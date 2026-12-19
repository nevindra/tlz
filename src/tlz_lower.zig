//! Lossless lowering from typed `.tlz` v0.1 (`CheckedSpec`) to standard
//! TLC-compatible TLA+ + CFG, plus bidirectional `SurfaceMap` (RFC-0001).

const std = @import("std");
const P = @import("tlz_parse.zig");
const T = @import("tlz_type.zig");

pub const Err = error{ LowerFailed, OutOfMemory };

pub const Diag = struct {
    msg: []const u8 = "",
    file: []const u8 = "",
    line: u32 = 0,
    col: u32 = 0,
    hint: ?[]const u8 = null,
};

pub const SurfaceVar = struct {
    name: []const u8,
    kind: T.VarKind,
    is_table: bool = false,
};

pub const HistKind = enum { once, historically, since, prev };

pub const HistMonitor = struct {
    var_name: []const u8,
    kind: HistKind,
    p_op: []const u8,
    q_op: ?[]const u8 = null,
    /// Non-null for per-entity quantified past-time monitors (`[dom_op -> BOOLEAN]`).
    dom_op: ?[]const u8 = null,
};

pub const GuardError = struct {
    action: []const u8,
    err_code: []const u8,
    pred_op: []const u8,
    expr_text: []const u8,
    line: u32,
};

/// Bidirectional surface metadata connecting lowered TLA+ internals back to
/// clean `.tlz` syntax for traces, `-trace-diff`, `tlz eval`, `tlz conform`,
/// `tlz audit`, and `tlz explain`.
pub const SurfaceMap = struct {
    spec_name: []const u8,
    profile_name: ?[]const u8 = null,
    vars: []const SurfaceVar = &.{},
    hist_monitors: []const HistMonitor = &.{},
    guard_errors: []const GuardError = &.{},
    law_names: []const []const u8 = &.{},
    witness_names: []const []const u8 = &.{},
    action_names: []const []const u8 = &.{},
    action_lines: []const u32 = &.{},
    fault_names: []const []const u8 = &.{},
    fault_lines: []const u32 = &.{},
    has_constraints: bool = false,

    pub fn isTableVar(sm: *const SurfaceMap, name: []const u8) bool {
        for (sm.vars) |v| if (std.mem.eql(u8, v.name, name)) return v.is_table;
        return false;
    }

    pub fn actionLine(sm: *const SurfaceMap, name: []const u8) ?u32 {
        for (sm.action_names, 0..) |nm, i| {
            if (std.mem.eql(u8, nm, name) and i < sm.action_lines.len) return sm.action_lines[i];
        }
        for (sm.fault_names, 0..) |nm, i| {
            if (std.mem.eql(u8, nm, name) and i < sm.fault_lines.len) return sm.fault_lines[i];
        }
        return null;
    }
};

pub const Lowered = struct {
    tla_src: []const u8,
    cfg_src: []const u8,
    surface: SurfaceMap,
};

const Lowerer = struct {
    a: std.mem.Allocator,
    cs: *const T.CheckedSpec,
    diag: *Diag,
    uniq: u32 = 0,
    /// Atomic `:sym` tags that belong to a mixed variant union (lower to `[tag |-> "sym"]`).
    mixed_syms: std.StringHashMapUnmanaged(void) = .empty,
    /// Symmetric set names whose `:sym` elements in `check` profiles become model values.
    sym_sets: std.StringHashMapUnmanaged(void) = .empty,
    /// Constant names emitted as TLA+ `CONSTANT`s (assigned in `.cfg`).
    cfg_consts: std.StringHashMapUnmanaged(*const P.Expr) = .empty,
    /// Needs recursive sum helpers
    need_sum_map: bool = false,
    need_sum_set: bool = false,
    /// Currently active `with target as alias:` mappings
    with_aliases: std.ArrayList(WithAlias) = .empty,
    /// Scoped local value types (pure/step params, `let` bindings) so Table/Map/Seq
    /// desugaring works identically on parameters and locals as on state variables.
    local_types: std.ArrayList(LocalType) = .empty,
    /// Past-time temporal monitor variables discovered in `law` blocks (#91).
    hist_defs: std.ArrayList(HistDef) = .empty,
    hist_by_key: std.StringHashMapUnmanaged(usize) = .empty,
    hist_by_expr: std.AutoHashMapUnmanaged(*const P.Expr, usize) = .empty,
    /// Named `require <cond> else :err_code` guards (RFC-0002 Phase 3).
    guard_errors: std.ArrayList(GuardError) = .empty,
    guard_error_defs: std.ArrayList([]const u8) = .empty,
    cur_action_name: []const u8 = "",
    cur_action_params: []const []const u8 = &.{},
    nested_guard_depth: u32 = 0,

    const QuantBind = struct {
        name: []const u8,
        dom_tla: []const u8,
    };

    const HistDef = struct {
        var_name: []const u8,
        kind: HistKind,
        p_op: []const u8,
        q_op: ?[]const u8 = null,
        p_expr: *const P.Expr,
        q_expr: ?*const P.Expr = null,
        param_name: ?[]const u8 = null,
        dom_op: ?[]const u8 = null,
        dom_tla: ?[]const u8 = null,
    };

    const WithAlias = struct {
        alias: []const u8,
        target: *const P.Expr,
    };

    const LocalType = struct {
        name: []const u8,
        ty: *const P.TypeExpr,
    };

    const StateEnv = struct {
        /// Current TLA+ expression string for each state variable (indexed like cs.vars)
        cur: [][]const u8,
        written: []bool,
        /// Accumulated local LET definitions (`name == expr`)
        lets: std.ArrayList(LetBind) = .empty,
        /// Accumulated guard conjuncts
        guards: std.ArrayList([]const u8) = .empty,

        const LetBind = struct { name: []const u8, expr: []const u8 };

        fn clone(e: *const StateEnv, a: std.mem.Allocator) !StateEnv {
            var out = StateEnv{
                .cur = try a.dupe([]const u8, e.cur),
                .written = try a.dupe(bool, e.written),
            };
            try out.lets.appendSlice(a, e.lets.items);
            try out.guards.appendSlice(a, e.guards.items);
            return out;
        }
    };

    fn fresh(l: *Lowerer, prefix: []const u8) ![]const u8 {
        l.uniq += 1;
        return std.fmt.allocPrint(l.a, "__{s}_{d}", .{ prefix, l.uniq });
    }

    fn safeLetName(l: *Lowerer, name: []const u8) Err![]const u8 {
        if (std.mem.eql(u8, name, "_")) return l.fresh("discard");
        return name;
    }

    fn fail(l: *Lowerer, line: u32, col: u32, comptime fmt: []const u8, args: anytype) Err {
        l.diag.* = .{
            .msg = std.fmt.allocPrint(l.a, fmt, args) catch "lowering error",
            .file = l.cs.spec_path,
            .line = line,
            .col = col,
        };
        return error.LowerFailed;
    }

    fn varIndex(l: *const Lowerer, name: []const u8) ?usize {
        for (l.cs.vars, 0..) |v, i| if (std.mem.eql(u8, v.name, name)) return i;
        return null;
    }

    fn lookupLocalType(l: *const Lowerer, name: []const u8) ?*const P.TypeExpr {
        var i = l.local_types.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, l.local_types.items[i].name, name)) return l.local_types.items[i].ty;
        }
        return null;
    }

    fn resolveExprType(l: *const Lowerer, e: *const P.Expr, depth: u32) ?*const P.TypeExpr {
        if (depth > 16) return null;
        return switch (e.data) {
            .ident => |nm| blk: {
                if (l.lookupLocalType(nm)) |ty| break :blk l.resolveTypeAlias(ty, 0);
                if (l.lookupWithAlias(nm)) |target| break :blk l.resolveExprType(target, depth + 1);
                if (l.cs.findVar(nm)) |vi| break :blk l.resolveTypeAlias(vi.ty, 0);
                break :blk null;
            },
            .prime => |inner| l.resolveExprType(inner, depth + 1),
            .field => |fd| blk: {
                if (l.resolveExprType(fd.target, depth + 1)) |tty| {
                    if (tty.data == .record) {
                        for (tty.data.record) |rf| {
                            if (std.mem.eql(u8, rf.name, fd.name)) break :blk l.resolveTypeAlias(rf.ty, 0);
                        }
                    }
                }
                break :blk null;
            },
            .index => |ix| blk: {
                if (l.resolveExprType(ix.target, depth + 1)) |tty| {
                    switch (tty.data) {
                        .table => |m| break :blk l.resolveTypeAlias(m.v, 0),
                        .map => |m| break :blk l.resolveTypeAlias(m.v, 0),
                        .seq => |sq| break :blk l.resolveTypeAlias(sq.elem, 0),
                        else => {},
                    }
                }
                break :blk null;
            },
            .call => |cl| blk: {
                if (cl.callee.data == .ident) {
                    if (l.cs.findPure(cl.callee.data.ident)) |pr| break :blk l.resolveTypeAlias(pr.ret, 0);
                }
                break :blk null;
            },
            .if_then_else => |x| l.resolveExprType(x.t, depth + 1) orelse l.resolveExprType(x.e, depth + 1),
            else => null,
        };
    }

    fn isTableExpr(l: *const Lowerer, e: *const P.Expr) bool {
        if (l.resolveExprType(e, 0)) |ty| return ty.data == .table;
        return false;
    }

    fn isSeqExpr(l: *const Lowerer, e: *const P.Expr) bool {
        if (l.resolveExprType(e, 0)) |ty| return ty.data == .seq;
        return false;
    }

    fn isMapExpr(l: *const Lowerer, e: *const P.Expr) bool {
        if (l.resolveExprType(e, 0)) |ty| return ty.data == .map;
        return false;
    }

    fn resolveTypeAlias(l: *const Lowerer, ty: *const P.TypeExpr, depth: u32) *const P.TypeExpr {
        if (depth > 16) return ty;
        if (ty.data == .named) {
            if (l.cs.findType(ty.data.named)) |r| return l.resolveTypeAlias(r, depth + 1);
        }
        return ty;
    }

    fn scanMixedVariants(l: *Lowerer, ty: *const P.TypeExpr) !void {
        switch (ty.data) {
            .variant => |arms| {
                var has_ctor = false;
                for (arms) |arm| if (arm == .ctor) {
                    has_ctor = true;
                    break;
                };
                if (has_ctor) {
                    for (arms) |arm| switch (arm) {
                        .sym => |s| try l.mixed_syms.put(l.a, s, {}),
                        .ctor => |ct| for (ct.fields) |f| try l.scanMixedVariants(f.ty),
                    };
                }
            },
            .record => |fs| for (fs) |f| try l.scanMixedVariants(f.ty),
            .tuple => |ts| for (ts) |et| try l.scanMixedVariants(et),
            .set => |et| try l.scanMixedVariants(et),
            .option => |et| try l.scanMixedVariants(et),
            .map => |m| {
                try l.scanMixedVariants(m.k);
                try l.scanMixedVariants(m.v);
            },
            .table => |m| {
                try l.scanMixedVariants(m.k);
                try l.scanMixedVariants(m.v);
            },
            .seq => |sq| try l.scanMixedVariants(sq.elem),
            else => {},
        }
    }

    /// Lowers a `.tlz` TypeExpr into a TLA+ domain set expression (for TypeOK & bindings).
    fn lowerTypeDomain(l: *Lowerer, ty: *const P.TypeExpr) Err![]const u8 {
        switch (ty.data) {
            .bool_ => return "BOOLEAN",
            .int_ => return "Int",
            .nat_ => return "Nat",
            .named => |nm| return nm,
            .range => |rg| {
                const lo = try l.lowerExpr(rg.lo, null);
                const hi = try l.lowerExpr(rg.hi, null);
                return std.fmt.allocPrint(l.a, "({s}..{s})", .{ lo, hi });
            },
            .variant => |arms| {
                var has_ctor = false;
                for (arms) |arm| if (arm == .ctor) {
                    has_ctor = true;
                    break;
                };
                if (!has_ctor) {
                    var s: std.ArrayList(u8) = .empty;
                    try s.append(l.a, '{');
                    for (arms, 0..) |arm, i| {
                        if (i > 0) try s.appendSlice(l.a, ", ");
                        try s.print(l.a, "\"{s}\"", .{arm.sym});
                    }
                    try s.append(l.a, '}');
                    return s.items;
                }
                var s: std.ArrayList(u8) = .empty;
                try s.append(l.a, '(');
                for (arms, 0..) |arm, i| {
                    if (i > 0) try s.appendSlice(l.a, " \\cup ");
                    switch (arm) {
                        .sym => |sym| try s.print(l.a, "{{[tag |-> \"{s}\"]}}", .{sym}),
                        .ctor => |ct| {
                            try s.print(l.a, "[tag: {{\"{s}\"}}", .{ct.name});
                            for (ct.fields) |f| {
                                const fd = try l.lowerTypeDomain(f.ty);
                                try s.print(l.a, ", {s}: {s}", .{ f.name, fd });
                            }
                            try s.append(l.a, ']');
                        },
                    }
                }
                try s.append(l.a, ')');
                return s.items;
            },
            .record => |fs| {
                var s: std.ArrayList(u8) = .empty;
                try s.append(l.a, '[');
                for (fs, 0..) |f, i| {
                    if (i > 0) try s.appendSlice(l.a, ", ");
                    const fd = try l.lowerTypeDomain(f.ty);
                    try s.print(l.a, "{s}: {s}", .{ f.name, fd });
                }
                try s.append(l.a, ']');
                return s.items;
            },
            .tuple => |ts| {
                var s: std.ArrayList(u8) = .empty;
                try s.append(l.a, '(');
                for (ts, 0..) |et, i| {
                    if (i > 0) try s.appendSlice(l.a, " \\X ");
                    try s.appendSlice(l.a, try l.lowerTypeDomain(et));
                }
                try s.append(l.a, ')');
                return s.items;
            },
            .set => |et| return std.fmt.allocPrint(l.a, "SUBSET ({s})", .{try l.lowerTypeDomain(et)}),
            .map => |m| return std.fmt.allocPrint(l.a, "[{s} -> {s}]", .{ try l.lowerTypeDomain(m.k), try l.lowerTypeDomain(m.v) }),
            .table => |m| {
                // RFC-0001 v4: Record-union slot so compile.zig's variantJoin packs into
                // a zero-heap __has-masked variant inside DomFn (100% symmetry-safe & TLC-valid).
                const kd = try l.lowerTypeDomain(m.k);
                const vd = try l.lowerTypeDomain(m.v);
                return std.fmt.allocPrint(l.a, "[{s} -> ({{[__present |-> FALSE]}} \\cup [__present: {{TRUE}}, __val: {s}])]", .{ kd, vd });
            },
            .option => |et| {
                const ed = try l.lowerTypeDomain(et);
                return std.fmt.allocPrint(l.a, "({{[__some |-> FALSE]}} \\cup [__some: {{TRUE}}, __val: {s}])", .{ed});
            },
            .seq => |sq| return std.fmt.allocPrint(l.a, "Seq({s})", .{try l.lowerTypeDomain(sq.elem)}),
        }
    }

    fn lookupWithAlias(l: *const Lowerer, name: []const u8) ?*const P.Expr {
        var i = l.with_aliases.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, l.with_aliases.items[i].alias, name)) return l.with_aliases.items[i].target;
        }
        return null;
    }

    /// Lowers a `.tlz` Expr to TLA+ source string.
    /// `env` is non-null inside action bodies so reads of state variables pick up
    /// their current SSA value `env.cur[vi]`.
    fn lowerExpr(l: *Lowerer, e: *const P.Expr, env: ?*const StateEnv) Err![]const u8 {
        switch (e.data) {
            .num => |n| return std.fmt.allocPrint(l.a, "{d}", .{n}),
            .boolean => |b| return if (b) "TRUE" else "FALSE",
            .str => |s| return std.fmt.allocPrint(l.a, "\"{s}\"", .{s}),
            .sym => |s| {
                if (l.mixed_syms.contains(s)) return std.fmt.allocPrint(l.a, "[tag |-> \"{s}\"]", .{s});
                return std.fmt.allocPrint(l.a, "\"{s}\"", .{s});
            },
            .ident => |nm| {
                if (std.mem.eql(u8, nm, "Bool")) return "BOOLEAN";
                if (std.mem.eql(u8, nm, "None")) return "[__some |-> FALSE]";
                if (l.lookupWithAlias(nm)) |target| return l.lowerExpr(target, env);
                if (env) |ev| {
                    if (l.varIndex(nm)) |vi| return ev.cur[vi];
                }
                return nm;
            },
            .prime => |inner| {
                const sub = try l.lowerExpr(inner, null);
                return std.fmt.allocPrint(l.a, "{s}'", .{sub});
            },
            .unop => |u| {
                if (u.op == .always and u.e.data == .call and u.e.data.call.callee.data == .ident and std.mem.eql(u8, u.e.data.call.callee.data.ident, "recoverable") and u.e.data.call.args.len == 1) {
                    const sub = try l.lowerExpr(u.e.data.call.args[0].val, env);
                    return std.fmt.allocPrint(l.a, "TLZ_RECOVERABLE({s})", .{sub});
                }
                const sub = try l.lowerExpr(u.e, env);
                return switch (u.op) {
                    .not => std.fmt.allocPrint(l.a, "(~({s}))", .{sub}),
                    .neg => std.fmt.allocPrint(l.a, "(-({s}))", .{sub}),
                    .eventually => std.fmt.allocPrint(l.a, "(<>({s}))", .{sub}),
                    .always => std.fmt.allocPrint(l.a, "([] ({s}))", .{sub}),
                };
            },
            .binop => |b| {
                // `tbl == {=>}` / `{=>} == tbl` / `tbl != {=>}` / `{=>} != tbl`,
                // and `tbl == { k => v, ... }` / `tbl == { k => v for k in ... }`
                if (b.op == .eq or b.op == .neq) {
                    const tbl_side: ?*const P.Expr =
                        if (l.isTableExpr(b.l) and b.r.data == .map_lit and b.r.data.map_lit.len == 0)
                            b.l
                        else if (l.isTableExpr(b.r) and b.l.data == .map_lit and b.l.data.map_lit.len == 0)
                            b.r
                        else
                            null;
                    if (tbl_side) |t_expr| {
                        const ts = try l.lowerExpr(t_expr, env);
                        const kv = try l.fresh("k");
                        if (b.op == .eq) {
                            return std.fmt.allocPrint(l.a, "(\\A {s} \\in DOMAIN {s} : ~{s}[{s}].__present)", .{ kv, ts, ts, kv });
                        } else {
                            return std.fmt.allocPrint(l.a, "(\\E {s} \\in DOMAIN {s} : {s}[{s}].__present)", .{ kv, ts, ts, kv });
                        }
                    }
                    const l_ty = l.resolveExprType(b.l, 0);
                    const r_ty = l.resolveExprType(b.r, 0);
                    if (l_ty != null and l_ty.?.data == .table and (b.r.data == .map_lit or b.r.data == .map_comp)) {
                        const ls = try l.lowerExpr(b.l, env);
                        const rs = try l.lowerTableExpr(b.r, l_ty.?.data.table.k, env);
                        return std.fmt.allocPrint(l.a, "({s} {s} {s})", .{ ls, if (b.op == .eq) "=" else "#", rs });
                    }
                    if (r_ty != null and r_ty.?.data == .table and (b.l.data == .map_lit or b.l.data == .map_comp)) {
                        const ls = try l.lowerTableExpr(b.l, r_ty.?.data.table.k, env);
                        const rs = try l.lowerExpr(b.r, env);
                        return std.fmt.allocPrint(l.a, "({s} {s} {s})", .{ ls, if (b.op == .eq) "=" else "#", rs });
                    }
                }
                // Special-case `k in tbl` / `k not in tbl` for Table[K, V]!
                if ((b.op == .in_ or b.op == .not_in) and l.isTableExpr(b.r)) {
                    const ks = try l.lowerExpr(b.l, env);
                    const ts = try l.lowerExpr(b.r, env);
                    if (b.op == .in_) {
                        return std.fmt.allocPrint(l.a, "(({s} \\in DOMAIN {s}) /\\ {s}[{s}].__present)", .{ ks, ts, ts, ks });
                    } else {
                        return std.fmt.allocPrint(l.a, "(~(({s} \\in DOMAIN {s}) /\\ {s}[{s}].__present))", .{ ks, ts, ts, ks });
                    }
                }
                // `k in map` -> `k \in DOMAIN map`
                if ((b.op == .in_ or b.op == .not_in) and l.isMapExpr(b.r)) {
                    const ks = try l.lowerExpr(b.l, env);
                    const ms = try l.lowerExpr(b.r, env);
                    return std.fmt.allocPrint(l.a, "({s} {s} DOMAIN {s})", .{ ks, if (b.op == .in_) "\\in" else "\\notin", ms });
                }
                const ls = try l.lowerExpr(b.l, env);
                const rs = try l.lowerExpr(b.r, env);
                const op = switch (b.op) {
                    .leads_to => " ~> ",
                    .implies => " => ",
                    .or_ => " \\/ ",
                    .and_ => " /\\ ",
                    .eq => " = ",
                    .neq => " # ",
                    .lt => " < ",
                    .le => " <= ",
                    .gt => " > ",
                    .ge => " >= ",
                    .in_ => " \\in ",
                    .not_in => " \\notin ",
                    .dotdot => "..",
                    .plus => " + ",
                    .minus => " - ",
                    .times => " * ",
                    .fdiv => " \\div ",
                    .mod => " % ",
                };
                return std.fmt.allocPrint(l.a, "({s}{s}{s})", .{ ls, op, rs });
            },
            .if_then_else => |x| {
                return std.fmt.allocPrint(l.a, "(IF {s} THEN {s} ELSE {s})", .{
                    try l.lowerExpr(x.c, env),
                    try l.lowerExpr(x.t, env),
                    try l.lowerExpr(x.e, env),
                });
            },
            .let_expr => |le| {
                const val_s = try l.lowerExpr(le.val, env);
                const saved_locals = l.local_types.items.len;
                defer l.local_types.shrinkRetainingCapacity(saved_locals);
                if (l.resolveExprType(le.val, 0)) |lty| {
                    try l.local_types.append(l.a, .{ .name = le.name, .ty = lty });
                }
                const lname = try l.safeLetName(le.name);
                return std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{
                    lname,
                    val_s,
                    try l.lowerExpr(le.body, env),
                });
            },
            .quant => |q| return l.lowerQuant(q.kind, q.binds, q.body, env),
            .agg => |ag| return l.lowerAgg(ag, env),
            .set_lit => |xs| {
                var s: std.ArrayList(u8) = .empty;
                try s.append(l.a, '{');
                for (xs, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(l.a, ", ");
                    try s.appendSlice(l.a, try l.lowerExpr(x, env));
                }
                try s.append(l.a, '}');
                return s.items;
            },
            .seq_lit => |xs| {
                var s: std.ArrayList(u8) = .empty;
                try s.appendSlice(l.a, "<<");
                for (xs, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(l.a, ", ");
                    try s.appendSlice(l.a, try l.lowerExpr(x, env));
                }
                try s.appendSlice(l.a, ">>");
                return s.items;
            },
            .tuple_lit => |xs| {
                var s: std.ArrayList(u8) = .empty;
                try s.appendSlice(l.a, "<<");
                for (xs, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(l.a, ", ");
                    try s.appendSlice(l.a, try l.lowerExpr(x, env));
                }
                try s.appendSlice(l.a, ">>");
                return s.items;
            },
            .set_comp => |sc| return l.lowerSetComp(sc.expr, sc.binds, sc.filter, env),
            .map_lit => |ms| {
                if (ms.len == 0) return "[x \\in {} |-> 0]";
                const kv = try l.fresh("k");
                var dom: std.ArrayList(u8) = .empty;
                try dom.append(l.a, '{');
                const keys = try l.a.alloc([]const u8, ms.len);
                const vals = try l.a.alloc([]const u8, ms.len);
                for (ms, 0..) |m, i| {
                    keys[i] = try l.lowerExpr(m.key, env);
                    vals[i] = try l.lowerExpr(m.val, env);
                    if (i > 0) try dom.appendSlice(l.a, ", ");
                    try dom.appendSlice(l.a, keys[i]);
                }
                try dom.append(l.a, '}');
                var body = vals[ms.len - 1];
                var i: usize = ms.len - 1;
                while (i > 0) {
                    i -= 1;
                    body = try std.fmt.allocPrint(l.a, "IF {s} = {s} THEN {s} ELSE {s}", .{ kv, keys[i], vals[i], body });
                }
                return std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> {s}]", .{ kv, dom.items, body });
            },
            .map_comp => |mc| {
                if (mc.binds.len != 1 or mc.binds[0].names.len != 1) {
                    return l.fail(e.line, e.col, "map comprehension must bind a single key variable", .{});
                }
                const kn = mc.binds[0].names[0];
                const dom = try l.lowerExpr(mc.binds[0].domain, env);
                const val = try l.lowerExpr(mc.val, env);
                if (mc.filter) |flt| {
                    const fs = try l.lowerExpr(flt, env);
                    return std.fmt.allocPrint(l.a, "[{s} \\in {{ {s} \\in {s} : {s} }} |-> {s}]", .{ kn, kn, dom, fs, val });
                }
                return std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> {s}]", .{ kn, dom, val });
            },
            .rec_lit => |rc| {
                if (rc.spread) |sp| {
                    const base = try l.lowerExpr(sp, env);
                    if (rc.fields.len == 0) return base;
                    var s: std.ArrayList(u8) = .empty;
                    try s.print(l.a, "[{s} EXCEPT ", .{base});
                    for (rc.fields, 0..) |f, i| {
                        if (i > 0) try s.appendSlice(l.a, ", ");
                        try s.print(l.a, "!.{s} = {s}", .{ f.name, try l.lowerExpr(f.val, env) });
                    }
                    try s.append(l.a, ']');
                    return s.items;
                }
                var s: std.ArrayList(u8) = .empty;
                try s.append(l.a, '[');
                for (rc.fields, 0..) |f, i| {
                    if (i > 0) try s.appendSlice(l.a, ", ");
                    try s.print(l.a, "{s} |-> {s}", .{ f.name, try l.lowerExpr(f.val, env) });
                }
                try s.append(l.a, ']');
                return s.items;
            },
            .field => |fd| {
                if (std.mem.eql(u8, fd.name, "len")) {
                    const tgt = try l.lowerExpr(fd.target, env);
                    if (l.isSeqExpr(fd.target)) return std.fmt.allocPrint(l.a, "Len({s})", .{tgt});
                    if (l.isTableExpr(fd.target)) {
                        const k = try l.fresh("k");
                        return std.fmt.allocPrint(l.a, "Cardinality({{ {s} \\in DOMAIN {s} : {s}[{s}].__present }})", .{ k, tgt, tgt, k });
                    }
                    if (l.isMapExpr(fd.target)) return std.fmt.allocPrint(l.a, "Cardinality(DOMAIN {s})", .{tgt});
                    return std.fmt.allocPrint(l.a, "Cardinality({s})", .{tgt});
                }
                if (std.mem.eql(u8, fd.name, "keys")) {
                    const tgt = try l.lowerExpr(fd.target, env);
                    if (l.isTableExpr(fd.target)) {
                        const k = try l.fresh("k");
                        return std.fmt.allocPrint(l.a, "{{ {s} \\in DOMAIN {s} : {s}[{s}].__present }}", .{ k, tgt, tgt, k });
                    }
                    return std.fmt.allocPrint(l.a, "(DOMAIN {s})", .{tgt});
                }
                if (std.mem.eql(u8, fd.name, "values")) {
                    const tgt = try l.lowerExpr(fd.target, env);
                    const k = try l.fresh("k");
                    if (l.isTableExpr(fd.target)) {
                        const tk = try l.fresh("tk");
                        return std.fmt.allocPrint(l.a, "{{ {s}[{s}].__val : {s} \\in {{ {s} \\in DOMAIN {s} : {s}[{s}].__present }} }}", .{ tgt, k, k, tk, tgt, tgt, tk });
                    }
                    return std.fmt.allocPrint(l.a, "{{ {s}[{s}] : {s} \\in DOMAIN {s} }}", .{ tgt, k, k, tgt });
                }
                const tgt = try l.lowerExpr(fd.target, env);
                return std.fmt.allocPrint(l.a, "{s}.{s}", .{ tgt, fd.name });
            },
            .index => |ix| {
                const tgt = try l.lowerExpr(ix.target, env);
                const idx = try l.lowerExpr(ix.idx, env);
                if (l.isTableExpr(ix.target)) {
                    return std.fmt.allocPrint(l.a, "{s}[{s}].__val", .{ tgt, idx });
                }
                return std.fmt.allocPrint(l.a, "{s}[{s}]", .{ tgt, idx });
            },
            .call => |cl| {
                if (cl.callee.data == .ident) {
                    const fnm = cl.callee.data.ident;
                    // Built-in Option constructor `Some(x)`
                    if (std.mem.eql(u8, fnm, "Some") and cl.args.len == 1) {
                        return std.fmt.allocPrint(l.a, "[__some |-> TRUE, __val |-> {s}]", .{try l.lowerExpr(cl.args[0].val, env)});
                    }
                    // Built-in `min(a, b)` / `max(a, b)`
                    if (std.mem.eql(u8, fnm, "min") and cl.args.len == 2) {
                        const a0 = try l.lowerExpr(cl.args[0].val, env);
                        const a1 = try l.lowerExpr(cl.args[1].val, env);
                        return std.fmt.allocPrint(l.a, "(IF {s} <= {s} THEN {s} ELSE {s})", .{ a0, a1, a0, a1 });
                    }
                    if (std.mem.eql(u8, fnm, "max") and cl.args.len == 2) {
                        const a0 = try l.lowerExpr(cl.args[0].val, env);
                        const a1 = try l.lowerExpr(cl.args[1].val, env);
                        return std.fmt.allocPrint(l.a, "(IF {s} >= {s} THEN {s} ELSE {s})", .{ a0, a1, a0, a1 });
                    }
                    // #91: Past-time monitors (`once`, `historically`, `since`, `prev`) & `recoverable`
                    if (std.mem.eql(u8, fnm, "recoverable") and cl.args.len == 1) {
                        return std.fmt.allocPrint(l.a, "TLZ_RECOVERABLE({s})", .{try l.lowerExpr(cl.args[0].val, env)});
                    }
                    if ((std.mem.eql(u8, fnm, "once") or std.mem.eql(u8, fnm, "historically") or std.mem.eql(u8, fnm, "prev")) and cl.args.len == 1) {
                        if (l.hist_by_expr.get(e)) |idx| {
                            const hd = l.hist_defs.items[idx];
                            if (hd.param_name) |pn| return std.fmt.allocPrint(l.a, "{s}[{s}]", .{ hd.var_name, pn });
                            return hd.var_name;
                        }
                    }
                    if (std.mem.eql(u8, fnm, "since") and cl.args.len == 2) {
                        if (l.hist_by_expr.get(e)) |idx| {
                            const hd = l.hist_defs.items[idx];
                            if (hd.param_name) |pn| return std.fmt.allocPrint(l.a, "{s}[{s}]", .{ hd.var_name, pn });
                            return hd.var_name;
                        }
                    }
                    // Variant constructor `Prepared(rm: r)` -> `[tag |-> "Prepared", rm |-> r]`
                    if (l.cs.findCtor(fnm)) |ct| {
                        var s: std.ArrayList(u8) = .empty;
                        try s.print(l.a, "[tag |-> \"{s}\"", .{ct.name});
                        for (cl.args, 0..) |arg, idx| {
                            const field_name = arg.name orelse if (idx < ct.fields.len) ct.fields[idx].name else return l.fail(e.line, e.col, "too many arguments to variant '{s}'", .{fnm});
                            try s.print(l.a, ", {s} |-> {s}", .{ field_name, try l.lowerExpr(arg.val, env) });
                        }
                        try s.append(l.a, ']');
                        return s.items;
                    }
                    // Pure function call
                    const pure_decl = l.cs.findPure(fnm);
                    var s: std.ArrayList(u8) = .empty;
                    try s.appendSlice(l.a, fnm);
                    if (cl.args.len > 0) {
                        try s.append(l.a, '(');
                        for (cl.args, 0..) |arg, idx| {
                            if (idx > 0) try s.appendSlice(l.a, ", ");
                            const arg_s = blk: {
                                if (pure_decl) |pd| if (idx < pd.params.len) {
                                    const pty = l.resolveTypeAlias(pd.params[idx].ty, 0);
                                    if (pty.data == .table) break :blk try l.lowerTableExpr(arg.val, pty.data.table.k, env);
                                };
                                break :blk try l.lowerExpr(arg.val, env);
                            };
                            try s.appendSlice(l.a, arg_s);
                        }
                        try s.append(l.a, ')');
                    }
                    return s.items;
                }
                if (cl.callee.data == .field) {
                    const fd = cl.callee.data.field;
                    if (std.mem.eql(u8, fd.name, "slice") and cl.args.len == 2) {
                        const tgt = try l.lowerExpr(fd.target, env);
                        const lo = try l.lowerExpr(cl.args[0].val, env);
                        const hi = try l.lowerExpr(cl.args[1].val, env);
                        return std.fmt.allocPrint(l.a, "SubSeq({s}, {s}, {s})", .{ tgt, lo, hi });
                    }
                }
                return l.fail(e.line, e.col, "unsupported call expression", .{});
            },
            .match_expr => |me| {
                const sv = try l.fresh("m");
                const scrut = try l.lowerExpr(me.scrutinee, env);
                var body: []const u8 = "CHOOSE _never \\in {} : TRUE";
                var idx = me.arms.len;
                while (idx > 0) {
                    idx -= 1;
                    const arm = me.arms[idx];
                    const arm_body = try l.lowerExpr(arm.body, env);
                    if (arm.pat == .wildcard and arm.guard == null) {
                        body = arm_body;
                    } else {
                        const cond = try l.lowerMatchCond(sv, arm.pat, arm.guard, env);
                        const wrapped = try l.wrapMatchBinds(sv, arm.pat, arm_body);
                        body = try std.fmt.allocPrint(l.a, "(IF {s} THEN {s} ELSE {s})", .{ cond, wrapped, body });
                    }
                }
                return std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{ sv, scrut, body });
            },
            .within => |w| {
                switch (w.body.data) {
                    .binop => |b| if (b.op == .leads_to) {
                        const ps = try l.lowerExpr(b.l, env);
                        const qs = try l.lowerExpr(b.r, env);
                        return std.fmt.allocPrint(l.a, "TLZ_WITHIN_LEADSTO({d}, {s}, {s})", .{ w.bound, ps, qs });
                    },
                    .unop => |u| if (u.op == .eventually) {
                        const qs = try l.lowerExpr(u.e, env);
                        return std.fmt.allocPrint(l.a, "TLZ_WITHIN_EVENTUALLY({d}, {s})", .{ w.bound, qs });
                    },
                    else => {},
                }
                return l.fail(e.line, e.col, "within({d}) body must be `P ~> Q` or `eventually Q`", .{w.bound});
            },
        }
    }

    fn lowerMatchCond(l: *Lowerer, sv: []const u8, pat: P.MatchPat, guard: ?*const P.Expr, env: ?*const StateEnv) Err![]const u8 {
        const base = switch (pat) {
            .wildcard => "TRUE",
            .sym => |s| if (l.mixed_syms.contains(s))
                try std.fmt.allocPrint(l.a, "({s}.tag = \"{s}\")", .{ sv, s })
            else
                try std.fmt.allocPrint(l.a, "({s} = \"{s}\")", .{ sv, s }),
            .num => |n| try std.fmt.allocPrint(l.a, "({s} = {d})", .{ sv, n }),
            .boolean => |b| try std.fmt.allocPrint(l.a, "({s} = {s})", .{ sv, if (b) "TRUE" else "FALSE" }),
            .ident => |nm| if (std.mem.eql(u8, nm, "None"))
                try std.fmt.allocPrint(l.a, "(~{s}.__some)", .{sv})
            else
                "TRUE",
            .variant => |v| if (std.mem.eql(u8, v.tag, "Some"))
                try std.fmt.allocPrint(l.a, "({s}.__some)", .{sv})
            else
                try std.fmt.allocPrint(l.a, "({s}.tag = \"{s}\")", .{ sv, v.tag }),
        };
        if (guard) |g| {
            const gs = try l.lowerExpr(g, env);
            const gwrap = try l.wrapMatchBinds(sv, pat, gs);
            return std.fmt.allocPrint(l.a, "({s} /\\ {s})", .{ base, gwrap });
        }
        return base;
    }

    fn wrapMatchBinds(l: *Lowerer, sv: []const u8, pat: P.MatchPat, inner: []const u8) Err![]const u8 {
        switch (pat) {
            .ident => |nm| {
                if (std.mem.eql(u8, nm, "None")) return inner;
                return std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{ nm, sv, inner });
            },
            .variant => |v| {
                if (v.fields.len == 0) return inner;
                if (std.mem.eql(u8, v.tag, "Some")) {
                    return std.fmt.allocPrint(l.a, "(LET {s} == {s}.__val IN {s})", .{ v.fields[0], sv, inner });
                }
                const ct = l.cs.findCtor(v.tag) orelse return l.fail(0, 0, "unknown variant '{s}' in match pattern", .{v.tag});
                var s: std.ArrayList(u8) = .empty;
                try s.appendSlice(l.a, "(LET ");
                for (v.fields, 0..) |bn, i| {
                    if (i >= ct.fields.len) return l.fail(0, 0, "too many bindings for variant '{s}'", .{v.tag});
                    if (i > 0) try s.append(l.a, ' ');
                    try s.print(l.a, "{s} == {s}.{s}", .{ bn, sv, ct.fields[i].name });
                }
                try s.print(l.a, " IN {s})", .{inner});
                return s.items;
            },
            else => return inner,
        }
    }

    /// Lowers `all` / `any` / `no`, iterating by key for `tbl.values` / `map.values`
    /// so equal values never deduplicate and `compile.zig` stays on the fast path.
    fn lowerQuant(l: *Lowerer, kind: P.QuantKind, binds: []const P.BindParam, body: *const P.Expr, env: ?*const StateEnv) Err![]const u8 {
        if (binds.len == 1 and binds[0].names.len == 1 and binds[0].domain.data == .field and std.mem.eql(u8, binds[0].domain.data.field.name, "values")) {
            const target = binds[0].domain.data.field.target;
            const vname = binds[0].names[0];
            const kv = try l.fresh("k");
            const ts = try l.lowerExpr(target, env);
            const saved_locals = l.local_types.items.len;
            defer l.local_types.shrinkRetainingCapacity(saved_locals);
            if (l.resolveExprType(target, 0)) |tty| {
                switch (tty.data) {
                    .table => |m| try l.local_types.append(l.a, .{ .name = vname, .ty = l.resolveTypeAlias(m.v, 0) }),
                    .map => |m| try l.local_types.append(l.a, .{ .name = vname, .ty = l.resolveTypeAlias(m.v, 0) }),
                    else => {},
                }
            }
            const bs = try l.lowerExpr(body, env);
            if (l.isTableExpr(target)) {
                return switch (kind) {
                    .all => std.fmt.allocPrint(l.a, "(\\A {s} \\in DOMAIN {s} : {s}[{s}].__present => (LET {s} == {s}[{s}].__val IN {s}))", .{ kv, ts, ts, kv, vname, ts, kv, bs }),
                    .any => std.fmt.allocPrint(l.a, "(\\E {s} \\in DOMAIN {s} : {s}[{s}].__present /\\ (LET {s} == {s}[{s}].__val IN {s}))", .{ kv, ts, ts, kv, vname, ts, kv, bs }),
                    .no => std.fmt.allocPrint(l.a, "(\\A {s} \\in DOMAIN {s} : {s}[{s}].__present => (LET {s} == {s}[{s}].__val IN ~({s})))", .{ kv, ts, ts, kv, vname, ts, kv, bs }),
                };
            }
            if (l.isMapExpr(target)) {
                return switch (kind) {
                    .all => std.fmt.allocPrint(l.a, "(\\A {s} \\in DOMAIN {s} : (LET {s} == {s}[{s}] IN {s}))", .{ kv, ts, vname, ts, kv, bs }),
                    .any => std.fmt.allocPrint(l.a, "(\\E {s} \\in DOMAIN {s} : (LET {s} == {s}[{s}] IN {s}))", .{ kv, ts, vname, ts, kv, bs }),
                    .no => std.fmt.allocPrint(l.a, "(\\A {s} \\in DOMAIN {s} : (LET {s} == {s}[{s}] IN ~({s})))", .{ kv, ts, vname, ts, kv, bs }),
                };
            }
        }
        const quant_kw = switch (kind) {
            .all, .no => "\\A",
            .any => "\\E",
        };
        var s: std.ArrayList(u8) = .empty;
        try s.print(l.a, "({s} ", .{quant_kw});
        for (binds, 0..) |b, i| {
            if (i > 0) try s.appendSlice(l.a, ", ");
            for (b.names, 0..) |nm, j| {
                if (j > 0) try s.appendSlice(l.a, ", ");
                try s.appendSlice(l.a, nm);
            }
            try s.print(l.a, " \\in {s}", .{try l.lowerExpr(b.domain, env)});
        }
        const bs = try l.lowerExpr(body, env);
        if (kind == .no) {
            try s.print(l.a, " : ~({s}))", .{bs});
        } else {
            try s.print(l.a, " : {s})", .{bs});
        }
        return s.items;
    }

    /// RFC-0001 v4 Section 3.3 #9: Multiplicity-preserving `sum(...)` & `union(...)`
    /// ALWAYS fold by key/index/element, NEVER over a deduplicated image set.
    fn lowerAgg(l: *Lowerer, ag: anytype, env: ?*const StateEnv) Err![]const u8 {
        if (ag.kind == .union_) {
            if (ag.direct) |d| {
                return std.fmt.allocPrint(l.a, "(UNION ({s}))", .{try l.lowerExpr(d, env)});
            }
            const sc = try l.lowerSetComp(ag.expr.?, ag.binds, ag.filter, env);
            return std.fmt.allocPrint(l.a, "(UNION {s})", .{sc});
        }
        // `sum(...)`:
        if (ag.direct) |d| {
            if (d.data == .field and std.mem.eql(u8, d.data.field.name, "values")) {
                l.need_sum_map = true;
                const tgt = d.data.field.target;
                const ts = try l.lowerExpr(tgt, env);
                if (l.isTableExpr(tgt)) {
                    const k = try l.fresh("k");
                    return std.fmt.allocPrint(l.a, "__SumMap({{ {s} \\in DOMAIN {s} : {s}[{s}].__present }}, [{s} \\in DOMAIN {s} |-> IF {s}[{s}].__present THEN {s}[{s}].__val ELSE 0])", .{ k, ts, ts, k, k, ts, ts, k, ts, k });
                }
                return std.fmt.allocPrint(l.a, "__SumMap(DOMAIN {s}, {s})", .{ ts, ts });
            }
            l.need_sum_set = true;
            return std.fmt.allocPrint(l.a, "__SumSet({s})", .{try l.lowerExpr(d, env)});
        }
        // Comprehension `sum(expr for x in dom [where filt])`
        l.need_sum_map = true;
        if (ag.binds.len != 1 or ag.binds[0].names.len != 1) {
            return l.fail(ag.expr.?.line, ag.expr.?.col, "sum comprehension currently supports a single bound variable", .{});
        }
        const xname = ag.binds[0].names[0];
        const dom = ag.binds[0].domain;
        const saved_locals = l.local_types.items.len;
        defer l.local_types.shrinkRetainingCapacity(saved_locals);
        if (dom.data == .field and std.mem.eql(u8, dom.data.field.name, "values")) {
            if (l.resolveExprType(dom.data.field.target, 0)) |tty| {
                switch (tty.data) {
                    .table => |m| try l.local_types.append(l.a, .{ .name = xname, .ty = l.resolveTypeAlias(m.v, 0) }),
                    .map => |m| try l.local_types.append(l.a, .{ .name = xname, .ty = l.resolveTypeAlias(m.v, 0) }),
                    else => {},
                }
            }
        } else if (l.resolveExprType(dom, 0)) |dty| {
            if (dty.data == .seq) try l.local_types.append(l.a, .{ .name = xname, .ty = l.resolveTypeAlias(dty.data.seq.elem, 0) });
        }
        const es = try l.lowerExpr(ag.expr.?, env);
        const fs_opt: ?[]const u8 = if (ag.filter) |flt| try l.lowerExpr(flt, env) else null;

        if (dom.data == .field and std.mem.eql(u8, dom.data.field.name, "values")) {
            const tgt = dom.data.field.target;
            const ts = try l.lowerExpr(tgt, env);
            const kv = try l.fresh("k");
            if (l.isTableExpr(tgt)) {
                const pred = if (fs_opt) |fs|
                    try std.fmt.allocPrint(l.a, "{s}[{s}].__present /\\ (LET {s} == {s}[{s}].__val IN {s})", .{ ts, kv, xname, ts, kv, fs })
                else
                    try std.fmt.allocPrint(l.a, "{s}[{s}].__present", .{ ts, kv });
                return std.fmt.allocPrint(l.a, "__SumMap({{ {s} \\in DOMAIN {s} : {s} }}, [{s} \\in DOMAIN {s} |-> IF {s}[{s}].__present THEN (LET {s} == {s}[{s}].__val IN {s}) ELSE 0])", .{
                    kv, ts, pred, kv, ts, ts, kv, xname, ts, kv, es,
                });
            }
            const set_s = if (fs_opt) |fs|
                try std.fmt.allocPrint(l.a, "{{ {s} \\in DOMAIN {s} : (LET {s} == {s}[{s}] IN {s}) }}", .{ kv, ts, xname, ts, kv, fs })
            else
                try std.fmt.allocPrint(l.a, "DOMAIN {s}", .{ts});
            return std.fmt.allocPrint(l.a, "__SumMap({s}, [{s} \\in DOMAIN {s} |-> (LET {s} == {s}[{s}] IN {s})])", .{
                set_s, kv, ts, xname, ts, kv, es,
            });
        }

        if (l.isSeqExpr(dom)) {
            const sq = try l.lowerExpr(dom, env);
            const iv = try l.fresh("i");
            const set_s = if (fs_opt) |fs|
                try std.fmt.allocPrint(l.a, "{{ {s} \\in 1..Len({s}) : (LET {s} == {s}[{s}] IN {s}) }}", .{ iv, sq, xname, sq, iv, fs })
            else
                try std.fmt.allocPrint(l.a, "(1..Len({s}))", .{sq});
            return std.fmt.allocPrint(l.a, "__SumMap({s}, [{s} \\in 1..Len({s}) |-> (LET {s} == {s}[{s}] IN {s})])", .{
                set_s, iv, sq, xname, sq, iv, es,
            });
        }

        const ds = try l.lowerExpr(dom, env);
        const set_s = if (fs_opt) |fs|
            try std.fmt.allocPrint(l.a, "{{ {s} \\in {s} : {s} }}", .{ xname, ds, fs })
        else
            ds;
        return std.fmt.allocPrint(l.a, "__SumMap({s}, [{s} \\in {s} |-> {s}])", .{ set_s, xname, ds, es });
    }

    fn lowerSetComp(l: *Lowerer, expr: *const P.Expr, binds: []const P.BindParam, filter: ?*const P.Expr, env: ?*const StateEnv) Err![]const u8 {
        if (binds.len == 1 and binds[0].names.len == 1) {
            const x = binds[0].names[0];
            const dom = try l.lowerExpr(binds[0].domain, env);
            const es = try l.lowerExpr(expr, env);
            if (filter) |flt| {
                const fs = try l.lowerExpr(flt, env);
                if (expr.data == .ident and std.mem.eql(u8, expr.data.ident, x)) {
                    return std.fmt.allocPrint(l.a, "{{ {s} \\in {s} : {s} }}", .{ x, dom, fs });
                }
                return std.fmt.allocPrint(l.a, "{{ {s} : {s} \\in {{ {s} \\in {s} : {s} }} }}", .{ es, x, x, dom, fs });
            }
            return std.fmt.allocPrint(l.a, "{{ {s} : {s} \\in {s} }}", .{ es, x, dom });
        }
        return l.fail(expr.line, expr.col, "set comprehension currently supports a single bound variable", .{});
    }

    /// Lowers a non-empty `Map[K, V]` literal using the declared finite key domain `K`
    /// so `compile.zig` shares the exact `DomFn` domain ID with `TypeOK` under `--strict-pack`.
    fn lowerMapLitWithDom(l: *Lowerer, ms: []const P.MapEntry, key_ty: *const P.TypeExpr, env: ?*const StateEnv) Err![]const u8 {
        const kd = try l.lowerTypeDomain(key_ty);
        const kv = try l.fresh("k");
        const keys = try l.a.alloc([]const u8, ms.len);
        const vals = try l.a.alloc([]const u8, ms.len);
        for (ms, 0..) |m, i| {
            keys[i] = try l.lowerExpr(m.key, env);
            vals[i] = try l.lowerExpr(m.val, env);
        }
        var body = vals[ms.len - 1];
        var i: usize = ms.len - 1;
        while (i > 0) {
            i -= 1;
            body = try std.fmt.allocPrint(l.a, "IF {s} = {s} THEN {s} ELSE {s}", .{ kv, keys[i], vals[i], body });
        }
        return std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> {s}]", .{ kv, kd, body });
    }

    /// Lowers an expression whose expected type is `Table[key_ty, V]` so map literals (`{=>}`,
    /// `{ k => v, ... }`) and comprehensions (`{ k => v for k in ... }`) always produce a
    /// full-domain `[k \in key_dom |-> [__present |-> ...]]` function matching `TypeOK` and
    /// `compile.zig`'s zero-heap `DomFn` packing.
    fn lowerTableExpr(l: *Lowerer, e: *const P.Expr, key_ty: *const P.TypeExpr, env: ?*const StateEnv) Err![]const u8 {
        switch (e.data) {
            .map_lit => |ms| {
                const kd = try l.lowerTypeDomain(key_ty);
                const kv = try l.fresh("k");
                if (ms.len == 0) {
                    return std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> [__present |-> FALSE]]", .{ kv, kd });
                }
                var body: []const u8 = "[__present |-> FALSE]";
                var i = ms.len;
                while (i > 0) {
                    i -= 1;
                    const ks = try l.lowerExpr(ms[i].key, env);
                    const vs = try l.lowerExpr(ms[i].val, env);
                    body = try std.fmt.allocPrint(l.a, "IF {s} = {s} THEN [__present |-> TRUE, __val |-> {s}] ELSE {s}", .{ kv, ks, vs, body });
                }
                return std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> {s}]", .{ kv, kd, body });
            },
            .map_comp => |mc| {
                if (mc.binds.len != 1 or mc.binds[0].names.len != 1) {
                    return l.fail(e.line, e.col, "map comprehension must bind a single key variable", .{});
                }
                const kd = try l.lowerTypeDomain(key_ty);
                const kn = mc.binds[0].names[0];
                const dom_s = try l.lowerExpr(mc.binds[0].domain, env);
                const vs = try l.lowerExpr(mc.val, env);
                if (mc.filter == null and std.mem.eql(u8, dom_s, kd)) {
                    return std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> [__present |-> TRUE, __val |-> {s}]]", .{ kn, kd, vs });
                }
                const cond: []const u8 = blk: {
                    if (mc.filter) |flt| {
                        const fs = try l.lowerExpr(flt, env);
                        if (std.mem.eql(u8, dom_s, kd)) break :blk fs;
                        break :blk try std.fmt.allocPrint(l.a, "(({s} \\in {s}) /\\ ({s}))", .{ kn, dom_s, fs });
                    }
                    break :blk try std.fmt.allocPrint(l.a, "({s} \\in {s})", .{ kn, dom_s });
                };
                return std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> IF {s} THEN [__present |-> TRUE, __val |-> {s}] ELSE [__present |-> FALSE]]", .{ kn, kd, cond, vs });
            },
            .if_then_else => |x| {
                return std.fmt.allocPrint(l.a, "(IF {s} THEN {s} ELSE {s})", .{
                    try l.lowerExpr(x.c, env),
                    try l.lowerTableExpr(x.t, key_ty, env),
                    try l.lowerTableExpr(x.e, key_ty, env),
                });
            },
            .let_expr => |le| {
                const val_s = try l.lowerExpr(le.val, env);
                const saved_locals = l.local_types.items.len;
                defer l.local_types.shrinkRetainingCapacity(saved_locals);
                if (l.resolveExprType(le.val, 0)) |lty| {
                    try l.local_types.append(l.a, .{ .name = le.name, .ty = lty });
                }
                return std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{
                    le.name,
                    val_s,
                    try l.lowerTableExpr(le.body, key_ty, env),
                });
            },
            .match_expr => |me| {
                const sv = try l.fresh("m");
                const scrut = try l.lowerExpr(me.scrutinee, env);
                var body: []const u8 = "CHOOSE _never \\in {} : TRUE";
                var idx = me.arms.len;
                while (idx > 0) {
                    idx -= 1;
                    const arm = me.arms[idx];
                    const arm_body = try l.lowerTableExpr(arm.body, key_ty, env);
                    if (arm.pat == .wildcard and arm.guard == null) {
                        body = arm_body;
                    } else {
                        const cond = try l.lowerMatchCond(sv, arm.pat, arm.guard, env);
                        const wrapped = try l.wrapMatchBinds(sv, arm.pat, arm_body);
                        body = try std.fmt.allocPrint(l.a, "(IF {s} THEN {s} ELSE {s})", .{ cond, wrapped, body });
                    }
                }
                return std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{ sv, scrut, body });
            },
            else => return l.lowerExpr(e, env),
        }
    }

    // ---- Statement / Action Lowering ----

    fn newStateEnv(l: *Lowerer) !StateEnv {
        const cur = try l.a.alloc([]const u8, l.cs.vars.len);
        const written = try l.a.alloc(bool, l.cs.vars.len);
        for (l.cs.vars, 0..) |v, i| {
            cur[i] = v.name;
            written[i] = false;
        }
        return .{ .cur = cur, .written = written };
    }

    fn emitLeaf(l: *Lowerer, env: *const StateEnv, rejected: bool) Err![]const u8 {
        if (rejected) return "FALSE";
        var parts: std.ArrayList([]const u8) = .empty;
        for (env.guards.items) |g| try parts.append(l.a, g);

        var unch: std.ArrayList([]const u8) = .empty;
        for (l.cs.vars, 0..) |v, i| {
            if (env.written[i]) {
                try parts.append(l.a, try std.fmt.allocPrint(l.a, "{s}' = {s}", .{ v.name, env.cur[i] }));
            } else {
                try unch.append(l.a, v.name);
            }
        }
        if (unch.items.len == 1) {
            try parts.append(l.a, try std.fmt.allocPrint(l.a, "UNCHANGED {s}", .{unch.items[0]}));
        } else if (unch.items.len > 1) {
            var u: std.ArrayList(u8) = .empty;
            try u.appendSlice(l.a, "UNCHANGED <<");
            for (unch.items, 0..) |un, idx| {
                if (idx > 0) try u.appendSlice(l.a, ", ");
                try u.appendSlice(l.a, un);
            }
            try u.appendSlice(l.a, ">>");
            try parts.append(l.a, u.items);
        }
        if (parts.items.len == 0) return "TRUE";

        var body: std.ArrayList(u8) = .empty;
        try body.append(l.a, '(');
        for (parts.items, 0..) |pt, idx| {
            if (idx > 0) try body.appendSlice(l.a, " /\\ ");
            try body.appendSlice(l.a, pt);
        }
        try body.append(l.a, ')');

        var res: []const u8 = body.items;
        // Wrap accumulated SSA / local LET bindings from innermost to outermost
        var i = env.lets.items.len;
        while (i > 0) {
            i -= 1;
            const lb = env.lets.items[i];
            res = try std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{ lb.name, lb.expr, res });
        }
        return res;
    }

    const LValPath = struct {
        root_var: usize,
        /// Path elements after the root variable: `.index(expr)` or `.field(name)`
        elems: []const Elem,
        const Elem = union(enum) {
            index: *const P.Expr,
            field: []const u8,
        };
    };

    fn resolveLVal(l: *Lowerer, e: *const P.Expr) Err!LValPath {
        var rev: std.ArrayList(LValPath.Elem) = .empty;
        var cur = e;
        while (true) {
            switch (cur.data) {
                .ident => |nm| {
                    if (l.lookupWithAlias(nm)) |alias_tgt| {
                        cur = alias_tgt;
                        continue;
                    }
                    const vi = l.varIndex(nm) orelse return l.fail(cur.line, cur.col, "cannot assign to non-state variable '{s}'", .{nm});
                    std.mem.reverse(LValPath.Elem, rev.items);
                    return .{ .root_var = vi, .elems = rev.items };
                },
                .index => |ix| {
                    try rev.append(l.a, .{ .index = ix.idx });
                    cur = ix.target;
                },
                .field => |fd| {
                    try rev.append(l.a, .{ .field = fd.name });
                    cur = fd.target;
                },
                else => return l.fail(cur.line, cur.col, "invalid assignment target", .{}),
            }
        }
    }

    fn applyAssign(l: *Lowerer, env: *StateEnv, target: *const P.Expr, op: P.AssignOp, rhs_expr: *const P.Expr) Err!void {
        const lv = try l.resolveLVal(target);
        const vi = lv.root_var;
        const vinfo = l.cs.vars[vi];
        const rhs = blk: {
            if (op == .eq) {
                if (l.resolveExprType(target, 0)) |tty| {
                    if (tty.data == .table) break :blk try l.lowerTableExpr(rhs_expr, tty.data.table.k, env);
                    if (tty.data == .map and rhs_expr.data == .map_lit and rhs_expr.data.map_lit.len > 0) {
                        break :blk try l.lowerMapLitWithDom(rhs_expr.data.map_lit, tty.data.map.k, env);
                    }
                }
            }
            break :blk try l.lowerExpr(rhs_expr, env);
        };

        var new_val: []const u8 = undefined;
        if (lv.elems.len == 0) {
            new_val = switch (op) {
                .eq => rhs,
                .add_eq => try std.fmt.allocPrint(l.a, "({s} + ({s}))", .{ env.cur[vi], rhs }),
                .sub_eq => try std.fmt.allocPrint(l.a, "({s} - ({s}))", .{ env.cur[vi], rhs }),
                .push_set => try std.fmt.allocPrint(l.a, "({s} \\cup {{{s}}})", .{ env.cur[vi], rhs }),
            };
        } else if (vinfo.is_table and lv.elems[0] == .index) {
            const k_str = try l.lowerExpr(lv.elems[0].index, env);
            if (lv.elems.len == 1) {
                // `tbl[k] = val`
                if (op != .eq) return l.fail(target.line, target.col, "compound assignment on whole table slot is not supported", .{});
                new_val = try std.fmt.allocPrint(l.a, "[{s} EXCEPT ![{s}] = [__present |-> TRUE, __val |-> {s}]]", .{ env.cur[vi], k_str, rhs });
            } else {
                // `tbl[k].field... op= val`
                var path_s: std.ArrayList(u8) = .empty;
                try path_s.print(l.a, "![{s}].__val", .{k_str});
                for (lv.elems[1..]) |el| switch (el) {
                    .field => |fnm| try path_s.print(l.a, ".{s}", .{fnm}),
                    .index => |ix| try path_s.print(l.a, "[{s}]", .{try l.lowerExpr(ix, env)}),
                };
                const val_s = switch (op) {
                    .eq => rhs,
                    .add_eq => try std.fmt.allocPrint(l.a, "(@ + ({s}))", .{rhs}),
                    .sub_eq => try std.fmt.allocPrint(l.a, "(@ - ({s}))", .{rhs}),
                    .push_set => try std.fmt.allocPrint(l.a, "(@ \\cup {{{s}}})", .{rhs}),
                };
                new_val = try std.fmt.allocPrint(l.a, "[{s} EXCEPT {s} = {s}]", .{ env.cur[vi], path_s.items, val_s });
            }
        } else {
            var path_s: std.ArrayList(u8) = .empty;
            try path_s.append(l.a, '!');
            for (lv.elems) |el| switch (el) {
                .field => |fnm| try path_s.print(l.a, ".{s}", .{fnm}),
                .index => |ix| try path_s.print(l.a, "[{s}]", .{try l.lowerExpr(ix, env)}),
            };
            const val_s = switch (op) {
                .eq => rhs,
                .add_eq => try std.fmt.allocPrint(l.a, "(@ + ({s}))", .{rhs}),
                .sub_eq => try std.fmt.allocPrint(l.a, "(@ - ({s}))", .{rhs}),
                .push_set => try std.fmt.allocPrint(l.a, "(@ \\cup {{{s}}})", .{rhs}),
            };
            new_val = try std.fmt.allocPrint(l.a, "[{s} EXCEPT {s} = {s}]", .{ env.cur[vi], path_s.items, val_s });
        }

        const ssa = try l.fresh(vinfo.name);
        try env.lets.append(l.a, .{ .name = ssa, .expr = new_val });
        env.cur[vi] = ssa;
        env.written[vi] = true;
    }

    fn applyMethodOrStep(l: *Lowerer, env: *StateEnv, cl_expr: *const P.Expr) Err!void {
        const cl = cl_expr.data.call;
        // Method mutation: `set.delete(x)`, `tbl.delete(k)`, `seq.push(x)`
        if (cl.callee.data == .field) {
            const fd = cl.callee.data.field;
            const lv = try l.resolveLVal(fd.target);
            const vi = lv.root_var;
            const vinfo = l.cs.vars[vi];
            if (std.mem.eql(u8, fd.name, "delete") and cl.args.len == 1) {
                const arg = try l.lowerExpr(cl.args[0].val, env);
                var new_val: []const u8 = undefined;
                if (lv.elems.len == 0 and vinfo.is_table) {
                    // RFC-0001 v4: reset to symmetry-invariant `[__present |-> FALSE]`
                    new_val = try std.fmt.allocPrint(l.a, "[{s} EXCEPT ![{s}] = [__present |-> FALSE]]", .{ env.cur[vi], arg });
                } else if (lv.elems.len == 0) {
                    new_val = try std.fmt.allocPrint(l.a, "({s} \\ {{{s}}})", .{ env.cur[vi], arg });
                } else if (l.isTableExpr(fd.target)) {
                    var path_s: std.ArrayList(u8) = .empty;
                    try path_s.append(l.a, '!');
                    for (lv.elems) |el| switch (el) {
                        .field => |fnm| try path_s.print(l.a, ".{s}", .{fnm}),
                        .index => |ix| try path_s.print(l.a, "[{s}]", .{try l.lowerExpr(ix, env)}),
                    };
                    new_val = try std.fmt.allocPrint(l.a, "[{s} EXCEPT {s}[{s}] = [__present |-> FALSE]]", .{ env.cur[vi], path_s.items, arg });
                } else {
                    var path_s: std.ArrayList(u8) = .empty;
                    try path_s.append(l.a, '!');
                    for (lv.elems) |el| switch (el) {
                        .field => |fnm| try path_s.print(l.a, ".{s}", .{fnm}),
                        .index => |ix| try path_s.print(l.a, "[{s}]", .{try l.lowerExpr(ix, env)}),
                    };
                    new_val = try std.fmt.allocPrint(l.a, "[{s} EXCEPT {s} = (@ \\ {{{s}}})]", .{ env.cur[vi], path_s.items, arg });
                }
                const ssa = try l.fresh(vinfo.name);
                try env.lets.append(l.a, .{ .name = ssa, .expr = new_val });
                env.cur[vi] = ssa;
                env.written[vi] = true;
                return;
            }
            if (std.mem.eql(u8, fd.name, "push") and cl.args.len == 1 and lv.elems.len == 0) {
                const arg = try l.lowerExpr(cl.args[0].val, env);
                const new_val = try std.fmt.allocPrint(l.a, "Append({s}, {s})", .{ env.cur[vi], arg });
                const ssa = try l.fresh(vinfo.name);
                try env.lets.append(l.a, .{ .name = ssa, .expr = new_val });
                env.cur[vi] = ssa;
                env.written[vi] = true;
                return;
            }
            if (std.mem.eql(u8, fd.name, "pop_front") and cl.args.len == 0 and lv.elems.len == 0) {
                const new_val = try std.fmt.allocPrint(l.a, "Tail({s})", .{env.cur[vi]});
                const ssa = try l.fresh(vinfo.name);
                try env.lets.append(l.a, .{ .name = ssa, .expr = new_val });
                env.cur[vi] = ssa;
                env.written[vi] = true;
                return;
            }
            if (std.mem.eql(u8, fd.name, "pop_back") and cl.args.len == 0 and lv.elems.len == 0) {
                const new_val = try std.fmt.allocPrint(l.a, "SubSeq({s}, 1, Len({s}) - 1)", .{ env.cur[vi], env.cur[vi] });
                const ssa = try l.fresh(vinfo.name);
                try env.lets.append(l.a, .{ .name = ssa, .expr = new_val });
                env.cur[vi] = ssa;
                env.written[vi] = true;
                return;
            }
            return l.fail(cl_expr.line, cl_expr.col, "unsupported mutating method '.{s}'", .{fd.name});
        }
        // `step` helper call
        if (cl.callee.data == .ident) {
            const st = l.cs.findStep(cl.callee.data.ident) orelse
                return l.fail(cl_expr.line, cl_expr.col, "unknown step helper '{s}'", .{cl.callee.data.ident});
            if (cl.args.len != st.params.len) {
                return l.fail(cl_expr.line, cl_expr.col, "step '{s}' expects {d} args, got {d}", .{ st.name, st.params.len, cl.args.len });
            }
            // Bind arguments via fresh SSA names + with_aliases so step parameter names
            // never shadow or self-recurse with caller variables (e.g. `LET id == id`).
            const saved_aliases = l.with_aliases.items.len;
            defer l.with_aliases.shrinkRetainingCapacity(saved_aliases);
            const saved_locals = l.local_types.items.len;
            defer l.local_types.shrinkRetainingCapacity(saved_locals);
            for (st.params, cl.args) |pm, arg| {
                const pty = l.resolveTypeAlias(pm.ty, 0);
                const av = if (pty.data == .table)
                    try l.lowerTableExpr(arg.val, pty.data.table.k, env)
                else
                    try l.lowerExpr(arg.val, env);
                const tmp_name = try l.fresh("arg");
                try env.lets.append(l.a, .{ .name = tmp_name, .expr = av });
                const tmp_node = try l.a.create(P.Expr);
                tmp_node.* = .{ .line = arg.val.line, .col = arg.val.col, .data = .{ .ident = tmp_name } };
                try l.with_aliases.append(l.a, .{ .alias = pm.name, .target = tmp_node });
                try l.local_types.append(l.a, .{ .name = pm.name, .ty = pty });
                try l.local_types.append(l.a, .{ .name = tmp_name, .ty = pty });
            }
            try l.execInlineStmts(env, st.body);
            return;
        }
        return l.fail(cl_expr.line, cl_expr.col, "unsupported call statement", .{});
    }

    fn applyForWhere(l: *Lowerer, env: *StateEnv, fw: anytype) Err!void {
        if (fw.iter.data != .ident) return l.fail(fw.iter.line, fw.iter.col, "'for ... where:' target must be a Table or Map state variable", .{});
        const vi = l.varIndex(fw.iter.data.ident) orelse return l.fail(fw.iter.line, fw.iter.col, "unknown state variable '{s}'", .{fw.iter.data.ident});
        const vinfo = l.cs.vars[vi];
        if (!vinfo.is_table and !vinfo.is_map) return l.fail(fw.iter.line, fw.iter.col, "'for ... where:' requires a Table or Map state variable", .{});

        // Build per-key EXCEPT updates over the single entry `tbl[k]`.
        // Also allow mutating the loop value alias `v.field = ...` (like `with tbl[k] as v:`).
        var val_alias_target: ?*P.Expr = null;
        if (fw.val != null) {
            const key_ident = try l.a.create(P.Expr);
            key_ident.* = .{ .line = fw.iter.line, .col = fw.iter.col, .data = .{ .ident = fw.key } };
            const idx_e = try l.a.create(P.Expr);
            idx_e.* = .{ .line = fw.iter.line, .col = fw.iter.col, .data = .{ .index = .{ .target = fw.iter, .idx = key_ident } } };
            val_alias_target = idx_e;
        }
        var updates: std.ArrayList([]const u8) = .empty;
        for (fw.body) |bs| {
            if (bs.data != .assign) return l.fail(bs.line, bs.col, "only key-independent field assignments are allowed in 'for ... where:'", .{});
            const as = bs.data.assign;
            const lv = blk: {
                if (fw.val) |vn| {
                    try l.with_aliases.append(l.a, .{ .alias = vn, .target = val_alias_target.? });
                    defer _ = l.with_aliases.pop();
                    break :blk try l.resolveLVal(as.target);
                }
                break :blk try l.resolveLVal(as.target);
            };
            if (lv.root_var != vi or lv.elems.len < 2 or lv.elems[0] != .index) {
                return l.fail(bs.line, bs.col, "assignment inside 'for {s} in {s}:' must update '{s}[{s}]'", .{ fw.key, vinfo.name, vinfo.name, fw.key });
            }
            var path_s: std.ArrayList(u8) = .empty;
            try path_s.append(l.a, '!');
            for (lv.elems[1..]) |el| switch (el) {
                .field => |fnm| try path_s.print(l.a, ".{s}", .{fnm}),
                .index => |ix| try path_s.print(l.a, "[{s}]", .{try l.lowerExpr(ix, env)}),
            };
            const rhs = try l.lowerExpr(as.val, env);
            const val_s = switch (as.op) {
                .eq => rhs,
                .add_eq => try std.fmt.allocPrint(l.a, "(@ + ({s}))", .{rhs}),
                .sub_eq => try std.fmt.allocPrint(l.a, "(@ - ({s}))", .{rhs}),
                .push_set => try std.fmt.allocPrint(l.a, "(@ \\cup {{{s}}})", .{rhs}),
            };
            try updates.append(l.a, try std.fmt.allocPrint(l.a, "{s} = {s}", .{ path_s.items, val_s }));
        }
        var upd_str: std.ArrayList(u8) = .empty;
        for (updates.items, 0..) |u, idx| {
            if (idx > 0) try upd_str.appendSlice(l.a, ", ");
            try upd_str.appendSlice(l.a, u);
        }

        const cur_v = env.cur[vi];
        const k = fw.key;
        const filt_s: ?[]const u8 = if (fw.filter) |flt| try l.lowerExpr(flt, env) else null;
        const rty = l.resolveTypeAlias(vinfo.ty, 0);
        const dom_s = if (rty.data == .table)
            try l.lowerTypeDomain(rty.data.table.k)
        else if (rty.data == .map)
            try l.lowerTypeDomain(rty.data.map.k)
        else
            try std.fmt.allocPrint(l.a, "DOMAIN {s}", .{cur_v});
        var new_val: []const u8 = undefined;
        if (vinfo.is_table) {
            const val_bind = if (fw.val) |vn| try std.fmt.allocPrint(l.a, "LET {s} == {s}[{s}].__val IN ", .{ vn, cur_v, k }) else "";
            const cond = if (filt_s) |fs|
                try std.fmt.allocPrint(l.a, "{s}[{s}].__present /\\ ({s}{s})", .{ cur_v, k, val_bind, fs })
            else
                try std.fmt.allocPrint(l.a, "{s}[{s}].__present", .{ cur_v, k });
            const updated_elem = try std.fmt.allocPrint(l.a, "[__present |-> TRUE, __val |-> ({s}[{s}[{s}].__val EXCEPT {s}])]", .{ val_bind, cur_v, k, upd_str.items });
            new_val = try std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> IF {s} THEN {s} ELSE {s}[{s}]]", .{ k, dom_s, cond, updated_elem, cur_v, k });
        } else {
            const val_bind = if (fw.val) |vn| try std.fmt.allocPrint(l.a, "LET {s} == {s}[{s}] IN ", .{ vn, cur_v, k }) else "";
            const cond = if (filt_s) |fs| try std.fmt.allocPrint(l.a, "({s}{s})", .{ val_bind, fs }) else "TRUE";
            const updated_elem = try std.fmt.allocPrint(l.a, "({s}[{s}[{s}] EXCEPT {s}])", .{ val_bind, cur_v, k, upd_str.items });
            new_val = try std.fmt.allocPrint(l.a, "[{s} \\in {s} |-> IF {s} THEN {s} ELSE {s}[{s}]]", .{ k, dom_s, cond, updated_elem, cur_v, k });
        }
        const ssa = try l.fresh(vinfo.name);
        try env.lets.append(l.a, .{ .name = ssa, .expr = new_val });
        env.cur[vi] = ssa;
        env.written[vi] = true;
    }

    fn lowerRequire(l: *Lowerer, env: *StateEnv, cond: *const P.Expr, err_code: []const u8, line: u32) Err!void {
        const cond_tla = try l.lowerExpr(cond, env);
        try env.guards.append(l.a, cond_tla);
        if (l.cur_action_name.len == 0 or l.nested_guard_depth > 0) return;

        const req_idx = l.guard_errors.items.len;
        const pred_op = try std.fmt.allocPrint(l.a, "__tlz_req_{d}", .{req_idx});
        var expr_buf: std.ArrayList(u8) = .empty;
        try P.fmtExpr(l.a, &expr_buf, cond);

        // Wrap accumulated env.lets from innermost to outermost so `let` bindings
        // and `with tbl[k] as o:` work automatically inside the predicate helper.
        var pred_body: []const u8 = cond_tla;
        var li = env.lets.items.len;
        while (li > 0) {
            li -= 1;
            const lb = env.lets.items[li];
            pred_body = try std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{ lb.name, lb.expr, pred_body });
        }

        var def_buf: std.ArrayList(u8) = .empty;
        try def_buf.appendSlice(l.a, pred_op);
        if (l.cur_action_params.len > 0) {
            try def_buf.append(l.a, '(');
            for (l.cur_action_params, 0..) |pn, i| {
                if (i > 0) try def_buf.appendSlice(l.a, ", ");
                try def_buf.appendSlice(l.a, pn);
            }
            try def_buf.append(l.a, ')');
        }
        try def_buf.print(l.a, " == {s}\n", .{pred_body});
        try l.guard_error_defs.append(l.a, def_buf.items);
        try l.guard_errors.append(l.a, .{
            .action = l.cur_action_name,
            .err_code = err_code,
            .pred_op = pred_op,
            .expr_text = expr_buf.items,
            .line = line,
        });
    }

    fn execInlineStmts(l: *Lowerer, env: *StateEnv, stmts: []const *P.Stmt) Err!void {
        const saved_locals = l.local_types.items.len;
        defer l.local_types.shrinkRetainingCapacity(saved_locals);
        for (stmts) |s| switch (s.data) {
            .when => |e| {
                if (l.cur_action_name.len == 0) return l.fail(s.line, s.col, "unsupported statement inside step helper", .{});
                try env.guards.append(l.a, try l.lowerExpr(e, env));
            },
            .require_ => |rq| {
                if (l.cur_action_name.len == 0) return l.fail(s.line, s.col, "unsupported statement inside step helper", .{});
                try l.lowerRequire(env, rq.cond, rq.err_code, s.line);
            },
            .let_ => |le| {
                const lname = try l.safeLetName(le.name);
                try env.lets.append(l.a, .{ .name = lname, .expr = try l.lowerExpr(le.val, env) });
                if (!std.mem.eql(u8, le.name, "_")) {
                    if (l.resolveExprType(le.val, 0)) |lty| {
                        try l.local_types.append(l.a, .{ .name = le.name, .ty = lty });
                    }
                }
            },
            .assign => |as| try l.applyAssign(env, as.target, as.op, as.val),
            .swap => |sw| {
                const lv1 = try l.resolveLVal(sw.lhs1);
                const lv2 = try l.resolveLVal(sw.lhs2);
                const r1 = blk: {
                    if (l.resolveExprType(sw.lhs1, 0)) |t1| if (t1.data == .table) break :blk try l.lowerTableExpr(sw.rhs1, t1.data.table.k, env);
                    break :blk try l.lowerExpr(sw.rhs1, env);
                };
                const r2 = blk: {
                    if (l.resolveExprType(sw.lhs2, 0)) |t2| if (t2.data == .table) break :blk try l.lowerTableExpr(sw.rhs2, t2.data.table.k, env);
                    break :blk try l.lowerExpr(sw.rhs2, env);
                };
                const s1 = try l.fresh(l.cs.vars[lv1.root_var].name);
                const s2 = try l.fresh(l.cs.vars[lv2.root_var].name);
                try env.lets.append(l.a, .{ .name = s1, .expr = r1 });
                try env.lets.append(l.a, .{ .name = s2, .expr = r2 });
                env.cur[lv1.root_var] = s1;
                env.written[lv1.root_var] = true;
                env.cur[lv2.root_var] = s2;
                env.written[lv2.root_var] = true;
            },
            .expr_call => |cl| try l.applyMethodOrStep(env, cl),
            .for_where => |fw| try l.applyForWhere(env, fw),
            .with_ => |w| {
                try l.with_aliases.append(l.a, .{ .alias = w.alias, .target = w.target });
                defer _ = l.with_aliases.pop();
                try l.execInlineStmts(env, w.body);
            },
            else => return l.fail(s.line, s.col, "unsupported statement inside step helper", .{}),
        };
    }

    fn lowerStmtList(l: *Lowerer, env: *StateEnv, stmts: []const *P.Stmt) Err![]const u8 {
        const saved_locals = l.local_types.items.len;
        defer l.local_types.shrinkRetainingCapacity(saved_locals);
        for (stmts, 0..) |s, idx| {
            switch (s.data) {
                .when => |e| try env.guards.append(l.a, try l.lowerExpr(e, env)),
                .require_ => |rq| try l.lowerRequire(env, rq.cond, rq.err_code, s.line),
                .let_ => |le| {
                    const lname = try l.safeLetName(le.name);
                    const is_discard = std.mem.eql(u8, le.name, "_");
                    // Handle pop/pop_front/pop_back idioms: `let job = queue.pop_front()`, `let last = stack.pop_back()`, or `let job = running.pop(w)`
                    if (le.val.data == .call and le.val.data.call.callee.data == .field) {
                        const fd = le.val.data.call.callee.data.field;
                        if (std.mem.eql(u8, fd.name, "pop_front") and le.val.data.call.args.len == 0) {
                            const lv = try l.resolveLVal(fd.target);
                            const vi = lv.root_var;
                            const cur_q = env.cur[vi];
                            if (!is_discard) {
                                try env.lets.append(l.a, .{ .name = lname, .expr = try std.fmt.allocPrint(l.a, "Head({s})", .{cur_q}) });
                                if (l.resolveExprType(fd.target, 0)) |tty| {
                                    if (tty.data == .seq) try l.local_types.append(l.a, .{ .name = le.name, .ty = l.resolveTypeAlias(tty.data.seq.elem, 0) });
                                }
                            }
                            const ssa = try l.fresh(l.cs.vars[vi].name);
                            try env.lets.append(l.a, .{ .name = ssa, .expr = try std.fmt.allocPrint(l.a, "Tail({s})", .{cur_q}) });
                            env.cur[vi] = ssa;
                            env.written[vi] = true;
                            continue;
                        }
                        if (std.mem.eql(u8, fd.name, "pop_back") and le.val.data.call.args.len == 0) {
                            const lv = try l.resolveLVal(fd.target);
                            const vi = lv.root_var;
                            const cur_q = env.cur[vi];
                            if (!is_discard) {
                                try env.lets.append(l.a, .{ .name = lname, .expr = try std.fmt.allocPrint(l.a, "{s}[Len({s})]", .{ cur_q, cur_q }) });
                                if (l.resolveExprType(fd.target, 0)) |tty| {
                                    if (tty.data == .seq) try l.local_types.append(l.a, .{ .name = le.name, .ty = l.resolveTypeAlias(tty.data.seq.elem, 0) });
                                }
                            }
                            const ssa = try l.fresh(l.cs.vars[vi].name);
                            try env.lets.append(l.a, .{ .name = ssa, .expr = try std.fmt.allocPrint(l.a, "SubSeq({s}, 1, Len({s}) - 1)", .{ cur_q, cur_q }) });
                            env.cur[vi] = ssa;
                            env.written[vi] = true;
                            continue;
                        }
                        if (std.mem.eql(u8, fd.name, "pop") and le.val.data.call.args.len == 1) {
                            const lv = try l.resolveLVal(fd.target);
                            const vi = lv.root_var;
                            const cur_t = env.cur[vi];
                            const k = try l.lowerExpr(le.val.data.call.args[0].val, env);
                            if (!is_discard) {
                                const val_e = if (l.cs.vars[vi].is_table)
                                    try std.fmt.allocPrint(l.a, "{s}[{s}].__val", .{ cur_t, k })
                                else
                                    try std.fmt.allocPrint(l.a, "{s}[{s}]", .{ cur_t, k });
                                try env.lets.append(l.a, .{ .name = lname, .expr = val_e });
                                if (l.resolveExprType(fd.target, 0)) |tty| {
                                    switch (tty.data) {
                                        .table => |m| try l.local_types.append(l.a, .{ .name = le.name, .ty = l.resolveTypeAlias(m.v, 0) }),
                                        .map => |m| try l.local_types.append(l.a, .{ .name = le.name, .ty = l.resolveTypeAlias(m.v, 0) }),
                                        else => {},
                                    }
                                }
                            }
                            const ssa = try l.fresh(l.cs.vars[vi].name);
                            try env.lets.append(l.a, .{ .name = ssa, .expr = try std.fmt.allocPrint(l.a, "[{s} EXCEPT ![{s}] = [__present |-> FALSE]]", .{ cur_t, k }) });
                            env.cur[vi] = ssa;
                            env.written[vi] = true;
                            continue;
                        }
                    }
                    try env.lets.append(l.a, .{ .name = lname, .expr = try l.lowerExpr(le.val, env) });
                    if (!is_discard) {
                        if (l.resolveExprType(le.val, 0)) |lty| {
                            try l.local_types.append(l.a, .{ .name = le.name, .ty = lty });
                        }
                    }
                },
                .pick => |pk| {
                    // Wrap remaining statements in `\E name \in dom : [filter /\] <rest>`
                    const ds = try l.lowerExpr(pk.domain, env);
                    var sub_env = try env.clone(l.a);
                    sub_env.guards.clearRetainingCapacity();
                    sub_env.lets.clearRetainingCapacity();
                    if (pk.filter) |flt| try sub_env.guards.append(l.a, try l.lowerExpr(flt, &sub_env));
                    l.nested_guard_depth += 1;
                    defer l.nested_guard_depth -= 1;
                    const rest = try l.lowerStmtList(&sub_env, stmts[idx + 1 ..]);
                    const exists_s = try std.fmt.allocPrint(l.a, "(\\E {s} \\in {s} : {s})", .{ pk.name, ds, rest });
                    return l.wrapGuardsAndLets(env, exists_s);
                },
                .assign => |as| try l.applyAssign(env, as.target, as.op, as.val),
                .swap => |sw| {
                    const lv1 = try l.resolveLVal(sw.lhs1);
                    const lv2 = try l.resolveLVal(sw.lhs2);
                    const r1 = blk: {
                        if (l.resolveExprType(sw.lhs1, 0)) |t1| if (t1.data == .table) break :blk try l.lowerTableExpr(sw.rhs1, t1.data.table.k, env);
                        break :blk try l.lowerExpr(sw.rhs1, env);
                    };
                    const r2 = blk: {
                        if (l.resolveExprType(sw.lhs2, 0)) |t2| if (t2.data == .table) break :blk try l.lowerTableExpr(sw.rhs2, t2.data.table.k, env);
                        break :blk try l.lowerExpr(sw.rhs2, env);
                    };
                    const s1 = try l.fresh(l.cs.vars[lv1.root_var].name);
                    const s2 = try l.fresh(l.cs.vars[lv2.root_var].name);
                    try env.lets.append(l.a, .{ .name = s1, .expr = r1 });
                    try env.lets.append(l.a, .{ .name = s2, .expr = r2 });
                    env.cur[lv1.root_var] = s1;
                    env.written[lv1.root_var] = true;
                    env.cur[lv2.root_var] = s2;
                    env.written[lv2.root_var] = true;
                },
                .expr_call => |cl| try l.applyMethodOrStep(env, cl),
                .for_where => |fw| try l.applyForWhere(env, fw),
                .with_ => |w| {
                    try l.with_aliases.append(l.a, .{ .alias = w.alias, .target = w.target });
                    defer _ = l.with_aliases.pop();
                    if (idx + 1 == stmts.len) {
                        return l.lowerStmtList(env, w.body);
                    }
                    try l.execInlineStmts(env, w.body);
                },
                .noop => return l.emitLeaf(env, false),
                .reject => return l.emitLeaf(env, true),
                .if_ => |x| {
                    l.nested_guard_depth += 1;
                    defer l.nested_guard_depth -= 1;
                    const cond = try l.lowerExpr(x.cond, env);
                    var t_env = try env.clone(l.a);
                    t_env.guards.clearRetainingCapacity();
                    t_env.lets.clearRetainingCapacity();
                    const t_str = try l.lowerStmtList(&t_env, x.then_body);

                    var e_env = try env.clone(l.a);
                    e_env.guards.clearRetainingCapacity();
                    e_env.lets.clearRetainingCapacity();
                    const e_str = if (x.else_body) |eb|
                        try l.lowerStmtList(&e_env, eb)
                    else
                        try l.emitLeaf(&e_env, false);

                    const branch_s = try std.fmt.allocPrint(l.a, "(IF {s} THEN {s} ELSE {s})", .{ cond, t_str, e_str });
                    return l.wrapGuardsAndLets(env, branch_s);
                },
                .match_ => |m| {
                    l.nested_guard_depth += 1;
                    defer l.nested_guard_depth -= 1;
                    const sv = try l.fresh("m");
                    const scrut = try l.lowerExpr(m.scrutinee, env);
                    var branch_s: []const u8 = "FALSE";
                    var ai = m.arms.len;
                    while (ai > 0) {
                        ai -= 1;
                        const arm = m.arms[ai];
                        var a_env = try env.clone(l.a);
                        a_env.guards.clearRetainingCapacity();
                        a_env.lets.clearRetainingCapacity();
                        const arm_str = try l.lowerStmtList(&a_env, arm.body);
                        if (arm.pat == .wildcard and arm.guard == null) {
                            branch_s = arm_str;
                        } else {
                            const cond = try l.lowerMatchCond(sv, arm.pat, arm.guard, env);
                            const wrapped = try l.wrapMatchBinds(sv, arm.pat, arm_str);
                            branch_s = try std.fmt.allocPrint(l.a, "(IF {s} THEN {s} ELSE {s})", .{ cond, wrapped, branch_s });
                        }
                    }
                    const full = try std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{ sv, scrut, branch_s });
                    return l.wrapGuardsAndLets(env, full);
                },
                .either_ => |bs| {
                    l.nested_guard_depth += 1;
                    defer l.nested_guard_depth -= 1;
                    var disj: std.ArrayList(u8) = .empty;
                    try disj.append(l.a, '(');
                    for (bs, 0..) |b, bi| {
                        if (bi > 0) try disj.appendSlice(l.a, " \\/ ");
                        var b_env = try env.clone(l.a);
                        b_env.guards.clearRetainingCapacity();
                        b_env.lets.clearRetainingCapacity();
                        try disj.appendSlice(l.a, try l.lowerStmtList(&b_env, b));
                    }
                    try disj.append(l.a, ')');
                    return l.wrapGuardsAndLets(env, disj.items);
                },
            }
        }
        return l.emitLeaf(env, false);
    }

    fn wrapGuardsAndLets(l: *Lowerer, env: *const StateEnv, inner: []const u8) Err![]const u8 {
        var res = inner;
        if (env.guards.items.len > 0) {
            var s: std.ArrayList(u8) = .empty;
            try s.append(l.a, '(');
            for (env.guards.items) |g| try s.print(l.a, "{s} /\\ ", .{g});
            try s.print(l.a, "{s})", .{res});
            res = s.items;
        }
        var i = env.lets.items.len;
        while (i > 0) {
            i -= 1;
            const lb = env.lets.items[i];
            res = try std.fmt.allocPrint(l.a, "(LET {s} == {s} IN {s})", .{ lb.name, lb.expr, res });
        }
        return res;
    }

    fn exprToCfgVal(l: *Lowerer, e: *const P.Expr, as_model: bool) Err![]const u8 {
        switch (e.data) {
            .num => |n| return std.fmt.allocPrint(l.a, "{d}", .{n}),
            .boolean => |b| return if (b) "TRUE" else "FALSE",
            .str => |s| return std.fmt.allocPrint(l.a, "\"{s}\"", .{s}),
            .sym => |s| {
                if (as_model) return s;
                return std.fmt.allocPrint(l.a, "\"{s}\"", .{s});
            },
            .ident => |nm| return nm,
            .set_lit => |xs| {
                var s: std.ArrayList(u8) = .empty;
                try s.append(l.a, '{');
                for (xs, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(l.a, ", ");
                    try s.appendSlice(l.a, try l.exprToCfgVal(x, as_model));
                }
                try s.append(l.a, '}');
                return s.items;
            },
            else => return l.fail(e.line, e.col, "check profile assignment must be a constant literal (int, bool, :sym, or set)", .{}),
        }
    }

    fn exprMentionsIdent(e: *const P.Expr, name: []const u8) bool {
        return switch (e.data) {
            .ident => |nm| std.mem.eql(u8, nm, name),
            .num, .boolean, .str, .sym => false,
            .unop => |u| exprMentionsIdent(u.e, name),
            .binop => |b| exprMentionsIdent(b.l, name) or exprMentionsIdent(b.r, name),
            .if_then_else => |x| exprMentionsIdent(x.c, name) or exprMentionsIdent(x.t, name) or exprMentionsIdent(x.e, name),
            .let_expr => |le| exprMentionsIdent(le.val, name) or (!std.mem.eql(u8, le.name, name) and exprMentionsIdent(le.body, name)),
            .quant => |q| blk: {
                for (q.binds) |bp| {
                    if (exprMentionsIdent(bp.domain, name)) break :blk true;
                    for (bp.names) |bn| if (std.mem.eql(u8, bn, name)) break :blk false;
                }
                break :blk exprMentionsIdent(q.body, name);
            },
            .agg => |ag| blk: {
                if (ag.direct) |d| if (exprMentionsIdent(d, name)) break :blk true;
                for (ag.binds) |bp| {
                    if (exprMentionsIdent(bp.domain, name)) break :blk true;
                    for (bp.names) |bn| if (std.mem.eql(u8, bn, name)) break :blk false;
                }
                if (ag.expr) |ex| if (exprMentionsIdent(ex, name)) break :blk true;
                if (ag.filter) |fl| if (exprMentionsIdent(fl, name)) break :blk true;
                break :blk false;
            },
            .set_lit, .seq_lit, .tuple_lit => |xs| blk: {
                for (xs) |x| if (exprMentionsIdent(x, name)) break :blk true;
                break :blk false;
            },
            .set_comp => |sc| blk: {
                for (sc.binds) |bp| {
                    if (exprMentionsIdent(bp.domain, name)) break :blk true;
                    for (bp.names) |bn| if (std.mem.eql(u8, bn, name)) break :blk false;
                }
                if (exprMentionsIdent(sc.expr, name)) break :blk true;
                if (sc.filter) |fl| if (exprMentionsIdent(fl, name)) break :blk true;
                break :blk false;
            },
            .map_lit => |ms| blk: {
                for (ms) |m| if (exprMentionsIdent(m.key, name) or exprMentionsIdent(m.val, name)) break :blk true;
                break :blk false;
            },
            .map_comp => |mc| blk: {
                for (mc.binds) |bp| {
                    if (exprMentionsIdent(bp.domain, name)) break :blk true;
                    for (bp.names) |bn| if (std.mem.eql(u8, bn, name)) break :blk false;
                }
                if (exprMentionsIdent(mc.key, name) or exprMentionsIdent(mc.val, name)) break :blk true;
                if (mc.filter) |fl| if (exprMentionsIdent(fl, name)) break :blk true;
                break :blk false;
            },
            .rec_lit => |rc| blk: {
                if (rc.spread) |sp| if (exprMentionsIdent(sp, name)) break :blk true;
                for (rc.fields) |fl| if (exprMentionsIdent(fl.val, name)) break :blk true;
                break :blk false;
            },
            .call => |cl| blk: {
                if (exprMentionsIdent(cl.callee, name)) break :blk true;
                for (cl.args) |ag| if (exprMentionsIdent(ag.val, name)) break :blk true;
                break :blk false;
            },
            .field => |fl| exprMentionsIdent(fl.target, name),
            .index => |ix| exprMentionsIdent(ix.target, name) or exprMentionsIdent(ix.idx, name),
            .match_expr => |mx| blk: {
                if (exprMentionsIdent(mx.scrutinee, name)) break :blk true;
                for (mx.arms) |arm| {
                    if (arm.guard) |g| if (exprMentionsIdent(g, name)) break :blk true;
                    if (exprMentionsIdent(arm.body, name)) break :blk true;
                }
                break :blk false;
            },
            .prime => |pe| exprMentionsIdent(pe, name),
            .within => |w| exprMentionsIdent(w.body, name),
        };
    }

    fn exprMentionsStateVar(l: *const Lowerer, e: *const P.Expr) bool {
        for (l.cs.vars) |v| {
            if (exprMentionsIdent(e, v.name)) return true;
        }
        return false;
    }

    /// Resolves a static finite TLA+ domain for a quantifier binding domain so
    /// per-entity past-time monitors pack into fixed-domain `DomFn(bool)`.
    fn resolveStaticQuantDomain(l: *Lowerer, dom: *const P.Expr) Err!?[]const u8 {
        if (dom.data == .field) {
            const fd = dom.data.field;
            if (std.mem.eql(u8, fd.name, "keys")) {
                if (l.resolveExprType(fd.target, 0)) |tty| {
                    switch (tty.data) {
                        .table => |m| return try l.lowerTypeDomain(m.k),
                        .map => |m| return try l.lowerTypeDomain(m.k),
                        else => {},
                    }
                }
            }
            if (std.mem.eql(u8, fd.name, "values")) {
                if (l.resolveExprType(fd.target, 0)) |tty| {
                    switch (tty.data) {
                        .table => |m| return try l.lowerTypeDomain(m.v),
                        .map => |m| return try l.lowerTypeDomain(m.v),
                        else => {},
                    }
                }
            }
        }
        if (!l.exprMentionsStateVar(dom)) {
            return try l.lowerExpr(dom, null);
        }
        if (l.resolveExprType(dom, 0)) |tty| {
            if (tty.data == .set) return try l.lowerTypeDomain(tty.data.set);
        }
        return null;
    }

    fn collectPastMonitors(l: *Lowerer, e: *const P.Expr, qbinds: *std.ArrayList(QuantBind)) Err!void {
        switch (e.data) {
            .call => |cl| {
                // Post-order: register inner past-time operators first
                for (cl.args) |arg| try l.collectPastMonitors(arg.val, qbinds);
                if (cl.callee.data == .ident) {
                    const nm = cl.callee.data.ident;
                    const kind: ?HistKind = if (std.mem.eql(u8, nm, "once") and cl.args.len == 1)
                        .once
                    else if (std.mem.eql(u8, nm, "historically") and cl.args.len == 1)
                        .historically
                    else if (std.mem.eql(u8, nm, "prev") and cl.args.len == 1)
                        .prev
                    else if (std.mem.eql(u8, nm, "since") and cl.args.len == 2)
                        .since
                    else
                        null;
                    if (kind) |k| {
                        // Detect enclosing quantifier variables referenced free inside this past-time call
                        var dep: ?QuantBind = null;
                        for (qbinds.items) |qb| {
                            var used = exprMentionsIdent(cl.args[0].val, qb.name);
                            if (k == .since) used = used or exprMentionsIdent(cl.args[1].val, qb.name);
                            if (!used) continue;
                            if (dep != null and !std.mem.eql(u8, dep.?.name, qb.name)) {
                                return l.fail(e.line, e.col, "past-time operator '{s}(...)' can depend on at most one enclosing quantifier variable (found '{s}' and '{s}')", .{ nm, dep.?.name, qb.name });
                            }
                            dep = qb;
                        }
                        if (dep != null and dep.?.dom_tla.len == 0) {
                            return l.fail(e.line, e.col, "past-time operator '{s}(...)' depends on '{s}', whose quantifier domain has no static finite bound", .{ nm, dep.?.name });
                        }

                        var kb: std.ArrayList(u8) = .empty;
                        try P.fmtExpr(l.a, &kb, e);
                        if (dep) |qb| {
                            try kb.print(l.a, "|{s}:{s}", .{ qb.name, qb.dom_tla });
                        }
                        if (l.hist_by_key.get(kb.items)) |existing_idx| {
                            try l.hist_by_expr.put(l.a, e, existing_idx);
                        } else {
                            const idx = l.hist_defs.items.len;
                            try l.hist_by_key.put(l.a, kb.items, idx);
                            try l.hist_by_expr.put(l.a, e, idx);
                            try l.hist_defs.append(l.a, .{
                                .var_name = try std.fmt.allocPrint(l.a, "__tlz_hist_{d}", .{idx}),
                                .kind = k,
                                .p_op = try std.fmt.allocPrint(l.a, "__tlz_hist_p{d}", .{idx}),
                                .q_op = if (k == .since) try std.fmt.allocPrint(l.a, "__tlz_hist_q{d}", .{idx}) else null,
                                .p_expr = cl.args[0].val,
                                .q_expr = if (k == .since) cl.args[1].val else null,
                                .param_name = if (dep) |qb| qb.name else null,
                                .dom_op = if (dep != null) try std.fmt.allocPrint(l.a, "__tlz_hist_d{d}", .{idx}) else null,
                                .dom_tla = if (dep) |qb| qb.dom_tla else null,
                            });
                        }
                    }
                }
            },
            .unop => |u| try l.collectPastMonitors(u.e, qbinds),
            .binop => |b| {
                try l.collectPastMonitors(b.l, qbinds);
                try l.collectPastMonitors(b.r, qbinds);
            },
            .if_then_else => |x| {
                try l.collectPastMonitors(x.c, qbinds);
                try l.collectPastMonitors(x.t, qbinds);
                try l.collectPastMonitors(x.e, qbinds);
            },
            .let_expr => |le| {
                try l.collectPastMonitors(le.val, qbinds);
                try l.collectPastMonitors(le.body, qbinds);
            },
            .quant => |q| {
                const saved = qbinds.items.len;
                defer qbinds.shrinkRetainingCapacity(saved);
                for (q.binds) |bp| {
                    const dtla = (try l.resolveStaticQuantDomain(bp.domain)) orelse "";
                    for (bp.names) |bn| {
                        try qbinds.append(l.a, .{ .name = bn, .dom_tla = dtla });
                    }
                }
                try l.collectPastMonitors(q.body, qbinds);
            },
            .within => |w| try l.collectPastMonitors(w.body, qbinds),
            .prime => |pe| try l.collectPastMonitors(pe, qbinds),
            else => {},
        }
    }

    fn isTemporalExpr(e: *const P.Expr) bool {
        return switch (e.data) {
            .within => true,
            .call => |cl| blk: {
                if (cl.callee.data == .ident and std.mem.eql(u8, cl.callee.data.ident, "recoverable")) break :blk true;
                for (cl.args) |ag| if (isTemporalExpr(ag.val)) break :blk true;
                break :blk false;
            },
            .unop => |u| u.op == .eventually or u.op == .always or isTemporalExpr(u.e),
            .binop => |b| b.op == .leads_to or isTemporalExpr(b.l) or isTemporalExpr(b.r),
            .quant => |q| isTemporalExpr(q.body),
            .let_expr => |le| isTemporalExpr(le.body),
            .if_then_else => |x| isTemporalExpr(x.c) or isTemporalExpr(x.t) or isTemporalExpr(x.e),
            else => false,
        };
    }

    fn hasPrimedExpr(e: *const P.Expr) bool {
        return switch (e.data) {
            .prime => true,
            .num, .boolean, .str, .sym, .ident => false,
            .unop => |u| hasPrimedExpr(u.e),
            .binop => |b| hasPrimedExpr(b.l) or hasPrimedExpr(b.r),
            .if_then_else => |x| hasPrimedExpr(x.c) or hasPrimedExpr(x.t) or hasPrimedExpr(x.e),
            .let_expr => |le| hasPrimedExpr(le.val) or hasPrimedExpr(le.body),
            .quant => |q| blk: {
                for (q.binds) |bp| if (hasPrimedExpr(bp.domain)) break :blk true;
                break :blk hasPrimedExpr(q.body);
            },
            .agg => |ag| blk: {
                if (ag.direct) |d| if (hasPrimedExpr(d)) break :blk true;
                if (ag.expr) |ex| if (hasPrimedExpr(ex)) break :blk true;
                for (ag.binds) |bp| if (hasPrimedExpr(bp.domain)) break :blk true;
                if (ag.filter) |fl| if (hasPrimedExpr(fl)) break :blk true;
                break :blk false;
            },
            .set_lit => |xs| blk: {
                for (xs) |x| if (hasPrimedExpr(x)) break :blk true;
                break :blk false;
            },
            .set_comp => |sc| blk: {
                if (hasPrimedExpr(sc.expr)) break :blk true;
                for (sc.binds) |bp| if (hasPrimedExpr(bp.domain)) break :blk true;
                if (sc.filter) |fl| if (hasPrimedExpr(fl)) break :blk true;
                break :blk false;
            },
            .seq_lit => |xs| blk: {
                for (xs) |x| if (hasPrimedExpr(x)) break :blk true;
                break :blk false;
            },
            .map_lit => |ms| blk: {
                for (ms) |m| if (hasPrimedExpr(m.key) or hasPrimedExpr(m.val)) break :blk true;
                break :blk false;
            },
            .map_comp => |mc| blk: {
                if (hasPrimedExpr(mc.key) or hasPrimedExpr(mc.val)) break :blk true;
                for (mc.binds) |bp| if (hasPrimedExpr(bp.domain)) break :blk true;
                if (mc.filter) |fl| if (hasPrimedExpr(fl)) break :blk true;
                break :blk false;
            },
            .rec_lit => |rc| blk: {
                if (rc.spread) |sp| if (hasPrimedExpr(sp)) break :blk true;
                for (rc.fields) |fl| if (hasPrimedExpr(fl.val)) break :blk true;
                break :blk false;
            },
            .tuple_lit => |xs| blk: {
                for (xs) |x| if (hasPrimedExpr(x)) break :blk true;
                break :blk false;
            },
            .call => |cl| blk: {
                if (hasPrimedExpr(cl.callee)) break :blk true;
                for (cl.args) |ag| if (hasPrimedExpr(ag.val)) break :blk true;
                break :blk false;
            },
            .field => |fl| hasPrimedExpr(fl.target),
            .index => |ix| hasPrimedExpr(ix.target) or hasPrimedExpr(ix.idx),
            .match_expr => |mx| blk: {
                if (hasPrimedExpr(mx.scrutinee)) break :blk true;
                for (mx.arms) |arm| {
                    if (arm.guard) |g| if (hasPrimedExpr(g)) break :blk true;
                    if (hasPrimedExpr(arm.body)) break :blk true;
                }
                break :blk false;
            },
            .within => |w| hasPrimedExpr(w.body),
        };
    }
};

pub fn lower(a: std.mem.Allocator, cs: *const T.CheckedSpec, profile_name: ?[]const u8, diag: *Diag) Err!Lowered {
    var l = Lowerer{ .a = a, .cs = cs, .diag = diag };

    for (cs.symmetrics) |s| try l.sym_sets.put(a, s.name, {});
    for (cs.types) |td| try l.scanMixedVariants(td.ty);
    for (cs.vars) |v| try l.scanMixedVariants(v.ty);

    // Select active `check` profile (if any)
    var active_check: ?P.CheckDecl = null;
    if (profile_name) |pn| {
        for (cs.checks) |ch| {
            if (std.mem.eql(u8, ch.name, pn)) {
                active_check = ch;
                break;
            }
        }
        if (active_check == null) {
            return l.fail(cs.spec_file.line, 1, "unknown check profile '{s}'", .{pn});
        }
    } else if (cs.checks.len > 0) {
        active_check = cs.checks[0];
    }

    // Populate cfg_consts from defaults + active check profile overrides
    for (cs.consts) |c| {
        if (c.val) |v| try l.cfg_consts.put(a, c.name, v);
    }
    if (active_check) |ch| {
        for (ch.assigns) |as| try l.cfg_consts.put(a, as.name, as.val);
    }

    var qbinds: std.ArrayList(Lowerer.QuantBind) = .empty;
    for (cs.laws) |lw| try l.collectPastMonitors(lw.body, &qbinds);

    // Determine ordered constant list (symmetric sets + all consts)
    var const_names: std.ArrayList([]const u8) = .empty;
    var const_seen: std.StringHashMapUnmanaged(void) = .empty;
    for (cs.symmetrics) |s| {
        if (!const_seen.contains(s.name)) {
            try const_seen.put(a, s.name, {});
            try const_names.append(a, s.name);
        }
    }
    for (cs.consts) |c| {
        if (!const_seen.contains(c.name)) {
            try const_seen.put(a, c.name, {});
            try const_names.append(a, c.name);
        }
    }

    // Build body sections first so we know whether __SumMap / __SumSet helpers are needed.
    var defs: std.ArrayList(u8) = .empty;

    // Type domain definitions
    for (cs.types) |td| {
        try defs.print(a, "{s} == {s}\n", .{ td.name, try l.lowerTypeDomain(td.ty) });
    }
    if (cs.types.len > 0) try defs.append(a, '\n');

    // Pure helpers
    for (cs.pures) |pr| {
        const saved_locals = l.local_types.items.len;
        defer l.local_types.shrinkRetainingCapacity(saved_locals);
        for (pr.params) |pm| {
            try l.local_types.append(a, .{ .name = pm.name, .ty = l.resolveTypeAlias(pm.ty, 0) });
        }
        try defs.print(a, "{s}", .{pr.name});
        if (pr.params.len > 0) {
            try defs.append(a, '(');
            for (pr.params, 0..) |pm, i| {
                if (i > 0) try defs.appendSlice(a, ", ");
                try defs.appendSlice(a, pm.name);
            }
            try defs.append(a, ')');
        }
        const rty = l.resolveTypeAlias(pr.ret, 0);
        const body_s = if (rty.data == .table)
            try l.lowerTableExpr(pr.body, rty.data.table.k, null)
        else
            try l.lowerExpr(pr.body, null);
        try defs.print(a, " == {s}\n", .{body_s});
    }
    if (cs.pures.len > 0) try defs.append(a, '\n');

    // Domain operators for per-entity past-time monitors (defined before TypeOK for TLC!)
    var has_dom_ops = false;
    for (l.hist_defs.items) |hd| {
        if (hd.dom_op) |dop| {
            try defs.print(a, "{s} == {s}\n", .{ dop, hd.dom_tla.? });
            has_dom_ops = true;
        }
    }
    if (has_dom_ops) try defs.append(a, '\n');

    // TypeOK (feeds compile.zig's inferStatePacking & wide bitset promotion directly!)
    try defs.appendSlice(a, "TypeOK ==\n");
    for (cs.vars) |v| {
        const dom = try l.lowerTypeDomain(v.ty);
        if (v.is_seq) {
            const rty = l.resolveTypeAlias(v.ty, 0);
            const max_s = try l.lowerExpr(rty.data.seq.max, null);
            try defs.print(a, "  /\\ {s} \\in {s} /\\ Len({s}) <= {s}\n", .{ v.name, dom, v.name, max_s });
        } else {
            try defs.print(a, "  /\\ {s} \\in {s}\n", .{ v.name, dom });
        }
    }
    for (l.hist_defs.items) |hd| {
        if (hd.dom_op) |dop| {
            try defs.print(a, "  /\\ ({s} \\in [{s} -> BOOLEAN])\n", .{ hd.var_name, dop });
        } else {
            try defs.print(a, "  /\\ {s} \\in BOOLEAN\n", .{hd.var_name});
        }
    }
    try defs.append(a, '\n');

    // Past-time monitor predicates & transition update (#91)
    if (l.hist_defs.items.len > 0) {
        for (l.hist_defs.items) |hd| {
            if (hd.param_name) |pn| {
                try defs.print(a, "{s}({s}) == {s}\n", .{ hd.p_op, pn, try l.lowerExpr(hd.p_expr, null) });
                if (hd.q_op) |qop| {
                    try defs.print(a, "{s}({s}) == {s}\n", .{ qop, pn, try l.lowerExpr(hd.q_expr.?, null) });
                }
            } else {
                try defs.print(a, "{s} == {s}\n", .{ hd.p_op, try l.lowerExpr(hd.p_expr, null) });
                if (hd.q_op) |qop| {
                    try defs.print(a, "{s} == {s}\n", .{ qop, try l.lowerExpr(hd.q_expr.?, null) });
                }
            }
        }
        try defs.appendSlice(a, "__tlz_hist_update ==\n");
        for (l.hist_defs.items) |hd| {
            if (hd.param_name) |pn| {
                const dop = hd.dom_op.?;
                switch (hd.kind) {
                    .once => try defs.print(a, "  /\\ {s}' = [{s} \\in {s} |-> {s}[{s}] \\/ ({s}({s}))']\n", .{ hd.var_name, pn, dop, hd.var_name, pn, hd.p_op, pn }),
                    .historically => try defs.print(a, "  /\\ {s}' = [{s} \\in {s} |-> {s}[{s}] /\\ ({s}({s}))']\n", .{ hd.var_name, pn, dop, hd.var_name, pn, hd.p_op, pn }),
                    .since => try defs.print(a, "  /\\ {s}' = [{s} \\in {s} |-> ({s}({s}))' \\/ (({s}({s}))' /\\ {s}[{s}])]\n", .{ hd.var_name, pn, dop, hd.q_op.?, pn, hd.p_op, pn, hd.var_name, pn }),
                    .prev => try defs.print(a, "  /\\ {s}' = [{s} \\in {s} |-> {s}({s})]\n", .{ hd.var_name, pn, dop, hd.p_op, pn }),
                }
            } else {
                switch (hd.kind) {
                    .once => try defs.print(a, "  /\\ {s}' = ({s} \\/ ({s})')\n", .{ hd.var_name, hd.var_name, hd.p_op }),
                    .historically => try defs.print(a, "  /\\ {s}' = ({s} /\\ ({s})')\n", .{ hd.var_name, hd.var_name, hd.p_op }),
                    .since => try defs.print(a, "  /\\ {s}' = (({s})' \\/ (({s})' /\\ {s}))\n", .{ hd.var_name, hd.q_op.?, hd.p_op, hd.var_name }),
                    .prev => try defs.print(a, "  /\\ {s}' = ({s})\n", .{ hd.var_name, hd.p_op }),
                }
            }
        }
        try defs.append(a, '\n');
    }

    // Init
    try defs.appendSlice(a, "Init ==\n");
    for (cs.vars) |v| {
        const init_s = if (v.is_table)
            try l.lowerTableExpr(v.init, v.table_key_ty.?, null)
        else if (v.is_map and v.init.data == .map_lit and v.init.data.map_lit.len > 0)
            try l.lowerMapLitWithDom(v.init.data.map_lit, l.resolveTypeAlias(v.ty, 0).data.map.k, null)
        else
            try l.lowerExpr(v.init, null);
        try defs.print(a, "  /\\ {s} = {s}\n", .{ v.name, init_s });
    }
    for (l.hist_defs.items) |hd| {
        if (hd.param_name) |pn| {
            const dop = hd.dom_op.?;
            switch (hd.kind) {
                .once, .historically => try defs.print(a, "  /\\ {s} = [{s} \\in {s} |-> {s}({s})]\n", .{ hd.var_name, pn, dop, hd.p_op, pn }),
                .since => try defs.print(a, "  /\\ {s} = [{s} \\in {s} |-> {s}({s})]\n", .{ hd.var_name, pn, dop, hd.q_op.?, pn }),
                .prev => try defs.print(a, "  /\\ {s} = [{s} \\in {s} |-> FALSE]\n", .{ hd.var_name, pn, dop }),
            }
        } else {
            switch (hd.kind) {
                .once, .historically => try defs.print(a, "  /\\ {s} = ({s})\n", .{ hd.var_name, hd.p_op }),
                .since => try defs.print(a, "  /\\ {s} = ({s})\n", .{ hd.var_name, hd.q_op.? }),
                .prev => try defs.print(a, "  /\\ {s} = FALSE\n", .{hd.var_name}),
            }
        }
    }
    try defs.append(a, '\n');

    // Actions & faults
    var action_names: std.ArrayList([]const u8) = .empty;
    var action_lines: std.ArrayList(u32) = .empty;
    var fault_names: std.ArrayList([]const u8) = .empty;
    var fault_lines: std.ArrayList(u32) = .empty;
    var next_disj: std.ArrayList([]const u8) = .empty;

    for (cs.actions) |act| {
        if (act.is_fault) {
            try fault_names.append(a, act.name);
            try fault_lines.append(a, act.line);
        } else {
            try action_names.append(a, act.name);
            try action_lines.append(a, act.line);
        }
        var env = try l.newStateEnv();

        // Emit parameterized action operator `act(p1, p2) == ...`
        var flat_params: std.ArrayList([]const u8) = .empty;
        for (act.params) |bp| for (bp.names) |pn| try flat_params.append(a, pn);

        l.cur_action_name = act.name;
        l.cur_action_params = flat_params.items;
        l.nested_guard_depth = 0;
        const body_s = try l.lowerStmtList(&env, act.body);
        l.cur_action_name = "";
        l.cur_action_params = &.{};

        try defs.print(a, "{s}", .{act.name});
        if (flat_params.items.len > 0) {
            try defs.append(a, '(');
            for (flat_params.items, 0..) |pn, i| {
                if (i > 0) try defs.appendSlice(a, ", ");
                try defs.appendSlice(a, pn);
            }
            try defs.append(a, ')');
        }
        if (l.hist_defs.items.len > 0) {
            try defs.print(a, " == ({s}) /\\ __tlz_hist_update\n\n", .{body_s});
        } else {
            try defs.print(a, " == {s}\n\n", .{body_s});
        }

        if (act.params.len == 0) {
            try next_disj.append(a, act.name);
        } else {
            var ex: std.ArrayList(u8) = .empty;
            try ex.appendSlice(a, "(\\E ");
            for (act.params, 0..) |bp, i| {
                if (i > 0) try ex.appendSlice(a, ", ");
                for (bp.names, 0..) |pn, j| {
                    if (j > 0) try ex.appendSlice(a, ", ");
                    try ex.appendSlice(a, pn);
                }
                try ex.print(a, " \\in {s}", .{try l.lowerExpr(bp.domain, null)});
            }
            try ex.print(a, " : {s}(", .{act.name});
            for (flat_params.items, 0..) |pn, i| {
                if (i > 0) try ex.appendSlice(a, ", ");
                try ex.appendSlice(a, pn);
            }
            try ex.appendSlice(a, "))");
            try next_disj.append(a, ex.items);
        }
    }

    // Optional `terminal:` predicate(s): allow stuttering on valid terminal states
    // while keeping deadlock detection active for all unexpected stuck states!
    if (cs.terminals.len > 0) {
        try defs.appendSlice(a, "__tlz_terminal == (");
        for (cs.terminals, 0..) |tm, i| {
            if (i > 0) try defs.appendSlice(a, " \\/ ");
            try defs.print(a, "({s})", .{try l.lowerExpr(tm, null)});
        }
        try defs.appendSlice(a, ") /\\ UNCHANGED vars\n\n");
        try next_disj.append(a, "__tlz_terminal");
    }

    // Next
    try defs.appendSlice(a, "Next ==\n");
    if (next_disj.items.len == 0) {
        try defs.appendSlice(a, "  FALSE\n\n");
    } else {
        for (next_disj.items) |nd| try defs.print(a, "  \\/ {s}\n", .{nd});
        try defs.append(a, '\n');
    }

    // Unreferenced predicate helpers for `require <cond> else :err_code` (RFC-0002 Phase 3).
    // Ignored by TLC / BFS; evaluated by `tlz mbt` when probing disabled actions.
    if (l.guard_error_defs.items.len > 0) {
        for (l.guard_error_defs.items) |gd| try defs.appendSlice(a, gd);
        try defs.append(a, '\n');
    }

    // min_check -> ASSUME
    for (cs.min_checks) |mc| {
        try defs.print(a, "ASSUME {s}\n", .{try l.lowerExpr(mc, null)});
    }
    if (cs.min_checks.len > 0) try defs.append(a, '\n');

    // Laws (safety INVARIANT vs action/temporal PROPERTY)
    var inv_names: std.ArrayList([]const u8) = .empty;
    var prop_names: std.ArrayList([]const u8) = .empty;
    var law_names: std.ArrayList([]const u8) = .empty;
    for (cs.laws) |lw| {
        try law_names.append(a, lw.name);
        const bs = try l.lowerExpr(lw.body, null);
        if (lw.always_step or (!Lowerer.isTemporalExpr(lw.body) and Lowerer.hasPrimedExpr(lw.body))) {
            try defs.print(a, "{s} == [][{s}]_vars\n", .{ lw.name, bs });
            try prop_names.append(a, lw.name);
        } else if (Lowerer.isTemporalExpr(lw.body)) {
            try defs.print(a, "{s} == {s}\n", .{ lw.name, bs });
            try prop_names.append(a, lw.name);
        } else {
            try defs.print(a, "{s} == {s}\n", .{ lw.name, bs });
            try inv_names.append(a, lw.name);
        }
    }
    if (cs.laws.len > 0) try defs.append(a, '\n');

    // Witnesses
    var witness_names: std.ArrayList([]const u8) = .empty;
    for (cs.witnesses) |wt| {
        const wn = try std.fmt.allocPrint(a, "Witness_{s}", .{wt.name});
        try witness_names.append(a, wt.name);
        try defs.print(a, "{s} == {s}\n", .{ wn, try l.lowerExpr(wt.body, null) });
    }
    if (cs.witnesses.len > 0) try defs.append(a, '\n');

    // Constraint & View
    if (cs.constraints.len > 0) {
        try defs.appendSlice(a, "__Constraint ==\n");
        for (cs.constraints) |cn| try defs.print(a, "  /\\ {s}\n", .{try l.lowerExpr(cn, null)});
        try defs.append(a, '\n');
    }
    if (cs.views.len > 0) {
        try defs.print(a, "__View == {s}\n\n", .{try l.lowerExpr(cs.views[0], null)});
    }

    // Symmetry (safe when no temporal properties)
    const has_props = prop_names.items.len > 0;
    const emit_sym = cs.symmetrics.len > 0 and !has_props;
    if (emit_sym) {
        try defs.appendSlice(a, "__Sym == ");
        for (cs.symmetrics, 0..) |s, i| {
            if (i > 0) try defs.appendSlice(a, " \\cup ");
            try defs.print(a, "Permutations({s})", .{s.name});
        }
        try defs.appendSlice(a, "\n\n");
    }

    // Specification with Fairness (when `fair` or temporal `PROPERTY` is present)
    const use_spec = cs.fairs.len > 0 or has_props;
    if (use_spec) {
        try defs.appendSlice(a, "Spec ==\n  /\\ Init\n  /\\ [][Next]_vars\n");
        for (cs.fairs) |fr| {
            const fkw = if (fr.strong) "SF_vars" else "WF_vars";
            if (fr.binds.len > 0) {
                for (fr.calls) |cl| {
                    try defs.appendSlice(a, "  /\\ (\\A ");
                    for (fr.binds, 0..) |bp, i| {
                        if (i > 0) try defs.appendSlice(a, ", ");
                        for (bp.names, 0..) |pn, j| {
                            if (j > 0) try defs.appendSlice(a, ", ");
                            try defs.appendSlice(a, pn);
                        }
                        try defs.print(a, " \\in {s}", .{try l.lowerExpr(bp.domain, null)});
                    }
                    try defs.print(a, " : {s}({s}", .{ fkw, cl.name });
                    if (cl.args.len > 0) {
                        try defs.append(a, '(');
                        for (cl.args, 0..) |arg, j| {
                            if (j > 0) try defs.appendSlice(a, ", ");
                            try defs.appendSlice(a, try l.lowerExpr(arg, null));
                        }
                        try defs.append(a, ')');
                    }
                    try defs.appendSlice(a, "))\n");
                }
            } else {
                for (fr.calls) |cl| {
                    // Find action in cs.actions to see if it has params (existential fairness)
                    var act_opt: ?P.ActionDecl = null;
                    for (cs.actions) |ac| if (std.mem.eql(u8, ac.name, cl.name)) {
                        act_opt = ac;
                        break;
                    };
                    if (act_opt != null and act_opt.?.params.len > 0 and cl.args.len == 0) {
                        const ac = act_opt.?;
                        try defs.print(a, "  /\\ {s}(\\E ", .{fkw});
                        var fp: std.ArrayList([]const u8) = .empty;
                        for (ac.params, 0..) |bp, i| {
                            if (i > 0) try defs.appendSlice(a, ", ");
                            for (bp.names, 0..) |pn, j| {
                                if (j > 0) try defs.appendSlice(a, ", ");
                                try defs.appendSlice(a, pn);
                                try fp.append(a, pn);
                            }
                            try defs.print(a, " \\in {s}", .{try l.lowerExpr(bp.domain, null)});
                        }
                        try defs.print(a, " : {s}(", .{ac.name});
                        for (fp.items, 0..) |pn, i| {
                            if (i > 0) try defs.appendSlice(a, ", ");
                            try defs.appendSlice(a, pn);
                        }
                        try defs.appendSlice(a, "))\n");
                    } else {
                        try defs.print(a, "  /\\ {s}({s}", .{ fkw, cl.name });
                        if (cl.args.len > 0) {
                            try defs.append(a, '(');
                            for (cl.args, 0..) |arg, j| {
                                if (j > 0) try defs.appendSlice(a, ", ");
                                try defs.appendSlice(a, try l.lowerExpr(arg, null));
                            }
                            try defs.append(a, ')');
                        }
                        try defs.appendSlice(a, ")\n");
                    }
                }
            }
        }
        try defs.append(a, '\n');
    }

    // Assemble final TLA+ module
    var tla: std.ArrayList(u8) = .empty;
    try tla.print(a, "---- MODULE {s} ----\n", .{cs.name});
    try tla.appendSlice(a, "EXTENDS Integers, Sequences, FiniteSets, TLC\n\n");
    if (const_names.items.len > 0) {
        try tla.appendSlice(a, "CONSTANTS ");
        for (const_names.items, 0..) |cn, i| {
            if (i > 0) try tla.appendSlice(a, ", ");
            try tla.appendSlice(a, cn);
        }
        try tla.appendSlice(a, "\n\n");
    }
    try tla.appendSlice(a, "VARIABLES ");
    for (cs.vars, 0..) |v, i| {
        if (i > 0) try tla.appendSlice(a, ", ");
        try tla.appendSlice(a, v.name);
    }
    for (l.hist_defs.items) |hd| {
        try tla.print(a, ", {s}", .{hd.var_name});
    }
    try tla.appendSlice(a, "\n\nvars == <<");
    for (cs.vars, 0..) |v, i| {
        if (i > 0) try tla.appendSlice(a, ", ");
        try tla.appendSlice(a, v.name);
    }
    for (l.hist_defs.items) |hd| {
        try tla.print(a, ", {s}", .{hd.var_name});
    }
    try tla.appendSlice(a, ">>\n\n");

    if (l.need_sum_map) {
        try tla.appendSlice(a,
            \\RECURSIVE __SumMap(_, _)
            \\__SumMap(S, f) ==
            \\  IF S = {} THEN 0
            \\  ELSE LET _x == CHOOSE _e \in S : TRUE
            \\       IN f[_x] + __SumMap(S \ {_x}, f)
            \\
            \\
        );
    }
    if (l.need_sum_set) {
        try tla.appendSlice(a,
            \\RECURSIVE __SumSet(_)
            \\__SumSet(S) ==
            \\  IF S = {} THEN 0
            \\  ELSE LET _x == CHOOSE _e \in S : TRUE
            \\       IN _x + __SumSet(S \ {_x})
            \\
            \\
        );
    }
    try tla.appendSlice(a, defs.items);
    try tla.appendSlice(a, "====\n");

    // Assemble CFG
    var cfg: std.ArrayList(u8) = .empty;
    if (use_spec) {
        try cfg.appendSlice(a, "SPECIFICATION Spec\n");
    } else {
        try cfg.appendSlice(a, "INIT Init\nNEXT Next\n");
    }
    if (const_names.items.len > 0) {
        try cfg.appendSlice(a, "\nCONSTANTS\n");
        for (const_names.items) |cn| {
            const val_e = l.cfg_consts.get(cn) orelse return l.fail(cs.spec_file.line, 1, "constant '{s}' has no default value and is not assigned in check profile", .{cn});
            const as_model = l.sym_sets.contains(cn);
            const cv = try l.exprToCfgVal(val_e, as_model);
            try cfg.print(a, "  {s} = {s}\n", .{ cn, cv });
        }
    }
    try cfg.appendSlice(a, "\nINVARIANTS\n  TypeOK\n");
    for (inv_names.items) |inm| try cfg.print(a, "  {s}\n", .{inm});
    if (prop_names.items.len > 0) {
        try cfg.appendSlice(a, "\nPROPERTIES\n");
        for (prop_names.items) |pnm| try cfg.print(a, "  {s}\n", .{pnm});
    }
    if (cs.constraints.len > 0) try cfg.appendSlice(a, "\nCONSTRAINT __Constraint\n");
    if (cs.views.len > 0) try cfg.appendSlice(a, "\nVIEW __View\n");
    if (emit_sym) try cfg.appendSlice(a, "\nSYMMETRY __Sym\n");

    var svars = try a.alloc(SurfaceVar, cs.vars.len);
    for (cs.vars, 0..) |v, i| {
        svars[i] = .{ .name = v.name, .kind = v.kind, .is_table = v.is_table };
    }
    var hmons = try a.alloc(HistMonitor, l.hist_defs.items.len);
    for (l.hist_defs.items, 0..) |hd, i| {
        hmons[i] = .{ .var_name = hd.var_name, .kind = hd.kind, .p_op = hd.p_op, .q_op = hd.q_op, .dom_op = hd.dom_op };
    }

    return .{
        .tla_src = tla.items,
        .cfg_src = cfg.items,
        .surface = .{
            .spec_name = cs.name,
            .profile_name = if (active_check) |ch| ch.name else null,
            .vars = svars,
            .hist_monitors = hmons,
            .guard_errors = l.guard_errors.items,
            .law_names = law_names.items,
            .witness_names = witness_names.items,
            .action_names = action_names.items,
            .action_lines = action_lines.items,
            .fault_names = fault_names.items,
            .fault_lines = fault_lines.items,
            .has_constraints = cs.constraints.len > 0,
        },
    };
}
