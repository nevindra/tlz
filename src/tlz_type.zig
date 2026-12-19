//! Static type checker, explicit finite-bound validator, and `follows` contract
//! merger for `.tlz` v0.1 (RFC-0001).

const std = @import("std");
const P = @import("tlz_parse.zig");

pub const Diag = struct {
    msg: []const u8 = "",
    file: []const u8 = "",
    line: u32 = 0,
    col: u32 = 0,
    hint: ?[]const u8 = null,
};

pub const Err = error{ TypeFailed, OutOfMemory };

pub const VarKind = enum {
    observable,
    internal,
    state_only,
};

pub const VarInfo = struct {
    name: []const u8,
    ty: *P.TypeExpr,
    init: *P.Expr,
    kind: VarKind,
    is_table: bool = false,
    table_key_ty: ?*P.TypeExpr = null,
    table_val_ty: ?*P.TypeExpr = null,
    is_map: bool = false,
    is_seq: bool = false,
    line: u32,
    col: u32,
};

pub const VariantCtor = struct {
    name: []const u8,
    fields: []const P.TypedParam,
    type_name: []const u8,
};

pub const CheckedSpec = struct {
    name: []const u8,
    follows: ?[]const u8 = null,
    laws_file: ?*const P.File = null,
    laws_path: ?[]const u8 = null,
    spec_file: *const P.File,
    spec_path: []const u8,
    consts: []const P.ConstDecl,
    symmetrics: []const P.SymDecl,
    types: []const P.TypeDecl,
    vars: []const VarInfo,
    ctors: []const VariantCtor,
    pures: []const P.PureDecl,
    steps: []const P.StepDecl,
    actions: []const P.ActionDecl,
    fairs: []const P.FairDecl,
    laws: []const P.LawDecl,
    witnesses: []const P.WitnessDecl,
    min_checks: []const *P.Expr,
    terminals: []const *P.Expr,
    constraints: []const *P.Expr,
    views: []const *P.Expr,
    checks: []const P.CheckDecl,

    pub fn findVar(cs: *const CheckedSpec, name: []const u8) ?VarInfo {
        for (cs.vars) |v| if (std.mem.eql(u8, v.name, name)) return v;
        return null;
    }

    pub fn findType(cs: *const CheckedSpec, name: []const u8) ?*P.TypeExpr {
        for (cs.types) |td| if (std.mem.eql(u8, td.name, name)) return td.ty;
        return null;
    }

    pub fn findCtor(cs: *const CheckedSpec, name: []const u8) ?VariantCtor {
        for (cs.ctors) |c| if (std.mem.eql(u8, c.name, name)) return c;
        return null;
    }

    pub fn findStep(cs: *const CheckedSpec, name: []const u8) ?P.StepDecl {
        for (cs.steps) |s| if (std.mem.eql(u8, s.name, name)) return s;
        return null;
    }

    pub fn findPure(cs: *const CheckedSpec, name: []const u8) ?P.PureDecl {
        for (cs.pures) |p| if (std.mem.eql(u8, p.name, name)) return p;
        return null;
    }

    pub fn isSymmetric(cs: *const CheckedSpec, name: []const u8) bool {
        for (cs.symmetrics) |s| if (std.mem.eql(u8, s.name, name)) return true;
        return false;
    }

    pub fn findConst(cs: *const CheckedSpec, name: []const u8) ?P.ConstDecl {
        for (cs.consts) |c| if (std.mem.eql(u8, c.name, name)) return c;
        return null;
    }
};

const Checker = struct {
    a: std.mem.Allocator,
    spec_path: []const u8,
    laws_path: ?[]const u8,
    diag: *Diag,
    type_map: std.StringHashMapUnmanaged(*P.TypeExpr) = .empty,

    fn fail(c: *Checker, file: []const u8, line: u32, col: u32, hint_msg: ?[]const u8, comptime fmt: []const u8, args: anytype) Err {
        c.diag.* = .{
            .msg = std.fmt.allocPrint(c.a, fmt, args) catch "type error",
            .file = file,
            .line = line,
            .col = col,
            .hint = hint_msg,
        };
        return error.TypeFailed;
    }

    fn resolveAlias(c: *const Checker, ty: *P.TypeExpr, depth: u32) *P.TypeExpr {
        if (depth > 16) return ty;
        if (ty.data == .named) {
            if (c.type_map.get(ty.data.named)) |resolved| return c.resolveAlias(resolved, depth + 1);
        }
        return ty;
    }

    /// Enforce RFC-0001 Section 3.2: state/observable/internal variables MUST have
    /// explicit finite bounds (reject unbounded Int / Nat in state declarations).
    fn checkFiniteType(c: *Checker, file: []const u8, var_name: []const u8, ty0: *P.TypeExpr, depth: u32) Err!void {
        if (depth > 24) return;
        const ty = c.resolveAlias(ty0, 0);
        switch (ty.data) {
            .int_, .nat_ => return c.fail(
                file,
                ty0.line,
                ty0.col,
                "use a parametric finite range like 0..MaxCash and bind MaxCash in your check profile",
                "state variable '{s}' uses unbounded {s}; .tlz requires explicit finite bounds on state declarations",
                .{ var_name, if (ty.data == .int_) "Int" else "Nat" },
            ),
            .bool_, .named, .range => {},
            .variant => |arms| for (arms) |arm| switch (arm) {
                .sym => {},
                .ctor => |ct| for (ct.fields) |f| try c.checkFiniteType(file, var_name, f.ty, depth + 1),
            },
            .record => |fs| for (fs) |f| try c.checkFiniteType(file, var_name, f.ty, depth + 1),
            .tuple => |ts| for (ts) |et| try c.checkFiniteType(file, var_name, et, depth + 1),
            .set => |et| try c.checkFiniteType(file, var_name, et, depth + 1),
            .option => |et| try c.checkFiniteType(file, var_name, et, depth + 1),
            .map => |m| {
                try c.checkFiniteType(file, var_name, m.k, depth + 1);
                try c.checkFiniteType(file, var_name, m.v, depth + 1);
            },
            .table => |m| {
                try c.checkFiniteType(file, var_name, m.k, depth + 1);
                try c.checkFiniteType(file, var_name, m.v, depth + 1);
            },
            .seq => |sq| try c.checkFiniteType(file, var_name, sq.elem, depth + 1),
        }
    }

    /// Static check for obvious literal initializer mismatches so `tlz lint`
    /// catches agent mistakes (e.g. `:none` for `Option[T]`, `{}` for `Table`,
    /// typos in enum symbols) before BFS hits `TypeOK`.
    fn checkInitLiteral(c: *Checker, file: []const u8, var_name: []const u8, ty0: *P.TypeExpr, init_e: *const P.Expr) Err!void {
        const ty = c.resolveAlias(ty0, 0);
        switch (ty.data) {
            .option => {
                switch (init_e.data) {
                    .sym => |s| {
                        const hint: []const u8 = if (std.mem.eql(u8, s, "none"))
                            "use 'None' (without leading colon) or 'Some(val)' for Option[T]"
                        else
                            "initialize Option[T] with 'None' or 'Some(val)'";
                        return c.fail(file, init_e.line, init_e.col, hint, "invalid initializer ':{s}' for Option variable '{s}'", .{ s, var_name });
                    },
                    .num, .boolean, .str, .set_lit, .seq_lit, .map_lit, .rec_lit => {
                        return c.fail(file, init_e.line, init_e.col, "initialize Option[T] with 'None' or 'Some(val)'", "invalid literal initializer for Option variable '{s}'", .{var_name});
                    },
                    .call => |cl| {
                        if (cl.callee.data == .ident and !std.mem.eql(u8, cl.callee.data.ident, "Some")) {
                            return c.fail(file, init_e.line, init_e.col, "wrap values in 'Some(...)' or use 'None'", "Option variable '{s}' initialized with '{s}(...)' instead of 'Some(...)'", .{ var_name, cl.callee.data.ident });
                        }
                    },
                    else => {},
                }
            },
            .bool_ => switch (init_e.data) {
                .num, .str, .sym, .set_lit, .seq_lit, .map_lit, .rec_lit => return c.fail(
                    file,
                    init_e.line,
                    init_e.col,
                    "use 'true' or 'false' for Bool variables",
                    "invalid non-boolean initializer for Bool variable '{s}'",
                    .{var_name},
                ),
                else => {},
            },
            .set => switch (init_e.data) {
                .seq_lit => return c.fail(file, init_e.line, init_e.col, "use '{}' for an empty Set (not '[]')", "Set variable '{s}' initialized with a sequence literal", .{var_name}),
                .map_lit => return c.fail(file, init_e.line, init_e.col, "use '{}' for an empty Set (not '{=>}')", "Set variable '{s}' initialized with a map literal", .{var_name}),
                .rec_lit => return c.fail(file, init_e.line, init_e.col, "use '{}' for a Set literal", "Set variable '{s}' initialized with a record literal", .{var_name}),
                else => {},
            },
            .seq => switch (init_e.data) {
                .set_lit => return c.fail(file, init_e.line, init_e.col, "use '[]' for an empty Seq (not '{}')", "Seq variable '{s}' initialized with a set literal", .{var_name}),
                .map_lit => return c.fail(file, init_e.line, init_e.col, "use '[]' for an empty Seq (not '{=>}')", "Seq variable '{s}' initialized with a map literal", .{var_name}),
                .rec_lit => return c.fail(file, init_e.line, init_e.col, "use '[]' for a Seq literal", "Seq variable '{s}' initialized with a record literal", .{var_name}),
                else => {},
            },
            .table, .map => switch (init_e.data) {
                .set_lit => return c.fail(file, init_e.line, init_e.col, "use '{=>}' for an empty Table/Map (not '{}')", "Table/Map variable '{s}' initialized with a set literal", .{var_name}),
                .seq_lit => return c.fail(file, init_e.line, init_e.col, "use '{=>}' for an empty Table/Map (not '[]')", "Table/Map variable '{s}' initialized with a sequence literal", .{var_name}),
                else => {},
            },
            .variant => |arms| {
                if (init_e.data == .sym) {
                    const s = init_e.data.sym;
                    var found = false;
                    for (arms) |arm| {
                        if (arm == .sym and std.mem.eql(u8, arm.sym, s)) {
                            found = true;
                            break;
                        }
                    }
                    if (!found) {
                        return c.fail(file, init_e.line, init_e.col, "check the allowed enum tags in the variable's type declaration", "unknown variant tag ':{s}' in initializer for '{s}'", .{ s, var_name });
                    }
                }
            },
            else => {},
        }
    }

    fn collectCtors(c: *Checker, out: *std.ArrayList(VariantCtor), type_name: []const u8, ty: *P.TypeExpr) Err!void {
        switch (ty.data) {
            .variant => |arms| for (arms) |arm| switch (arm) {
                .sym => {},
                .ctor => |ct| try out.append(c.a, .{ .name = ct.name, .fields = ct.fields, .type_name = type_name }),
            },
            .set => |et| try c.collectCtors(out, type_name, et),
            .seq => |sq| try c.collectCtors(out, type_name, sq.elem),
            .map => |m| try c.collectCtors(out, type_name, m.v),
            .table => |m| try c.collectCtors(out, type_name, m.v),
            .option => |et| try c.collectCtors(out, type_name, et),
            else => {},
        }
    }

    /// Validates RFC-0001 Section 3.3 action structural rules:
    /// - No `when` after a state mutation
    /// - Branching (`if`/`match`/`either`) in tail position (no trailing statements)
    /// - Every leaf path must mutate at least one variable, write `noop`, or write `reject`
    fn validateLawExpr(ck: *Checker, file: []const u8, law_name: []const u8, e: *const P.Expr, in_past: bool) Err!void {
        switch (e.data) {
            .within => |w| {
                if (in_past) {
                    return ck.fail(file, e.line, e.col, null, "law '{s}': within(...) cannot appear inside a past-time operator", .{law_name});
                }
                const ok = switch (w.body.data) {
                    .binop => |b| b.op == .leads_to,
                    .unop => |u| u.op == .eventually,
                    else => false,
                };
                if (!ok) {
                    return ck.fail(file, e.line, e.col, "use `within(k): P ~> Q` or `within(k): eventually Q`", "law '{s}': within({d}) body must be `P ~> Q` or `eventually Q`", .{ law_name, w.bound });
                }
                try ck.validateLawExpr(file, law_name, w.body, false);
            },
            .call => |cl| {
                if (cl.callee.data == .ident) {
                    const nm = cl.callee.data.ident;
                    if (std.mem.eql(u8, nm, "once") or std.mem.eql(u8, nm, "historically") or std.mem.eql(u8, nm, "prev")) {
                        if (cl.args.len != 1) {
                            return ck.fail(file, e.line, e.col, null, "law '{s}': {s}(P) expects 1 argument, got {d}", .{ law_name, nm, cl.args.len });
                        }
                        try ck.validateLawExpr(file, law_name, cl.args[0].val, true);
                        return;
                    }
                    if (std.mem.eql(u8, nm, "since")) {
                        if (cl.args.len != 2) {
                            return ck.fail(file, e.line, e.col, null, "law '{s}': since(P, Q) expects 2 arguments, got {d}", .{ law_name, cl.args.len });
                        }
                        try ck.validateLawExpr(file, law_name, cl.args[0].val, true);
                        try ck.validateLawExpr(file, law_name, cl.args[1].val, true);
                        return;
                    }
                    if (std.mem.eql(u8, nm, "recoverable")) {
                        if (in_past) {
                            return ck.fail(file, e.line, e.col, null, "law '{s}': recoverable(P) cannot appear inside a past-time operator", .{law_name});
                        }
                        if (cl.args.len != 1) {
                            return ck.fail(file, e.line, e.col, null, "law '{s}': recoverable(P) expects 1 argument, got {d}", .{ law_name, cl.args.len });
                        }
                        try ck.validateLawExpr(file, law_name, cl.args[0].val, false);
                        return;
                    }
                }
                for (cl.args) |arg| try ck.validateLawExpr(file, law_name, arg.val, in_past);
            },
            .unop => |u| try ck.validateLawExpr(file, law_name, u.e, in_past),
            .binop => |b| {
                try ck.validateLawExpr(file, law_name, b.l, in_past);
                try ck.validateLawExpr(file, law_name, b.r, in_past);
            },
            .if_then_else => |x| {
                try ck.validateLawExpr(file, law_name, x.c, in_past);
                try ck.validateLawExpr(file, law_name, x.t, in_past);
                try ck.validateLawExpr(file, law_name, x.e, in_past);
            },
            .let_expr => |l| {
                try ck.validateLawExpr(file, law_name, l.val, in_past);
                try ck.validateLawExpr(file, law_name, l.body, in_past);
            },
            .quant => |q| try ck.validateLawExpr(file, law_name, q.body, in_past),
            .prime => |pe| try ck.validateLawExpr(file, law_name, pe, in_past),
            else => {},
        }
    }

    fn validateStmts(c: *Checker, stmts: []const *P.Stmt, mutated_before: bool, in_step: bool, owner: []const u8, line: u32) Err!bool {
        if (stmts.len == 0) {
            if (mutated_before) return true;
            return c.fail(c.spec_path, line, 1, "add a state assignment, 'noop', or 'reject'", "empty branch in '{s}'", .{owner});
        }
        var mutated = mutated_before;
        for (stmts, 0..) |s, idx| {
            const is_last = idx + 1 == stmts.len;
            switch (s.data) {
                .when, .require_ => {
                    const kw = if (s.data == .when) "when" else "require";
                    if (in_step) return c.fail(c.spec_path, s.line, s.col, "move guards into the calling 'on' action", "'{s}' guard is not allowed inside 'step {s}' in .tlz v0.1", .{ kw, owner });
                    if (mutated) return c.fail(c.spec_path, s.line, s.col, "move guards before state assignments (or use 'if')", "'{s}' guard cannot appear after a state mutation in '{s}'", .{ kw, owner });
                },
                .pick => {
                    if (in_step) return c.fail(c.spec_path, s.line, s.col, null, "'pick' is not allowed inside 'step {s}'", .{owner});
                    if (mutated) return c.fail(c.spec_path, s.line, s.col, "place 'pick' before state assignments", "'pick' cannot appear after a state mutation in '{s}'", .{owner});
                },
                .let_ => |le| {
                    if (le.val.data == .call and le.val.data.call.callee.data == .field) {
                        const m = le.val.data.call.callee.data.field.name;
                        if (std.mem.eql(u8, m, "pop_front") or std.mem.eql(u8, m, "pop_back") or std.mem.eql(u8, m, "pop")) {
                            mutated = true;
                        }
                    }
                },
                .noop, .reject => {
                    if (!is_last) return c.fail(c.spec_path, s.line, s.col, null, "'{s}' must be the last statement in its branch", .{if (s.data == .noop) "noop" else "reject"});
                    return true;
                },
                .assign, .swap, .expr_call => {
                    mutated = true;
                },
                .for_where => |fw| {
                    // Validate body has no `when` or nested branching
                    _ = try c.validateForBody(fw.body, owner);
                    mutated = true;
                },
                .with_ => |w| {
                    const sub_ok = try c.validateStmts(w.body, mutated, in_step, owner, w.target.line);
                    if (!is_last) {
                        // A `with` block without branching is fine mid-block if it mutated;
                        // if it ended in a branch, disallow trailing statements.
                        if (endsWithBranch(w.body)) {
                            return c.fail(c.spec_path, s.line, s.col, "move trailing statements into each branch or before the branch", "branching inside 'with' must be in tail position in '{s}'", .{owner});
                        }
                    }
                    if (sub_ok) mutated = true;
                },
                .if_ => |x| {
                    if (!is_last) return c.fail(c.spec_path, s.line, s.col, "use 'if c then a else b' in a 'let', or put 'if:' in tail position", "'if:' branching must be in tail position in '{s}' (.tlz v0.1)", .{owner});
                    const t_ok = try c.validateStmts(x.then_body, mutated, in_step, owner, s.line);
                    const e_ok = if (x.else_body) |eb|
                        try c.validateStmts(eb, mutated, in_step, owner, s.line)
                    else if (mutated)
                        true // single-arm tail `if` allowed when mutations precede it
                    else
                        return c.fail(c.spec_path, s.line, s.col, "add 'else: noop' or 'else: reject'", "single-arm 'if:' in '{s}' has no preceding mutation and no 'else:' branch", .{owner});
                    return t_ok and e_ok;
                },
                .match_ => |m| {
                    if (!is_last) return c.fail(c.spec_path, s.line, s.col, "put 'match:' in tail position", "'match:' branching must be in tail position in '{s}' (.tlz v0.1)", .{owner});
                    if (m.arms.len == 0) return c.fail(c.spec_path, s.line, s.col, null, "'match:' in '{s}' has no cases", .{owner});
                    var all_ok = true;
                    for (m.arms) |arm| {
                        const arm_ok = try c.validateStmts(arm.body, mutated, in_step, owner, arm.line);
                        all_ok = all_ok and arm_ok;
                    }
                    return all_ok;
                },
                .either_ => |bs| {
                    if (!is_last) return c.fail(c.spec_path, s.line, s.col, "put 'either:' in tail position", "'either:' branching must be in tail position in '{s}' (.tlz v0.1)", .{owner});
                    var all_ok = true;
                    for (bs) |b| {
                        const b_ok = try c.validateStmts(b, mutated, in_step, owner, s.line);
                        all_ok = all_ok and b_ok;
                    }
                    return all_ok;
                },
            }
        }
        if (!mutated and !in_step) {
            return c.fail(c.spec_path, line, 1, "add a state assignment, explicit 'noop', or 'reject'", "action '{s}' has a path with no state mutation and no explicit 'noop'/'reject'", .{owner});
        }
        return mutated;
    }

    fn validateForBody(c: *Checker, stmts: []const *P.Stmt, owner: []const u8) Err!void {
        for (stmts) |s| switch (s.data) {
            .assign, .expr_call, .let_ => {},
            else => return c.fail(c.spec_path, s.line, s.col, "use key-independent assignments inside 'for ... where:'", "unsupported statement inside 'for' loop in '{s}'", .{owner}),
        };
    }
};

fn endsWithBranch(stmts: []const *P.Stmt) bool {
    if (stmts.len == 0) return false;
    const last = stmts[stmts.len - 1];
    return switch (last.data) {
        .if_, .match_, .either_ => true,
        .with_ => |w| endsWithBranch(w.body),
        else => false,
    };
}

/// Validates a standalone `laws` file (finite-bound checks on `observable:` declarations).
pub fn checkLaws(
    a: std.mem.Allocator,
    laws_file: *const P.File,
    laws_path: []const u8,
    diag: *Diag,
) Err!void {
    var ck = Checker{ .a = a, .spec_path = laws_path, .laws_path = laws_path, .diag = diag };
    for (laws_file.types) |td| {
        try ck.type_map.put(a, td.name, td.ty);
    }
    var seen_obs: std.StringHashMapUnmanaged(void) = .empty;
    for (laws_file.observables) |obs| {
        if (seen_obs.contains(obs.name)) {
            return ck.fail(laws_path, obs.line, obs.col, null, "duplicate observable variable '{s}'", .{obs.name});
        }
        const ty = obs.ty orelse return ck.fail(laws_path, obs.line, obs.col, null, "observable '{s}' must have an explicit type", .{obs.name});
        try ck.checkFiniteType(laws_path, obs.name, ty, 0);
        try seen_obs.put(a, obs.name, {});
    }
}

pub fn check(
    a: std.mem.Allocator,
    spec_file: *const P.File,
    spec_path: []const u8,
    laws_file: ?*const P.File,
    laws_path: ?[]const u8,
    diag: *Diag,
) Err!CheckedSpec {
    var ck = Checker{ .a = a, .spec_path = spec_path, .laws_path = laws_path, .diag = diag };

    if (spec_file.kind == .laws) {
        return ck.fail(spec_path, spec_file.line, spec_file.col, "check a 'spec ... follows ...' file that implements this laws contract", "cannot verify a standalone 'laws' file directly without a 'spec'", .{});
    }

    var consts: std.ArrayList(P.ConstDecl) = .empty;
    var syms: std.ArrayList(P.SymDecl) = .empty;
    var types: std.ArrayList(P.TypeDecl) = .empty;
    var pures: std.ArrayList(P.PureDecl) = .empty;
    var laws: std.ArrayList(P.LawDecl) = .empty;
    var witnesses: std.ArrayList(P.WitnessDecl) = .empty;
    var min_checks: std.ArrayList(*P.Expr) = .empty;
    var terminals: std.ArrayList(*P.Expr) = .empty;

    if (laws_file) |lf| {
        if (lf.kind != .laws) {
            return ck.fail(laws_path orelse spec_path, lf.line, lf.col, null, "followed file '{s}' must begin with 'laws {s}:'", .{ laws_path orelse "", spec_file.follows orelse "" });
        }
        try consts.appendSlice(a, lf.consts);
        try syms.appendSlice(a, lf.symmetrics);
        try types.appendSlice(a, lf.types);
        try pures.appendSlice(a, lf.pures);
        try laws.appendSlice(a, lf.laws);
        try witnesses.appendSlice(a, lf.witnesses);
        try min_checks.appendSlice(a, lf.min_checks);
        try terminals.appendSlice(a, lf.terminals);
    }

    try consts.appendSlice(a, spec_file.consts);
    try syms.appendSlice(a, spec_file.symmetrics);
    try types.appendSlice(a, spec_file.types);
    try pures.appendSlice(a, spec_file.pures);
    try laws.appendSlice(a, spec_file.laws);
    try witnesses.appendSlice(a, spec_file.witnesses);
    try min_checks.appendSlice(a, spec_file.min_checks);
    try terminals.appendSlice(a, spec_file.terminals);

    for (types.items) |td| {
        try ck.type_map.put(a, td.name, td.ty);
    }

    // Collect variant constructors across all type aliases and state types
    var ctors: std.ArrayList(VariantCtor) = .empty;
    for (types.items) |td| try ck.collectCtors(&ctors, td.name, td.ty);

    // Build unified state variable list (`observable` + `state` + `internal`)
    var vars: std.ArrayList(VarInfo) = .empty;
    var seen_vars: std.StringHashMapUnmanaged(void) = .empty;

    // 1. Observables from `laws_file` (must be initialized in `spec_file.states`)
    if (laws_file) |lf| {
        for (lf.observables) |obs| {
            const ty = obs.ty orelse return ck.fail(laws_path orelse spec_path, obs.line, obs.col, null, "observable '{s}' must have an explicit type", .{obs.name});
            try ck.checkFiniteType(laws_path orelse spec_path, obs.name, ty, 0);
            try ck.collectCtors(&ctors, obs.name, ty);
            // Find matching init in spec_file.states
            var init_e: ?*P.Expr = null;
            for (spec_file.states) |st| {
                if (std.mem.eql(u8, st.name, obs.name)) {
                    init_e = st.init;
                    break;
                }
            }
            if (init_e == null) {
                return ck.fail(spec_path, spec_file.line, spec_file.col, "initialize every observable variable from 'laws' inside 'state:'", "spec '{s}' does not initialize observable '{s}' from '{s}'", .{ spec_file.name, obs.name, lf.name });
            }
            try ck.checkInitLiteral(spec_path, obs.name, ty, init_e.?);
            const rty = ck.resolveAlias(ty, 0);
            try vars.append(a, .{
                .name = obs.name,
                .ty = ty,
                .init = init_e.?,
                .kind = .observable,
                .is_table = rty.data == .table,
                .table_key_ty = if (rty.data == .table) rty.data.table.k else null,
                .table_val_ty = if (rty.data == .table) rty.data.table.v else null,
                .is_map = rty.data == .map,
                .is_seq = rty.data == .seq,
                .line = obs.line,
                .col = obs.col,
            });
            try seen_vars.put(a, obs.name, {});
        }
    }

    // 2. Spec's own `state:` declarations (skip observables already added above)
    for (spec_file.states) |st| {
        if (seen_vars.contains(st.name)) continue;
        const ty = st.ty orelse return ck.fail(spec_path, st.line, st.col, "specify ': Type' on state variables not declared in 'observable:'", "state variable '{s}' is missing an explicit type", .{st.name});
        const init_e = st.init orelse return ck.fail(spec_path, st.line, st.col, null, "state variable '{s}' is missing an initial value '= ...'", .{st.name});
        try ck.checkFiniteType(spec_path, st.name, ty, 0);
        try ck.checkInitLiteral(spec_path, st.name, ty, init_e);
        try ck.collectCtors(&ctors, st.name, ty);
        const rty = ck.resolveAlias(ty, 0);
        try vars.append(a, .{
            .name = st.name,
            .ty = ty,
            .init = init_e,
            .kind = .state_only,
            .is_table = rty.data == .table,
            .table_key_ty = if (rty.data == .table) rty.data.table.k else null,
            .table_val_ty = if (rty.data == .table) rty.data.table.v else null,
            .is_map = rty.data == .map,
            .is_seq = rty.data == .seq,
            .line = st.line,
            .col = st.col,
        });
        try seen_vars.put(a, st.name, {});
    }

    // 3. Spec's `internal:` declarations
    for (spec_file.internals) |it| {
        if (seen_vars.contains(it.name)) return ck.fail(spec_path, it.line, it.col, null, "duplicate state variable '{s}'", .{it.name});
        const ty = it.ty orelse return ck.fail(spec_path, it.line, it.col, null, "internal variable '{s}' must have an explicit type", .{it.name});
        const init_e = it.init orelse return ck.fail(spec_path, it.line, it.col, null, "internal variable '{s}' must have an initial value", .{it.name});
        try ck.checkFiniteType(spec_path, it.name, ty, 0);
        try ck.checkInitLiteral(spec_path, it.name, ty, init_e);
        try ck.collectCtors(&ctors, it.name, ty);
        const rty = ck.resolveAlias(ty, 0);
        try vars.append(a, .{
            .name = it.name,
            .ty = ty,
            .init = init_e,
            .kind = .internal,
            .is_table = rty.data == .table,
            .table_key_ty = if (rty.data == .table) rty.data.table.k else null,
            .table_val_ty = if (rty.data == .table) rty.data.table.v else null,
            .is_map = rty.data == .map,
            .is_seq = rty.data == .seq,
            .line = it.line,
            .col = it.col,
        });
        try seen_vars.put(a, it.name, {});
    }

    if (vars.items.len == 0) {
        return ck.fail(spec_path, spec_file.line, spec_file.col, "declare at least one variable in 'state:'", "spec '{s}' has no state variables", .{spec_file.name});
    }

    // Validate all `step` helpers and `on`/`fault` actions
    for (spec_file.steps) |st| {
        _ = try ck.validateStmts(st.body, false, true, st.name, st.line);
    }
    for (spec_file.actions) |act| {
        _ = try ck.validateStmts(act.body, false, false, act.name, act.line);
    }

    // Validate temporal / past-time / bounded-deadline / recoverability laws (#91)
    for (laws.items) |lw| {
        try ck.validateLawExpr(spec_path, lw.name, lw.body, false);
    }

    return .{
        .name = spec_file.name,
        .follows = spec_file.follows,
        .laws_file = laws_file,
        .laws_path = laws_path,
        .spec_file = spec_file,
        .spec_path = spec_path,
        .consts = consts.items,
        .symmetrics = syms.items,
        .types = types.items,
        .vars = vars.items,
        .ctors = ctors.items,
        .pures = pures.items,
        .steps = spec_file.steps,
        .actions = spec_file.actions,
        .fairs = spec_file.fairs,
        .laws = laws.items,
        .witnesses = witnesses.items,
        .min_checks = min_checks.items,
        .terminals = terminals.items,
        .constraints = spec_file.constraints,
        .views = spec_file.views,
        .checks = spec_file.checks,
    };
}
