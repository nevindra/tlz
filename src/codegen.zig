//! Drift-proof typed contract, adapter interface, pure-state law validator,
//! and starter harness generator for `.tlz` specs (RFC-0002 Phase 3).
//!
//! Public APIs:
//!   - `emitBuild(a, cs, surface, lang)` -> overwriteable `*.tlz.gen.ts` / `*.tlz.gen.py`
//!   - `emitInitHarness(a, cs, lang, gen_import_path)` -> one-time `*.harness.ts` / `*.harness.py`

const std = @import("std");
const P = @import("tlz_parse.zig");
const T = @import("tlz_type.zig");
const L = @import("tlz_lower.zig");

pub const Lang = enum { ts, py };

const EmitErr = error{OutOfMemory};
const ExprErr = error{ OutOfMemory, Untranslatable };

const SkippedLaw = struct {
    name: []const u8,
    reason: []const u8,
};

const GenCtx = struct {
    a: std.mem.Allocator,
    cs: *const T.CheckedSpec,
    surface: *const L.SurfaceMap,
    lang: Lang,
    /// Hoisted helper class definitions for Python TypedDicts.
    hoisted: std.ArrayList([]const u8) = .empty,
    hoist_seq: u32 = 0,
    emitted_types: std.StringHashMapUnmanaged(void) = .empty,
    /// Local bound variable names during expression translation (shadow state vars).
    locals: std.ArrayList([]const u8) = .empty,
    /// Pure/const names emitted as constants (so we don't prefix them with `state.`).
    const_names: std.StringHashMapUnmanaged(void) = .empty,

    fn isLocal(g: *const GenCtx, name: []const u8) bool {
        for (g.locals.items) |ln| {
            if (std.mem.eql(u8, ln, name)) return true;
        }
        return false;
    }

    fn isPyKeyword(name: []const u8) bool {
        const kws = [_][]const u8{
            "False",  "None",   "True",    "and",      "as",       "assert", "async",
            "await",  "break",  "class",   "continue", "def",      "del",    "elif",
            "else",   "except", "finally", "for",      "from",     "global", "if",
            "import", "in",     "is",      "lambda",   "nonlocal", "not",    "or",
            "pass",   "raise",  "return",  "try",      "while",    "with",   "yield",
            "type",   "match",  "case",
        };
        for (kws) |k| if (std.mem.eql(u8, name, k)) return true;
        return false;
    }

    fn safeTsProp(g: *const GenCtx, name: []const u8) EmitErr![]const u8 {
        if (isValidIdent(name)) return name;
        return std.fmt.allocPrint(g.a, "\"{s}\"", .{name});
    }

    fn isValidIdent(s: []const u8) bool {
        if (s.len == 0) return false;
        if (!std.ascii.isAlphabetic(s[0]) and s[0] != '_') return false;
        for (s[1..]) |c| if (!std.ascii.isAlphanumeric(c) and c != '_') return false;
        return true;
    }

    fn pascalCase(g: *const GenCtx, name: []const u8) EmitErr![]const u8 {
        var out: std.ArrayList(u8) = .empty;
        var cap = true;
        for (name) |c| {
            if (c == '_' or c == '-') {
                cap = true;
            } else if (cap) {
                try out.append(g.a, std.ascii.toUpper(c));
                cap = false;
            } else {
                try out.append(g.a, c);
            }
        }
        if (out.items.len == 0) return "Item";
        return out.items;
    }

    fn appendQuoted(a: std.mem.Allocator, out: *std.ArrayList(u8), s: []const u8) EmitErr!void {
        try out.append(a, '"');
        for (s) |c| {
            switch (c) {
                '"' => try out.appendSlice(a, "\\\""),
                '\\' => try out.appendSlice(a, "\\\\"),
                '\n' => try out.appendSlice(a, "\\n"),
                '\r' => try out.appendSlice(a, "\\r"),
                '\t' => try out.appendSlice(a, "\\t"),
                else => {
                    if (c < 0x20) {
                        try out.print(a, "\\u{x:0>4}", .{c});
                    } else {
                        try out.append(a, c);
                    }
                },
            }
        }
        try out.append(a, '"');
    }

    fn resolveAlias(g: *const GenCtx, ty: *const P.TypeExpr, depth: u32) *const P.TypeExpr {
        if (depth > 16) return ty;
        if (ty.data == .named) {
            if (g.cs.findType(ty.data.named)) |r| return g.resolveAlias(r, depth + 1);
        }
        return ty;
    }

    fn isSimpleKeyType(g: *const GenCtx, ty0: *const P.TypeExpr) bool {
        const ty = g.resolveAlias(ty0, 0);
        return switch (ty.data) {
            .range, .int_, .nat_ => true,
            .named => |nm| g.cs.isSymmetric(nm) or g.cs.findConst(nm) != null,
            .variant => |arms| blk: {
                for (arms) |arm| if (arm == .ctor) break :blk false;
                break :blk true;
            },
            else => false,
        };
    }

    fn emitPyRecordClass(g: *GenCtx, class_name: []const u8, fields: []const P.TypedParam) EmitErr![]const u8 {
        var needs_func = false;
        for (fields) |f| {
            if (isPyKeyword(f.name) or !isValidIdent(f.name)) {
                needs_func = true;
                break;
            }
        }
        var buf: std.ArrayList(u8) = .empty;
        if (needs_func) {
            try buf.print(g.a, "{s} = TypedDict(\"{s}\", {{\n", .{ class_name, class_name });
            for (fields) |f| {
                const ft = try g.emitType(f.ty);
                try buf.appendSlice(g.a, "    ");
                try appendQuoted(g.a, &buf, f.name);
                try buf.print(g.a, ": {s},\n", .{ft});
            }
            try buf.appendSlice(g.a, "})\n");
        } else if (fields.len == 0) {
            try buf.print(g.a, "class {s}(TypedDict):\n    pass\n", .{class_name});
        } else {
            try buf.print(g.a, "class {s}(TypedDict):\n", .{class_name});
            for (fields) |f| {
                const ft = try g.emitType(f.ty);
                try buf.print(g.a, "    {s}: {s}\n", .{ f.name, ft });
            }
        }
        try g.hoisted.append(g.a, buf.items);
        return class_name;
    }

    fn emitPyRecordFields(g: *GenCtx, class_name: []const u8, tag_val: ?[]const u8, fields: []const P.TypedParam) EmitErr![]const u8 {
        var needs_func = false;
        for (fields) |f| {
            if (isPyKeyword(f.name) or !isValidIdent(f.name)) {
                needs_func = true;
                break;
            }
        }
        var buf: std.ArrayList(u8) = .empty;
        if (needs_func) {
            try buf.print(g.a, "{s} = TypedDict(\"{s}\", {{\n", .{ class_name, class_name });
            if (tag_val) |tv| {
                try buf.appendSlice(g.a, "    \"tag\": Literal[");
                try appendQuoted(g.a, &buf, tv);
                try buf.appendSlice(g.a, "],\n");
            }
            for (fields) |f| {
                const ft = try g.emitType(f.ty);
                try buf.appendSlice(g.a, "    ");
                try appendQuoted(g.a, &buf, f.name);
                try buf.print(g.a, ": {s},\n", .{ft});
            }
            try buf.appendSlice(g.a, "})\n");
        } else {
            try buf.print(g.a, "class {s}(TypedDict):\n", .{class_name});
            if (tag_val == null and fields.len == 0) {
                try buf.appendSlice(g.a, "    pass\n");
            } else {
                if (tag_val) |tv| {
                    try buf.appendSlice(g.a, "    tag: Literal[");
                    try appendQuoted(g.a, &buf, tv);
                    try buf.appendSlice(g.a, "]\n");
                }
                for (fields) |f| {
                    const ft = try g.emitType(f.ty);
                    try buf.print(g.a, "    {s}: {s}\n", .{ f.name, ft });
                }
            }
        }
        try g.hoisted.append(g.a, buf.items);
        return class_name;
    }

    fn emitType(g: *GenCtx, ty: *const P.TypeExpr) EmitErr![]const u8 {
        var out: std.ArrayList(u8) = .empty;
        switch (ty.data) {
            .bool_ => return if (g.lang == .ts) "boolean" else "bool",
            .int_, .nat_, .range => return if (g.lang == .ts) "number" else "int",
            .named => |nm| {
                if (g.cs.findType(nm) != null or g.cs.isSymmetric(nm)) return nm;
                if (g.cs.findConst(nm)) |cd| {
                    if (cd.val) |cv| return g.inferDomainType(cv);
                    if (cd.ty) |ct| return g.emitType(ct);
                }
                return nm;
            },
            .variant => |arms| {
                var has_ctor = false;
                for (arms) |arm| if (arm == .ctor) {
                    has_ctor = true;
                    break;
                };
                if (!has_ctor) {
                    if (g.lang == .ts) {
                        for (arms, 0..) |arm, i| {
                            if (i > 0) try out.appendSlice(g.a, " | ");
                            try appendQuoted(g.a, &out, arm.sym);
                        }
                        return if (out.items.len > 0) out.items else "never";
                    } else {
                        if (arms.len == 0) return "str";
                        try out.appendSlice(g.a, "Literal[");
                        for (arms, 0..) |arm, i| {
                            if (i > 0) try out.appendSlice(g.a, ", ");
                            try appendQuoted(g.a, &out, arm.sym);
                        }
                        try out.append(g.a, ']');
                        return out.items;
                    }
                }
                if (g.lang == .ts) {
                    for (arms, 0..) |arm, i| {
                        if (i > 0) try out.appendSlice(g.a, " | ");
                        switch (arm) {
                            .sym => |s| {
                                try out.appendSlice(g.a, "{ tag: ");
                                try appendQuoted(g.a, &out, s);
                                try out.appendSlice(g.a, " }");
                            },
                            .ctor => |ct| {
                                try out.appendSlice(g.a, "{ tag: ");
                                try appendQuoted(g.a, &out, ct.name);
                                for (ct.fields) |f| {
                                    const ft = try g.emitType(f.ty);
                                    try out.print(g.a, "; {s}: {s}", .{ try g.safeTsProp(f.name), ft });
                                }
                                try out.appendSlice(g.a, " }");
                            },
                        }
                    }
                    return out.items;
                } else {
                    var arm_names: std.ArrayList([]const u8) = .empty;
                    for (arms) |arm| {
                        g.hoist_seq += 1;
                        switch (arm) {
                            .sym => |s| {
                                const cname = try std.fmt.allocPrint(g.a, "_Variant_{s}_{d}", .{ try g.pascalCase(s), g.hoist_seq });
                                _ = try g.emitPyRecordFields(cname, s, &.{});
                                try arm_names.append(g.a, cname);
                            },
                            .ctor => |ct| {
                                const cname = try std.fmt.allocPrint(g.a, "_Variant_{s}_{d}", .{ try g.pascalCase(ct.name), g.hoist_seq });
                                _ = try g.emitPyRecordFields(cname, ct.name, ct.fields);
                                try arm_names.append(g.a, cname);
                            },
                        }
                    }
                    if (arm_names.items.len == 1) return arm_names.items[0];
                    try out.appendSlice(g.a, "Union[");
                    for (arm_names.items, 0..) |nm, i| {
                        if (i > 0) try out.appendSlice(g.a, ", ");
                        try out.appendSlice(g.a, nm);
                    }
                    try out.append(g.a, ']');
                    return out.items;
                }
            },
            .record => |fs| {
                if (g.lang == .ts) {
                    try out.appendSlice(g.a, "{ ");
                    for (fs, 0..) |f, i| {
                        if (i > 0) try out.appendSlice(g.a, "; ");
                        const ft = try g.emitType(f.ty);
                        try out.print(g.a, "{s}: {s}", .{ try g.safeTsProp(f.name), ft });
                    }
                    try out.appendSlice(g.a, " }");
                    return out.items;
                } else {
                    g.hoist_seq += 1;
                    const cname = try std.fmt.allocPrint(g.a, "_Rec_{d}", .{g.hoist_seq});
                    return try g.emitPyRecordClass(cname, fs);
                }
            },
            .tuple => |ts| {
                if (g.lang == .ts) {
                    try out.append(g.a, '[');
                    for (ts, 0..) |et, i| {
                        if (i > 0) try out.appendSlice(g.a, ", ");
                        try out.appendSlice(g.a, try g.emitType(et));
                    }
                    try out.append(g.a, ']');
                    return out.items;
                } else {
                    try out.appendSlice(g.a, "tuple[");
                    for (ts, 0..) |et, i| {
                        if (i > 0) try out.appendSlice(g.a, ", ");
                        try out.appendSlice(g.a, try g.emitType(et));
                    }
                    try out.append(g.a, ']');
                    return out.items;
                }
            },
            .set => |et| {
                const elem = try g.emitType(et);
                return if (g.lang == .ts)
                    std.fmt.allocPrint(g.a, "Array<{s}>", .{elem})
                else
                    std.fmt.allocPrint(g.a, "list[{s}]", .{elem});
            },
            .seq => |sq| {
                const elem = try g.emitType(sq.elem);
                return if (g.lang == .ts)
                    std.fmt.allocPrint(g.a, "Array<{s}>", .{elem})
                else
                    std.fmt.allocPrint(g.a, "list[{s}]", .{elem});
            },
            .map => |m| {
                const vt = try g.emitType(m.v);
                if (g.lang == .ts) {
                    if (g.isSimpleKeyType(m.k)) {
                        const kt = try g.emitType(m.k);
                        return std.fmt.allocPrint(g.a, "Record<{s}, {s}>", .{ kt, vt });
                    }
                    return std.fmt.allocPrint(g.a, "Record<string, {s}>", .{vt});
                } else {
                    const kt = if (g.isSimpleKeyType(m.k)) try g.emitType(m.k) else "str";
                    return std.fmt.allocPrint(g.a, "dict[{s}, {s}]", .{ kt, vt });
                }
            },
            .table => |m| {
                const vt = try g.emitType(m.v);
                if (g.lang == .ts) {
                    if (g.isSimpleKeyType(m.k)) {
                        const kt = try g.emitType(m.k);
                        return std.fmt.allocPrint(g.a, "Partial<Record<{s}, {s}>>", .{ kt, vt });
                    }
                    return std.fmt.allocPrint(g.a, "Record<string, {s}>", .{vt});
                } else {
                    const kt = if (g.isSimpleKeyType(m.k)) try g.emitType(m.k) else "str";
                    return std.fmt.allocPrint(g.a, "dict[{s}, {s}]", .{ kt, vt });
                }
            },
            .option => |et| {
                const inner = try g.emitType(et);
                return if (g.lang == .ts)
                    std.fmt.allocPrint(g.a, "{s} | null", .{inner})
                else
                    std.fmt.allocPrint(g.a, "Optional[{s}]", .{inner});
            },
        }
    }

    fn inferDomainType(g: *GenCtx, dom: *const P.Expr) EmitErr![]const u8 {
        switch (dom.data) {
            .ident => |nm| {
                if (std.mem.eql(u8, nm, "Bool")) return if (g.lang == .ts) "boolean" else "bool";
                if (g.cs.findType(nm) != null or g.cs.isSymmetric(nm)) return nm;
                if (g.cs.findConst(nm)) |cd| {
                    if (cd.val) |cv| return g.inferDomainType(cv);
                    if (cd.ty) |ct| return g.emitType(ct);
                }
                if (g.cs.findVar(nm)) |vi| {
                    const rty = g.resolveAlias(vi.ty, 0);
                    if (rty.data == .set) return g.emitType(rty.data.set);
                }
                return nm;
            },
            .binop => |b| {
                if (b.op == .dotdot) return if (g.lang == .ts) "number" else "int";
                return if (g.lang == .ts) "unknown" else "Any";
            },
            .set_lit => |xs| {
                if (xs.len == 0) return if (g.lang == .ts) "unknown" else "Any";
                var all_sym = true;
                var all_num = true;
                var all_bool = true;
                var all_str = true;
                for (xs) |x| {
                    if (x.data != .sym) all_sym = false;
                    if (x.data != .num) all_num = false;
                    if (x.data != .boolean) all_bool = false;
                    if (x.data != .str) all_str = false;
                }
                if (all_num) return if (g.lang == .ts) "number" else "int";
                if (all_bool) return if (g.lang == .ts) "boolean" else "bool";
                if (all_sym or all_str) {
                    var out: std.ArrayList(u8) = .empty;
                    if (g.lang == .ts) {
                        for (xs, 0..) |x, i| {
                            if (i > 0) try out.appendSlice(g.a, " | ");
                            try appendQuoted(g.a, &out, if (x.data == .sym) x.data.sym else x.data.str);
                        }
                    } else {
                        try out.appendSlice(g.a, "Literal[");
                        for (xs, 0..) |x, i| {
                            if (i > 0) try out.appendSlice(g.a, ", ");
                            try appendQuoted(g.a, &out, if (x.data == .sym) x.data.sym else x.data.str);
                        }
                        try out.append(g.a, ']');
                    }
                    return out.items;
                }
                return if (g.lang == .ts) "unknown" else "Any";
            },
            .field => |fd| {
                if (fd.target.data == .ident) {
                    if (g.cs.findVar(fd.target.data.ident)) |vi| {
                        const rty = g.resolveAlias(vi.ty, 0);
                        if (std.mem.eql(u8, fd.name, "keys")) {
                            return switch (rty.data) {
                                .table => |m| g.emitType(m.k),
                                .map => |m| g.emitType(m.k),
                                else => if (g.lang == .ts) "unknown" else "Any",
                            };
                        }
                        if (std.mem.eql(u8, fd.name, "values")) {
                            return switch (rty.data) {
                                .table => |m| g.emitType(m.v),
                                .map => |m| g.emitType(m.v),
                                else => if (g.lang == .ts) "unknown" else "Any",
                            };
                        }
                    }
                }
                return if (g.lang == .ts) "unknown" else "Any";
            },
            else => return if (g.lang == .ts) "unknown" else "Any",
        }
    }

    fn collectErrorCodes(g: *const GenCtx) EmitErr![]const []const u8 {
        var out: std.ArrayList([]const u8) = .empty;
        for (g.surface.guard_errors) |ge| {
            var seen = false;
            for (out.items) |prev| {
                if (std.mem.eql(u8, prev, ge.err_code)) {
                    seen = true;
                    break;
                }
            }
            if (!seen) try out.append(g.a, ge.err_code);
        }
        return out.items;
    }

    fn classifySkippedReason(e: *const P.Expr, always_step: bool) ?[]const u8 {
        if (always_step) return "always_step";
        return findTemporalReason(e);
    }

    fn findTemporalReason(e: *const P.Expr) ?[]const u8 {
        return switch (e.data) {
            .prime => "primed-step-law",
            .within => "within",
            .unop => |u| switch (u.op) {
                .eventually => "eventually",
                .always => "always",
                else => findTemporalReason(u.e),
            },
            .binop => |b| if (b.op == .leads_to)
                "leads-to"
            else
                findTemporalReason(b.l) orelse findTemporalReason(b.r),
            .call => |cl| blk: {
                if (cl.callee.data == .ident) {
                    const nm = cl.callee.data.ident;
                    if (std.mem.eql(u8, nm, "once")) break :blk "once";
                    if (std.mem.eql(u8, nm, "historically")) break :blk "historically";
                    if (std.mem.eql(u8, nm, "prev")) break :blk "prev";
                    if (std.mem.eql(u8, nm, "since")) break :blk "since";
                    if (std.mem.eql(u8, nm, "recoverable")) break :blk "recoverable";
                }
                if (findTemporalReason(cl.callee)) |r| break :blk r;
                for (cl.args) |ag| if (findTemporalReason(ag.val)) |r| break :blk r;
                break :blk null;
            },
            .if_then_else => |x| findTemporalReason(x.c) orelse findTemporalReason(x.t) orelse findTemporalReason(x.e),
            .let_expr => |le| findTemporalReason(le.val) orelse findTemporalReason(le.body),
            .quant => |q| blk: {
                for (q.binds) |bp| if (findTemporalReason(bp.domain)) |r| break :blk r;
                break :blk findTemporalReason(q.body);
            },
            .agg => |ag| blk: {
                if (ag.direct) |d| if (findTemporalReason(d)) |r| break :blk r;
                if (ag.expr) |ex| if (findTemporalReason(ex)) |r| break :blk r;
                if (ag.filter) |fl| if (findTemporalReason(fl)) |r| break :blk r;
                for (ag.binds) |bp| if (findTemporalReason(bp.domain)) |r| break :blk r;
                break :blk null;
            },
            .set_lit, .seq_lit, .tuple_lit => |xs| blk: {
                for (xs) |x| if (findTemporalReason(x)) |r| break :blk r;
                break :blk null;
            },
            .set_comp => |sc| blk: {
                if (findTemporalReason(sc.expr)) |r| break :blk r;
                if (sc.filter) |fl| if (findTemporalReason(fl)) |r| break :blk r;
                for (sc.binds) |bp| if (findTemporalReason(bp.domain)) |r| break :blk r;
                break :blk null;
            },
            .map_lit => |ms| blk: {
                for (ms) |m| if (findTemporalReason(m.key) orelse findTemporalReason(m.val)) |r| break :blk r;
                break :blk null;
            },
            .map_comp => |mc| blk: {
                if (findTemporalReason(mc.key) orelse findTemporalReason(mc.val)) |r| break :blk r;
                if (mc.filter) |fl| if (findTemporalReason(fl)) |r| break :blk r;
                for (mc.binds) |bp| if (findTemporalReason(bp.domain)) |r| break :blk r;
                break :blk null;
            },
            .rec_lit => |rc| blk: {
                if (rc.spread) |sp| if (findTemporalReason(sp)) |r| break :blk r;
                for (rc.fields) |fl| if (findTemporalReason(fl.val)) |r| break :blk r;
                break :blk null;
            },
            .field => |fd| findTemporalReason(fd.target),
            .index => |ix| findTemporalReason(ix.target) orelse findTemporalReason(ix.idx),
            .match_expr => |mx| blk: {
                if (findTemporalReason(mx.scrutinee)) |r| break :blk r;
                for (mx.arms) |arm| {
                    if (arm.guard) |gd| if (findTemporalReason(gd)) |r| break :blk r;
                    if (findTemporalReason(arm.body)) |r| break :blk r;
                }
                break :blk null;
            },
            else => null,
        };
    }

    fn emitConstLit(g: *GenCtx, e: *const P.Expr) ExprErr![]const u8 {
        var out: std.ArrayList(u8) = .empty;
        switch (e.data) {
            .num => |n| try out.print(g.a, "{d}", .{n}),
            .boolean => |b| try out.appendSlice(g.a, if (g.lang == .ts) (if (b) "true" else "false") else (if (b) "True" else "False")),
            .str => |s| try appendQuoted(g.a, &out, s),
            .sym => |s| try appendQuoted(g.a, &out, s),
            .set_lit => |xs| {
                try out.append(g.a, '[');
                for (xs, 0..) |x, i| {
                    if (i > 0) try out.appendSlice(g.a, ", ");
                    try out.appendSlice(g.a, try g.emitConstLit(x));
                }
                try out.append(g.a, ']');
            },
            else => return error.Untranslatable,
        }
        return out.items;
    }

    fn emitLawExpr(g: *GenCtx, e: *const P.Expr) ExprErr![]const u8 {
        var out: std.ArrayList(u8) = .empty;
        switch (e.data) {
            .num => |n| try out.print(g.a, "{d}", .{n}),
            .boolean => |b| try out.appendSlice(g.a, if (g.lang == .ts) (if (b) "true" else "false") else (if (b) "True" else "False")),
            .str => |s| try appendQuoted(g.a, &out, s),
            .sym => |s| try appendQuoted(g.a, &out, s),
            .ident => |nm| {
                if (std.mem.eql(u8, nm, "None")) return if (g.lang == .ts) "null" else "None";
                if (std.mem.eql(u8, nm, "Bool")) return if (g.lang == .ts) "[false, true]" else "[False, True]";
                if (g.isLocal(nm) or g.const_names.contains(nm)) return nm;
                if (g.cs.findVar(nm) != null) {
                    return if (g.lang == .ts)
                        std.fmt.allocPrint(g.a, "state.{s}", .{nm})
                    else
                        std.fmt.allocPrint(g.a, "state[\"{s}\"]", .{nm});
                }
                return error.Untranslatable;
            },
            .unop => |u| switch (u.op) {
                .not => {
                    const sub = try g.emitLawExpr(u.e);
                    if (g.lang == .ts) {
                        try out.print(g.a, "(!({s}))", .{sub});
                    } else {
                        try out.print(g.a, "(not ({s}))", .{sub});
                    }
                },
                .neg => {
                    const sub = try g.emitLawExpr(u.e);
                    try out.print(g.a, "(-({s}))", .{sub});
                },
                else => return error.Untranslatable,
            },
            .binop => |b| {
                if (b.op == .dotdot) {
                    const lo = try g.emitLawExpr(b.l);
                    const hi = try g.emitLawExpr(b.r);
                    return if (g.lang == .ts)
                        std.fmt.allocPrint(g.a, "__tlzRange({s}, {s})", .{ lo, hi })
                    else
                        std.fmt.allocPrint(g.a, "range({s}, ({s}) + 1)", .{ lo, hi });
                }
                if (b.op == .in_ or b.op == .not_in) {
                    const lv = try g.emitLawExpr(b.l);
                    if (b.r.data == .binop and b.r.data.binop.op == .dotdot) {
                        const lo = try g.emitLawExpr(b.r.data.binop.l);
                        const hi = try g.emitLawExpr(b.r.data.binop.r);
                        if (b.op == .in_) {
                            return if (g.lang == .ts)
                                std.fmt.allocPrint(g.a, "(({s}) >= ({s}) && ({s}) <= ({s}))", .{ lv, lo, lv, hi })
                            else
                                std.fmt.allocPrint(g.a, "(({s}) <= ({s}) <= ({s}))", .{ lo, lv, hi });
                        } else {
                            return if (g.lang == .ts)
                                std.fmt.allocPrint(g.a, "(({s}) < ({s}) || ({s}) > ({s}))", .{ lv, lo, lv, hi })
                            else
                                std.fmt.allocPrint(g.a, "(not (({s}) <= ({s}) <= ({s})))", .{ lo, lv, hi });
                        }
                    }
                    const rv = try g.emitLawExpr(b.r);
                    if (g.lang == .ts) {
                        return if (b.op == .in_)
                            std.fmt.allocPrint(g.a, "__tlzIn({s}, {s})", .{ lv, rv })
                        else
                            std.fmt.allocPrint(g.a, "(!__tlzIn({s}, {s}))", .{ lv, rv });
                    } else {
                        return if (b.op == .in_)
                            std.fmt.allocPrint(g.a, "(({s}) in ({s}))", .{ lv, rv })
                        else
                            std.fmt.allocPrint(g.a, "(({s}) not in ({s}))", .{ lv, rv });
                    }
                }
                const lv = try g.emitLawExpr(b.l);
                const rv = try g.emitLawExpr(b.r);
                switch (b.op) {
                    .implies => if (g.lang == .ts)
                        try out.print(g.a, "(!({s}) || ({s}))", .{ lv, rv })
                    else
                        try out.print(g.a, "((not ({s})) or ({s}))", .{ lv, rv }),
                    .and_ => if (g.lang == .ts)
                        try out.print(g.a, "(({s}) && ({s}))", .{ lv, rv })
                    else
                        try out.print(g.a, "(({s}) and ({s}))", .{ lv, rv }),
                    .or_ => if (g.lang == .ts)
                        try out.print(g.a, "(({s}) || ({s}))", .{ lv, rv })
                    else
                        try out.print(g.a, "(({s}) or ({s}))", .{ lv, rv }),
                    .eq => if (g.lang == .ts)
                        try out.print(g.a, "(({s}) === ({s}))", .{ lv, rv })
                    else
                        try out.print(g.a, "(({s}) == ({s}))", .{ lv, rv }),
                    .neq => if (g.lang == .ts)
                        try out.print(g.a, "(({s}) !== ({s}))", .{ lv, rv })
                    else
                        try out.print(g.a, "(({s}) != ({s}))", .{ lv, rv }),
                    .lt => try out.print(g.a, "(({s}) < ({s}))", .{ lv, rv }),
                    .le => try out.print(g.a, "(({s}) <= ({s}))", .{ lv, rv }),
                    .gt => try out.print(g.a, "(({s}) > ({s}))", .{ lv, rv }),
                    .ge => try out.print(g.a, "(({s}) >= ({s}))", .{ lv, rv }),
                    .plus => try out.print(g.a, "(({s}) + ({s}))", .{ lv, rv }),
                    .minus => try out.print(g.a, "(({s}) - ({s}))", .{ lv, rv }),
                    .times => try out.print(g.a, "(({s}) * ({s}))", .{ lv, rv }),
                    .fdiv => if (g.lang == .ts)
                        try out.print(g.a, "Math.floor(({s}) / ({s}))", .{ lv, rv })
                    else
                        try out.print(g.a, "(({s}) // ({s}))", .{ lv, rv }),
                    .mod => try out.print(g.a, "(({s}) % ({s}))", .{ lv, rv }),
                    else => return error.Untranslatable,
                }
            },
            .if_then_else => |x| {
                const c = try g.emitLawExpr(x.c);
                const t = try g.emitLawExpr(x.t);
                const el = try g.emitLawExpr(x.e);
                if (g.lang == .ts) {
                    try out.print(g.a, "(({s}) ? ({s}) : ({s}))", .{ c, t, el });
                } else {
                    try out.print(g.a, "(({s}) if ({s}) else ({s}))", .{ t, c, el });
                }
            },
            .let_expr => |le| {
                const val = try g.emitLawExpr(le.val);
                try g.locals.append(g.a, le.name);
                defer _ = g.locals.pop();
                const body = try g.emitLawExpr(le.body);
                if (g.lang == .ts) {
                    try out.print(g.a, "(({s}: any) => ({s}))({s})", .{ le.name, body, val });
                } else {
                    try out.print(g.a, "(lambda {s}: ({s}))({s})", .{ le.name, body, val });
                }
            },
            .field => |fd| {
                const tgt = try g.emitLawExpr(fd.target);
                if (std.mem.eql(u8, fd.name, "keys")) {
                    if (g.lang == .ts)
                        try out.print(g.a, "Object.keys({s})", .{tgt})
                    else
                        try out.print(g.a, "list(({s}).keys())", .{tgt});
                } else if (std.mem.eql(u8, fd.name, "values")) {
                    if (g.lang == .ts)
                        try out.print(g.a, "Object.values({s})", .{tgt})
                    else
                        try out.print(g.a, "list(({s}).values())", .{tgt});
                } else if (std.mem.eql(u8, fd.name, "len") or std.mem.eql(u8, fd.name, "card")) {
                    if (g.lang == .ts)
                        try out.print(g.a, "__tlzLen({s})", .{tgt})
                    else
                        try out.print(g.a, "len({s})", .{tgt});
                } else {
                    if (g.lang == .ts) {
                        try out.print(g.a, "({s}).{s}", .{ tgt, fd.name });
                    } else {
                        try out.print(g.a, "({s})[", .{tgt});
                        try appendQuoted(g.a, &out, fd.name);
                        try out.append(g.a, ']');
                    }
                }
            },
            .index => |ix| {
                const tgt = try g.emitLawExpr(ix.target);
                const idx = try g.emitLawExpr(ix.idx);
                if (g.lang == .ts) {
                    try out.print(g.a, "({s})[{s}]", .{ tgt, idx });
                } else {
                    try out.print(g.a, "__tlzGet({s}, {s})", .{ tgt, idx });
                }
            },
            .set_lit, .seq_lit => |xs| {
                try out.append(g.a, '[');
                for (xs, 0..) |x, i| {
                    if (i > 0) try out.appendSlice(g.a, ", ");
                    try out.appendSlice(g.a, try g.emitLawExpr(x));
                }
                try out.append(g.a, ']');
            },
            .quant => |q| {
                const saved = g.locals.items.len;
                defer g.locals.shrinkRetainingCapacity(saved);
                if (q.binds.len != 1 or q.binds[0].names.len != 1) return error.Untranslatable;
                const bp = q.binds[0];
                const nm = bp.names[0];
                const dom = try g.emitLawExpr(bp.domain);
                try g.locals.append(g.a, nm);
                const body = try g.emitLawExpr(q.body);
                if (g.lang == .ts) {
                    const fn_name = switch (q.kind) {
                        .all => "__tlzAll",
                        .any => "__tlzAny",
                        .no => "!__tlzAny",
                    };
                    try out.print(g.a, "({s}({s}, ({s}: any) => ({s})))", .{ fn_name, dom, nm, body });
                } else {
                    const fn_name = switch (q.kind) {
                        .all => "all",
                        .any => "any",
                        .no => "not any",
                    };
                    try out.print(g.a, "({s}(({s}) for {s} in __tlzIter({s})))", .{ fn_name, body, nm, dom });
                }
            },
            .agg => |ag| {
                if (ag.kind != .sum) return error.Untranslatable;
                if (ag.direct) |d| {
                    const ds = try g.emitLawExpr(d);
                    if (g.lang == .ts) {
                        try out.print(g.a, "__tlzSumVals({s})", .{ds});
                    } else {
                        try out.print(g.a, "__tlz_sum_vals({s})", .{ds});
                    }
                } else {
                    if (ag.binds.len != 1 or ag.binds[0].names.len != 1) return error.Untranslatable;
                    const bp = ag.binds[0];
                    const nm = bp.names[0];
                    const dom = try g.emitLawExpr(bp.domain);
                    const saved = g.locals.items.len;
                    defer g.locals.shrinkRetainingCapacity(saved);
                    try g.locals.append(g.a, nm);
                    const expr = try g.emitLawExpr(ag.expr.?);
                    const filt: ?[]const u8 = if (ag.filter) |fl| try g.emitLawExpr(fl) else null;
                    if (g.lang == .ts) {
                        if (filt) |fl| {
                            try out.print(g.a, "__tlzSum({s}, ({s}: any) => (({s}) ? ({s}) : 0))", .{ dom, nm, fl, expr });
                        } else {
                            try out.print(g.a, "__tlzSum({s}, ({s}: any) => ({s}))", .{ dom, nm, expr });
                        }
                    } else {
                        if (filt) |fl| {
                            try out.print(g.a, "sum(({s}) for {s} in __tlzIter({s}) if ({s}))", .{ expr, nm, dom, fl });
                        } else {
                            try out.print(g.a, "sum(({s}) for {s} in __tlzIter({s}))", .{ expr, nm, dom });
                        }
                    }
                }
            },
            else => return error.Untranslatable,
        }
        return out.items;
    }
};

/// Generates overwriteable `*.tlz.gen.ts` or `*.tlz.gen.py` containing:
///   1. Strongly typed `State` / `ObservableState` types
///   2. `ActionArgs` map & `ErrorCode` union
///   3. Typed `Adapter` interface + NDJSON stdio runner (`runMbtHarness` / `run_mbt_harness`)
///      + `IdBijection` + `SplitBarrier` helpers
///   4. Pure-state `assertStateLaws(state)` + explicit `SKIPPED_TEMPORAL_LAWS`
pub fn emitBuild(
    a: std.mem.Allocator,
    cs: *const T.CheckedSpec,
    surface: *const L.SurfaceMap,
    lang: Lang,
) ![]const u8 {
    var g = GenCtx{ .a = a, .cs = cs, .surface = surface, .lang = lang };
    return switch (lang) {
        .ts => emitBuildTs(&g),
        .py => emitBuildPy(&g),
    };
}

/// Generates a thin one-time starter harness (`*.harness.ts` or `*.harness.py`)
/// implementing the generated `Adapter` interface from `gen_import_path`.
pub fn emitInitHarness(
    a: std.mem.Allocator,
    cs: *const T.CheckedSpec,
    lang: Lang,
    gen_import_path: []const u8,
) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    switch (lang) {
        .ts => {
            try out.print(a,
                \\// One-time MBT harness skeleton for spec `{s}` (generated by `tlz test --init-harness ts`).
                \\// Safe to edit! When `{s}` changes, re-run `tlz build --lang ts` and TypeScript
                \\// will report compile errors for any added, removed, or changed actions.
                \\import {{
                \\  type Adapter,
                \\  type ActionArgs,
                \\  type ActionResult,
                \\  type ObservableState,
                \\  IdBijection,
                \\  SplitBarrier,
                \\  assertStateLaws,
                \\  runMbtHarness,
                \\}} from "{s}";
                \\
                \\class {s}Harness implements Adapter {{
                \\  private readonly ids = new IdBijection();
                \\  private readonly barrier = new SplitBarrier();
                \\
                \\  async reset(seed: number): Promise<ObservableState> {{
                \\    this.ids.reset();
                \\    this.barrier.reset();
                \\    // TODO: reset your in-process test DB / service using `seed` and return ObservableState.
                \\    throw new Error(`TODO: implement reset(${{seed}})`);
                \\  }}
                \\
                \\  async getState(): Promise<ObservableState> {{
                \\    // TODO: read and return the current ObservableState snapshot.
                \\    throw new Error("TODO: implement getState()");
                \\  }}
                \\
            , .{ cs.name, cs.spec_path, gen_import_path, cs.name });
            for (cs.actions) |act| {
                try out.print(a,
                    \\  async {s}(args: ActionArgs["{s}"]): Promise<ActionResult> {{
                    \\    // TODO: invoke real app handler for `{s}` and map domain errors to `{{ ok: false, rejected: true, error: "..." }}`.
                    \\    void args;
                    \\    throw new Error("TODO: implement {s}");
                    \\  }}
                    \\
                , .{ act.name, act.name, act.name, act.name });
            }
            try out.print(a,
                \\}}
                \\
                \\// Keep `assertStateLaws` handy inside unit tests or after mutations.
                \\void assertStateLaws;
                \\
                \\runMbtHarness(new {s}Harness()).catch((err) => {{
                \\  console.error(err);
                \\  process.exit(1);
                \\}});
                \\
            , .{cs.name});
        },
        .py => {
            try out.print(a,
                \\# One-time MBT harness skeleton for spec `{s}` (generated by `tlz test --init-harness py`).
                \\# Safe to edit! When `{s}` changes, re-run `tlz build --lang py` and mypy/pyright
                \\# will report type errors for any added, removed, or changed actions.
                \\from __future__ import annotations
                \\
                \\from typing import Any
                \\
                \\from {s} import (
                \\    Adapter,
                \\    IdBijection,
                \\    ObservableState,
                \\    SplitBarrier,
                \\    assert_state_laws,
                \\    ok_result,
                \\    rejected_result,
                \\    run_mbt_harness,
                \\)
                \\
                \\
                \\class {s}Harness:
                \\    def __init__(self) -> None:
                \\        self.ids = IdBijection()
                \\        self.barrier = SplitBarrier()
                \\
                \\    def reset(self, seed: int) -> ObservableState:
                \\        self.ids.reset()
                \\        self.barrier.reset()
                \\        # TODO: reset your in-process test DB / service using `seed` and return ObservableState.
                \\        raise NotImplementedError(f"TODO: implement reset({{seed}})")
                \\
                \\    def get_state(self) -> ObservableState:
                \\        # TODO: read and return the current ObservableState snapshot.
                \\        raise NotImplementedError("TODO: implement get_state()")
                \\
            , .{ cs.name, cs.spec_path, gen_import_path, cs.name });
            for (cs.actions) |act| {
                try out.print(a,
                    \\    def {s}(self, args: dict[str, Any]) -> dict[str, Any]:
                    \\        # TODO: invoke real app handler for `{s}` and return ok_result(state) or rejected_result("err_code").
                    \\        raise NotImplementedError("TODO: implement {s}")
                    \\
                , .{ act.name, act.name, act.name });
            }
            try out.print(a,
                \\
                \\def _typecheck_adapter(adapter: Adapter) -> None:
                \\    _ = (adapter, assert_state_laws, ok_result, rejected_result)
                \\
                \\
                \\if __name__ == "__main__":
                \\    run_mbt_harness({s}Harness())
                \\
            , .{cs.name});
        },
    }
    return out.items;
}

fn hasObservables(cs: *const T.CheckedSpec) bool {
    for (cs.vars) |v| if (v.kind == .observable) return true;
    return false;
}

fn emitBuildTs(g: *GenCtx) EmitErr![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    const a = g.a;
    const cs = g.cs;

    try out.print(a,
        \\// AUTO-GENERATED by `tlz build --lang ts` from `{s}` ({s}).
        \\// DO NOT EDIT — re-run `tlz build` when the `.tlz` spec changes.
        \\
        \\import * as readline from "node:readline";
        \\
    , .{ cs.name, cs.spec_path });

    // Symmetric set types (string IDs on the wire)
    for (cs.symmetrics) |sym| {
        if (!g.emitted_types.contains(sym.name)) {
            try g.emitted_types.put(a, sym.name, {});
            try out.print(a, "export type {s} = string;\n", .{sym.name});
        }
    }

    // Named type declarations
    for (cs.types) |td| {
        if (g.emitted_types.contains(td.name)) continue;
        try g.emitted_types.put(a, td.name, {});
        const ts_ty = try g.emitType(td.ty);
        try out.print(a, "export type {s} = {s};\n", .{ td.name, ts_ty });
    }
    if (cs.symmetrics.len > 0 or cs.types.len > 0) try out.append(a, '\n');

    // Simple constants referenced by pure-state laws
    var emitted_any_const = false;
    for (cs.consts) |cd| {
        if (cd.val) |cv| {
            if (g.emitConstLit(cv)) |lit| {
                try g.const_names.put(a, cd.name, {});
                try out.print(a, "export const {s} = {s} as const;\n", .{ cd.name, lit });
                emitted_any_const = true;
            } else |_| {}
        }
    }
    if (emitted_any_const) try out.append(a, '\n');

    // State & ObservableState
    try out.appendSlice(a, "export interface State {\n");
    for (cs.vars) |v| {
        const vt = try g.emitType(v.ty);
        try out.print(a, "  {s}: {s};\n", .{ try g.safeTsProp(v.name), vt });
    }
    try out.appendSlice(a, "}\n\n");

    const has_obs = hasObservables(cs);
    try out.appendSlice(a, "export interface ObservableState {\n");
    for (cs.vars) |v| {
        if (has_obs and v.kind != .observable) continue;
        const vt = try g.emitType(v.ty);
        try out.print(a, "  {s}: {s};\n", .{ try g.safeTsProp(v.name), vt });
    }
    try out.appendSlice(a, "}\n\n");

    // ActionArgs map
    try out.appendSlice(a, "export interface ActionArgs {\n");
    for (cs.actions) |act| {
        try out.print(a, "  {s}: ", .{try g.safeTsProp(act.name)});
        if (act.params.len == 0) {
            try out.appendSlice(a, "Record<string, never>;\n");
        } else {
            try out.appendSlice(a, "{ ");
            var first = true;
            for (act.params) |bp| {
                const pt = try g.inferDomainType(bp.domain);
                for (bp.names) |pn| {
                    if (!first) try out.appendSlice(a, "; ");
                    first = false;
                    try out.print(a, "{s}: {s}", .{ try g.safeTsProp(pn), pt });
                }
            }
            try out.appendSlice(a, " };\n");
        }
    }
    try out.appendSlice(a, "}\n\n");

    // ErrorCode union
    const err_codes = try g.collectErrorCodes();
    if (err_codes.len == 0) {
        try out.appendSlice(a, "export type ErrorCode = never;\n");
        try out.appendSlice(a, "export const ERROR_CODES: readonly string[] = [] as const;\n\n");
    } else {
        try out.appendSlice(a, "export type ErrorCode = ");
        for (err_codes, 0..) |ec, i| {
            if (i > 0) try out.appendSlice(a, " | ");
            try GenCtx.appendQuoted(a, &out, ec);
        }
        try out.appendSlice(a, ";\nexport const ERROR_CODES: readonly ErrorCode[] = [");
        for (err_codes, 0..) |ec, i| {
            if (i > 0) try out.appendSlice(a, ", ");
            try GenCtx.appendQuoted(a, &out, ec);
        }
        try out.appendSlice(a, "] as const;\n\n");
    }

    // ActionResult & Adapter interface
    try out.appendSlice(a,
        \\export type ActionResult =
        \\  | { ok: true; state: ObservableState }
        \\  | { ok: false; rejected: true; error?: ErrorCode | string }
        \\  | { ok: false; rejected?: false; error: string };
        \\
        \\export interface Adapter {
        \\  reset(seed: number): ObservableState | Promise<ObservableState>;
        \\  getState(): ObservableState | Promise<ObservableState>;
        \\
    );
    for (cs.actions) |act| {
        try out.print(a, "  {s}(args: ActionArgs[\"{s}\"]): ActionResult | Promise<ActionResult>;\n", .{ act.name, act.name });
    }
    try out.appendSlice(a, "}\n\n");

    // IdBijection + SplitBarrier helpers + pure law runtime helpers
    try out.appendSlice(a,
        \\/** Maps real application IDs (UUIDs/strings) <-> finite model IDs (1..N). */
        \\export class IdBijection {
        \\  private readonly realToModel = new Map<string, number>();
        \\  private readonly modelToReal = new Map<number, string>();
        \\  private nextId = 1;
        \\
        \\  register(realId: string, modelId?: number): number {
        \\    const existing = this.realToModel.get(realId);
        \\    if (existing !== undefined) return existing;
        \\    const id = modelId ?? this.nextId++;
        \\    if (this.modelToReal.has(id) && this.modelToReal.get(id) !== realId) {
        \\      throw new Error(`IdBijection conflict: model ID ${id} already mapped`);
        \\    }
        \\    this.realToModel.set(realId, id);
        \\    this.modelToReal.set(id, realId);
        \\    if (id >= this.nextId) this.nextId = id + 1;
        \\    return id;
        \\  }
        \\
        \\  toModel(realId: string): number {
        \\    const id = this.realToModel.get(realId);
        \\    if (id === undefined) throw new Error(`IdBijection: unknown real ID "${realId}"`);
        \\    return id;
        \\  }
        \\
        \\  toReal(modelId: number): string {
        \\    const id = this.modelToReal.get(modelId);
        \\    if (id === undefined) throw new Error(`IdBijection: unknown model ID ${modelId}`);
        \\    return id;
        \\  }
        \\
        \\  hasReal(realId: string): boolean {
        \\    return this.realToModel.has(realId);
        \\  }
        \\
        \\  hasModel(modelId: number): boolean {
        \\    return this.modelToReal.has(modelId);
        \\  }
        \\
        \\  entries(): Array<[string, number]> {
        \\    return Array.from(this.realToModel.entries());
        \\  }
        \\
        \\  reset(): void {
        \\    this.realToModel.clear();
        \\    this.modelToReal.clear();
        \\    this.nextId = 1;
        \\  }
        \\}
        \\
        \\/** Coordinates split-action concurrency races (`start_*` / `finish_*`). */
        \\export class SplitBarrier {
        \\  private readonly waiters = new Map<string, Array<() => void>>();
        \\  private readonly released = new Set<string>();
        \\
        \\  arrive(key: string): Promise<void> {
        \\    if (this.released.has(key)) return Promise.resolve();
        \\    return new Promise<void>((resolve) => {
        \\      const list = this.waiters.get(key) ?? [];
        \\      list.push(resolve);
        \\      this.waiters.set(key, list);
        \\    });
        \\  }
        \\
        \\  wait(key: string): Promise<void> {
        \\    return this.arrive(key);
        \\  }
        \\
        \\  release(key: string): void {
        \\    this.released.add(key);
        \\    const list = this.waiters.get(key) ?? [];
        \\    this.waiters.delete(key);
        \\    for (const resolve of list) resolve();
        \\  }
        \\
        \\  releaseAll(): void {
        \\    for (const key of Array.from(this.waiters.keys())) this.release(key);
        \\  }
        \\
        \\  pending(): string[] {
        \\    return Array.from(this.waiters.keys());
        \\  }
        \\
        \\  reset(): void {
        \\    this.releaseAll();
        \\    this.released.clear();
        \\  }
        \\}
        \\
        \\function __tlzRange(lo: number, hi: number): number[] {
        \\  const out: number[] = [];
        \\  for (let i = lo; i <= hi; i++) out.push(i);
        \\  return out;
        \\}
        \\
        \\function __tlzIter(col: unknown): any[] {
        \\  if (Array.isArray(col)) return col;
        \\  if (col && typeof col === "object") return Object.values(col as Record<string, unknown>);
        \\  return [];
        \\}
        \\
        \\function __tlzIn(x: unknown, col: unknown): boolean {
        \\  if (Array.isArray(col)) return col.includes(x);
        \\  if (col && typeof col === "object") {
        \\    return Object.prototype.hasOwnProperty.call(col, String(x));
        \\  }
        \\  return false;
        \\}
        \\
        \\function __tlzLen(col: unknown): number {
        \\  if (Array.isArray(col)) return col.length;
        \\  if (col && typeof col === "object") return Object.keys(col as Record<string, unknown>).length;
        \\  return 0;
        \\}
        \\
        \\function __tlzAll(col: unknown, pred: (x: any) => boolean): boolean {
        \\  return __tlzIter(col).every(pred);
        \\}
        \\
        \\function __tlzAny(col: unknown, pred: (x: any) => boolean): boolean {
        \\  return __tlzIter(col).some(pred);
        \\}
        \\
        \\function __tlzSum(col: unknown, fn: (x: any) => number): number {
        \\  return __tlzIter(col).reduce((acc, x) => acc + fn(x), 0);
        \\}
        \\
        \\function __tlzSumVals(col: unknown): number {
        \\  return __tlzIter(col).reduce((acc: number, x: any) => acc + Number(x), 0);
        \\}
        \\
        \\
    );

    // Classify laws into pure-state assertions vs skipped temporal/step laws
    var skipped: std.ArrayList(SkippedLaw) = .empty;
    var pure_checks: std.ArrayList(struct { name: []const u8, expr: []const u8 }) = .empty;
    for (cs.laws) |lw| {
        if (GenCtx.classifySkippedReason(lw.body, lw.always_step)) |reason| {
            try skipped.append(a, .{ .name = lw.name, .reason = reason });
            continue;
        }
        g.locals.clearRetainingCapacity();
        if (g.emitLawExpr(lw.body)) |expr_s| {
            try pure_checks.append(a, .{ .name = lw.name, .expr = expr_s });
        } else |_| {
            try skipped.append(a, .{ .name = lw.name, .reason = "untranslatable" });
        }
    }

    try out.appendSlice(a, "// Temporal, past-time, and step laws skipped from single-state snapshots (verified by `tlz test`).\n");
    try out.appendSlice(a, "export const SKIPPED_TEMPORAL_LAWS: readonly string[] = [");
    for (skipped.items, 0..) |sk, i| {
        if (i > 0) try out.appendSlice(a, ", ");
        try GenCtx.appendQuoted(a, &out, sk.name);
    }
    try out.appendSlice(a, "] as const;\n");
    for (skipped.items) |sk| {
        try out.print(a, "//   skipped: {s} ({s})\n", .{ sk.name, sk.reason });
    }
    try out.append(a, '\n');

    try out.appendSlice(a, "/** Asserts all pure single-state laws on a snapshot. */\n");
    try out.appendSlice(a, "export function assertStateLaws(state: State): void {\n");
    if (pure_checks.items.len == 0) {
        try out.appendSlice(a, "  void state;\n");
    } else {
        for (pure_checks.items) |pc| {
            try out.print(a, "  if (!({s})) {{\n    throw new Error(", .{pc.expr});
            try GenCtx.appendQuoted(a, &out, try std.fmt.allocPrint(a, "law violated: {s}", .{pc.name}));
            try out.appendSlice(a, ");\n  }\n");
        }
    }
    try out.appendSlice(a, "}\n\n");

    // NDJSON stdio harness runner
    try out.appendSlice(a,
        \\/** Built-in NDJSON stdio runner loop for `tlz test --cmd`. */
        \\export async function runMbtHarness(adapter: Adapter): Promise<void> {
        \\  const rl = readline.createInterface({ input: process.stdin, crlfDelay: Infinity });
        \\  const writeLine = (obj: unknown) => {
        \\    process.stdout.write(JSON.stringify(obj) + "\n");
        \\  };
        \\  for await (const line of rl) {
        \\    const trimmed = line.trim();
        \\    if (!trimmed) continue;
        \\    try {
        \\      const req = JSON.parse(trimmed) as { op?: string; seed?: number; name?: string; args?: any };
        \\      if (req.op === "reset") {
        \\        const state = await adapter.reset(Number(req.seed ?? 0));
        \\        writeLine({ ok: true, state });
        \\      } else if (req.op === "get_state") {
        \\        const state = await adapter.getState();
        \\        writeLine({ ok: true, state });
        \\      } else if (req.op === "action") {
        \\        const args = req.args ?? {};
        \\        switch (req.name) {
        \\
    );
    for (cs.actions) |act| {
        try out.print(a,
            \\          case "{s}":
            \\            writeLine(await adapter.{s}(args));
            \\            break;
            \\
        , .{ act.name, act.name });
    }
    try out.appendSlice(a,
        \\          default:
        \\            writeLine({ ok: false, rejected: false, error: `unknown action: ${String(req.name)}` });
        \\        }
        \\      } else {
        \\        writeLine({ ok: false, rejected: false, error: `unknown op: ${String(req.op)}` });
        \\      }
        \\    } catch (err) {
        \\      const msg = err instanceof Error ? err.message : String(err);
        \\      writeLine({ ok: false, rejected: false, error: msg });
        \\    }
        \\  }
        \\}
        \\
    );
    return out.items;
}

fn emitBuildPy(g: *GenCtx) EmitErr![]const u8 {
    var header: std.ArrayList(u8) = .empty;
    var types_buf: std.ArrayList(u8) = .empty;
    var body: std.ArrayList(u8) = .empty;
    const a = g.a;
    const cs = g.cs;

    try header.print(a,
        \\# AUTO-GENERATED by `tlz build --lang py` from `{s}` ({s}).
        \\# DO NOT EDIT — re-run `tlz build` when the `.tlz` spec changes.
        \\from __future__ import annotations
        \\
        \\import json
        \\import sys
        \\import threading
        \\from typing import Any, Literal, Optional, Protocol, TypedDict, Union
        \\
        \\
    , .{ cs.name, cs.spec_path });

    // Symmetric set aliases
    for (cs.symmetrics) |sym| {
        if (!g.emitted_types.contains(sym.name)) {
            try g.emitted_types.put(a, sym.name, {});
            try types_buf.print(a, "{s} = str\n", .{sym.name});
        }
    }

    // Named type aliases
    for (cs.types) |td| {
        if (g.emitted_types.contains(td.name)) continue;
        try g.emitted_types.put(a, td.name, {});
        const py_ty = try g.emitType(td.ty);
        try types_buf.print(a, "{s} = {s}\n", .{ td.name, py_ty });
    }

    // Simple constants referenced by pure-state laws
    for (cs.consts) |cd| {
        if (cd.val) |cv| {
            if (g.emitConstLit(cv)) |lit| {
                try g.const_names.put(a, cd.name, {});
                try body.print(a, "{s} = {s}\n", .{ cd.name, lit });
            } else |_| {}
        }
    }
    if (g.const_names.count() > 0) try body.append(a, '\n');

    // State & ObservableState
    try emitPyFieldsClass(g, &body, "State", cs.vars, false);
    try body.append(a, '\n');
    try emitPyFieldsClass(g, &body, "ObservableState", cs.vars, hasObservables(cs));
    try body.append(a, '\n');

    // Per-action Args TypedDicts
    var action_arg_types: std.ArrayList([]const u8) = .empty;
    for (cs.actions) |act| {
        const cls_name = try std.fmt.allocPrint(a, "{s}Args", .{try g.pascalCase(act.name)});
        try action_arg_types.append(a, cls_name);
        try body.print(a, "class {s}(TypedDict):\n", .{cls_name});
        if (act.params.len == 0) {
            try body.appendSlice(a, "    pass\n\n");
        } else {
            for (act.params) |bp| {
                const pt = try g.inferDomainType(bp.domain);
                for (bp.names) |pn| {
                    try body.print(a, "    {s}: {s}\n", .{ pn, pt });
                }
            }
            try body.append(a, '\n');
        }
    }

    // ErrorCode
    const err_codes = try g.collectErrorCodes();
    if (err_codes.len == 0) {
        try body.appendSlice(a, "ErrorCode = str\nERROR_CODES: tuple[str, ...] = ()\n\n");
    } else {
        try body.appendSlice(a, "ErrorCode = Literal[");
        for (err_codes, 0..) |ec, i| {
            if (i > 0) try body.appendSlice(a, ", ");
            try GenCtx.appendQuoted(a, &body, ec);
        }
        try body.appendSlice(a, "]\nERROR_CODES: tuple[str, ...] = (");
        for (err_codes, 0..) |ec, i| {
            if (i > 0) try body.appendSlice(a, ", ");
            try GenCtx.appendQuoted(a, &body, ec);
        }
        if (err_codes.len == 1) try body.append(a, ',');
        try body.appendSlice(a, ")\n\n");
    }

    // Result helpers & Adapter Protocol
    try body.appendSlice(a,
        \\def ok_result(state: ObservableState) -> dict[str, Any]:
        \\    return {"ok": True, "state": state}
        \\
        \\
        \\def rejected_result(error: Optional[str] = None) -> dict[str, Any]:
        \\    if error is None:
        \\        return {"ok": False, "rejected": True}
        \\    return {"ok": False, "rejected": True, "error": error}
        \\
        \\
        \\class Adapter(Protocol):
        \\    def reset(self, seed: int) -> ObservableState: ...
        \\    def get_state(self) -> ObservableState: ...
        \\
    );
    for (cs.actions, action_arg_types.items) |act, acls| {
        try body.print(a, "    def {s}(self, args: {s}) -> dict[str, Any]: ...\n", .{ act.name, acls });
    }
    try body.appendSlice(a, "\n\n");

    // IdBijection, SplitBarrier, law helpers
    try body.appendSlice(a,
        \\class IdBijection:
        \\    """Maps real application IDs (UUIDs/strings) <-> finite model IDs (1..N)."""
        \\
        \\    def __init__(self) -> None:
        \\        self._real_to_model: dict[str, int] = {}
        \\        self._model_to_real: dict[int, str] = {}
        \\        self._next_id = 1
        \\
        \\    def register(self, real_id: str, model_id: Optional[int] = None) -> int:
        \\        if real_id in self._real_to_model:
        \\            return self._real_to_model[real_id]
        \\        mid = model_id if model_id is not None else self._next_id
        \\        if mid in self._model_to_real and self._model_to_real[mid] != real_id:
        \\            raise ValueError(f"IdBijection conflict: model ID {mid} already mapped")
        \\        self._real_to_model[real_id] = mid
        \\        self._model_to_real[mid] = real_id
        \\        if mid >= self._next_id:
        \\            self._next_id = mid + 1
        \\        return mid
        \\
        \\    def to_model(self, real_id: str) -> int:
        \\        return self._real_to_model[real_id]
        \\
        \\    def to_real(self, model_id: int) -> str:
        \\        return self._model_to_real[model_id]
        \\
        \\    def has_real(self, real_id: str) -> bool:
        \\        return real_id in self._real_to_model
        \\
        \\    def has_model(self, model_id: int) -> bool:
        \\        return model_id in self._model_to_real
        \\
        \\    def entries(self) -> list[tuple[str, int]]:
        \\        return list(self._real_to_model.items())
        \\
        \\    def reset(self) -> None:
        \\        self._real_to_model.clear()
        \\        self._model_to_real.clear()
        \\        self._next_id = 1
        \\
        \\
        \\class SplitBarrier:
        \\    """Coordinates split-action concurrency races (`start_*` / `finish_*`)."""
        \\
        \\    def __init__(self) -> None:
        \\        self._lock = threading.Lock()
        \\        self._events: dict[str, threading.Event] = {}
        \\        self._released: set[str] = set()
        \\
        \\    def _event_for(self, key: str) -> threading.Event:
        \\        with self._lock:
        \\            ev = self._events.get(key)
        \\            if ev is None:
        \\                ev = threading.Event()
        \\                if key in self._released:
        \\                    ev.set()
        \\                self._events[key] = ev
        \\            return ev
        \\
        \\    def arrive(self, key: str, timeout: Optional[float] = 5.0) -> bool:
        \\        return self._event_for(key).wait(timeout=timeout)
        \\
        \\    def wait(self, key: str, timeout: Optional[float] = 5.0) -> bool:
        \\        return self.arrive(key, timeout=timeout)
        \\
        \\    def release(self, key: str) -> None:
        \\        with self._lock:
        \\            self._released.add(key)
        \\            ev = self._events.get(key)
        \\            if ev is not None:
        \\                ev.set()
        \\
        \\    def release_all(self) -> None:
        \\        with self._lock:
        \\            for key, ev in self._events.items():
        \\                self._released.add(key)
        \\                ev.set()
        \\
        \\    def pending(self) -> list[str]:
        \\        with self._lock:
        \\            return [k for k, ev in self._events.items() if not ev.is_set()]
        \\
        \\    def reset(self) -> None:
        \\        with self._lock:
        \\            for ev in self._events.values():
        \\                ev.set()
        \\            self._events.clear()
        \\            self._released.clear()
        \\
        \\
        \\def __tlzIter(col: Any) -> Any:
        \\    if isinstance(col, dict):
        \\        return list(col.values())
        \\    return col
        \\
        \\
        \\def __tlzGet(col: Any, key: Any) -> Any:
        \\    if isinstance(col, dict):
        \\        if key in col:
        \\            return col[key]
        \\        return col[str(key)]
        \\    return col[key]
        \\
        \\
        \\def __tlz_sum_vals(col: Any) -> int:
        \\    if isinstance(col, dict):
        \\        return sum(col.values())
        \\    return sum(col)
        \\
        \\
    );

    // Pure-state law assertions & SKIPPED_TEMPORAL_LAWS
    var skipped: std.ArrayList(SkippedLaw) = .empty;
    var pure_checks: std.ArrayList(struct { name: []const u8, expr: []const u8 }) = .empty;
    for (cs.laws) |lw| {
        if (GenCtx.classifySkippedReason(lw.body, lw.always_step)) |reason| {
            try skipped.append(a, .{ .name = lw.name, .reason = reason });
            continue;
        }
        g.locals.clearRetainingCapacity();
        if (g.emitLawExpr(lw.body)) |expr_s| {
            try pure_checks.append(a, .{ .name = lw.name, .expr = expr_s });
        } else |_| {
            try skipped.append(a, .{ .name = lw.name, .reason = "untranslatable" });
        }
    }

    try body.appendSlice(a, "# Temporal, past-time, and step laws skipped from single-state snapshots (verified by `tlz test`).\n");
    try body.appendSlice(a, "SKIPPED_TEMPORAL_LAWS: tuple[str, ...] = (");
    for (skipped.items, 0..) |sk, i| {
        if (i > 0) try body.appendSlice(a, ", ");
        try GenCtx.appendQuoted(a, &body, sk.name);
    }
    if (skipped.items.len == 1) try body.append(a, ',');
    try body.appendSlice(a, ")\n");
    for (skipped.items) |sk| {
        try body.print(a, "#   skipped: {s} ({s})\n", .{ sk.name, sk.reason });
    }
    try body.appendSlice(a, "\n\ndef assert_state_laws(state: State) -> None:\n");
    if (pure_checks.items.len == 0) {
        try body.appendSlice(a, "    return None\n");
    } else {
        for (pure_checks.items) |pc| {
            try body.print(a, "    if not ({s}):\n        raise AssertionError(", .{pc.expr});
            try GenCtx.appendQuoted(a, &body, try std.fmt.allocPrint(a, "law violated: {s}", .{pc.name}));
            try body.appendSlice(a, ")\n");
        }
    }
    try body.appendSlice(a, "\n\n");

    // NDJSON runner loop
    try body.appendSlice(a,
        \\def run_mbt_harness(adapter: Adapter) -> None:
        \\    """Built-in NDJSON stdio runner loop for `tlz test --cmd`."""
        \\    for line in sys.stdin:
        \\        trimmed = line.strip()
        \\        if not trimmed:
        \\            continue
        \\        try:
        \\            req = json.loads(trimmed)
        \\            op = req.get("op")
        \\            if op == "reset":
        \\                state = adapter.reset(int(req.get("seed", 0)))
        \\                resp: dict[str, Any] = {"ok": True, "state": state}
        \\            elif op == "get_state":
        \\                resp = {"ok": True, "state": adapter.get_state()}
        \\            elif op == "action":
        \\                name = req.get("name")
        \\                args = req.get("args") or {}
        \\                handlers = {
        \\
    );
    for (cs.actions) |act| {
        try body.print(a, "                    \"{s}\": adapter.{s},\n", .{ act.name, act.name });
    }
    try body.appendSlice(a,
        \\                }
        \\                handler = handlers.get(name)
        \\                if handler is None:
        \\                    resp = {"ok": False, "rejected": False, "error": f"unknown action: {name}"}
        \\                else:
        \\                    resp = handler(args)
        \\            else:
        \\                resp = {"ok": False, "rejected": False, "error": f"unknown op: {op}"}
        \\        except Exception as exc:
        \\            resp = {"ok": False, "rejected": False, "error": str(exc)}
        \\        sys.stdout.write(json.dumps(resp) + "\n")
        \\        sys.stdout.flush()
        \\
    );

    // Assemble header + hoisted TypedDicts + type aliases + body
    var final_out: std.ArrayList(u8) = .empty;
    try final_out.appendSlice(a, header.items);
    for (g.hoisted.items) |h| {
        try final_out.appendSlice(a, h);
        try final_out.append(a, '\n');
    }
    if (types_buf.items.len > 0) {
        try final_out.appendSlice(a, types_buf.items);
        try final_out.append(a, '\n');
    }
    try final_out.appendSlice(a, body.items);
    return final_out.items;
}

fn emitPyFieldsClass(g: *GenCtx, out: *std.ArrayList(u8), class_name: []const u8, vars: []const T.VarInfo, obs_only: bool) EmitErr!void {
    const a = g.a;
    var count: usize = 0;
    for (vars) |v| {
        if (obs_only and v.kind != .observable) continue;
        count += 1;
    }
    try out.print(a, "class {s}(TypedDict):\n", .{class_name});
    if (count == 0) {
        try out.appendSlice(a, "    pass\n");
        return;
    }
    for (vars) |v| {
        if (obs_only and v.kind != .observable) continue;
        const vt = try g.emitType(v.ty);
        try out.print(a, "    {s}: {s}\n", .{ v.name, vt });
    }
}

// ------------------------------------------------------------------- unit tests

test "require guard parse, format, typecheck, and lower" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const src =
        \\spec Escrow:
        \\  symmetric User
        \\  const MaxAmt = 5
        \\  const User : Set[User] = {:u1, :u2}
        \\  type Status = :open | :paid | :refunded
        \\  type Order = { buyer: User, amount: 1..MaxAmt, status: Status }
        \\  state:
        \\    orders : Table[1..2, Order] = {=>}
        \\    escrow : 0..10 = 0
        \\  on open_order(id in 1..2, u in User, amt in 1..MaxAmt):
        \\    when id not in orders
        \\    require escrow + amt <= 10 else :escrow_cap
        \\    orders[id] = { buyer: u, amount: amt, status: :open }
        \\    escrow += amt
        \\  on pay(id in 1..2):
        \\    require id in orders else :not_found
        \\    let o = orders[id]
        \\    require o.status == :open else :already_settled
        \\    with orders[id] as cur:
        \\      require cur.amount > 0 else :zero_amount
        \\      cur.status = :paid
        \\    escrow -= o.amount
        \\  law escrow_non_negative: escrow >= 0
        \\  law paid_once: all id in orders.keys: orders[id].status == :paid implies once(id in orders.keys)
        \\  law monotonic: always_step: escrow' <= 10
        \\  check small: User = {:u1, :u2}
        \\
    ;

    var pd = P.Diag{};
    const f = try P.parse(a, src, &pd);
    const formatted = try P.formatFile(a, &f);
    try std.testing.expect(std.mem.indexOf(u8, formatted, "require ") != null);
    try std.testing.expect(std.mem.indexOf(u8, formatted, " else :escrow_cap\n") != null);
    try std.testing.expect(std.mem.indexOf(u8, formatted, " else :already_settled\n") != null);

    var td = T.Diag{};
    const cs = try T.check(a, &f, "Escrow.tlz", null, null, &td);
    var ld = L.Diag{};
    const low = try L.lower(a, &cs, null, &ld);

    try std.testing.expectEqual(@as(usize, 4), low.surface.guard_errors.len);
    try std.testing.expectEqualStrings("escrow_cap", low.surface.guard_errors[0].err_code);
    try std.testing.expectEqualStrings("__tlz_req_0", low.surface.guard_errors[0].pred_op);
    try std.testing.expectEqualStrings("not_found", low.surface.guard_errors[1].err_code);
    try std.testing.expectEqualStrings("already_settled", low.surface.guard_errors[2].err_code);
    try std.testing.expectEqualStrings("zero_amount", low.surface.guard_errors[3].err_code);

    // Lowered TLA+ must contain unreferenced helper predicate ops wrapping LET bindings
    try std.testing.expect(std.mem.indexOf(u8, low.tla_src, "__tlz_req_2(id) == (LET o == orders[id].__val IN") != null);
    try std.testing.expect(std.mem.indexOf(u8, low.tla_src, "__tlz_req_3(id) == ") != null);

    // Emit TypeScript & Python artifacts
    const ts = try emitBuild(a, &cs, &low.surface, .ts);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export interface State") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export interface ActionArgs") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export type ErrorCode = \"escrow_cap\" | \"not_found\" | \"already_settled\" | \"zero_amount\";") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export interface Adapter") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export class IdBijection") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export class SplitBarrier") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export async function runMbtHarness") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export function assertStateLaws") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "SKIPPED_TEMPORAL_LAWS") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "\"paid_once\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "\"monotonic\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "law violated: escrow_non_negative") != null);

    const py = try emitBuild(a, &cs, &low.surface, .py);
    try std.testing.expect(std.mem.indexOf(u8, py, "class State(TypedDict):") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "class Adapter(Protocol):") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "ErrorCode = Literal[\"escrow_cap\", \"not_found\", \"already_settled\", \"zero_amount\"]") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "class IdBijection:") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "class SplitBarrier:") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "def run_mbt_harness") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "def assert_state_laws") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "SKIPPED_TEMPORAL_LAWS") != null);

    const ts_h = try emitInitHarness(a, &cs, .ts, "./Escrow.tlz.gen.ts");
    try std.testing.expect(std.mem.indexOf(u8, ts_h, "implements Adapter") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts_h, "async open_order(") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts_h, "async pay(") != null);

    const py_h = try emitInitHarness(a, &cs, .py, "Escrow_tlz_gen");
    try std.testing.expect(std.mem.indexOf(u8, py_h, "def open_order(") != null);
    try std.testing.expect(std.mem.indexOf(u8, py_h, "def pay(") != null);
}

test "require after state mutation is rejected by tlz_type" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const src =
        \\spec BadReq:
        \\  state:
        \\    x : 0..5 = 0
        \\  on inc:
        \\    x += 1
        \\    require x <= 5 else :overflow
        \\
    ;
    var pd = P.Diag{};
    const f = try P.parse(a, src, &pd);
    var td = T.Diag{};
    try std.testing.expectError(error.TypeFailed, T.check(a, &f, "BadReq.tlz", null, null, &td));
}

test "codegen handles all .tlz type constructs (Option, Tuple, Set, Map, Table, Seq, Mixed Variant)" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const src =
        \\spec AllTypes:
        \\  type Ids = 1..2
        \\  type Msg = :idle | Data(val: 0..3, ok: Bool)
        \\  type Pair = (1..2, Bool)
        \\  type Row = { m: Msg, p: Pair, opt: Option[1..3] }
        \\  state:
        \\    tbl : Table[Ids, Row] = {=>}
        \\    mp : Map[Ids, 0..3] = { id => 0 for id in Ids }
        \\    st : Set[Ids] = {}
        \\    sq : Seq[Ids, max: 3] = []
        \\    flag : Bool = false
        \\  on step_one(id in Ids):
        \\    when id not in st
        \\    st << id
        \\  law nonempty_or_flag: flag or st.card >= 0
        \\  law deadline: within(2): eventually flag
        \\  law recov: always recoverable(not flag)
        \\  law lt: not flag ~> flag
        \\
    ;
    var pd = P.Diag{};
    const f = try P.parse(a, src, &pd);
    var td = T.Diag{};
    const cs = try T.check(a, &f, "AllTypes.tlz", null, null, &td);
    var ld = L.Diag{};
    const low = try L.lower(a, &cs, null, &ld);

    const ts = try emitBuild(a, &cs, &low.surface, .ts);
    try std.testing.expect(std.mem.indexOf(u8, ts, "{ tag: \"idle\" } | { tag: \"Data\"; val: number; ok: boolean }") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "export type Pair = [number, boolean];") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "opt: number | null") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "\"deadline\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "\"recov\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts, "\"lt\"") != null);

    const py = try emitBuild(a, &cs, &low.surface, .py);
    try std.testing.expect(std.mem.indexOf(u8, py, "Union[") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "tuple[int, bool]") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "Optional[int]") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "\"deadline\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "\"recov\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, py, "\"lt\"") != null);
}
