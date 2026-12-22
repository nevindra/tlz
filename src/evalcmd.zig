//! `tlz eval`: evaluate an expression of a spec, with the cfg's constants, and
//! optionally in a given state. A constant or state expression gives its value;
//! an action (an expression with primes, such as `Next` or `Send("a")`) gives
//! the successors of the state under it, each with the action that made it.
//!
//! main.zig appends the expression and the state to the module as two
//! definitions (`expr_def` and `state_def`), so they are parsed and resolved
//! like the rest of the spec.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const rt = @import("rt.zig");
const conform = @import("conform.zig");
const compile = @import("compile.zig");
const check = @import("check.zig");
const format = @import("format.zig");

pub const expr_def = "TLZ_EVAL_EXPR__";
pub const state_def = "TLZ_EVAL_STATE__";

pub const Opts = struct {
    json: bool,
    /// the expression as the user wrote it (for messages)
    expr_text: []const u8,
    has_state: bool,
    why_not: bool = false,
    find_path: bool = false,
    inspect_state: bool = false,
    max_states: ?u64 = null,
    max_depth: ?u64 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    spath: []const u8 = "",
    out_w: ?*std.Io.Writer = null,
    err_w: ?*std.Io.Writer = null,
};

pub const FailedGuard = struct {
    action: ?[]const u8 = null,
    file: []const u8,
    line: u32,
    expr: []const u8,
    value: V.Value = .{ .boolean = false },
    detail: ?[]const u8 = null,
};

fn renderNodeExpr(a: std.mem.Allocator, n: *const ast.Node) ![]const u8 {
    var buf: std.Io.Writer.Allocating = .init(a);
    try ast.formatExpr(&buf.writer, n);
    return buf.written();
}

fn pushFailedGuard(
    a: std.mem.Allocator,
    p: *const E.Program,
    spath: []const u8,
    line_base: u32,
    node: *const ast.Node,
    action: ?[]const u8,
    val: V.Value,
    detail: ?[]const u8,
    out: *std.ArrayList(FailedGuard),
) !void {
    if (out.items.len >= 64) return;
    const raw_line = node.line;
    const in_expr = line_base > 0 and raw_line >= line_base and raw_line < ast.line_stride;
    const fl = ast.fileLine(p.src_files, spath, if (in_expr) 0 else raw_line);
    const expr_s = try renderNodeExpr(a, node);
    // Avoid duplicate entries for the exact same (action, line, expr)
    for (out.items) |g| {
        const same_act = if (g.action == null and action == null) true else if (g.action != null and action != null) std.mem.eql(u8, g.action.?, action.?) else false;
        if (same_act and g.line == fl.line and std.mem.eql(u8, g.expr, expr_s)) return;
    }
    try out.append(a, .{
        .action = action,
        .file = fl.file,
        .line = fl.line,
        .expr = expr_s,
        .value = val,
        .detail = detail,
    });
}

fn evalGuardPred(a: std.mem.Allocator, p: *const E.Program, st: []const V.Value, n: *ast.Node, env: E.Env) ?V.Value {
    var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{} };
    return c.eval(n, env) catch null;
}

pub fn collectFailedGuards(
    a: std.mem.Allocator,
    p: *const E.Program,
    spath: []const u8,
    line_base: u32,
    st: []const V.Value,
    node: *ast.Node,
    env: E.Env,
    action: ?[]const u8,
    depth: u32,
    out: *std.ArrayList(FailedGuard),
) anyerror!void {
    if (depth > 12 or out.items.len >= 64) return;
    switch (node.data) {
        .disj => |xs| {
            for (xs) |x| try collectFailedGuards(a, p, spath, line_base, st, x, env, action, depth + 1, out);
        },
        .conj => |xs| {
            for (xs) |x| {
                var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
                if (compile.statePred(x, &seen, a)) {
                    const v = evalGuardPred(a, p, st, x, env) orelse break;
                    if (v == .boolean and !v.boolean) {
                        const before = out.items.len;
                        // Drill into compound guards (nested /\, helper ops) to report leaf guards
                        if (x.data == .conj or x.data == .ident or x.data == .app) {
                            try collectFailedGuards(a, p, spath, line_base, st, x, env, action, depth + 1, out);
                        }
                        if (out.items.len == before) {
                            try pushFailedGuard(a, p, spath, line_base, x, action, v, null, out);
                        }
                    }
                } else {
                    try collectFailedGuards(a, p, spath, line_base, st, x, env, action, depth + 1, out);
                }
            }
        },
        .ident => |id| {
            if (id.ref == .op) {
                const d = id.ref.op;
                if (d.params.len == 0 and d.fn_binds == null) {
                    const next_act = if (std.mem.eql(u8, d.name, expr_def)) action else d.name;
                    const before = out.items.len;
                    try collectFailedGuards(a, p, spath, line_base, st, d.body, null, next_act, depth + 1, out);
                    if (out.items.len == before) {
                        var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
                        if (compile.statePred(node, &seen, a)) {
                            if (evalGuardPred(a, p, st, node, env)) |v| if (v == .boolean and !v.boolean) {
                                try pushFailedGuard(a, p, spath, line_base, node, action, v, null, out);
                            };
                        }
                    }
                }
            }
        },
        .app => |ap| {
            if (ap.ref == .op) {
                const d = ap.ref.op;
                if (d.fn_binds == null and ap.args.len == d.params.len) {
                    var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{} };
                    var call_env: E.Env = null;
                    var act_buf: std.Io.Writer.Allocating = .init(a);
                    try act_buf.writer.print("{s}(", .{d.name});
                    var ok = true;
                    for (ap.args, 0..) |arg, idx| {
                        if (d.opParam(idx)) {
                            ok = false;
                            break;
                        }
                        const av = c.eval(arg, env) catch {
                            ok = false;
                            break;
                        };
                        if (idx > 0) try act_buf.writer.writeAll(", ");
                        try V.format(av, p.intern.names.items, &act_buf.writer);
                        const fr = try a.create(E.Frame);
                        fr.* = .{ .b = .{ .val = av }, .next = call_env };
                        call_env = fr;
                    }
                    try act_buf.writer.writeByte(')');
                    if (ok) {
                        const before = out.items.len;
                        try collectFailedGuards(a, p, spath, line_base, st, d.body, call_env, act_buf.written(), depth + 1, out);
                        if (out.items.len == before) {
                            var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
                            if (compile.statePred(node, &seen, a)) {
                                if (evalGuardPred(a, p, st, node, env)) |v| if (v == .boolean and !v.boolean) {
                                    try pushFailedGuard(a, p, spath, line_base, node, action, v, null, out);
                                };
                            }
                        }
                        return;
                    }
                }
            }
            var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
            if (compile.statePred(node, &seen, a)) {
                if (evalGuardPred(a, p, st, node, env)) |v| if (v == .boolean and !v.boolean) {
                    try pushFailedGuard(a, p, spath, line_base, node, action, v, null, out);
                };
            }
        },
        .exists => |q| {
            if (q.binds.len == 1 and q.binds[0].names.len == 1 and q.binds[0].pattern == null) {
                var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{} };
                const sv = c.eval(q.binds[0].set, env) catch return;
                if (sv != .set) return;
                if (sv.set.len == 0) {
                    try pushFailedGuard(a, p, spath, line_base, node, action, .{ .boolean = false }, "existential quantifier domain is empty", out);
                    return;
                }
                const lim = @min(sv.set.len, 8);
                for (sv.set[0..lim]) |elem| {
                    const fr = try a.create(E.Frame);
                    fr.* = .{ .b = .{ .val = elem }, .next = env };
                    try collectFailedGuards(a, p, spath, line_base, st, q.body, fr, action, depth + 1, out);
                    if (out.items.len >= 64) break;
                }
            }
        },
        .if_ => |x| {
            const cv = evalGuardPred(a, p, st, x.c, env) orelse return;
            if (cv == .boolean) {
                try collectFailedGuards(a, p, spath, line_base, st, if (cv.boolean) x.t else x.e, env, action, depth + 1, out);
            }
        },
        .let => |l| {
            var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{} };
            const e = c.letEnv(l.defs, env) catch return;
            try collectFailedGuards(a, p, spath, line_base, st, l.body, e, action, depth + 1, out);
        },
        else => {
            var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
            if (compile.statePred(node, &seen, a)) {
                if (evalGuardPred(a, p, st, node, env)) |v| if (v == .boolean and !v.boolean) {
                    try pushFailedGuard(a, p, spath, line_base, node, action, v, null, out);
                };
            }
        },
    }
}

pub fn writeFailedGuardsJson(w: *std.Io.Writer, p: *const E.Program, guards: []const FailedGuard) !void {
    try w.writeAll(",\"failedGuards\":[");
    for (guards, 0..) |g, gi| {
        if (gi > 0) try w.writeByte(',');
        try w.writeByte('{');
        if (g.action) |act| {
            try w.writeAll("\"action\":");
            try rt.jsonStr(w, act);
            try w.writeByte(',');
        }
        try w.writeAll("\"file\":");
        try rt.jsonStr(w, g.file);
        try w.print(",\"line\":{d},\"expr\":", .{g.line});
        try rt.jsonStr(w, g.expr);
        try w.writeAll(",\"value\":");
        try conform.writeValueJson(p.intern.names.items, w, g.value);
        if (g.detail) |det| {
            try w.writeAll(",\"detail\":");
            try rt.jsonStr(w, det);
        }
        try w.writeByte('}');
    }
    try w.writeByte(']');
}

/// Turns a -state argument into a TLA+ predicate. The argument is either a
/// predicate already (`x = 1 /\ y = <<>>`) or a JSON object: a trace step
/// (its "stateText", else its "state"), or {"var": value, ...} where a value is
/// TLA+ text (as in "stateText") or a JSON value (numbers, Booleans, arrays as
/// sequences, objects as records; a nested string is a TLA+ string).
pub fn statePredicate(a: std.mem.Allocator, arg: []const u8) ![]const u8 {
    const t = std.mem.trim(u8, arg, " \t\r\n");
    if (t.len == 0 or t[0] != '{') return t;
    const parsed = std.json.parseFromSlice(std.json.Value, a, t, .{}) catch return error.BadState;
    var obj = switch (parsed.value) {
        .object => |o| o,
        else => return error.BadState,
    };
    if (obj.get("stateText")) |st| {
        if (st != .object) return error.BadState;
        obj = st.object;
    } else if (obj.get("state")) |st| {
        if (st != .object) return error.BadState;
        obj = st.object;
    }
    var out: std.ArrayList(u8) = .empty;
    var it = obj.iterator();
    var n: usize = 0;
    while (it.next()) |kv| : (n += 1) {
        if (n > 0) try out.appendSlice(a, " /\\ ");
        try out.print(a, "{s} = (", .{kv.key_ptr.*});
        switch (kv.value_ptr.*) {
            .string => |s| try out.appendSlice(a, s),
            else => |v| try jsonToTla(a, &out, v),
        }
        try out.append(a, ')');
    }
    if (n == 0) return "TRUE";
    return out.items;
}

fn isIdentKey(s: []const u8) bool {
    if (s.len == 0) return false;
    if (!std.ascii.isAlphabetic(s[0]) and s[0] != '_') return false;
    for (s[1..]) |ch| if (!std.ascii.isAlphanumeric(ch) and ch != '_') return false;
    return true;
}

fn writeTlaQuoted(a: std.mem.Allocator, out: *std.ArrayList(u8), s: []const u8) !void {
    try out.append(a, '"');
    for (s) |ch| switch (ch) {
        '"' => try out.appendSlice(a, "\\\""),
        '\\' => try out.appendSlice(a, "\\\\"),
        '\n' => try out.appendSlice(a, "\\n"),
        '\t' => try out.appendSlice(a, "\\t"),
        '\r' => try out.appendSlice(a, "\\r"),
        else => try out.append(a, ch),
    };
    try out.append(a, '"');
}

fn jsonToTla(a: std.mem.Allocator, out: *std.ArrayList(u8), v: std.json.Value) !void {
    switch (v) {
        .null => return error.BadState,
        .bool => |b| try out.appendSlice(a, if (b) "TRUE" else "FALSE"),
        .integer => |x| try out.print(a, "{d}", .{x}),
        .float => return error.BadState,
        .number_string => |s| try out.appendSlice(a, s),
        .string => |s| try writeTlaQuoted(a, out, s),
        .array => |arr| {
            try out.appendSlice(a, "<<");
            for (arr.items, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try jsonToTla(a, out, x);
            }
            try out.appendSlice(a, ">>");
        },
        .object => |o| {
            if (o.count() == 0) return out.appendSlice(a, "<<>>");
            var all_ident = true;
            var check_it = o.iterator();
            while (check_it.next()) |kv| if (!isIdentKey(kv.key_ptr.*)) {
                all_ident = false;
                break;
            };
            var it = o.iterator();
            var i: usize = 0;
            if (all_ident) {
                try out.append(a, '[');
                while (it.next()) |kv| : (i += 1) {
                    if (i > 0) try out.appendSlice(a, ", ");
                    try out.print(a, "{s} |-> ", .{kv.key_ptr.*});
                    try jsonToTla(a, out, kv.value_ptr.*);
                }
                try out.append(a, ']');
            } else {
                // Function with integer, tuple, or arbitrary keys: (k1 :> v1 @@ k2 :> v2)
                try out.append(a, '(');
                while (it.next()) |kv| : (i += 1) {
                    if (i > 0) try out.appendSlice(a, " @@ ");
                    const k = kv.key_ptr.*;
                    if (std.fmt.parseInt(i64, k, 10)) |_| {
                        try out.appendSlice(a, k);
                    } else |_| if (k.len > 0 and (k[0] == '<' or k[0] == '{' or k[0] == '[' or k[0] == '(')) {
                        try out.appendSlice(a, k);
                    } else {
                        try writeTlaQuoted(a, out, k);
                    }
                    try out.appendSlice(a, " :> ");
                    try jsonToTla(a, out, kv.value_ptr.*);
                }
                try out.append(a, ')');
            }
        },
    }
}

/// Collects complete states (the -state predicate's, or an action's successors).
const Collect = struct {
    a: std.mem.Allocator,
    states: std.ArrayList([]const V.Value) = .empty,
    labels: std.ArrayList(u32) = .empty,
    params: std.ArrayList([]const V.Value) = .empty,
    missing: ?[]const u8 = null,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const col: *Collect = @ptrCast(@alignCast(ctx));
        const st = try col.a.alloc(V.Value, c.next.len);
        for (c.next, st, 0..) |nv, *v, i| v.* = nv orelse {
            col.missing = c.p.var_names[i];
            return error.EvalFailed;
        };
        // skip duplicates (two branches can make the same state)
        for (col.states.items) |old| {
            const same = for (old, st) |x, y| {
                if (!V.eql(x, y)) break false;
            } else true;
            if (same) return;
        }
        try col.states.append(col.a, st);
        try col.labels.append(col.a, c.cov_label);
        try col.params.append(col.a, try col.a.dupe(V.Value, c.cov_args));
    }
};

fn writeValue(w: *std.Io.Writer, p: *const E.Program, v: V.Value, a: std.mem.Allocator) !void {
    try w.writeAll("\"value\":");
    try conform.writeValueJson(p.intern.names.items, w, v);
    try w.writeAll(",\"valueText\":");
    var vb: std.Io.Writer.Allocating = .init(a);
    try V.format(v, p.intern.names.items, &vb.writer);
    try rt.jsonStr(w, vb.written());
}

fn writeState(w: *std.Io.Writer, p: *const E.Program, st: []const V.Value, a: std.mem.Allocator) !void {
    try w.writeAll("\"state\":{");
    for (st, p.m.variables, 0..) |v, name, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, name);
        try w.writeByte(':');
        try conform.writeValueJson(p.intern.names.items, w, v);
    }
    try w.writeAll("},\"stateText\":{");
    for (st, p.m.variables, 0..) |v, name, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, name);
        try w.writeByte(':');
        var vb: std.Io.Writer.Allocating = .init(a);
        try V.format(v, p.intern.names.items, &vb.writer);
        try rt.jsonStr(w, vb.written());
    }
    try w.writeByte('}');
}

fn printState(w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
    for (st, p.m.variables) |v, name| {
        try w.print("/\\ {s} = ", .{name});
        try V.format(v, p.intern.names.items, w);
        try w.writeByte('\n');
    }
}

const Failure = struct { msg: []const u8, line: u32 = 0, hint: ?[]const u8 = null };

fn writeFailJson(w: *std.Io.Writer, f: Failure, in_expr: bool) !void {
    try w.writeAll("{\"status\":\"error\",\"message\":");
    try rt.jsonStr(w, f.msg);
    if (f.line > 0) {
        if (in_expr) try w.writeAll(",\"where\":\"expression\"") else try w.print(",\"line\":{d}", .{f.line});
    }
    if (f.hint) |h| {
        try w.writeAll(",\"hint\":");
        try rt.jsonStr(w, h);
    }
    try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
}

fn fail(io: std.Io, o: Opts, f: Failure, line_base: u32) !u8 {
    // a line inside the appended definitions is a line of the expression
    const in_expr = f.line >= line_base and line_base > 0;
    if (o.json) {
        if (o.out_w) |w| {
            try writeFailJson(w, f, in_expr);
        } else {
            var buf: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &buf);
            try writeFailJson(&fw.interface, f, in_expr);
            try fw.interface.flush();
        }
    } else if (o.err_w) |ew| {
        if (f.line > 0 and !in_expr) try ew.print("Error: line {d}: {s}\n", .{ f.line, f.msg }) else try ew.print("Error: {s}\n", .{f.msg});
        if (f.hint) |h| try ew.print("Hint: {s}\n", .{h});
    } else {
        if (f.line > 0 and !in_expr) std.debug.print("Error: line {d}: {s}\n", .{ f.line, f.msg }) else std.debug.print("Error: {s}\n", .{f.msg});
        if (f.hint) |h| std.debug.print("Hint: {s}\n", .{h});
    }
    return 255;
}

fn writeOut(io: std.Io, o: Opts, data: []const u8) !void {
    if (o.out_w) |ow| {
        try ow.writeAll(data);
    } else {
        var buf: [4096]u8 = undefined;
        var fw = std.Io.File.stdout().writerStreaming(io, &buf);
        try fw.interface.writeAll(data);
        try fw.interface.flush();
    }
}

fn runFindPath(a: std.mem.Allocator, io: std.Io, p: *E.Program, ed: *ast.Def, o: Opts, line_base: u32) !u8 {
    // Negate predicate and check as a temporary invariant via BFS to find the shortest path.
    const neg = try a.create(ast.Node);
    neg.* = .{ .line = ed.body.line, .data = .{ .unop = .{ .op = .lnot, .e = ed.body } } };

    const saved_invs = p.invariants;
    const saved_names = p.invariant_names;
    const saved_post = p.postcondition;
    p.invariants = try a.dupe(*ast.Node, &.{neg});
    p.invariant_names = try a.dupe([]const u8, &.{"__tlz_find_path__"});
    p.postcondition = null;
    defer {
        p.invariants = saved_invs;
        p.invariant_names = saved_names;
        p.postcondition = saved_post;
    }

    const res = try check.run(p, .{
        .threads = 1,
        .check_deadlock = false,
        .io = io,
        .max_states = o.max_states,
        .max_depth = o.max_depth,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
    });

    if (res.outcome == .eval_error) {
        return fail(io, o, .{ .msg = res.err_msg, .line = res.err_line }, line_base);
    }

    var out_buf: std.Io.Writer.Allocating = .init(a);
    const w = &out_buf.writer;
    if (res.outcome == .invariant) {
        const steps = if (res.trace) |tr| (if (tr.len > 0) tr.len - 1 else 0) else 0;
        if (o.json) {
            try w.writeAll("{\"status\":\"ok\",\"found\":true");
            try w.print(",\"steps\":{d},\"generated\":{d},\"distinct\":{d}", .{ steps, res.generated, res.distinct });
            if (res.trace) |tr| try format.writeTrace(a, w, p, tr, res.trace_labels);
            try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        } else {
            try w.print("Found path in {d} step(s) (explored {d} distinct state(s)):\n", .{ steps, res.distinct });
            if (res.trace) |tr| {
                try format.printTraceText(a, w, p, tr, res.trace_labels);
            } else if (res.bad_state) |bs| {
                try printState(w, p, bs);
            }
        }
        try writeOut(io, o, out_buf.written());
        return 0;
    }

    if (res.outcome == .bound) {
        const reason = @tagName(res.bound);
        if (o.json) {
            try w.print("{{\"status\":\"incomplete\",\"found\":false,\"reason\":\"{s}\",\"generated\":{d},\"distinct\":{d},\"depth\":{d},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ reason, res.generated, res.distinct, res.depth, rt.version, rt.schema });
        } else {
            try w.print("No path found before bound ({s}): explored {d} distinct state(s).\n", .{ reason, res.distinct });
        }
        try writeOut(io, o, out_buf.written());
        return 98;
    }

    if (o.json) {
        try w.print("{{\"status\":\"ok\",\"found\":false,\"generated\":{d},\"distinct\":{d},\"depth\":{d},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ res.generated, res.distinct, res.depth, rt.version, rt.schema });
    } else {
        try w.print("No reachable state satisfies the expression (explored {d} distinct state(s)).\n", .{res.distinct});
    }
    try writeOut(io, o, out_buf.written());
    return 0;
}

const TopAction = struct {
    name: []const u8,
    node: *ast.Node,
};

fn collectTopActions(a: std.mem.Allocator, node: *ast.Node, out: *std.ArrayList(TopAction), depth: u32) !void {
    if (depth > 8 or out.items.len >= 128) return;
    switch (node.data) {
        .disj => |xs| {
            for (xs) |x| try collectTopActions(a, x, out, depth + 1);
        },
        .ident => |id| {
            if (id.ref == .op and id.ref.op.params.len == 0 and id.ref.op.fn_binds == null) {
                if (std.mem.startsWith(u8, id.name, "__tlz_")) return;
                if (id.ref.op.body.data == .disj and depth < 2) {
                    try collectTopActions(a, id.ref.op.body, out, depth + 1);
                    return;
                }
                try out.append(a, .{ .name = id.name, .node = node });
            } else {
                try out.append(a, .{ .name = id.name, .node = node });
            }
        },
        .app => |ap| {
            if (std.mem.startsWith(u8, ap.name, "__tlz_")) return;
            try out.append(a, .{ .name = ap.name, .node = node });
        },
        .exists => |q| {
            if (q.body.data == .app) {
                if (std.mem.startsWith(u8, q.body.data.app.name, "__tlz_")) return;
                try out.append(a, .{ .name = q.body.data.app.name, .node = node });
            } else {
                try out.append(a, .{ .name = try renderNodeExpr(a, node), .node = node });
            }
        },
        else => {
            try out.append(a, .{ .name = try renderNodeExpr(a, node), .node = node });
        },
    }
}

fn runInspectState(a: std.mem.Allocator, io: std.Io, p: *E.Program, states: []const []const V.Value, o: Opts, line_base: u32) !u8 {
    var top_actions: std.ArrayList(TopAction) = .empty;
    try collectTopActions(a, p.next, &top_actions, 0);

    var out_buf: std.Io.Writer.Allocating = .init(a);
    const w = &out_buf.writer;
    const nvars = p.m.variables.len;

    const max_states: usize = @min(states.len, 16);
    if (o.json) {
        try w.writeAll("{\"status\":\"ok\",\"states\":[");
    }
    for (states[0..max_states], 0..) |st, si| {
        const Enabled = struct { name: []const u8, count: usize, samples: []const []const V.Value };
        const Disabled = struct { name: []const u8, guards: []const FailedGuard };
        var enabled_list: std.ArrayList(Enabled) = .empty;
        var disabled_list: std.ArrayList(Disabled) = .empty;

        for (top_actions.items) |ta| {
            var col = Collect{ .a = a };
            const next = try a.alloc(?V.Value, nvars);
            @memset(next, null);
            const trail = try a.alloc(u32, nvars + 1);
            const same = try a.alloc(bool, nvars);
            var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = next, .trail = trail, .same = same, .cov_on = true, .cov_root = null };
            c.act(ta.node, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch |e| {
                if (e != error.EvalFailed) return e;
            };
            if (col.states.items.len > 0) {
                var samples: std.ArrayList([]const V.Value) = .empty;
                for (col.params.items) |prm| {
                    if (prm.len == 0) continue;
                    if (samples.items.len >= 5) break;
                    try samples.append(a, prm);
                }
                try enabled_list.append(a, .{
                    .name = ta.name,
                    .count = col.states.items.len,
                    .samples = samples.items,
                });
            } else {
                var fgs: std.ArrayList(FailedGuard) = .empty;
                try collectFailedGuards(a, p, o.spath, line_base, st, ta.node, null, ta.name, 0, &fgs);
                try disabled_list.append(a, .{ .name = ta.name, .guards = fgs.items });
            }
        }

        if (o.json) {
            if (si > 0) try w.writeByte(',');
            try w.writeByte('{');
            try writeState(w, p, st, a);
            try w.writeAll(",\"enabledActions\":[");
            for (enabled_list.items, 0..) |ea, ei| {
                if (ei > 0) try w.writeByte(',');
                try w.writeAll("{\"name\":");
                try rt.jsonStr(w, ea.name);
                try w.print(",\"count\":{d}", .{ea.count});
                if (ea.samples.len > 0) {
                    try w.writeAll(",\"samples\":[");
                    for (ea.samples, 0..) |sp, spi| {
                        if (spi > 0) try w.writeByte(',');
                        try w.writeByte('[');
                        for (sp, 0..) |pv, pvi| {
                            if (pvi > 0) try w.writeByte(',');
                            try conform.writeValueJson(p.intern.names.items, w, pv);
                        }
                        try w.writeByte(']');
                    }
                    try w.writeByte(']');
                }
                try w.writeByte('}');
            }
            try w.writeAll("],\"disabledActions\":[");
            for (disabled_list.items, 0..) |da, di| {
                if (di > 0) try w.writeByte(',');
                try w.writeAll("{\"name\":");
                try rt.jsonStr(w, da.name);
                try writeFailedGuardsJson(w, p, da.guards);
                try w.writeByte('}');
            }
            try w.writeAll("]}");
        } else {
            if (max_states > 1) try w.print("State {d}:\n", .{si + 1});
            try printState(w, p, st);
            try w.print("\nEnabled actions ({d}):\n", .{enabled_list.items.len});
            for (enabled_list.items) |ea| {
                try w.print("  + {s} ({d} successor(s))", .{ ea.name, ea.count });
                if (ea.samples.len > 0) {
                    try w.writeAll(" e.g. ");
                    for (ea.samples, 0..) |sp, spi| {
                        if (spi > 0) try w.writeAll(", ");
                        try w.writeByte('(');
                        for (sp, 0..) |pv, pvi| {
                            if (pvi > 0) try w.writeAll(", ");
                            try V.format(pv, p.intern.names.items, w);
                        }
                        try w.writeByte(')');
                    }
                }
                try w.writeByte('\n');
            }
            try w.print("\nDisabled actions ({d}):\n", .{disabled_list.items.len});
            for (disabled_list.items) |da| {
                try w.print("  - {s}\n", .{da.name});
                for (da.guards) |g| {
                    try w.print("      guard: {s} => ", .{g.expr});
                    try V.format(g.value, p.intern.names.items, w);
                    if (g.detail) |det| try w.print(" ({s})", .{det});
                    try w.writeByte('\n');
                }
            }
        }
    }
    if (o.json) {
        try w.writeByte(']');
        if (states.len == 1) {
            try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        } else {
            try w.print(",\"truncated\":{},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ states.len > max_states, rt.version, rt.schema });
        }
    }
    try writeOut(io, o, out_buf.written());
    return 0;
}

/// Evaluates the appended expression. `line_base` is the first line of the
/// appended definitions (errors there are in the user's expression or state).
pub fn run(a: std.mem.Allocator, io: std.Io, p: *E.Program, o: Opts, line_base: u32) !u8 {
    const ed = p.m.findDef(expr_def).?;
    const sd = p.m.findDef(state_def).?;
    const nvars = p.m.variables.len;
    if (o.find_path) return runFindPath(a, io, p, ed, o, line_base);
    var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    const is_action = !compile.statePred(ed.body, &seen, a);
    const reads = E.readsStateVar(ed.body);

    // the states to evaluate in
    var states: std.ArrayList([]const V.Value) = .empty;
    if (o.has_state or o.inspect_state) {
        const st_body = if (o.has_state) sd.body else p.init;
        var col = Collect{ .a = a };
        const next = try a.alloc(?V.Value, nvars);
        @memset(next, null);
        const trail = try a.alloc(u32, nvars + 1);
        const same = try a.alloc(bool, nvars);
        var c = E.Ctx{ .p = p, .a = a, .next = next, .init_mode = true, .trail = trail, .same = same };
        c.act(st_body, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch |e| {
            if (e != error.EvalFailed) return e;
            if (col.missing) |m| return fail(io, o, .{ .msg = try std.fmt.allocPrint(a, "-state does not give a value to variable '{s}'", .{m}), .hint = "give every variable: x = 1 /\\ y = <<>>, or paste a trace step's \"stateText\"" }, 0);
            return fail(io, o, .{ .msg = try std.fmt.allocPrint(a, "in -state: {s}", .{c.err_msg}) }, 0);
        };
        if (col.states.items.len == 0) return fail(io, o, .{ .msg = if (o.has_state) "-state is FALSE: it describes no state" else "Init is FALSE: no initial state" }, 0);
        states = col.states;
        if (o.inspect_state) return runInspectState(a, io, p, states.items, o, line_base);
    } else if (reads) {
        return fail(io, o, .{ .msg = "the expression reads state variables", .hint = "pass -state 'x = 1 /\\ y = 2' (or a trace step's \"stateText\" as JSON)" }, 0);
    }

    // Buffer all output before writing so an error mid-loop never leaves partial JSON on stdout.
    var out_buf: std.Io.Writer.Allocating = .init(a);
    const w = &out_buf.writer;

    if (!o.has_state) {
        var c = E.Ctx{ .p = p, .a = a, .next = &.{} };
        const v = c.eval(ed.body, null) catch |e| {
            if (e != error.EvalFailed) return e;
            return fail(io, o, .{ .msg = c.err_msg, .line = c.err_line }, line_base);
        };
        if (o.json) {
            try w.writeAll("{\"status\":\"ok\",");
            try writeValue(w, p, v, a);
            try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        } else {
            try V.format(v, p.intern.names.items, w);
            try w.writeByte('\n');
        }
        if (o.out_w) |ow| {
            try ow.writeAll(out_buf.written());
        } else {
            var buf: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &buf);
            try fw.interface.writeAll(out_buf.written());
            try fw.interface.flush();
        }
        return 0;
    }

    var single_failed_guards: ?[]const FailedGuard = null;
    var single_enabled: ?bool = null;
    if (o.json) try w.writeAll("{\"status\":\"ok\",\"kind\":");
    if (o.json) try w.writeAll(if (is_action) "\"action\",\"states\":[" else "\"value\",\"states\":[");
    for (states.items, 0..) |st, k| {
        if (o.json) {
            if (k > 0) try w.writeByte(',');
            try w.writeByte('{');
            try writeState(w, p, st, a);
            try w.writeByte(',');
        } else if (states.items.len > 1) {
            try w.print("In state {d}:\n", .{k + 1});
            try printState(w, p, st);
        }
        if (!is_action) {
            var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{} };
            const v = c.eval(ed.body, null) catch |e| {
                if (e != error.EvalFailed) return e;
                return fail(io, o, .{ .msg = c.err_msg, .line = c.err_line }, line_base);
            };
            if (o.json) {
                try writeValue(w, p, v, a);
                try w.writeByte('}');
            } else {
                try V.format(v, p.intern.names.items, w);
                try w.writeByte('\n');
            }
            continue;
        }
        // an action: its successors from st
        var col = Collect{ .a = a };
        const next = try a.alloc(?V.Value, nvars);
        @memset(next, null);
        const trail = try a.alloc(u32, nvars + 1);
        const same = try a.alloc(bool, nvars);
        var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = next, .trail = trail, .same = same, .cov_on = true, .cov_root = null };
        c.act(ed.body, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch |e| {
            if (e != error.EvalFailed) return e;
            if (col.missing) |m| return fail(io, o, .{ .msg = try std.fmt.allocPrint(a, "a successor does not assign variable '{s}'", .{m}), .hint = "add UNCHANGED for the variables the action does not change" }, 0);
            return fail(io, o, .{ .msg = c.err_msg, .line = c.err_line }, line_base);
        };
        const default_name = std.mem.trim(u8, o.expr_text, " \t\r\n");
        if (o.json) try w.writeAll("\"successors\":[");
        if (!o.json and col.states.items.len == 0) try w.writeAll("No successor: the action is not enabled in this state.\n");
        for (col.states.items, col.labels.items, col.params.items, 0..) |s2, lab, prm, i| {
            const name = if (lab != 0) E.labelName(p, lab, a) else default_name;
            if (o.json) {
                if (i > 0) try w.writeByte(',');
                try w.writeAll("{\"action\":");
                try rt.jsonStr(w, name);
                if (prm.len > 0) {
                    try w.writeAll(",\"params\":[");
                    for (prm, 0..) |pv, j| {
                        if (j > 0) try w.writeByte(',');
                        try conform.writeValueJson(p.intern.names.items, w, pv);
                    }
                    try w.writeByte(']');
                }
                try w.writeAll(",\"changed\":[");
                var n: usize = 0;
                for (s2, st, p.m.variables) |x, y, vn| if (!V.eql(x, y)) {
                    if (n > 0) try w.writeByte(',');
                    try rt.jsonStr(w, vn);
                    n += 1;
                };
                try w.writeAll("],");
                try writeState(w, p, s2, a);
                try w.writeByte('}');
            } else {
                try w.print("Successor {d}: <{s}", .{ i + 1, name });
                if (prm.len > 0) {
                    try w.writeAll("(");
                    for (prm, 0..) |pv, j| {
                        if (j > 0) try w.writeAll(", ");
                        try V.format(pv, p.intern.names.items, w);
                    }
                    try w.writeAll(")");
                }
                try w.writeAll(">\n");
                try printState(w, p, s2);
                try w.writeByte('\n');
            }
        }
        const enabled = col.states.items.len > 0;
        var failed_guards: std.ArrayList(FailedGuard) = .empty;
        if (o.why_not and !enabled) {
            try collectFailedGuards(a, p, o.spath, line_base, st, ed.body, null, null, 0, &failed_guards);
        }
        if (states.items.len == 1) {
            single_enabled = enabled;
            if (o.why_not and !enabled) single_failed_guards = failed_guards.items;
        }
        if (o.json) {
            try w.print("],\"enabled\":{s}", .{if (enabled) "true" else "false"});
            if (o.why_not and !enabled) try writeFailedGuardsJson(w, p, failed_guards.items);
            try w.writeByte('}');
        } else if (o.why_not and !enabled) {
            if (failed_guards.items.len > 0) {
                try w.writeAll("Failed guards:\n");
                for (failed_guards.items) |g| {
                    try w.writeAll("  - ");
                    if (g.line > 0) try w.print("{s}:{d}: ", .{ g.file, g.line });
                    if (g.action) |act| try w.print("({s}) ", .{act});
                    try w.print("{s} => ", .{g.expr});
                    try V.format(g.value, p.intern.names.items, w);
                    if (g.detail) |det| try w.print(" ({s})", .{det});
                    try w.writeByte('\n');
                }
            }
        }
    }
    if (o.json) {
        try w.writeByte(']');
        if (o.why_not and is_action and single_enabled != null) {
            try w.print(",\"enabled\":{s}", .{if (single_enabled.?) "true" else "false"});
            if (single_failed_guards) |fgs| try writeFailedGuardsJson(w, p, fgs);
        }
        try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
    }
    if (o.out_w) |ow| {
        try ow.writeAll(out_buf.written());
    } else {
        var buf: [4096]u8 = undefined;
        var fw = std.Io.File.stdout().writerStreaming(io, &buf);
        try fw.interface.writeAll(out_buf.written());
        try fw.interface.flush();
    }
    return 0;
}

test "evalcmd.statePredicate handles predicates, trace steps, escaping & non-ident keys" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // Plain TLA+ predicate passes through unchanged
    try std.testing.expectEqualStrings("x = 1", try statePredicate(a, "  x = 1  "));
    // Trace step prefers stateText
    const p1 = try statePredicate(a, "{\"state\":{\"x\":99},\"stateText\":{\"x\":\"{1, 2}\"}}");
    try std.testing.expectEqualStrings("x = ({1, 2})", p1);
    // Escaped string & non-ident record key
    const p2 = try statePredicate(a, "{\"r\": {\"a b\": \"hi\\n\\\"q\\\"\"}}");
    try std.testing.expect(std.mem.indexOf(u8, p2, ":>") != null);
    try std.testing.expect(std.mem.indexOf(u8, p2, "\\n\\\"q\\\"") != null);
}
