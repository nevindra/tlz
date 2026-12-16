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

pub const expr_def = "TLZ_EVAL_EXPR__";
pub const state_def = "TLZ_EVAL_STATE__";

pub const Opts = struct {
    json: bool,
    /// the expression as the user wrote it (for messages)
    expr_text: []const u8,
    has_state: bool,
};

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

fn fail(io: std.Io, o: Opts, f: Failure, line_base: u32) !u8 {
    // a line inside the appended definitions is a line of the expression
    const in_expr = f.line >= line_base and line_base > 0;
    var buf: [4096]u8 = undefined;
    if (o.json) {
        var fw = std.Io.File.stdout().writer(io, &buf);
        const w = &fw.interface;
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
        try w.flush();
    } else {
        if (f.line > 0 and !in_expr) std.debug.print("Error: line {d}: {s}\n", .{ f.line, f.msg }) else std.debug.print("Error: {s}\n", .{f.msg});
        if (f.hint) |h| std.debug.print("Hint: {s}\n", .{h});
    }
    return 255;
}

/// Evaluates the appended expression. `line_base` is the first line of the
/// appended definitions (errors there are in the user's expression or state).
pub fn run(a: std.mem.Allocator, io: std.Io, p: *E.Program, o: Opts, line_base: u32) !u8 {
    const ed = p.m.findDef(expr_def).?;
    const sd = p.m.findDef(state_def).?;
    const nvars = p.m.variables.len;
    var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    const is_action = !compile.statePred(ed.body, &seen, a);
    const reads = E.readsStateVar(ed.body);

    // the states to evaluate in
    var states: std.ArrayList([]const V.Value) = .empty;
    if (o.has_state) {
        var col = Collect{ .a = a };
        const next = try a.alloc(?V.Value, nvars);
        @memset(next, null);
        const trail = try a.alloc(u32, nvars + 1);
        const same = try a.alloc(bool, nvars);
        var c = E.Ctx{ .p = p, .a = a, .next = next, .init_mode = true, .trail = trail, .same = same };
        c.act(sd.body, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch |e| {
            if (e != error.EvalFailed) return e;
            if (col.missing) |m| return fail(io, o, .{ .msg = try std.fmt.allocPrint(a, "-state does not give a value to variable '{s}'", .{m}), .hint = "give every variable: x = 1 /\\ y = <<>>, or paste a trace step's \"stateText\"" }, 0);
            return fail(io, o, .{ .msg = try std.fmt.allocPrint(a, "in -state: {s}", .{c.err_msg}) }, 0);
        };
        if (col.states.items.len == 0) return fail(io, o, .{ .msg = "-state is FALSE: it describes no state" }, 0);
        states = col.states;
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
        var buf: [4096]u8 = undefined;
        var fw = std.Io.File.stdout().writer(io, &buf);
        try fw.interface.writeAll(out_buf.written());
        try fw.interface.flush();
        return 0;
    }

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
        if (o.json) try w.print("],\"enabled\":{s}}}", .{if (col.states.items.len > 0) "true" else "false"});
    }
    if (o.json) try w.print("],\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writer(io, &buf);
    try fw.interface.writeAll(out_buf.written());
    try fw.interface.flush();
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
