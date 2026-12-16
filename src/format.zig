//! Output formatting for tlz: JSON schema 2, human-readable traces, coverage
//! reports, progress updates, and setup/assumption error reporting.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const check = @import("check.zig");
const rt = @import("rt.zig");
const conform = @import("conform.zig");

pub fn secsSince(io: std.Io, t0: std.Io.Timestamp) f64 {
    return @as(f64, @floatFromInt(t0.durationTo(std.Io.Timestamp.now(io, .awake)).nanoseconds)) / 1e9;
}

/// Prints a progress report at most once a second: an NDJSON line on stdout
/// with -json, a TLC-style line on stderr otherwise.
pub const ProgressPrinter = struct {
    io: std.Io,
    json: bool,
    t0: std.Io.Timestamp,
    last_s: f64 = 0,

    pub fn hook(pp: *ProgressPrinter) check.Progress {
        return .{ .ctx = pp, .f = report };
    }

    fn report(ctx: *anyopaque, st: check.Stats) void {
        const pp: *ProgressPrinter = @ptrCast(@alignCast(ctx));
        const t = secsSince(pp.io, pp.t0);
        if (t - pp.last_s < 1.0) return;
        pp.last_s = t;
        var buf: [512]u8 = undefined;
        if (pp.json) {
            var fw = std.Io.File.stdout().writer(pp.io, &buf);
            fw.interface.print("{{\"event\":\"progress\",\"depth\":{d},\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"elapsed\":{d:.3}}}\n", .{ st.depth, st.generated, st.distinct, st.queue, t }) catch return;
            fw.interface.flush() catch return;
        } else std.debug.print("Progress({d}) at {d:.1} s: {d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ st.depth, t, st.generated, st.distinct, st.queue });
    }
};

/// Where a setup problem is, and what may fix it.
pub const Loc = struct {
    file: ?[]const u8 = null,
    line: u32 = 0,
    col: u32 = 0,
    hint: ?[]const u8 = null,
};

/// The fields every JSON result ends with: the tool version and the schema version.
pub fn jsonTail(w: *std.Io.Writer) !void {
    try w.print(",\"version\":\"{s}\",\"schema\":{d}", .{ rt.version, rt.schema });
}

/// Reports a problem that stops the run before (or instead of) a search.
pub const Rep = struct {
    a: std.mem.Allocator,
    io: std.Io,
    json: bool,

    /// kind: "parse", "config", "semantic", or "unsupported" (valid TLA+ tlz
    /// does not handle yet).
    pub fn fail(r: Rep, kind: []const u8, code: u8, comptime fmt: []const u8, args: anytype) u8 {
        return r.failAt(kind, code, .{}, fmt, args);
    }

    pub fn failAt(r: Rep, kind: []const u8, code: u8, loc: Loc, comptime fmt: []const u8, args: anytype) u8 {
        const msg = std.fmt.allocPrint(r.a, fmt, args) catch "out of memory";
        if (r.json) {
            var buf: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writer(r.io, &buf);
            const w = &fw.interface;
            r.setupJson(w, kind, msg, loc) catch {};
            w.flush() catch {};
        } else {
            std.debug.print("Error: {s}\n", .{msg});
            if (loc.hint) |h| std.debug.print("Hint: {s}\n", .{h});
        }
        return code;
    }

    pub fn setupJson(_: Rep, w: *std.Io.Writer, kind: []const u8, msg: []const u8, loc: Loc) !void {
        try w.writeAll("{\"status\":\"setup-error\",\"kind\":");
        try rt.jsonStr(w, kind);
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, msg);
        if (loc.file) |f| {
            try w.writeAll(",\"file\":");
            try rt.jsonStr(w, f);
        }
        if (loc.line > 0) try w.print(",\"line\":{d}", .{loc.line});
        if (loc.col > 0) try w.print(",\"col\":{d}", .{loc.col});
        if (loc.hint) |h| {
            try w.writeAll(",\"hint\":");
            try rt.jsonStr(w, h);
        }
        try jsonTail(w);
        try w.writeAll("}\n");
    }

    /// An ASSUME that is false (status "assumption") or cannot be evaluated
    /// (status "error"): TLC's exit code 10 either way.
    pub fn assume(r: Rep, status: []const u8, msg: []const u8, loc: Loc) u8 {
        if (r.json) {
            var buf: [2048]u8 = undefined;
            var fw = std.Io.File.stdout().writer(r.io, &buf);
            const w = &fw.interface;
            w.print("{{\"status\":\"{s}\",\"message\":", .{status}) catch return 10;
            rt.jsonStr(w, msg) catch return 10;
            w.writeAll(",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0") catch return 10;
            if (loc.file) |f| {
                w.writeAll(",\"file\":") catch return 10;
                rt.jsonStr(w, f) catch return 10;
                w.print(",\"line\":{d},\"col\":{d}", .{ loc.line, loc.col }) catch return 10;
            }
            jsonTail(w) catch return 10;
            w.writeAll("}\n") catch return 10;
            w.flush() catch return 10;
        } else std.debug.print("Error: {s}\n", .{msg});
        return 10;
    }
};

/// A state as {"var": TLA+ text, ...}.
pub fn writeStateText(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
    try w.writeAll("{");
    for (st, p.m.variables, 0..) |v, name, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, name);
        try w.writeByte(':');
        var vb: std.Io.Writer.Allocating = .init(a);
        defer vb.deinit();
        try V.format(v, p.intern.names.items, &vb.writer);
        try rt.jsonStr(w, vb.written());
    }
    try w.writeAll("}");
}

/// A state as {"var": JSON value, ...}: the format `tlz conform` reads.
pub fn writeStateJson(w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
    try w.writeAll("{");
    for (st, p.m.variables, 0..) |v, name, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, name);
        try w.writeByte(':');
        try conform.writeValueJson(p.intern.names.items, w, v);
    }
    try w.writeAll("}");
}

/// ,"trace":[{"action", "changed", "state", "stateText"}, ...]: the step's
/// action (null for an initial state), the variables it changed, and the state.
pub fn writeTrace(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, tr: []const []const V.Value, labels: ?[]const u32) !void {
    try w.writeAll(",\"trace\":[");
    for (tr, 0..) |st, k| {
        if (k > 0) try w.writeByte(',');
        if (k == 0) try w.writeAll("{\"action\":null") else {
            try w.writeAll("{\"action\":");
            try rt.jsonStr(w, E.stepName(p, if (labels) |ls| ls[k] else 0, a));
            try w.writeAll(",\"changed\":[");
            var n: usize = 0;
            for (st, tr[k - 1], p.m.variables) |x, y, name| if (!V.eql(x, y)) {
                if (n > 0) try w.writeByte(',');
                try rt.jsonStr(w, name);
                n += 1;
            };
            try w.writeByte(']');
        }
        try w.writeAll(",\"state\":");
        try writeStateJson(w, p, st);
        try w.writeAll(",\"stateText\":");
        try writeStateText(a, w, p, st);
        if (p.alias) |an| {
            var ac = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{}, .level = @intCast(k + 1) };
            if (ac.eval(an, null)) |av| {
                try w.writeAll(",\"alias\":");
                try conform.writeValueJson(p.intern.names.items, w, av);
                try w.writeAll(",\"aliasText\":");
                var ab: std.Io.Writer.Allocating = .init(a);
                defer ab.deinit();
                try V.format(av, p.intern.names.items, &ab.writer);
                try rt.jsonStr(w, ab.written());
            } else |_| {}
        }
        try w.writeByte('}');
    }
    try w.writeByte(']');
}

/// One line of the coverage report: an action and its counts.
pub const CovLine = struct { name: []const u8, generated: u64, distinct: u64 };

/// The report rows (Init, then Next's actions in order, then any other label seen)
/// and the actions of Next that never produced a successor.
pub fn coverageReport(a: std.mem.Allocator, p: *const E.Program, res: check.Result, never: *std.ArrayList([]const u8)) ![]CovLine {
    var lines: std.ArrayList(CovLine) = .empty;
    const statics = try E.coverageActions(p, a);
    var order: std.ArrayList(u32) = .empty;
    try order.append(a, E.init_label);
    try order.appendSlice(a, statics);
    for (res.cov) |r| if (std.mem.indexOfScalar(u32, order.items, r.label) == null) try order.append(a, r.label);
    for (order.items) |label| {
        var g: u64 = 0;
        var d: u64 = 0;
        for (res.cov) |r| if (r.label == label) {
            g = r.generated;
            d = r.distinct;
        };
        const name = E.labelName(p, label, a);
        try lines.append(a, .{ .name = name, .generated = g, .distinct = d });
        if (g == 0 and label != E.init_label and std.mem.indexOfScalar(u32, statics, label) != null) try never.append(a, name);
    }
    return lines.items;
}

/// How a result came about, for the JSON tail.
pub const RunInfo = struct { path: []const u8, secs: f64, spath: []const u8 };

pub fn jsonResult(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, res: check.Result, coverage: bool, info: RunInfo) !void {
    const trace: ?[]const []const V.Value = res.trace orelse if (res.bad_state) |b| blk: {
        const one = try a.alloc([]const V.Value, 1);
        one[0] = b;
        break :blk one;
    } else null;
    try w.writeAll("{\"status\":");
    switch (res.outcome) {
        .ok => try w.writeAll("\"ok\""),
        .invariant => try w.writeAll(if (trace != null and trace.?.len == 1) "\"invariant-init\"" else "\"invariant\""),
        .deadlock => try w.writeAll("\"deadlock\""),
        .property => try w.writeAll(if (res.prop_kind == .action_box) "\"action-property\"" else "\"liveness\""),
        .eval_error => try w.writeAll("\"error\""),
        .budget, .bound => try w.writeAll("\"incomplete\""),
    }
    if (res.outcome == .invariant or res.outcome == .property) {
        try w.writeAll(",\"name\":");
        try rt.jsonStr(w, res.bad_invariant);
    }
    if (res.outcome == .eval_error) {
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, res.err_msg);
        try w.writeAll(",\"file\":");
        try rt.jsonStr(w, ast.fileLine(p.src_files, info.spath, res.err_line).file);
        if (res.err_line > 0) try w.print(",\"line\":{d}", .{ast.localLine(res.err_line)});
        if (res.trace != null) try w.writeAll(",\"hint\":\"the error happened while expanding the last state of the trace (computing its successors or checking them)\"");
    }
    if (res.outcome == .budget or res.outcome == .bound) {
        try w.writeAll(",\"reason\":");
        try rt.jsonStr(w, if (res.outcome == .budget) "budget" else @tagName(res.bound));
        try w.writeAll(",\"hint\":\"the search stopped before exploring every state; no error was found in the states explored so far. Raise the bound or add a CONSTRAINT to make the state space finite\"");
    }
    const at_init = res.outcome == .invariant and trace != null and trace.?.len == 1;
    try w.print(",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d}", .{ res.generated, if (at_init) 1 else res.distinct, if (at_init) 1 else res.queue_left, if (at_init) 1 else if (res.outcome == .invariant and trace != null) trace.?.len else res.depth });
    if (res.outcome == .property) {
        if (res.back_to) |k| try w.print(",\"loopTo\":{d}", .{k}) else try w.writeAll(",\"loopTo\":-1");
        if (res.jumped) try w.print(",\"hint\":\"{s}\"", .{rt.jumped_note});
    }
    if (trace) |tr| try writeTrace(a, w, p, tr, res.trace_labels);
    if (coverage) {
        var never: std.ArrayList([]const u8) = .empty;
        const lines = try coverageReport(a, p, res, &never);
        try w.writeAll(",\"coverage\":{\"actions\":[");
        for (lines, 0..) |l, k| {
            if (k > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, l.name);
            try w.print(",\"generated\":{d},\"distinct\":{d}}}", .{ l.generated, l.distinct });
        }
        try w.writeAll("],\"neverEnabled\":[");
        for (never.items, 0..) |nm, k| {
            if (k > 0) try w.writeByte(',');
            try rt.jsonStr(w, nm);
        }
        try w.writeAll("]}");
    }
    try w.print(",\"path\":\"{s}\",\"elapsed\":{d:.3}", .{ info.path, info.secs });
    try jsonTail(w);
    try w.writeAll("}\n");
}

pub fn exitCode(res: check.Result) u8 {
    return switch (res.outcome) {
        .ok => 0,
        .invariant => 12,
        .deadlock => 11,
        .property => 13,
        .eval_error => 255,
        .budget => 99,
        .bound => 98,
    };
}

pub fn printTraceText(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, trace: []const []const V.Value, labels: ?[]const u32) !void {
    for (trace, 0..) |st, k| {
        if (k == 0) try w.writeAll("State 1: <Initial predicate>\n") else try w.print("State {d}: <{s}>\n", .{ k + 1, E.stepName(p, if (labels) |ls| ls[k] else 0, a) });
        if (p.alias) |an| {
            var ac = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{}, .level = @intCast(k + 1) };
            if (ac.eval(an, null)) |av| {
                if (av == .func) {
                    var all_str = true;
                    for (av.func.keys) |fk| if (fk != .str) {
                        all_str = false;
                        break;
                    };
                    if (all_str and av.func.keys.len > 0) {
                        for (av.func.keys, av.func.vals) |fk, fv| {
                            try w.print("/\\ {s} = ", .{p.intern.names.items[fk.str]});
                            try V.format(fv, p.intern.names.items, w);
                            try w.writeByte('\n');
                        }
                        try w.writeByte('\n');
                        continue;
                    }
                }
            } else |_| {}
        }
        for (st, p.m.variables) |v, name| {
            try w.print("/\\ {s} = ", .{name});
            try V.format(v, p.intern.names.items, w);
            try w.writeByte('\n');
        }
        try w.writeByte('\n');
    }
}
