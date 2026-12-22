//! Output formatting for tlz: JSON schema 2, human-readable traces, coverage
//! reports, progress updates, and setup/assumption error reporting.

const std = @import("std");
const ast = @import("ast.zig");
const reduce = @import("reduce.zig");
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
            var fw = std.Io.File.stdout().writerStreaming(pp.io, &buf);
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
    quiet: bool = false,
    /// Optional capture writers (used by in-process WarmEngine / daemon / MCP).
    out_w: ?*std.Io.Writer = null,
    err_w: ?*std.Io.Writer = null,

    /// kind: "parse", "config", "semantic", or "unsupported" (valid TLA+ tlz
    /// does not handle yet).
    pub fn fail(r: Rep, kind: []const u8, code: u8, comptime fmt: []const u8, args: anytype) u8 {
        return r.failAt(kind, code, .{}, fmt, args);
    }

    pub fn failAt(r: Rep, kind: []const u8, code: u8, loc: Loc, comptime fmt: []const u8, args: anytype) u8 {
        if (r.quiet) return code;
        const msg = std.fmt.allocPrint(r.a, fmt, args) catch "out of memory";
        if (r.json) {
            if (r.out_w) |w| {
                r.setupJson(w, kind, msg, loc) catch {};
            } else {
                var buf: [4096]u8 = undefined;
                var fw = std.Io.File.stdout().writerStreaming(r.io, &buf);
                const w = &fw.interface;
                r.setupJson(w, kind, msg, loc) catch {};
                w.flush() catch {};
            }
        } else {
            if (r.err_w) |ew| {
                ew.print("Error: {s}\n", .{msg}) catch {};
                if (loc.hint) |h| ew.print("Hint: {s}\n", .{h}) catch {};
            } else {
                std.debug.print("Error: {s}\n", .{msg});
                if (loc.hint) |h| std.debug.print("Hint: {s}\n", .{h});
            }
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
            if (r.out_w) |w| {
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
            } else {
                var buf: [2048]u8 = undefined;
                var fw = std.Io.File.stdout().writerStreaming(r.io, &buf);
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
            }
        } else if (r.err_w) |ew| {
            ew.print("Error: {s}\n", .{msg}) catch {};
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

/// Unwraps a `.tlz` `Table[K, V]` lowered function (`[__present |-> TRUE, __val |-> v]`)
/// into a clean sparse JSON object containing only present entries.
/// Handles both `.func` (arbitrary finite key domain) and `.seq` (`1..n` integer key domain).
fn writeTableJson(names: []const []const u8, w: *std.Io.Writer, v: V.Value) !void {
    if (v != .func and v != .seq) return conform.writeValueJson(names, w, v);
    try w.writeByte('{');
    var first = true;
    if (v == .seq) {
        for (v.seq, 1..) |fv, idx| {
            if (fv != .func) continue;
            var present = false;
            var payload: ?V.Value = null;
            for (fv.func.keys, fv.func.vals) |sk, sv| {
                if (sk == .str and sk.str < names.len) {
                    if (std.mem.eql(u8, names[sk.str], "__present") and sv == .boolean) present = sv.boolean;
                    if (std.mem.eql(u8, names[sk.str], "__val")) payload = sv;
                }
            }
            if (!present) continue;
            if (!first) try w.writeByte(',');
            first = false;
            try w.print("\"{d}\":", .{idx});
            try conform.writeValueJson(names, w, payload orelse fv);
        }
        try w.writeByte('}');
        return;
    }
    for (v.func.keys, v.func.vals) |fk, fv| {
        if (fv != .func) continue;
        var present = false;
        var payload: ?V.Value = null;
        for (fv.func.keys, fv.func.vals) |sk, sv| {
            if (sk == .str and sk.str < names.len) {
                if (std.mem.eql(u8, names[sk.str], "__present") and sv == .boolean) present = sv.boolean;
                if (std.mem.eql(u8, names[sk.str], "__val")) payload = sv;
            }
        }
        if (!present) continue;
        if (!first) try w.writeByte(',');
        first = false;
        switch (fk) {
            .int => |x| try w.print("\"{d}\":", .{x}),
            .str => |id| {
                try rt.jsonStr(w, names[id]);
                try w.writeByte(':');
            },
            .model => |id| {
                try rt.jsonStr(w, names[id]);
                try w.writeByte(':');
            },
            else => {
                try w.writeAll("\"?\":");
            },
        }
        try conform.writeValueJson(names, w, payload orelse fv);
    }
    try w.writeByte('}');
}

/// A state as {"var": JSON value, ...}: the format `tlz conform` reads.
pub fn writeStateJson(w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
    try w.writeAll("{");
    for (st, p.m.variables, 0..) |v, name, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, name);
        try w.writeByte(':');
        if (k < p.table_vars.len and p.table_vars[k]) {
            try writeTableJson(p.intern.names.items, w, v);
        } else {
            try conform.writeValueJson(p.intern.names.items, w, v);
        }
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
pub const RunInfo = struct {
    path: []const u8,
    secs: f64,
    spath: []const u8,
    single_worker_reason: ?[]const u8 = null,
    fallback_reason: ?[]const u8 = null,
    inductive: bool = false,
};

pub fn jsonResult(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, res: check.Result, coverage: bool, info: RunInfo) !void {
    const trace: ?[]const []const V.Value = res.trace orelse if (res.bad_state) |b| blk: {
        const one = try a.alloc([]const V.Value, 1);
        one[0] = b;
        break :blk one;
    } else null;
    const ind_ok = info.inductive and res.outcome == .bound and res.bound == .maxdepth;
    const is_cti = info.inductive and res.outcome == .invariant and trace != null and trace.?.len >= 2;
    try w.writeAll("{\"status\":");
    if (ind_ok) {
        try w.writeAll("\"ok\"");
    } else switch (res.outcome) {
        .ok => try w.writeAll("\"ok\""),
        .invariant => try w.writeAll(if (is_cti) "\"cti\"" else if (trace != null and trace.?.len == 1 and !res.no_path) "\"invariant-init\"" else "\"invariant\""),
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
    if ((res.outcome == .budget or res.outcome == .bound) and !ind_ok) {
        try w.writeAll(",\"reason\":");
        try rt.jsonStr(w, if (res.outcome == .budget) "budget" else @tagName(res.bound));
        if (res.outcome == .bound and res.bound == .maxmem) {
            var mbuf: [32]u8 = undefined;
            try w.print(",\"peakRssBytes\":{d},\"maxMemBytes\":{d},\"hint\":\"Memory limit ({s}) reached. Try -reduce, narrower constants/bounds, or -maxstates.\"", .{ res.peak_rss_bytes, res.max_mem_bytes, rt.formatMemBytes(&mbuf, res.max_mem_bytes) });
        } else {
            try w.writeAll(",\"hint\":\"the search stopped before exploring every state; no error was found in the states explored so far. Raise the bound or add a CONSTRAINT to make the state space finite\"");
        }
    }
    const at_init = res.outcome == .invariant and trace != null and trace.?.len == 1 and !res.no_path;
    try w.print(",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d}", .{ res.generated, if (at_init) 1 else res.distinct, if (at_init) 1 else res.queue_left, if (at_init) 1 else if (res.outcome == .invariant and trace != null and !res.no_path) trace.?.len else res.depth });
    if (res.no_path) try w.writeAll(",\"hint\":\"a bound (-timeout, -maxmem) was reached before the path to this state was found: the trace is the violating state alone. Raise the bound for the whole trace\"");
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
    if (info.single_worker_reason) |reason| {
        try w.writeAll(",\"workers\":1,\"singleWorkerReason\":");
        try rt.jsonStr(w, reason);
    }
    if (info.fallback_reason) |reason| {
        try w.writeAll(",\"fallbackReason\":");
        try rt.jsonStr(w, reason);
    }
    if (info.inductive) try w.writeAll(",\"inductive\":true");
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
    try printTraceTextOpts(a, w, p, trace, labels, false);
}

pub fn printTraceDiff(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, trace: []const []const V.Value, labels: ?[]const u32) !void {
    try printTraceTextOpts(a, w, p, trace, labels, true);
}

fn formatValDiff(w: *std.Io.Writer, names: []const []const u8, var_name: []const u8, prev: V.Value, cur: V.Value) !void {
    if (prev == .set and cur == .set) {
        try w.print("/\\ {s} =", .{var_name});
        var any_add = false;
        for (cur.set) |x| if (!V.member(prev.set, x)) {
            if (!any_add) {
                try w.writeAll(" + {");
                any_add = true;
            } else try w.writeAll(", ");
            try V.format(x, names, w);
        };
        if (any_add) try w.writeByte('}');
        var any_rem = false;
        for (prev.set) |x| if (!V.member(cur.set, x)) {
            if (!any_rem) {
                try w.writeAll(" - {");
                any_rem = true;
            } else try w.writeAll(", ");
            try V.format(x, names, w);
        };
        if (any_rem) try w.writeByte('}');
        try w.writeByte('\n');
        return;
    }
    if (prev == .func and cur == .func) {
        const pf = prev.func;
        const cf = cur.func;
        var all_str = cf.keys.len > 0 or pf.keys.len > 0;
        for (pf.keys) |k| if (k != .str) {
            all_str = false;
            break;
        };
        if (all_str) for (cf.keys) |k| if (k != .str) {
            all_str = false;
            break;
        };
        try w.print("/\\ {s} (diff):\n", .{var_name});
        for (cf.keys, cf.vals) |ck, cv| {
            if (V.apply(pf, ck)) |pv| {
                if (!V.eql(pv, cv)) {
                    try w.writeAll("     ~ ");
                    if (all_str) try w.print(".{s}: ", .{names[ck.str]}) else {
                        try w.writeByte('[');
                        try V.format(ck, names, w);
                        try w.writeAll("]: ");
                    }
                    try V.format(pv, names, w);
                    try w.writeAll(" -> ");
                    try V.format(cv, names, w);
                    try w.writeByte('\n');
                }
            } else {
                try w.writeAll("     + ");
                if (all_str) try w.print(".{s} = ", .{names[ck.str]}) else {
                    try w.writeByte('[');
                    try V.format(ck, names, w);
                    try w.writeAll("] = ");
                }
                try V.format(cv, names, w);
                try w.writeByte('\n');
            }
        }
        for (pf.keys, pf.vals) |pk, pv| {
            if (V.apply(cf, pk) == null) {
                try w.writeAll("     - ");
                if (all_str) try w.print(".{s} = ", .{names[pk.str]}) else {
                    try w.writeByte('[');
                    try V.format(pk, names, w);
                    try w.writeAll("] = ");
                }
                try V.format(pv, names, w);
                try w.writeByte('\n');
            }
        }
        return;
    }
    try w.print("/\\ {s} = ", .{var_name});
    try V.format(prev, names, w);
    try w.writeAll(" -> ");
    try V.format(cur, names, w);
    try w.writeByte('\n');
}

fn printTraceTextOpts(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, trace: []const []const V.Value, labels: ?[]const u32, diff_only: bool) !void {
    for (trace, 0..) |st, k| {
        if (k == 0) try w.writeAll("State 1: <Initial predicate>\n") else try w.print("State {d}: <{s}>\n", .{ k + 1, E.stepName(p, if (labels) |ls| ls[k] else 0, a) });
        if (diff_only and k > 0) {
            var any = false;
            for (st, trace[k - 1], p.m.variables) |v, prev, name| {
                if (V.eql(v, prev)) continue;
                any = true;
                try formatValDiff(w, p.intern.names.items, name, prev, v);
            }
            if (!any) try w.writeAll("  (no variables changed)\n");
            try w.writeByte('\n');
            continue;
        }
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

/// Apalache ITF JSON value encoding.
fn writeItfValue(w: *std.Io.Writer, names: []const []const u8, v: V.Value) !void {
    switch (v) {
        .boolean => |b| try w.writeAll(if (b) "true" else "false"),
        .int => |x| {
            if (x >= -9007199254740991 and x <= 9007199254740991) {
                try w.print("{d}", .{x});
            } else {
                try w.print("{{\"#bigint\":\"{d}\"}}", .{x});
            }
        },
        .str => |id| try rt.jsonStr(w, names[id]),
        .model => |id| try rt.jsonStr(w, names[id]),
        .set => |xs| {
            try w.writeAll("{\"#set\":[");
            for (xs, 0..) |x, k| {
                if (k > 0) try w.writeByte(',');
                try writeItfValue(w, names, x);
            }
            try w.writeAll("]}");
        },
        .seq => |xs| {
            try w.writeByte('[');
            for (xs, 0..) |x, k| {
                if (k > 0) try w.writeByte(',');
                try writeItfValue(w, names, x);
            }
            try w.writeByte(']');
        },
        .func => |f| {
            var all_str = f.keys.len > 0;
            for (f.keys) |k| if (k != .str) {
                all_str = false;
                break;
            };
            if (all_str) {
                try w.writeByte('{');
                for (f.keys, f.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeByte(',');
                    try rt.jsonStr(w, names[k.str]);
                    try w.writeByte(':');
                    try writeItfValue(w, names, x);
                }
                try w.writeByte('}');
            } else {
                try w.writeAll("{\"#map\":[");
                for (f.keys, f.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeByte(',');
                    try w.writeByte('[');
                    try writeItfValue(w, names, k);
                    try w.writeByte(',');
                    try writeItfValue(w, names, x);
                    try w.writeByte(']');
                }
                try w.writeAll("]}");
            }
        },
    }
}

/// Writes a trace in Apalache ITF JSON format.
pub fn writeTraceItf(w: *std.Io.Writer, p: *const E.Program, trace: []const []const V.Value) !void {
    try w.print("{{\"#meta\":{{\"format\":\"ITF\",\"format-description\":\"https://apalache-mc.org/docs/adr/015adr-trace.html\",\"source\":\"tlz {s}\"}},\"vars\":[", .{rt.version});
    for (p.m.variables, 0..) |v, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, v);
    }
    try w.writeAll("],\"states\":[");
    for (trace, 0..) |st, idx| {
        if (idx > 0) try w.writeByte(',');
        try w.print("{{\"#meta\":{{\"index\":{d}}}", .{idx});
        for (st, p.m.variables) |v, name| {
            try w.writeByte(',');
            try rt.jsonStr(w, name);
            try w.writeByte(':');
            try writeItfValue(w, p.intern.names.items, v);
        }
        try w.writeByte('}');
    }
    try w.writeAll("]}\n");
}

/// Writes a trace as a Graphviz DOT directed graph.
pub fn writeTraceDot(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, trace: []const []const V.Value, labels: ?[]const u32, loop_to: ?usize) !void {
    try w.writeAll("digraph trace {\n  node [shape=box, fontname=\"monospace\"];\n");
    for (trace, 0..) |st, k| {
        try w.print("  s{d} [label=\"State {d}\\n", .{ k, k + 1 });
        for (st, p.m.variables) |v, name| {
            var vb: std.Io.Writer.Allocating = .init(a);
            defer vb.deinit();
            try V.format(v, p.intern.names.items, &vb.writer);
            try w.print("{s} = ", .{name});
            for (vb.written()) |ch| switch (ch) {
                '"', '\\' => {
                    try w.writeByte('\\');
                    try w.writeByte(ch);
                },
                '\n' => try w.writeAll("\\n"),
                else => try w.writeByte(ch),
            };
            try w.writeAll("\\n");
        }
        try w.writeAll("\"];\n");
        if (k > 0) {
            const act_name = E.stepName(p, if (labels) |ls| ls[k] else 0, a);
            try w.print("  s{d} -> s{d} [label=\"", .{ k - 1, k });
            for (act_name) |ch| switch (ch) {
                '"', '\\' => {
                    try w.writeByte('\\');
                    try w.writeByte(ch);
                },
                else => try w.writeByte(ch),
            };
            try w.writeAll("\"];\n");
        }
    }
    if (loop_to) |lt| if (trace.len > 0) {
        try w.print("  s{d} -> s{d} [label=\"loop\", style=dashed];\n", .{ trace.len - 1, lt });
    };
    try w.writeAll("}\n");
}

fn writeMermaidEscaped(w: *std.Io.Writer, s: []const u8) !void {
    for (s) |ch| switch (ch) {
        '"' => try w.writeAll("#quot;"),
        '<' => try w.writeAll("&lt;"),
        '>' => try w.writeAll("&gt;"),
        '\n' => try w.writeAll("\\n"),
        else => try w.writeByte(ch),
    };
}

/// Writes a counterexample trace as a Mermaid flowchart highlighting per-step
/// variable diffs, set additions/removals (e.g. message sets), and lasso loops.
pub fn writeTraceMermaid(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, trace: []const []const V.Value, labels: ?[]const u32, loop_to: ?usize) !void {
    try w.writeAll("flowchart TD\n");
    for (trace, 0..) |st, k| {
        var lbl: std.Io.Writer.Allocating = .init(a);
        defer lbl.deinit();
        if (k == 0) {
            try lbl.writer.writeAll("State 1: Init");
            for (st, p.m.variables) |v, name| {
                try lbl.writer.print("\\n{s} = ", .{name});
                var vb: std.Io.Writer.Allocating = .init(a);
                defer vb.deinit();
                try V.format(v, p.intern.names.items, &vb.writer);
                try writeMermaidEscaped(&lbl.writer, vb.written());
            }
        } else {
            try lbl.writer.print("State {d}", .{k + 1});
            var any = false;
            for (st, trace[k - 1], p.m.variables) |v, prev, name| {
                if (V.eql(v, prev)) continue;
                any = true;
                if (v == .set and prev == .set) {
                    for (v.set) |elem| if (!V.member(prev.set, elem)) {
                        var vb: std.Io.Writer.Allocating = .init(a);
                        defer vb.deinit();
                        try V.format(elem, p.intern.names.items, &vb.writer);
                        try lbl.writer.print("\\n{s} + ", .{name});
                        try writeMermaidEscaped(&lbl.writer, vb.written());
                    };
                    for (prev.set) |elem| if (!V.member(v.set, elem)) {
                        var vb: std.Io.Writer.Allocating = .init(a);
                        defer vb.deinit();
                        try V.format(elem, p.intern.names.items, &vb.writer);
                        try lbl.writer.print("\\n{s} - ", .{name});
                        try writeMermaidEscaped(&lbl.writer, vb.written());
                    };
                } else {
                    var vb: std.Io.Writer.Allocating = .init(a);
                    defer vb.deinit();
                    try V.format(v, p.intern.names.items, &vb.writer);
                    try lbl.writer.print("\\n{s} = ", .{name});
                    try writeMermaidEscaped(&lbl.writer, vb.written());
                }
            }
            if (!any) try lbl.writer.writeAll("\\n(no change)");
        }
        try w.print("    s{d}[\"{s}\"]\n", .{ k, lbl.written() });
        if (k > 0) {
            const act_name = E.stepName(p, if (labels) |ls| ls[k] else 0, a);
            try w.print("    s{d} -->|\"", .{k - 1});
            try writeMermaidEscaped(w, act_name);
            try w.print("\"| s{d}\n", .{k});
        }
    }
    if (loop_to) |lt| if (trace.len > 0) {
        try w.print("    s{d} -.->|\"loop back to State {d}\"| s{d}\n", .{ trace.len - 1, lt + 1, lt });
    };
}

pub fn dumpTraceFile(
    a: std.mem.Allocator,
    io: std.Io,
    kind: []const u8,
    path: []const u8,
    p: *const E.Program,
    trace: []const []const V.Value,
    labels: ?[]const u32,
    loop_to: ?usize,
) !void {
    var aw: std.Io.Writer.Allocating = .init(a);
    defer aw.deinit();
    if (std.mem.eql(u8, kind, "itf")) {
        try writeTraceItf(&aw.writer, p, trace);
    } else if (std.mem.eql(u8, kind, "dot")) {
        try writeTraceDot(a, &aw.writer, p, trace, labels, loop_to);
    } else if (std.mem.eql(u8, kind, "mermaid")) {
        try writeTraceMermaid(a, &aw.writer, p, trace, labels, loop_to);
    } else return error.UnsupportedTraceFormat;
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = path, .data = aw.written() });
}

/// Writes structured specification metadata for `tlz inspect`.
pub fn writeInspect(
    w: *std.Io.Writer,
    m: *const ast.Module,
    cfg_opt: ?*const @import("cfg.zig").Config,
    spath: []const u8,
    json: bool,
    dead_rules: []const reduce.DeadRule,
    por: ?reduce.PorPlan,
) !void {
    if (json) {
        try w.writeAll("{\"status\":\"ok\",\"file\":");
        try rt.jsonStr(w, spath);
        try w.writeAll(",\"module\":");
        try rt.jsonStr(w, m.name);
        try w.writeAll(",\"extends\":[");
        for (m.extends, 0..) |x, k| {
            if (k > 0) try w.writeByte(',');
            try rt.jsonStr(w, x);
        }
        try w.writeAll("],\"constants\":[");
        for (m.constants, 0..) |x, k| {
            if (k > 0) try w.writeByte(',');
            try rt.jsonStr(w, x);
        }
        try w.writeAll("],\"variables\":[");
        for (m.variables, 0..) |x, k| {
            if (k > 0) try w.writeByte(',');
            try rt.jsonStr(w, x);
        }
        try w.writeAll("],\"definitions\":[");
        for (m.defs, 0..) |d, k| {
            if (k > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, d.name);
            try w.print(",\"arity\":{d},\"line\":{d},\"local\":{s}}}", .{ d.params.len, ast.localLine(d.line), if (d.local) "true" else "false" });
        }
        try w.print("],\"assumes\":{d},\"instances\":{d}", .{ m.assumes.len, m.instances.len });
        if (cfg_opt) |c| {
            try w.writeAll(",\"config\":{");
            var need_comma = false;
            if (c.specification) |s| {
                try w.writeAll("\"specification\":");
                try rt.jsonStr(w, s);
                need_comma = true;
            }
            if (c.init) |s| {
                if (need_comma) try w.writeByte(',');
                try w.writeAll("\"init\":");
                try rt.jsonStr(w, s);
                need_comma = true;
            }
            if (c.next) |s| {
                if (need_comma) try w.writeByte(',');
                try w.writeAll("\"next\":");
                try rt.jsonStr(w, s);
                need_comma = true;
            }
            if (need_comma) try w.writeByte(',');
            try w.writeAll("\"invariants\":[");
            for (c.invariants.items, 0..) |x, k| {
                if (k > 0) try w.writeByte(',');
                try rt.jsonStr(w, x);
            }
            try w.writeAll("],\"properties\":[");
            for (c.properties.items, 0..) |x, k| {
                if (k > 0) try w.writeByte(',');
                try rt.jsonStr(w, x);
            }
            try w.print("],\"checkDeadlock\":{s}}}", .{if (c.check_deadlock) "true" else "false"});
        }
        if (dead_rules.len > 0) {
            try w.writeAll(",\"deadVarRules\":[");
            for (dead_rules, 0..) |r, k| {
                if (k > 0) try w.writeByte(',');
                try w.writeAll("{\"variable\":");
                try rt.jsonStr(w, m.variables[r.var_idx]);
                try w.writeAll(",\"when\":");
                try rt.jsonStr(w, r.guard_text);
                try w.writeByte('}');
            }
            try w.writeByte(']');
        }
        if (por) |pp| {
            try w.print(",\"por\":{{\"actions\":{d},\"independentPairs\":{d},\"ampleEligible\":{d}}}", .{
                pp.actions.len,
                pp.indep_pairs,
                @popCount(pp.ample_ok),
            });
        }
        try jsonTail(w);
        try w.writeAll("}\n");
        return;
    }
    try w.print("Module: {s} ({s})\n", .{ m.name, spath });
    if (m.extends.len > 0) {
        try w.writeAll("Extends:");
        for (m.extends) |x| try w.print(" {s}", .{x});
        try w.writeByte('\n');
    }
    if (m.constants.len > 0) {
        try w.writeAll("Constants:");
        for (m.constants) |x| try w.print(" {s}", .{x});
        try w.writeByte('\n');
    }
    if (m.variables.len > 0) {
        try w.writeAll("Variables:");
        for (m.variables) |x| try w.print(" {s}", .{x});
        try w.writeByte('\n');
    }
    try w.print("Definitions ({d}):\n", .{m.defs.len});
    for (m.defs) |d| {
        try w.print("  {s}", .{d.name});
        if (d.params.len > 0) try w.print("/{d}", .{d.params.len});
        if (d.local) try w.writeAll(" [LOCAL]");
        try w.print(" (line {d})\n", .{ast.localLine(d.line)});
    }
    if (m.assumes.len > 0) try w.print("Assumes: {d}\n", .{m.assumes.len});
    if (m.instances.len > 0) try w.print("Instances: {d}\n", .{m.instances.len});
    if (dead_rules.len > 0) {
        try w.print("Dead-variable canonicalization rules ({d}):\n", .{dead_rules.len});
        for (dead_rules) |r| {
            try w.print("  {s} dead when {s}\n", .{ m.variables[r.var_idx], r.guard_text });
        }
    }
    if (por) |pp| {
        try w.print("Partial Order Reduction: {d} action(s), {d} independent pair(s), {d} ample-eligible\n", .{
            pp.actions.len,
            pp.indep_pairs,
            @popCount(pp.ample_ok),
        });
    }
}
