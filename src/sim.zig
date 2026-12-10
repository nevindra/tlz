//! Random simulation (`-simulate`): instead of every state, follow random
//! behaviours from random initial states, each up to `depth` steps, checking the
//! invariants and deadlock on the way. It finds bugs in state spaces too big to
//! search, but a run without errors proves nothing about the states it missed.
//! Interpreter only; PROPERTIES are not checked.

const std = @import("std");
const V = @import("value.zig");
const E = @import("eval.zig");
const Value = V.Value;

pub const Opts = struct {
    /// behaviours to generate
    num: u64 = 1000,
    /// steps per behaviour (TLC's -depth)
    depth: u64 = 100,
    seed: u64,
    check_deadlock: bool,
    io: std.Io,
    deadline_ns: ?i96 = null,
};

pub const Outcome = enum { ok, invariant, deadlock, eval_error, timeout };

pub const Result = struct {
    outcome: Outcome = .ok,
    /// the violated invariant
    name: []const u8 = "",
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    generated: u64 = 0,
    /// the longest behaviour, in states
    depth: u64 = 0,
    traces: u64 = 0,
    seed: u64 = 0,
    /// the failing behaviour, and the action label of each step
    trace: ?[]const []const Value = null,
    labels: ?[]const u32 = null,
};

/// Keeps every complete state an action makes (in the step's arena).
const Collect = struct {
    a: std.mem.Allocator,
    states: std.ArrayList([]const Value) = .empty,
    labels: std.ArrayList(u32) = .empty,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const col: *Collect = @ptrCast(@alignCast(ctx));
        const st = try col.a.alloc(Value, c.next.len);
        for (c.next, st, 0..) |nv, *v, i| v.* = nv orelse {
            c.err_msg = std.fmt.allocPrint(c.a, "successor state does not assign variable '{s}'", .{c.p.var_names[i]}) catch "";
            return error.EvalFailed;
        };
        try col.states.append(col.a, st);
        try col.labels.append(col.a, c.cov_label);
    }
};

/// A copy of `st` in `a` (states made in a step's arena outlive it in the trace).
fn copyState(a: std.mem.Allocator, st: []const Value) ![]const Value {
    var buf: std.ArrayList(u8) = .empty;
    defer buf.deinit(std.heap.page_allocator);
    for (st) |v| try V.serialize(&buf, std.heap.page_allocator, v);
    var rd = V.Reader{ .b = buf.items };
    const out = try a.alloc(Value, st.len);
    for (out) |*v| v.* = try rd.read(a);
    return out;
}

pub fn run(p: *const E.Program, o: Opts, keep: std.mem.Allocator) !Result {
    var res = Result{ .seed = o.seed };
    var prng = std.Random.DefaultPrng.init(o.seed);
    const rnd = prng.random();
    const pa = std.heap.page_allocator;
    const nvars = p.m.variables.len;
    const trail = try pa.alloc(u32, nvars + 1);
    defer pa.free(trail);
    const same = try pa.alloc(bool, nvars);
    defer pa.free(same);
    const root = E.coverageRoot(p);

    // the initial states, once
    var init_arena = std.heap.ArenaAllocator.init(pa);
    defer init_arena.deinit();
    var inits = Collect{ .a = init_arena.allocator() };
    {
        const next = try init_arena.allocator().alloc(?Value, nvars);
        @memset(next, null);
        var c = E.Ctx{ .p = p, .a = init_arena.allocator(), .next = next, .init_mode = true, .trail = trail, .same = same, .level = 1 };
        c.act(p.init, null, null, .{ .ctx = &inits, .emit = Collect.emit }) catch |e| {
            if (e != error.EvalFailed) return e;
            res.outcome = .eval_error;
            res.err_msg = try keep.dupe(u8, c.err_msg);
            res.err_line = c.err_line;
            return res;
        };
    }
    res.generated = inits.states.items.len;
    if (inits.states.items.len == 0) return res;
    // invariants of the initial states, then the ones inside the model (CONSTRAINT)
    var starts: std.ArrayList([]const Value) = .empty;
    for (inits.states.items) |st| {
        var ic = E.Ctx{ .p = p, .a = init_arena.allocator(), .cur = st, .next = &.{}, .level = 1 };
        if (try failingInvariant(p, &ic, &res, keep)) |name| {
            res.outcome = .invariant;
            res.name = name;
            res.depth = 1;
            res.trace = try keep.dupe([]const Value, &.{try copyState(keep, st)});
            return res;
        } else if (res.outcome == .eval_error) {
            res.trace = try keep.dupe([]const Value, &.{try copyState(keep, st)});
            return res;
        }
        const inside = (try inModel(p, &ic, null, st, &res, keep)) orelse {
            res.trace = try keep.dupe([]const Value, &.{try copyState(keep, st)});
            return res;
        };
        if (inside) try starts.append(init_arena.allocator(), st);
    }
    if (starts.items.len == 0) {
        res.outcome = .eval_error;
        res.err_msg = "There is no state satisfying the initial state predicate and the state-constraint(s).";
        res.depth = 1;
        return res;
    }

    var step_arena = std.heap.ArenaAllocator.init(pa);
    defer step_arena.deinit();
    var trace_arena = std.heap.ArenaAllocator.init(pa);
    defer trace_arena.deinit();
    var trace: std.ArrayList([]const Value) = .empty;
    var labels: std.ArrayList(u32) = .empty;

    while (res.traces < o.num) {
        if (o.deadline_ns) |d| if (std.Io.Timestamp.now(o.io, .awake).nanoseconds >= d) {
            res.outcome = .timeout;
            return res;
        };
        _ = trace_arena.reset(.retain_capacity);
        const ta = trace_arena.allocator();
        trace = .empty;
        labels = .empty;
        const first = starts.items[rnd.uintLessThan(usize, starts.items.len)];
        try trace.append(ta, try copyState(ta, first));
        try labels.append(ta, 0);
        res.traces += 1;

        var d: u64 = 0;
        while (d < o.depth) : (d += 1) {
            if (d & 255 == 255) if (o.deadline_ns) |dl| if (std.Io.Timestamp.now(o.io, .awake).nanoseconds >= dl) {
                res.outcome = .timeout;
                res.depth = @max(res.depth, trace.items.len);
                return res;
            };
            _ = step_arena.reset(.retain_capacity);
            const sa = step_arena.allocator();
            const cur = trace.items[trace.items.len - 1];
            const level: u32 = @intCast(trace.items.len);
            var col = Collect{ .a = sa };
            const next = try sa.alloc(?Value, nvars);
            @memset(next, null);
            var c = E.Ctx{ .p = p, .a = sa, .cur = cur, .next = next, .trail = trail, .same = same, .level = level, .cov_on = true, .cov_root = root };
            c.act(p.next, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch |e| {
                if (e != error.EvalFailed) return e;
                res.outcome = .eval_error;
                res.err_msg = try keep.dupe(u8, c.err_msg);
                res.err_line = c.err_line;
                return finish(&res, keep, trace.items, labels.items);
            };
            if (col.states.items.len == 0) {
                if (o.check_deadlock) {
                    res.outcome = .deadlock;
                    return finish(&res, keep, trace.items, labels.items);
                }
                break;
            }
            // Only steps inside the model (CONSTRAINT, ACTION_CONSTRAINT) can be
            // taken. As in the full search, the successors outside it are still
            // counted and checked against the invariants.
            var choices: std.ArrayList(usize) = .empty;
            for (col.states.items, 0..) |st, k| {
                var ic = E.Ctx{ .p = p, .a = sa, .cur = st, .next = &.{}, .level = level + 1 };
                const inside = (try inModel(p, &ic, cur, st, &res, keep)) orelse
                    return finish(&res, keep, trace.items, labels.items);
                if (inside) {
                    try choices.append(sa, k);
                    continue;
                }
                res.generated += 1;
                if (try failingInvariant(p, &ic, &res, keep)) |name| {
                    res.outcome = .invariant;
                    res.name = name;
                    try trace.append(ta, try copyState(ta, st));
                    try labels.append(ta, col.labels.items[k]);
                    return finish(&res, keep, trace.items, labels.items);
                } else if (res.outcome == .eval_error) return finish(&res, keep, trace.items, labels.items);
            }
            if (choices.items.len == 0) break;
            const pick = choices.items[rnd.uintLessThan(usize, choices.items.len)];
            const st = col.states.items[pick];
            res.generated += 1;
            try trace.append(ta, try copyState(ta, st));
            try labels.append(ta, col.labels.items[pick]);
            res.depth = @max(res.depth, trace.items.len);
            var ic = E.Ctx{ .p = p, .a = sa, .cur = st, .next = &.{}, .level = level + 1 };
            if (try failingInvariant(p, &ic, &res, keep)) |name| {
                res.outcome = .invariant;
                res.name = name;
                return finish(&res, keep, trace.items, labels.items);
            } else if (res.outcome == .eval_error) return finish(&res, keep, trace.items, labels.items);
        }
        res.depth = @max(res.depth, trace.items.len);
    }
    return res;
}

/// Is `st` inside the model: its CONSTRAINTs, and with `from`, the
/// ACTION_CONSTRAINTs of the step from -> st? null on an evaluation error
/// (recorded in res).
fn inModel(p: *const E.Program, ic: *E.Ctx, from: ?[]const Value, st: []const Value, res: *Result, keep: std.mem.Allocator) !?bool {
    if (from) |cur| if (p.action_constraints.len > 0) {
        const next = try ic.a.alloc(?Value, st.len);
        for (next, st) |*x, v| x.* = v;
        var ac = E.Ctx{ .p = p, .a = ic.a, .cur = cur, .next = next, .level = ic.level };
        for (p.action_constraints) |n| {
            const ok = ac.evalBool(n, null) catch |e| {
                if (e != error.EvalFailed) return e;
                res.outcome = .eval_error;
                res.err_msg = try keep.dupe(u8, ac.err_msg);
                res.err_line = ac.err_line;
                return null;
            };
            if (!ok) return false;
        }
    };
    for (p.constraints) |n| {
        const ok = ic.evalBool(n, null) catch |e| {
            if (e != error.EvalFailed) return e;
            res.outcome = .eval_error;
            res.err_msg = try keep.dupe(u8, ic.err_msg);
            res.err_line = ic.err_line;
            return null;
        };
        if (!ok) return false;
    }
    return true;
}

/// The name of an invariant `ic.cur` violates; on an evaluation error, sets
/// res.outcome to .eval_error and returns null.
fn failingInvariant(p: *const E.Program, ic: *E.Ctx, res: *Result, keep: std.mem.Allocator) !?[]const u8 {
    for (p.invariants, p.invariant_names) |inv, name| {
        const ok = ic.evalBool(inv, null) catch |e| {
            if (e != error.EvalFailed) return e;
            res.outcome = .eval_error;
            res.err_msg = try keep.dupe(u8, ic.err_msg);
            res.err_line = ic.err_line;
            return null;
        };
        if (!ok) return name;
    }
    return null;
}

fn finish(res: *Result, keep: std.mem.Allocator, trace: []const []const Value, labels: []const u32) !Result {
    const tr = try keep.alloc([]const Value, trace.len);
    for (tr, trace) |*d, s| d.* = try copyState(keep, s);
    res.trace = tr;
    res.labels = try keep.dupe(u32, labels);
    res.depth = @max(res.depth, trace.len);
    return res.*;
}
