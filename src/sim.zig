//! Random simulation (`-simulate`): instead of every state, follow random
//! behaviours from random initial states, each up to `depth` steps, checking the
//! invariants and deadlock on the way. Supports multi-worker parallel sampling
//! (`workers > 1`) with deterministic per-worker seeding and progress callbacks.
//! Interpreter only; PROPERTIES are not checked.

const std = @import("std");
const V = @import("value.zig");
const E = @import("eval.zig");
const check = @import("check.zig");
const rt = @import("rt.zig");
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
    max_mem_bytes: ?u64 = null,
    workers: usize = 1,
    progress: ?check.Progress = null,
    guided: bool = false,
};

pub const Outcome = enum { ok, invariant, deadlock, eval_error, timeout, maxmem };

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
    guided: bool = false,
    coverage_buckets: u64 = 0,
    peak_rss_bytes: u64 = 0,
    max_mem_bytes: u64 = 0,
    /// the failing behaviour, and the action label of each step
    trace: ?[]const []const Value = null,
    labels: ?[]const u32 = null,
};

const cov_words = 1024; // 65536 buckets
const max_corpus = 128;

fn quantizeInt(x: i64) u64 {
    if (x >= -2 and x <= 16) return @intCast(x + 3); // exact buckets for -2..16
    if (x < 0) return 20 +% @as(u64, 64 - @clz(@abs(x)));
    return 100 +% @as(u64, 64 - @clz(@abs(x)));
}

fn quantizeLen(n: usize) u64 {
    if (n == 0) return 0;
    if (n == 1) return 1;
    if (n == 2) return 2;
    if (n <= 4) return 3;
    if (n <= 8) return 4;
    return 5;
}

fn quantizeValue(v: Value) u64 {
    return switch (v) {
        .boolean => |b| if (b) 1 else 0,
        .int => |x| quantizeInt(x),
        .str => |id| V.mix(0x101, id),
        .model => |id| V.mix(0x202, id),
        .set => |xs| V.mix(0x303, quantizeLen(xs.len)),
        .seq => |xs| blk: {
            var h = V.mix(0x404, quantizeLen(xs.len));
            if (xs.len > 0) h = V.mix(h, quantizeValue(xs[0]));
            break :blk h;
        },
        .func => |f| blk: {
            var h = V.mix(0x505, quantizeLen(f.keys.len));
            for (f.vals[0..@min(f.vals.len, 4)]) |fv| h = V.mix(h, quantizeValue(fv));
            break :blk h;
        },
    };
}

fn covBucket(st: []const Value, label: u32) u16 {
    var h: u64 = 0x517cc1b727220a95;
    for (st) |v| h = V.mix(h, quantizeValue(v));
    h = V.mix(h, @as(u64, label) *% 0x9e37_79b9_7f4a_7c15);
    return @truncate(h ^ (h >> 16));
}

fn isBucketNew(cov: *const [cov_words]std.atomic.Value(u64), bucket: u16) bool {
    const w = cov[bucket >> 6].load(.monotonic);
    return (w & (@as(u64, 1) << @intCast(bucket & 63))) == 0;
}

fn markBucket(cov: *[cov_words]std.atomic.Value(u64), bucket: u16) bool {
    const mask = @as(u64, 1) << @intCast(bucket & 63);
    const prev = cov[bucket >> 6].fetchOr(mask, .monotonic);
    return (prev & mask) == 0;
}

const CorpusEntry = struct {
    trace: [][]const Value,
    labels: []u32,
    energy: u32,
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
    const out = try a.alloc(Value, st.len);
    for (st, out) |v, *o| o.* = try V.copyTo(a, v);
    return out;
}

const SimWorker = struct {
    p: *const E.Program,
    o: Opts,
    starts: []const []const Value,
    root: ?*@import("ast.zig").Def,
    quota: u64,
    seed: u64,
    stop: *std.atomic.Value(bool),
    total_gen: *std.atomic.Value(u64),
    cov: ?*[cov_words]std.atomic.Value(u64) = null,
    res: Result = .{},
    arena: std.heap.ArenaAllocator = undefined,
    err: ?anyerror = null,

    fn run(w: *SimWorker) void {
        w.exec() catch |e| {
            w.err = e;
            w.stop.store(true, .release);
        };
    }

    fn exec(w: *SimWorker) !void {
        const pa = std.heap.smp_allocator;
        const keep = w.arena.allocator();
        const nvars = w.p.m.variables.len;
        const trail = try pa.alloc(u32, nvars + 1);
        defer pa.free(trail);
        const same = try pa.alloc(bool, nvars);
        defer pa.free(same);
        var step_arena = std.heap.ArenaAllocator.init(pa);
        defer step_arena.deinit();
        var trace_arena = std.heap.ArenaAllocator.init(pa);
        defer trace_arena.deinit();
        var corpus_arena = std.heap.ArenaAllocator.init(pa);
        defer corpus_arena.deinit();
        const ca = corpus_arena.allocator();
        var corpus: std.ArrayList(CorpusEntry) = .empty;

        var prng = std.Random.DefaultPrng.init(w.seed);
        const rnd = prng.random();
        var trace: std.ArrayList([]const Value) = .empty;
        var labels: std.ArrayList(u32) = .empty;

        while (w.res.traces < w.quota) {
            if (w.stop.load(.acquire)) return;
            if (w.o.deadline_ns) |dl| if (std.Io.Timestamp.now(w.o.io, .awake).nanoseconds >= dl) {
                w.res.outcome = .timeout;
                w.stop.store(true, .release);
                return;
            };
            if (rt.overMaxMem(w.o.max_mem_bytes, 0)) {
                w.res.outcome = .maxmem;
                w.res.peak_rss_bytes = rt.currentRssBytes();
                w.res.max_mem_bytes = w.o.max_mem_bytes orelse 0;
                w.stop.store(true, .release);
                return;
            }
            _ = trace_arena.reset(.retain_capacity);
            const ta = trace_arena.allocator();
            trace = .empty;
            labels = .empty;
            if (w.o.guided and corpus.items.len > 0 and rnd.uintLessThan(u8, 100) < 70) {
                var total_e: u64 = 0;
                for (corpus.items) |ce| total_e += ce.energy;
                var target = rnd.uintLessThan(u64, @max(1, total_e));
                var chosen_i: usize = 0;
                for (corpus.items, 0..) |ce, ci| {
                    if (target < ce.energy) {
                        chosen_i = ci;
                        break;
                    }
                    target -= ce.energy;
                }
                if (corpus.items[chosen_i].energy > 1) corpus.items[chosen_i].energy -= 1;
                const ce = corpus.items[chosen_i];
                for (ce.trace) |st| try trace.append(ta, try copyState(ta, st));
                for (ce.labels) |lb| try labels.append(ta, lb);
            } else {
                const first = w.starts[rnd.uintLessThan(usize, w.starts.len)];
                try trace.append(ta, try copyState(ta, first));
                try labels.append(ta, 0);
                if (w.cov) |cb| _ = markBucket(cb, covBucket(first, 0));
            }
            w.res.traces += 1;

            var d: u64 = if (trace.items.len > 0) trace.items.len - 1 else 0;
            while (d < w.o.depth) : (d += 1) {
                if (d & 255 == 255) {
                    if (w.stop.load(.acquire)) {
                        w.res.depth = @max(w.res.depth, trace.items.len);
                        return;
                    }
                    if (w.o.deadline_ns) |dl| if (std.Io.Timestamp.now(w.o.io, .awake).nanoseconds >= dl) {
                        w.res.outcome = .timeout;
                        w.res.depth = @max(w.res.depth, trace.items.len);
                        w.stop.store(true, .release);
                        return;
                    };
                    if (rt.overMaxMem(w.o.max_mem_bytes, 0)) {
                        w.res.outcome = .maxmem;
                        w.res.peak_rss_bytes = rt.currentRssBytes();
                        w.res.max_mem_bytes = w.o.max_mem_bytes orelse 0;
                        w.res.depth = @max(w.res.depth, trace.items.len);
                        w.stop.store(true, .release);
                        return;
                    }
                }
                _ = step_arena.reset(.retain_capacity);
                const sa = step_arena.allocator();
                const cur = trace.items[trace.items.len - 1];
                const level: u32 = @intCast(trace.items.len);
                var col = Collect{ .a = sa };
                const next = try sa.alloc(?Value, nvars);
                @memset(next, null);
                var c = E.Ctx{ .p = w.p, .a = sa, .cur = cur, .next = next, .trail = trail, .same = same, .level = level, .cov_on = true, .cov_root = w.root };
                c.act(w.p.next, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch |e| {
                    if (e != error.EvalFailed) return e;
                    w.res.outcome = .eval_error;
                    w.res.err_msg = try keep.dupe(u8, c.err_msg);
                    w.res.err_line = c.err_line;
                    w.res = try finish(&w.res, keep, trace.items, labels.items);
                    w.stop.store(true, .release);
                    return;
                };
                if (col.states.items.len == 0) {
                    if (w.o.check_deadlock) {
                        w.res.outcome = .deadlock;
                        w.res = try finish(&w.res, keep, trace.items, labels.items);
                        w.stop.store(true, .release);
                        return;
                    }
                    break;
                }
                var choices: std.ArrayList(usize) = .empty;
                for (col.states.items, 0..) |st, k| {
                    var ic = E.Ctx{ .p = w.p, .a = sa, .cur = st, .next = &.{}, .level = level + 1 };
                    const inside = (try inModel(w.p, &ic, cur, st, &w.res, keep)) orelse {
                        w.res = try finish(&w.res, keep, trace.items, labels.items);
                        w.stop.store(true, .release);
                        return;
                    };
                    if (inside) {
                        try choices.append(sa, k);
                        continue;
                    }
                    w.res.generated += 1;
                    if (try failingInvariant(w.p, &ic, &w.res, keep)) |name| {
                        w.res.outcome = .invariant;
                        w.res.name = name;
                        try trace.append(ta, try copyState(ta, st));
                        try labels.append(ta, col.labels.items[k]);
                        w.res = try finish(&w.res, keep, trace.items, labels.items);
                        w.stop.store(true, .release);
                        return;
                    } else if (w.res.outcome == .eval_error) {
                        w.res = try finish(&w.res, keep, trace.items, labels.items);
                        w.stop.store(true, .release);
                        return;
                    }
                }
                if (choices.items.len == 0) break;
                const pick = blk: {
                    if (w.cov) |cb| {
                        var novel: std.ArrayList(usize) = .empty;
                        for (choices.items) |k| {
                            if (isBucketNew(cb, covBucket(col.states.items[k], col.labels.items[k]))) try novel.append(sa, k);
                        }
                        if (novel.items.len > 0) break :blk novel.items[rnd.uintLessThan(usize, novel.items.len)];
                    }
                    break :blk choices.items[rnd.uintLessThan(usize, choices.items.len)];
                };
                const st = col.states.items[pick];
                const lb = col.labels.items[pick];
                w.res.generated += 1;
                try trace.append(ta, try copyState(ta, st));
                try labels.append(ta, lb);
                w.res.depth = @max(w.res.depth, trace.items.len);
                var ic = E.Ctx{ .p = w.p, .a = sa, .cur = st, .next = &.{}, .level = level + 1 };
                if (try failingInvariant(w.p, &ic, &w.res, keep)) |name| {
                    w.res.outcome = .invariant;
                    w.res.name = name;
                    w.res = try finish(&w.res, keep, trace.items, labels.items);
                    w.stop.store(true, .release);
                    return;
                } else if (w.res.outcome == .eval_error) {
                    w.res = try finish(&w.res, keep, trace.items, labels.items);
                    w.stop.store(true, .release);
                    return;
                }
                if (w.cov) |cb| if (markBucket(cb, covBucket(st, lb)) and trace.items.len < w.o.depth) {
                    const ctr = try ca.alloc([]const Value, trace.items.len);
                    for (ctr, trace.items) |*dst, src| dst.* = try copyState(ca, src);
                    const clb = try ca.dupe(u32, labels.items);
                    const entry = CorpusEntry{ .trace = ctr, .labels = clb, .energy = 16 };
                    if (corpus.items.len < max_corpus) {
                        try corpus.append(ca, entry);
                    } else {
                        var min_i: usize = 0;
                        for (corpus.items, 0..) |ce, ci| if (ce.energy < corpus.items[min_i].energy) {
                            min_i = ci;
                        };
                        corpus.items[min_i] = entry;
                    }
                };
            }
            w.res.depth = @max(w.res.depth, trace.items.len);
            if (w.o.progress) |pr| if (w.res.traces & 15 == 0) {
                const g = w.total_gen.fetchAdd(0, .monotonic) + w.res.generated;
                pr.f(pr.ctx, .{ .depth = w.res.depth, .generated = g, .distinct = 0, .queue = 0 });
            };
        }
    }
};

pub fn run(p: *const E.Program, o: Opts, keep: std.mem.Allocator) !Result {
    var res = Result{ .seed = o.seed };
    const pa = std.heap.smp_allocator;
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

    const nthreads: usize = @max(1, @min(o.workers, @as(usize, @intCast(@min(o.num, 64)))));
    var stop = std.atomic.Value(bool).init(false);
    var total_gen = std.atomic.Value(u64).init(res.generated);
    var cov_bitmap: [cov_words]std.atomic.Value(u64) = undefined;
    if (o.guided) {
        for (&cov_bitmap) |*cw| cw.* = std.atomic.Value(u64).init(0);
    }

    const ws = try pa.alloc(SimWorker, nthreads);
    defer pa.free(ws);
    for (ws, 0..) |*w, i| {
        const base = o.num / nthreads;
        const extra: u64 = if (i < o.num % nthreads) 1 else 0;
        var wo = o;
        if (i != 0) wo.progress = null;
        w.* = .{
            .p = p,
            .o = wo,
            .starts = starts.items,
            .root = root,
            .quota = base + extra,
            .seed = if (nthreads == 1) o.seed else V.mix(o.seed, @as(u64, @intCast(i + 1))),
            .stop = &stop,
            .total_gen = &total_gen,
            .cov = if (o.guided) &cov_bitmap else null,
            .arena = std.heap.ArenaAllocator.init(pa),
        };
    }
    defer for (ws) |*w| w.arena.deinit();

    if (nthreads == 1) {
        ws[0].run();
    } else {
        const ts = try pa.alloc(std.Thread, nthreads - 1);
        defer pa.free(ts);
        for (ts, ws[1..]) |*t, *w| t.* = try std.Thread.spawn(.{}, SimWorker.run, .{w});
        ws[0].run();
        for (ts) |t| t.join();
    }

    res.guided = o.guided;
    if (o.guided) {
        var bits: u64 = 0;
        for (&cov_bitmap) |*cw| bits += @popCount(cw.load(.monotonic));
        res.coverage_buckets = bits;
    }

    for (ws) |*w| {
        if (w.err) |e| return e;
        res.generated += w.res.generated;
        res.traces += w.res.traces;
        res.depth = @max(res.depth, w.res.depth);
    }
    // Prefer concrete violations over timeout/maxmem, breaking ties by lowest worker index.
    var winner: ?*const SimWorker = null;
    for (ws) |*w| {
        if (w.res.outcome == .ok) continue;
        const w_bound = w.res.outcome == .timeout or w.res.outcome == .maxmem;
        const prev_bound = if (winner) |pw| (pw.res.outcome == .timeout or pw.res.outcome == .maxmem) else true;
        if (winner == null or (prev_bound and !w_bound)) {
            winner = w;
        }
    }
    if (winner) |w| {
        res.outcome = w.res.outcome;
        res.name = w.res.name;
        res.err_msg = if (w.res.err_msg.len > 0) try keep.dupe(u8, w.res.err_msg) else "";
        res.err_line = w.res.err_line;
        res.peak_rss_bytes = w.res.peak_rss_bytes;
        res.max_mem_bytes = w.res.max_mem_bytes;
        if (w.res.trace) |tr| {
            const out = try keep.alloc([]const Value, tr.len);
            for (out, tr) |*d, s| d.* = try copyState(keep, s);
            res.trace = out;
        }
        if (w.res.labels) |ls| res.labels = try keep.dupe(u32, ls);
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
