//! Breadth-first search, level by level, on all cores.
//!
//! A state is stored as its serialized values; the 64-bit hash of those bytes
//! is its fingerprint (like TLC). Workers expand states into a per-worker
//! scratch arena that is reset after each state, and append new states to
//! their own output buffer, which becomes part of the next frontier.

const std = @import("std");
const V = @import("value.zig");
const Sym = @import("symmetry.zig");
const reduce = @import("reduce.zig");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const L = @import("liveness.zig");
const G = @import("graph.zig");
const rt = @import("rt.zig");
const guard_vm = @import("guard_vm.zig");
const vm = @import("vm.zig");
const Value = V.Value;

pub const Options = struct {
    threads: usize,
    check_deadlock: bool,
    io: std.Io,
    /// give up (outcome .budget) after this many seconds
    budget_s: ?f64 = null,
    /// give up (outcome .budget) as soon as this is set: the compiled checker
    /// that an auto run builds alongside is ready
    give_up: ?*const std.atomic.Value(bool) = null,
    /// temporal properties to check (builds the state graph while searching)
    live: ?*const L.Live = null,
    /// count, per action, the successors generated and the new states found
    coverage: bool = false,
    /// stop (outcome .bound) once this many distinct states are stored
    max_states: ?u64 = null,
    /// stop (outcome .bound) before expanding states deeper than this (initial states: 1)
    max_depth: ?u64 = null,
    /// stop (outcome .bound) at this time (awake clock, ns)
    deadline_ns: ?i96 = null,
    /// stop (outcome .bound, .maxmem) if RSS exceeds this many bytes
    max_mem_bytes: ?u64 = null,
    /// called after each level
    progress: ?Progress = null,
    /// disable the packed-state bytecode VM and force the AST interpreter (TLZ_NO_VM=1)
    no_vm: bool = false,
    /// collect at most 1 shortest counterexample per distinct violated invariant (up to max_violations)
    collect_all: bool = false,
    max_violations: usize = 16,
};

/// The counts so far, for progress reports.
/// The interpreter's share of an auto run is over: its time ran out, or the
/// compiled checker is ready.
pub fn overBudget(opts: Options, t_start: i96) bool {
    if (opts.give_up) |g| if (g.load(.monotonic)) return true;
    const b = opts.budget_s orelse return false;
    return @as(f64, @floatFromInt(nowNs(opts.io) - t_start)) / 1e9 > b;
}

pub const Stats = struct { depth: u64, generated: u64, distinct: u64, queue: u64 };

pub const Progress = struct {
    ctx: *anyopaque,
    f: *const fn (ctx: *anyopaque, st: Stats) void,
};

/// Why a search stopped early (outcome .bound).
pub const Bound = enum { none, maxstates, maxdepth, timeout, maxmem };

fn nowNs(io: std.Io) i96 {
    return std.Io.Timestamp.now(io, .awake).nanoseconds;
}

pub const Outcome = enum { ok, invariant, deadlock, eval_error, budget, property, bound };

/// Coverage of one action label (see eval.labelName).
pub const CovRow = struct { label: u32, generated: u64, distinct: u64 };

pub const Violation = struct {
    name: []const u8,
    trace: ?[]const []const Value = null,
    labels: ?[]const u32 = null,
};

pub const Result = struct {
    outcome: Outcome = .ok,
    generated: u64 = 0,
    distinct: u64 = 0,
    depth: u64 = 0,
    queue_left: u64 = 0,
    bad_state: ?[]const Value = null,
    /// a bound was reached before the way to `bad_state` was found again: there
    /// is no trace, and `bad_state` need not be an initial state
    no_path: bool = false,
    bad_fp: u64 = 0,
    /// States from an initial state to the bad one (invariant/deadlock), if it could be rebuilt.
    trace: ?[]const []const Value = null,
    bad_invariant: []const u8 = "",
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    /// .property: what kind of violation, and where a lasso loops back to
    prop_kind: L.Kind = .leadsto,
    /// index into `trace` of the state the cycle returns to (a lasso)
    back_to: ?usize = null,
    /// the behaviour ends in a state that stutters forever
    stutter: bool = false,
    /// a step of the trace leads to a state with the same view as the next
    /// one, not to that state (see replayLasso)
    jumped: bool = false,
    /// invariant violated by a state outside the model (CONSTRAINT): it was not
    /// stored, so its trace is the parent's plus this state
    bad_out: bool = false,
    bad_parent: u64 = 0,
    /// per action label, with Options.coverage
    cov: []const CovRow = &.{},
    /// the action label of each step of `trace` (index 0, the initial state, is 0)
    trace_labels: ?[]const u32 = null,
    /// .bound: which bound stopped the search
    bound: Bound = .none,
    /// .bound == .maxmem: observed RSS and configured memory ceiling in bytes
    peak_rss_bytes: u64 = 0,
    max_mem_bytes: u64 = 0,
    /// .eval_error: the state being expanded when it happened (0: an initial state)
    err_fp: u64 = 0,
    /// additional distinct invariant violations collected when Options.collect_all is true
    extra_violations: []const Violation = &.{},
};

// ------------------------------------------------------------ visited set

pub const normFp = rt.normFp;
const Visited = rt.Visited;
const Key = rt.Key;
const Won = rt.Won;

// ----------------------------------------------------------------- replay

/// Sink for replaying one step: keeps the first generated state whose
/// fingerprint is `target`. Fingerprints are computed exactly as in Worker.emit.
const Replay = struct {
    target: u64,
    cur_h: []const u64,
    keep: std.mem.Allocator,
    check_con: bool = true,
    found: ?[]Value = null,
    label: u32 = 0,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const r: *Replay = @ptrCast(@alignCast(ctx));
        if (r.found != null) return;
        // Respect CONSTRAINT / ACTION_CONSTRAINT so replay never picks an out-of-model intermediate successor
        if (r.check_con and (c.p.constraints.len > 0 or c.p.action_constraints.len > 0)) {
            const vals = try c.a.alloc(Value, c.next.len);
            for (vals, c.next) |*v, nv| v.* = nv orelse return error.EvalFailed;
            if (!c.init_mode) for (c.p.action_constraints) |an| {
                var ic = E.Ctx{ .p = c.p, .a = c.a, .cur = c.cur, .next = c.next, .level = c.level };
                if (!try ic.evalBool(an, null)) return;
            };
            for (c.p.constraints) |cn| {
                var ic = E.Ctx{ .p = c.p, .a = c.a, .cur = vals, .next = &.{}, .level = c.level };
                if (!try ic.evalBool(cn, null)) return;
            }
        }
        var fp: u64 = fp_seed;
        for (c.next, 0..) |nv, i| {
            const v = nv orelse return error.EvalFailed;
            const h = if (!c.init_mode and c.same[i]) r.cur_h[i] else V.hash(var_seed, v);
            fp = V.mix(fp, h);
        }
        if (reduced(c.p)) {
            const vals = try c.a.alloc(Value, c.next.len);
            for (vals, c.next) |*v, nv| v.* = nv.?;
            var ec: E.Ctx = undefined;
            fp = try reducedFp(c.p, c.a, vals, c.level, &ec, null);
        }
        if (normFp(fp) != r.target) return;
        const out = try r.keep.alloc(Value, c.next.len);
        for (c.next, out) |nv, *v| v.* = try V.copyTo(r.keep, nv.?);
        r.found = out;
        r.label = c.cov_label;
    }
};

/// Rebuilds the states whose (normalised) fingerprints are `fps`: fps[0] must be
/// an initial state and every next one a successor of the previous. Used by the
/// counterexample trace; reusable for any path of fingerprints.
pub fn replay(p: *const E.Program, fps: []const u64, a: std.mem.Allocator) ![]const []const Value {
    return replayL(p, fps, a, null);
}

/// replay, also naming the action of each step (labels[k] for state k).
pub fn replayL(p: *const E.Program, fps: []const u64, a: std.mem.Allocator, labels: ?*[]u32) ![]const []const Value {
    return replayFrom(p, fps, a, labels, null, null, false);
}

pub fn replayLOut(p: *const E.Program, fps: []const u64, a: std.mem.Allocator, labels: ?*[]u32) ![]const []const Value {
    return replayFrom(p, fps, a, labels, null, null, true);
}

/// A lasso's states (see replayL). With a VIEW, the state a step leads to can
/// be another one than the stored state with its view, and then lack the next
/// step: go on from the stored one, and set `jumped`.
/// The same at the end: `loop`, the state the cycle returns to, must be the one
/// the last step leads to, and a state that stutters forever the stored one.
fn replayLasso(p: *const E.Program, visited: *const Visited, fps: []const u64, loop: ?usize, a: std.mem.Allocator, labels: *[]u32, jumped: *bool) ![]const []const Value {
    if (!reduced(p)) return replayFrom(p, fps, a, labels, visited, jumped, false);
    const pa = std.heap.page_allocator;
    const last = fps.len - 1;
    if (loop) |l| {
        const closed = try std.mem.concat(pa, u64, &.{ fps, fps[l .. l + 1] });
        defer pa.free(closed);
        const states = try replayFrom(p, closed, a, labels, visited, jumped, false);
        if (!sameState(states[last + 1], states[l])) jumped.* = true;
        labels.* = labels.*[0..fps.len];
        return states[0..fps.len];
    }
    const states = try replayFrom(p, fps, a, labels, visited, jumped, false);
    const path = try visited.path(pa, fps[last]);
    defer pa.free(path);
    const kept = try replayL(p, path, a, null);
    if (sameState(states[last], kept[kept.len - 1])) return states;
    jumped.* = true;
    const out = try a.dupe([]const Value, states);
    out[last] = kept[kept.len - 1];
    return out;
}

fn sameState(x: []const Value, y: []const Value) bool {
    for (x, y) |a, b| if (!V.eql(a, b)) return false;
    return true;
}

fn replayFrom(p: *const E.Program, fps: []const u64, a: std.mem.Allocator, labels: ?*[]u32, visited: ?*const Visited, jumped: ?*bool, allow_last_out: bool) anyerror![]const []const Value {
    const pa = std.heap.page_allocator;
    const nvars = p.m.variables.len;
    const states = try a.alloc([]const Value, fps.len);
    const labs = try a.alloc(u32, fps.len);
    @memset(labs, 0);
    const root = E.coverageRoot(p);
    var arena = std.heap.ArenaAllocator.init(pa);
    defer arena.deinit();
    const trail = try pa.alloc(u32, nvars + 1);
    defer pa.free(trail);
    const same = try pa.alloc(bool, nvars);
    defer pa.free(same);
    const cur_h = try pa.alloc(u64, nvars);
    defer pa.free(cur_h);
    for (fps, 0..) |fp, k| {
        _ = arena.reset(.retain_capacity);
        const sa = arena.allocator();
        const next = try sa.alloc(?Value, nvars);
        var sink = Replay{ .target = normFp(fp), .cur_h = cur_h, .keep = a, .check_con = !(allow_last_out and k + 1 == fps.len) };
        // an error past the state looked for is not the trace's
        if (k == 0) {
            @memset(next, null);
            var c = E.Ctx{ .p = p, .a = sa, .next = next, .init_mode = true, .trail = trail, .same = same, .level = 1 };
            c.act(p.init, null, null, .{ .ctx = &sink, .emit = Replay.emit }) catch |e| if (sink.found == null) return e;
        } else for (0..2) |attempt| {
            if (attempt == 1) {
                const v = visited orelse break;
                const path = try v.path(pa, fps[k - 1]);
                defer pa.free(path);
                const found = try replayL(p, path, a, null);
                states[k - 1] = found[found.len - 1];
                jumped.?.* = true;
            }
            @memset(next, null);
            const cur = states[k - 1];
            for (cur, cur_h) |v, *h| h.* = V.hash(var_seed, v);
            var c = E.Ctx{ .p = p, .a = sa, .cur = cur, .next = next, .trail = trail, .same = same, .cov_on = true, .cov_root = root, .level = @intCast(k) };
            c.act(p.next, null, null, .{ .ctx = &sink, .emit = Replay.emit }) catch |e| if (sink.found == null) return e;
            if (sink.found != null) break;
        }
        states[k] = sink.found orelse return error.BrokenTrace;
        labs[k] = sink.label;
    }
    if (labels) |l| l.* = labs;
    return states;
}

// ---------------------------------------------------------------- workers

const Shared = struct {
    p: *const E.Program,
    visited: *Visited,
    frontier: []const []const u8,
    cursor: std.atomic.Value(usize) = .init(0),
    stop: std.atomic.Value(bool) = .init(false),
    opts: Options,
    nvars: usize,
    result: *Result,
    live: ?*const L.Live = null,
    /// the [][A]_v violation with the smallest key (see rt.Key)
    act_lock: std.atomic.Value(bool) = .init(false),
    act_viol: ?ActViol = null,
    act_key: u64 = Key.none,
    /// several workers expand this level in key order (see rt.Key)
    keyed: bool = false,
    /// per frontier state (keyed): its fingerprint, and how many successors
    /// its expansion generated
    level_fps: []u64 = &.{},
    gen_at: []u32 = &.{},
    /// the smallest key of an error found so far in this level: a frontier
    /// state past its index cannot give a smaller one
    fail_key: std.atomic.Value(u64) = .init(Key.none),
    /// the workers of a keyed level finish it together (Worker.finishLevel)
    barrier: rt.Barrier = .{},
    /// keyed: the next frontier, which the workers merge from their sorted
    /// states (`lists`, by part), and how many states it has
    next: std.ArrayList([]const u8) = .empty,
    next_fps: std.ArrayList(u64) = .empty,
    /// liveness: fingerprints of all stored states in BFS discovery order (#17)
    order: std.ArrayList(u64) = .empty,
    lists: [][]const rt.KeyedState = &.{},
    next_len: std.atomic.Value(usize) = .init(0),
    /// VIEW / SYMMETRY: states that differ can have one fingerprint. The one
    /// found with the smallest key is kept, as one worker does (Worker.out_keys).
    merges: bool = false,
    /// level of the states being expanded (TLCGet("level"); initial states: 1)
    level: u32 = 0,
    constrained: bool = false,
    cov_on: bool = false,
    cov_root: ?*ast.Def = null,
    /// set by a worker that saw the interpreter's share end (see overBudget)
    budget_hit: std.atomic.Value(bool) = .init(false),
    t_start: i96 = 0,
    /// set by a worker that hit -maxstates, -timeout or -maxmem (a Bound)
    bound_hit: std.atomic.Value(u8) = .init(0),
    last_mem_check_ns: std.atomic.Value(i64) = .init(0),
    /// the visited table grows when half full, at any time: an insert goes
    /// through a gate (each worker's in_insert) that a grower closes
    growing: std.atomic.Value(bool) = .init(false),
    workers: []Worker = &.{},
    /// Compiled linear bytecode for pure state invariants (null -> AST eval fallback).
    inv_bc: []const ?guard_vm.Code = &.{},
    /// persistent worker pool synchronization across BFS levels
    level_barrier: rt.Barrier = .{},
    pool_stop: std.atomic.Value(bool) = .init(false),
    /// collect_all mode state (single-threaded, zero contention)
    collect_all: bool = false,
    max_violations: usize = 16,
    total_invs: usize = 0,
    seen_viol: std.StringHashMapUnmanaged(void) = .empty,
    collected: std.ArrayList(Fail) = .empty,

    /// An error with key `key` was found in the level.
    fn lowerFail(sh: *Shared, key: u64) void {
        var b = sh.fail_key.load(.monotonic);
        while (key < b) b = sh.fail_key.cmpxchgWeak(b, key, .monotonic, .monotonic) orelse break;
    }
};

const ActViol = struct { from: u64, to: u64, act: u32 };

/// An error found while expanding (see rt.Key): the smallest key is reported.
const Fail = struct {
    key: u64,
    /// a stored state's fingerprint: then the key is the key it was found
    /// with, which a keyed level may still lower
    stored: u64 = 0,
    outcome: Outcome,
    name: []const u8 = "",
    bad_fp: u64 = 0,
    bad_parent: u64 = 0,
    outside: bool = false,
    state: ?[]const Value = null,
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    err_fp: u64 = 0,
};

/// Puts the error with the smallest key in `res` and returns where the
/// level ends (none if there was none). Clears the workers' fails.
fn settle(workers: []Worker, res: *Result) Won {
    var best: ?Fail = null;
    var best_key: u64 = Key.none;
    for (workers) |*w| {
        for (w.fails.items) |f| {
            // keyed: finishLevel read the keys of stored states
            const k = f.key;
            if (best == null or k < best_key) {
                best = f;
                best_key = k;
            }
        }
    }
    const f = best orelse return .{};
    // one worker stops expanding a state at an evaluation error, also when an
    // earlier successor was the first to violate an invariant
    var cut = Key.of(Key.index(best_key), Key.max_succ);
    for (workers) |*w| {
        for (w.fails.items) |x| if (x.outcome == .eval_error and x.key >= best_key) {
            cut = @min(cut, x.key);
        };
        w.fails.clearRetainingCapacity();
    }
    res.outcome = f.outcome;
    switch (f.outcome) {
        .eval_error => {
            res.err_msg = f.err_msg;
            res.err_line = f.err_line;
            res.err_fp = f.err_fp;
        },
        else => {
            res.bad_out = f.outside;
            res.bad_parent = f.bad_parent;
            res.bad_invariant = f.name;
            res.bad_fp = f.bad_fp;
            res.bad_state = f.state;
        },
    }
    return .{ .key = best_key, .cut = cut };
}

const fp_seed: u64 = 0x5eed_7a1a;
const var_seed: u64 = 0x7a1a_5eed;

/// VIEW, SYMMETRY, or dead-variable canonicalization: a state's fingerprint is not raw values.
fn reduced(p: *const E.Program) bool {
    return p.view != null or !p.sym.isEmpty() or p.dead_rules.len > 0;
}

const ViewCacheEntry = struct {
    raw: u64 = 0,
    canon: u64 = 0,
};

/// The fingerprint under VIEW / SYMMETRY / dead-variable canonicalization.
fn reducedFp(p: *const E.Program, a: std.mem.Allocator, vals: []const Value, level: u32, err: *E.Ctx, vcache: ?*[1024]ViewCacheEntry) !u64 {
    if (p.view) |vn| {
        err.* = E.Ctx{ .p = p, .a = a, .cur = vals, .next = &.{}, .level = level };
        const k = try err.eval(vn, null);
        if (!p.sym.isEmpty()) {
            const raw_v = V.hash(var_seed, k);
            const raw_tag = if (raw_v == 0) @as(u64, 1) else raw_v;
            if (vcache) |vc| {
                const slot = &vc[@intCast(raw_tag & 1023)];
                if (slot.raw == raw_tag) return slot.canon;
                const canon_fp = try Sym.canonicalValueGroupFp(a, k, p.sym);
                slot.* = .{ .raw = raw_tag, .canon = canon_fp };
                return canon_fp;
            }
            return Sym.canonicalValueGroupFp(a, k, p.sym);
        }
        return V.mix(fp_seed, V.hash(var_seed, k));
    }
    if (!p.sym.isEmpty() and p.dead_rules.len == 0) {
        return Sym.canonicalGroupFp(a, vals, p.sym);
    }
    const s = if (!p.sym.isEmpty()) try Sym.canonicalGroup(a, vals, p.sym) else vals;
    var fp: u64 = fp_seed;
    if (p.dead_rules.len > 0) {
        for (s, 0..) |v, i| {
            var dead = false;
            for (p.dead_rules) |r| {
                if (r.var_idx == i and V.eql(s[r.guard_var], r.guard_val)) {
                    dead = true;
                    break;
                }
            }
            fp = V.mix(fp, if (dead) reduce.deadSentinel(i) else V.hash(var_seed, v));
        }
    } else {
        for (s) |v| fp = V.mix(fp, V.hash(var_seed, v));
    }
    return fp;
}

fn sameNextState(c: *const E.Ctx) bool {
    for (c.cur, c.next, 0..) |cur_v, nv, i| {
        if (c.same[i]) continue;
        if (!V.eql(cur_v, nv.?)) return false;
    }
    return true;
}

/// The bits (fair.len + j) of the property actions (atoms) that hold on the
/// step from c.cur to c.next.
fn atomBits(c: *E.Ctx, lv: *const L.Live) !u64 {
    var bits: u64 = 0;
    for (lv.atoms, 0..) |at, j| {
        const ok = switch (at.kind) {
            .plain => try c.evalBool(at.a, at.env),
            .angle => try c.evalBool(at.a, at.env) and !try subUnchanged(c, at.sub.?, at.env),
            .square => try subUnchanged(c, at.sub.?, at.env) or try c.evalBool(at.a, at.env),
        };
        if (ok) bits |= @as(u64, 1) << @intCast(lv.fair.len + j);
    }
    return bits;
}

/// v' = v for a subscript that is not all the variables.
fn subUnchanged(c: *E.Ctx, sub: *ast.Node, env: E.Env) !bool {
    const before = try c.eval(sub, env);
    const saved = c.primed;
    c.primed = true;
    defer c.primed = saved;
    return V.eql(before, try c.eval(sub, env));
}

/// Sink for one fairness action enumerated from the state being expanded:
/// <<A>>_v steps mark their edge and make A enabled.
const FairSink = struct {
    w: *Worker,
    f: *const L.Fair,
    bit: u64,
    enabled: *u64,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const fs: *FairSink = @ptrCast(@alignCast(ctx));
        const w = fs.w;
        var fp: u64 = fp_seed;
        var partial = false;
        for (c.next, 0..) |nv, i| {
            const v = nv orelse {
                partial = true;
                continue;
            };
            const h = if (c.same[i]) w.cur_h[i] else V.hash(var_seed, v);
            fp = V.mix(fp, h);
        }
        // WF_x(A) where A assigns only some variables: the others may take any
        // value, so the A-steps are the Next steps that agree on the assigned ones.
        if (partial) {
            // the successors' variable hashes are needed: search again keeping them
            if (!w.keep_h) return error.NeedVarHashes;
            return fs.emitPartial(c);
        }
        if (reduced(c.p)) {
            const vals = try c.a.alloc(Value, c.next.len);
            for (vals, c.next) |*v, nv| v.* = nv.?;
            var ec: E.Ctx = undefined;
            fp = try w.reduce(fp, vals, c.a, c.level, &ec);
        }
        fp = normFp(fp);
        if (fs.f.all_vars) {
            if (sameNextState(c)) return;
        } else if (try subUnchanged(c, fs.f.sub, fs.f.env)) return;
        fs.enabled.* |= fs.bit;
        // binary search among the sorted Next successors
        var lo: usize = 0;
        var hi: usize = w.succ.items.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            const x = w.succ.items[mid];
            if (x == fp) {
                w.masks.items[mid] |= fs.bit;
                return;
            }
            if (x < fp) lo = mid + 1 else hi = mid;
        }
    }

    fn emitPartial(fs: *FairSink, c: *E.Ctx) !void {
        const w = fs.w;
        const nv = c.next.len;
        // <<A>>_v: as in TLC, v must read only variables that A assigns
        if (fs.f.all_vars) {
            c.err_msg = std.fmt.allocPrint(c.a, "fairness action does not assign every variable of its subscript", .{}) catch "";
            return error.EvalFailed;
        }
        if (try subUnchanged(c, fs.f.sub, fs.f.env)) return;
        fs.enabled.* |= fs.bit;
        for (w.succ.items, w.succ_hidx.items, 0..) |_, hi, j| {
            const hs = w.succ_h.items[hi * nv ..][0..nv];
            const match = for (c.next, 0..) |nx, i| {
                const v = nx orelse continue;
                const h = if (c.same[i]) w.cur_h[i] else V.hash(var_seed, v);
                if (h != hs[i]) break false;
            } else true;
            if (match) w.masks.items[j] |= fs.bit;
        }
    }
};

const Worker = struct {
    sh: *Shared,
    cur_h: []u64 = &.{}, // per-variable hashes of the state being expanded
    cur_fp: u64 = 0, // its fingerprint (0 while generating initial states)
    trail: []u32 = &.{},
    same: []bool = &.{},
    arena: std.heap.ArenaAllocator,
    out: std.ArrayList(u8) = .empty, // next-level states: u32 length + bytes
    offsets: std.ArrayList(usize) = .empty,
    tmp: std.ArrayList(u8) = .empty,
    generated: u64 = 0,
    successors: u64 = 0, // for the current state (deadlock check)
    err: ?anyerror = null,
    // liveness graph: the states expanded, with their edges
    rec: G.Records = .{},
    succ: std.ArrayList(u64) = .empty,
    /// per successor (in emission order) the hash of each variable, and per
    /// distinct successor in `succ` (after sorting) its index into it
    succ_h: std.ArrayList(u64) = .empty,
    /// per successor (as succ): the edge bits of the property's actions
    succ_bits: std.ArrayList(u64) = .empty,
    /// the edge bits of the steps that leave the model (CONSTRAINT): such a
    /// step is not in the graph, but still makes its action enabled
    out_bits: u64 = 0,
    /// VIEW / SYMMETRY: the reduced fingerprint of each state seen, by its
    /// plain fingerprint (a state is reached, expanded and fairness-stepped
    /// to many times; its smallest image under the group costs |group| copies)
    rcache: std.AutoHashMapUnmanaged(u64, u64) = .empty,
    /// Direct-mapped cache from raw VIEW hash -> canonical SYMMETRY fingerprint.
    vcache: [1024]ViewCacheEntry = @splat(.{}),

    succ_hidx: std.ArrayList(u32) = .empty,
    /// fill succ_h: there are fairness conditions
    keep_h: bool = false,
    masks: std.ArrayList(u64) = .empty,
    pbits: []u64 = &.{},
    cov: std.AutoHashMapUnmanaged(u32, [2]u64) = .empty,
    cur_label: u32 = 0,
    /// states of the current level expanded by this worker
    expanded: u64 = 0,
    /// index in the frontier of the state being expanded
    cur_idx: usize = 0,
    /// errors found (see Fail); the expansion's error is already among them
    fails: std.ArrayList(Fail) = .empty,
    eval_failed: bool = false,
    /// keyed: the fingerprint of each state in `out`, then the states with
    /// their keys, sorted (see finishLevel)
    out_fps: std.ArrayList(u64) = .empty,
    /// keyed, with Shared.merges: the key each state in `out` was found with
    out_keys: std.ArrayList(u64) = .empty,
    /// keyed, with -coverage: the successors generated in this level and the
    /// states found (see covLevel)
    cov_gen: std.ArrayList(CovRun) = .empty,
    cov_new: std.ArrayList(CovNew) = .empty,
    sorted: std.ArrayList(rt.KeyedState) = .empty,
    /// this worker's share of the table in fixLevel
    part: usize = 0,
    /// the rest of a chunk left when the visited table filled up
    in_insert: std.atomic.Value(bool) align(64) = .init(false),

    /// The key of the successor just generated.
    inline fn emitKey(w: *const Worker) u64 {
        return Key.of(w.cur_idx, w.successors -| 1);
    }

    fn reduce(w: *Worker, raw: u64, vals: []const Value, a: std.mem.Allocator, level: u32, ec: *E.Ctx) !u64 {
        const alloc = std.heap.smp_allocator;
        if (w.rcache.count() >= 65536) w.rcache.clearRetainingCapacity();
        const g = try w.rcache.getOrPut(alloc, raw);
        if (g.found_existing) return g.value_ptr.*;
        const fp = reducedFp(w.sh.p, a, vals, level, ec, &w.vcache) catch |e| {
            _ = w.rcache.remove(raw);
            return e;
        };
        g.value_ptr.* = fp;
        return fp;
    }

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const w: *Worker = @ptrCast(@alignCast(ctx));
        w.generated += 1;
        w.successors += 1;
        const vals = try c.a.alloc(Value, c.next.len);
        var fp: u64 = fp_seed;
        for (c.next, vals, 0..) |nv, *v, i| {
            v.* = nv orelse {
                c.err_msg = std.fmt.allocPrint(c.a, "successor state does not assign variable '{s}'", .{c.p.var_names[i]}) catch "";
                return error.EvalFailed;
            };
            const h = if (!c.init_mode and c.same[i]) w.cur_h[i] else V.hash(var_seed, v.*);
            fp = V.mix(fp, h);
            if (w.keep_h and !c.init_mode) try w.succ_h.append(std.heap.page_allocator, h);
        }
        var bits: u64 = 0;
        if (reduced(c.p)) {
            var ec: E.Ctx = undefined;
            fp = w.reduce(fp, vals, c.a, w.sh.level + 1, &ec) catch |e| {
                if (e == error.EvalFailed) w.failEvalAt(&ec, w.emitKey(), 0);
                return e;
            };
        }
        if (w.sh.live) |lv| if (!c.init_mode) {
            if (lv.acts.len > 0) try w.checkActs(c, lv, fp);
            if (lv.atoms.len > 0) bits = try atomBits(c, lv);
        };
        if (w.sh.cov_on) try w.covGenerated(if (c.init_mode) E.init_label else c.cov_label);
        if (w.sh.constrained and !try w.inModel(c, vals)) {
            // not stored and so never expanded, nor a step of the graph;
            // invariants are still checked on it
            w.out_bits |= bits;
            if (w.keep_h and !c.init_mode) w.succ_h.items.len -= vals.len;
            _ = try w.checkInv(vals, fp, c.a, true);
            return;
        }
        if (w.sh.live) |lv| if (lv.graph and !c.init_mode) {
            try w.succ.append(std.heap.page_allocator, normFp(fp));
            if (lv.atoms.len > 0) try w.succ_bits.append(std.heap.page_allocator, bits);
        };
        try w.admit(vals, fp, c.a);
    }

    /// `count` successors of one label in a row, the first with key `key`.
    const CovRun = struct { key: u64, label: u32, count: u32 };
    /// A state found with key `key`, perhaps not the smallest one for it.
    const CovNew = struct { key: u64, fp: u64, label: u32 };

    fn covAdd(w: *Worker, label: u32, which: usize, count: u64) !void {
        const g = try w.cov.getOrPut(std.heap.page_allocator, label);
        if (!g.found_existing) g.value_ptr.* = .{ 0, 0 };
        g.value_ptr[which] += count;
    }

    fn covGenerated(w: *Worker, label: u32) !void {
        w.cur_label = label;
        if (!w.sh.keyed) return w.covAdd(label, 0, 1);
        const key = w.emitKey();
        if (w.cov_gen.items.len > 0) {
            const r = &w.cov_gen.items[w.cov_gen.items.len - 1];
            if (r.label == label and r.key + r.count == key) {
                r.count += 1;
                return;
            }
        }
        try w.cov_gen.append(std.heap.page_allocator, .{ .key = key, .label = label, .count = 1 });
    }

    fn covFound(w: *Worker, fp: u64) !void {
        if (!w.sh.keyed) return w.covAdd(w.cur_label, 1, 1);
        try w.cov_new.append(std.heap.page_allocator, .{ .key = w.emitKey(), .fp = fp, .label = w.cur_label });
    }

    /// Counts what a keyed level did up to the successor with key `cut`.
    fn covLevel(w: *Worker, cut: u64) !void {
        for (w.cov_gen.items) |r| if (r.key <= cut) try w.covAdd(r.label, 0, @min(r.count, cut - r.key +| 1));
        for (w.cov_new.items) |x| if (x.key <= cut) try w.covAdd(x.label, 1, 1);
        w.cov_gen.clearRetainingCapacity();
        w.cov_new.clearRetainingCapacity();
    }

    /// How many states this worker stored in the level just done.
    fn nStored(w: *const Worker) usize {
        return if (w.sh.keyed) w.sorted.items.len else w.offsets.items.len;
    }

    /// CONSTRAINT / ACTION_CONSTRAINT: is the successor just generated in the
    /// model? Counted as generated either way, as TLC does.
    fn inModel(w: *Worker, c: *E.Ctx, vals: []const Value) !bool {
        const sh = w.sh;
        if (!c.init_mode) for (sh.p.action_constraints) |n| {
            const ok = c.evalBool(n, null) catch |e| {
                w.failEvalAt(c, w.emitKey(), 0);
                return e;
            };
            if (!ok) return false;
        };
        if (sh.p.constraints.len > 0) {
            var ic = E.Ctx{ .p = sh.p, .a = c.a, .cur = vals, .next = &.{}, .level = sh.level + 1 };
            for (sh.p.constraints) |n| {
                const ok = ic.evalBool(n, null) catch |e| {
                    w.failEvalAt(&ic, w.emitKey(), 0);
                    return e;
                };
                if (!ok) return false;
            }
        }
        return true;
    }

    /// [][A]_v properties: every step must satisfy A or leave v alone.
    fn checkActs(w: *Worker, c: *E.Ctx, lv: *const L.Live, fp: u64) !void {
        for (lv.acts, 0..) |ap, k| {
            if (ap.all_vars) {
                if (sameNextState(c)) continue;
            } else if (try subUnchanged(c, ap.sub, ap.env)) continue;
            if (try c.evalBool(ap.a, ap.env)) continue;
            const key = w.emitKey();
            const sh = w.sh;
            while (sh.act_lock.swap(true, .acquire)) std.atomic.spinLoopHint();
            defer sh.act_lock.store(false, .release);
            if (key < sh.act_key) {
                sh.act_key = key;
                sh.act_viol = .{ .from = w.cur_fp, .to = normFp(fp), .act = @intCast(k) };
            }
        }
    }

    /// Keeps a complete state if its fingerprint is new, or (Shared.merges)
    /// if it was found with a smaller key than the one with its fingerprint.
    fn admit(w: *Worker, vals: []const Value, fp: u64, scratch: std.mem.Allocator) !void {
        const found = try w.insert(fp);
        if (found == .old) return;
        if (w.sh.cov_on) try w.covFound(fp);
        if (found == .lowered and !w.sh.merges) return;
        w.tmp.clearRetainingCapacity();
        for (vals) |v| try V.serialize(&w.tmp, std.heap.page_allocator, v);
        if (try w.checkInv(vals, fp, scratch, false)) return;
        try w.offsets.append(std.heap.page_allocator, w.out.items.len);
        try w.out.appendSlice(std.heap.page_allocator, w.tmp.items);
        if (w.sh.keyed or (w.sh.live != null and w.sh.live.?.graph)) {
            try w.out_fps.append(std.heap.page_allocator, normFp(fp));
            if (w.sh.keyed and w.sh.merges) try w.out_keys.append(std.heap.page_allocator, w.emitKey());
        }
    }

    /// The invariants (and the state predicates of PROPERTIES that are
    /// invariants) on a state; TRUE, with the failure recorded, if one is
    /// violated or, on a state stored in a keyed level, cannot be evaluated.
    fn checkInv(w: *Worker, vals: []const Value, fp: u64, scratch: std.mem.Allocator, out: bool) !bool {
        var ic = E.Ctx{ .p = w.sh.p, .a = scratch, .cur = vals, .next = &.{}, .level = w.sh.level + 1 };
        // a stored state's errors have the key it was found with, which may still go down
        const stored: u64 = if (out) 0 else normFp(fp);
        for (w.sh.p.invariants, w.sh.p.invariant_names, 0..) |inv, name, ii| {
            if (w.sh.collect_all and w.sh.seen_viol.contains(name)) continue;
            const ok = if (ii < w.sh.inv_bc.len and w.sh.inv_bc[ii] != null)
                guard_vm.evalBool(w.sh.inv_bc[ii].?, vals) orelse (ic.evalBool(inv, null) catch |e| {
                    return w.invFailed(&ic, stored, e);
                })
            else
                ic.evalBool(inv, null) catch |e| {
                    return w.invFailed(&ic, stored, e);
                };
            if (!ok) {
                if (w.sh.collect_all) {
                    if (try w.recordCollected(vals, name, fp, out)) return true;
                    continue;
                }
                w.fail(.invariant, vals, name, fp, out, w.emitKey(), stored);
                return true;
            }
        }
        if (w.sh.live) |lv| for (lv.invs) |pi| {
            const pr = lv.props[pi];
            if (w.sh.collect_all and w.sh.seen_viol.contains(pr.name)) continue;
            const pd = lv.preds[pr.p];
            const ok = ic.evalBool(pd.node, pd.env) catch |e| {
                return w.invFailed(&ic, stored, e);
            };
            if (!ok) {
                if (w.sh.collect_all) {
                    if (try w.recordCollected(vals, pr.name, fp, out)) return true;
                    continue;
                }
                w.fail(.invariant, vals, pr.name, fp, out, w.emitKey(), stored);
                return true;
            }
        };
        return false;
    }

    fn recordCollected(w: *Worker, vals: []const Value, name: []const u8, fp: u64, out: bool) !bool {
        const pa = std.heap.page_allocator;
        try w.sh.seen_viol.put(pa, name, {});
        const copy: ?[]Value = blk: {
            const c = pa.alloc(Value, vals.len) catch break :blk null;
            for (vals, c) |v, *o| o.* = V.copyTo(pa, v) catch break :blk null;
            break :blk c;
        };
        try w.sh.collected.append(pa, .{
            .key = w.emitKey(),
            .outcome = .invariant,
            .name = name,
            .bad_fp = fp,
            .bad_parent = w.cur_fp,
            .outside = out,
            .state = copy,
        });
        if (w.sh.collected.items.len >= w.sh.max_violations or w.sh.collected.items.len >= w.sh.total_invs) {
            w.fail(.invariant, vals, name, fp, out, w.emitKey(), if (out) 0 else normFp(fp));
            return true;
        }
        return false;
    }

    fn invFailed(w: *Worker, ic: *const E.Ctx, stored_fp: u64, e: anyerror) !bool {
        w.failEvalAt(ic, w.emitKey(), stored_fp);
        if (!w.sh.keyed or stored_fp == 0 or e != error.EvalFailed) return e;
        // the error may turn out to be another state's successor: go on with
        // this one (settle finds where one worker stops)
        w.eval_failed = false;
        return true;
    }

    /// An error with key `key`; `stored`: the fingerprint of the stored state
    /// it is about (its key may still go down), or 0.
    fn fail(w: *Worker, what: Outcome, vals: []const Value, name: []const u8, fp: u64, outside: bool, key: u64, stored: u64) void {
        const alloc = std.heap.smp_allocator;
        const copy: ?[]Value = blk: {
            const out = alloc.alloc(Value, vals.len) catch break :blk null;
            for (vals, out) |v, *o| o.* = V.copyTo(alloc, v) catch break :blk null;
            break :blk out;
        };
        w.addFail(.{ .key = key, .stored = stored, .outcome = what, .name = name, .bad_fp = normFp(fp), .bad_parent = w.cur_fp, .outside = outside, .state = copy });
    }

    fn failEvalAt(w: *Worker, c: *const E.Ctx, key: u64, stored: u64) void {
        w.eval_failed = true;
        w.addFail(.{
            .key = key,
            .stored = stored,
            .outcome = .eval_error,
            .err_msg = std.heap.page_allocator.dupe(u8, c.err_msg) catch "",
            .err_line = c.err_line,
            .err_fp = w.cur_fp,
        });
    }

    fn addFail(w: *Worker, f: Fail) void {
        const sh = w.sh;
        w.fails.append(std.heap.page_allocator, f) catch {
            w.err = error.OutOfMemory;
            sh.stop.store(true, .release);
            return;
        };
        // an error of a state that may yet give way to another one with its
        // fingerprint waits for the end of the level (sortKeys)
        if (!(sh.keyed and sh.merges and f.stored != 0)) sh.lowerFail(f.key);
        // one worker: the first error is the one with the smallest key
        if (!sh.keyed) sh.stop.store(true, .release);
    }

    fn expand(w: *Worker, bytes: []const u8) !void {
        w.successors = 0;
        w.eval_failed = false;
        defer if (w.sh.keyed) {
            w.sh.gen_at[w.cur_idx] = @intCast(@min(w.successors, std.math.maxInt(u32)));
        };
        w.succ.clearRetainingCapacity();
        w.succ_bits.clearRetainingCapacity();
        w.out_bits = 0;
        w.succ_h.clearRetainingCapacity();
        _ = w.arena.reset(.retain_capacity);
        const a = w.arena.allocator();
        const sh = w.sh;
        const cur = try a.alloc(Value, sh.nvars);
        var rd = V.Reader{ .b = bytes };
        for (cur) |*v| v.* = try rd.read(a);
        var cfp: u64 = fp_seed;
        for (cur, w.cur_h) |v, *h| {
            h.* = V.hash(var_seed, v);
            cfp = V.mix(cfp, h.*);
        }
        if (reduced(sh.p)) {
            var ec: E.Ctx = undefined;
            cfp = w.reduce(cfp, cur, a, sh.level, &ec) catch |e| {
                if (e == error.EvalFailed) w.failEvalAt(&ec, Key.of(w.cur_idx, 0), 0);
                return e;
            };
        }
        w.cur_fp = normFp(cfp);
        if (sh.keyed) sh.level_fps[w.cur_idx] = w.cur_fp;
        const next = try a.alloc(?Value, sh.nvars);
        @memset(next, null);
        var c = E.Ctx{ .p = sh.p, .a = a, .cur = cur, .next = next, .trail = w.trail, .same = w.same, .level = sh.level, .cov_on = sh.cov_on, .cov_root = sh.cov_root };
        c.act(sh.p.next, null, null, .{ .ctx = w, .emit = emit }) catch |e| {
            if (!w.eval_failed) w.failEvalAt(&c, Key.of(w.cur_idx, w.successors), 0);
            return e;
        };
        if (sh.opts.check_deadlock and w.successors == 0) w.fail(.deadlock, cur, "", w.cur_fp, false, Key.of(w.cur_idx, Key.deadlock), 0);
        if (sh.live) |lv| if (lv.graph) w.record(&c, cur, lv) catch |e| {
            if (e != error.NeedVarHashes) w.failEvalAt(&c, Key.of(w.cur_idx, Key.after), 0);
            return e;
        };
    }

    /// Liveness: for the state just expanded, its successors, the fairness
    /// actions that step along each edge or are enabled, and its predicates.
    fn record(w: *Worker, c: *E.Ctx, cur: []const Value, lv: *const L.Live) !void {
        const pg = std.heap.page_allocator;
        const items = w.succ.items;
        var n: usize = 0;
        // atom bits by successor, merged as the successors are sorted and deduped
        var abits: []u64 = &.{};
        if (lv.atoms.len > 0) {
            const idx = try c.a.alloc(u32, items.len);
            for (idx, 0..) |*x, i| x.* = @intCast(i);
            std.mem.sort(u32, idx, items, struct {
                fn lt(fps: []const u64, a: u32, b: u32) bool {
                    return fps[a] < fps[b];
                }
            }.lt);
            const sorted = try c.a.alloc(u64, items.len);
            const sbits = try c.a.alloc(u64, items.len);
            for (idx, sorted, sbits) |k, *x, *b| {
                x.* = items[k];
                b.* = w.succ_bits.items[k];
            }
            abits = try c.a.alloc(u64, items.len);
            if (w.keep_h) try w.succ_hidx.resize(pg, items.len);
            for (sorted, sbits, idx) |x, b, k| {
                if (x == w.cur_fp) continue;
                if (n > 0 and items[n - 1] == x) {
                    abits[n - 1] |= b;
                    continue;
                }
                items[n] = x;
                abits[n] = b;
                if (w.keep_h) w.succ_hidx.items[n] = k;
                n += 1;
            }
            if (w.keep_h) w.succ_hidx.items.len = n;
        } else if (w.keep_h) {
            // keep, for each distinct successor, where its variable hashes are
            try w.succ_hidx.resize(pg, items.len);
            for (w.succ_hidx.items, 0..) |*x, i| x.* = @intCast(i);
            std.mem.sort(u32, w.succ_hidx.items, items, struct {
                fn lt(fps: []const u64, a: u32, b: u32) bool {
                    return fps[a] < fps[b];
                }
            }.lt);
            const sorted = try c.a.alloc(u64, items.len);
            for (w.succ_hidx.items, sorted) |k, *x| x.* = items[k];
            for (sorted, w.succ_hidx.items) |x, k| {
                if (x == w.cur_fp) continue;
                if (n > 0 and items[n - 1] == x) continue;
                items[n] = x;
                w.succ_hidx.items[n] = k;
                n += 1;
            }
            w.succ_hidx.items.len = n;
        } else {
            std.mem.sort(u64, items, {}, std.sort.asc(u64));
            for (items) |x| {
                if (x == w.cur_fp) continue;
                if (n > 0 and items[n - 1] == x) continue;
                items[n] = x;
                n += 1;
            }
        }
        w.succ.items.len = n;
        try w.masks.resize(pg, n);
        @memset(w.masks.items, 0);
        var enabled: u64 = 0;
        for (lv.fair, 0..) |f, k| {
            @memset(c.next, null);
            c.trail_len = 0;
            const bit = @as(u64, 1) << @intCast(k);
            var fs = FairSink{ .w = w, .f = &f, .bit = bit, .enabled = &enabled };
            c.unassigned = false;
            c.act(f.a, f.env, null, .{ .ctx = &fs, .emit = FairSink.emit }) catch |e| {
                // WF/SF inside a property, over an action that cannot be
                // enumerated (a substituted expression primed before its
                // variables are assigned): enabled when a successor is an A step
                const j = f.step_atom orelse return e;
                if (e != error.EvalFailed or !c.unassigned) return e;
                c.unassigned = false;
                const abit = @as(u64, 1) << @intCast(lv.fair.len + j);
                enabled &= ~bit;
                var any = w.out_bits;
                for (abits[0..n]) |b| any |= b;
                if (any & abit != 0) enabled |= bit;
            };
        }
        if (abits.len > 0) for (w.masks.items[0..n], abits[0..n]) |*m, b| {
            m.* |= b;
        };
        if (lv.stutter) {
            // a behaviour may stutter here forever: the edge to itself, with the
            // property actions evaluated on the step (no fairness action steps)
            for (c.next, cur) |*nx, v| nx.* = v;
            const b = if (lv.atoms.len > 0) try atomBits(c, lv) else 0;
            @memset(c.next, null);
            try w.succ.append(pg, w.cur_fp);
            try w.masks.append(pg, b);
            n += 1;
        }
        @memset(w.pbits, 0);
        var ic = E.Ctx{ .p = w.sh.p, .a = c.a, .cur = cur, .next = &.{} };
        for (lv.preds, 0..) |pr, i| {
            if (try ic.evalBool(pr.node, pr.env)) w.pbits[i / 64] |= @as(u64, 1) << @intCast(i % 64);
        }
        try w.rec.add(w.cur_fp, enabled, w.pbits, w.succ.items, w.masks.items);
    }

    /// -maxstates / -timeout / -maxmem, checked once per chunk of states.
    fn overBound(w: *Worker) ?Bound {
        const o = w.sh.opts;
        if (o.max_states) |m| if (w.sh.visited.count.load(.monotonic) >= m) return .maxstates;
        if (o.deadline_ns) |d| if (nowNs(o.io) >= d) return .timeout;
        if (o.max_mem_bytes) |mm| {
            const now_i64: i64 = @truncate(nowNs(o.io));
            const prev = w.sh.last_mem_check_ns.load(.monotonic);
            if (now_i64 - prev >= 50_000_000 and w.sh.last_mem_check_ns.cmpxchgWeak(prev, now_i64, .monotonic, .monotonic) == null) {
                if (rt.overMaxMem(mm, 0)) return .maxmem;
            }
        }
        return null;
    }

    fn run(w: *Worker) void {
        w.expandAll();
        if (w.sh.keyed) w.finishLevel();
    }

    fn poolLoop(w: *Worker) void {
        defer E.deinitThreadScratch();
        const sh = w.sh;
        const n = sh.workers.len;
        while (true) {
            sh.level_barrier.wait(sh.opts.io, n);
            if (sh.pool_stop.load(.acquire)) return;
            w.run();
            sh.level_barrier.wait(sh.opts.io, n);
        }
    }

    fn deinit(w: *Worker) void {
        const pa = std.heap.page_allocator;
        w.arena.deinit();
        w.out.deinit(pa);
        w.offsets.deinit(pa);
        w.tmp.deinit(pa);
        w.succ.deinit(pa);
        w.succ_h.deinit(pa);
        w.succ_hidx.deinit(pa);
        w.masks.deinit(pa);
        w.rcache.deinit(std.heap.smp_allocator);
        w.cov.deinit(pa);
        w.fails.deinit(pa);
        w.out_fps.deinit(pa);
        w.out_keys.deinit(pa);
        w.cov_gen.deinit(pa);
        w.cov_new.deinit(pa);
        w.sorted.deinit(pa);
        w.rec.deinit();
        pa.free(w.cur_h);
        pa.free(w.trail);
        pa.free(w.same);
        pa.free(w.pbits);
    }

    /// Keyed: once every worker has expanded its states, the keys of the states
    /// this worker stored (and of its errors about them), sorted, then, once
    /// every key is read, the parents of its share of the table and its part
    /// of the next frontier.
    fn finishLevel(w: *Worker) void {
        const sh = w.sh;
        const n = sh.workers.len;
        _ = sh.next_len.fetchAdd(w.out_fps.items.len, .monotonic);
        sh.barrier.wait(sh.opts.io, n);
        w.sortKeys() catch |e| w.failed(e);
        sh.lists[w.part] = w.sorted.items;
        const want_fps = sh.live != null and sh.live.?.graph;
        if (w.part == 0) {
            const nl = sh.next_len.load(.monotonic);
            sh.next.resize(std.heap.page_allocator, nl) catch |e| w.failed(e);
            if (want_fps) sh.next_fps.resize(std.heap.page_allocator, nl) catch |e| w.failed(e);
        }
        sh.barrier.wait(sh.opts.io, n);
        sh.visited.fixLevel(sh.level_fps, w.part, n);
        // a level that ends the search is not merged
        if (sh.stop.load(.acquire) or sh.fail_key.load(.acquire) != Key.none) return;
        rt.mergePart(sh.lists, sh.frontier.len, w.part, n, sh.next.items, if (want_fps) sh.next_fps.items else &.{}) catch |e| w.failed(e);
        if (sh.cov_on) w.covLevel(Key.none) catch |e| w.failed(e);
    }

    fn failed(w: *Worker, e: anyerror) void {
        w.err = e;
        w.sh.stop.store(true, .release);
    }

    fn sortKeys(w: *Worker) !void {
        const v = w.sh.visited;
        var kept: usize = 0;
        for (w.fails.items) |f| {
            var x = f;
            if (f.stored != 0) {
                x.key = v.keyOf(f.stored);
                x.stored = 0;
                // the state kept is another one with this fingerprint
                if (w.sh.merges and x.key != f.key) continue;
                // the state it was found from is the one its final key names
                x.bad_parent = w.sh.level_fps[Key.index(x.key)];
                x.err_fp = x.bad_parent;
                w.sh.lowerFail(x.key);
            }
            w.fails.items[kept] = x;
            kept += 1;
        }
        w.fails.items.len = kept;
        kept = 0;
        for (w.cov_new.items) |x| if (v.keyOf(x.fp) == x.key) {
            w.cov_new.items[kept] = x;
            kept += 1;
        };
        w.cov_new.items.len = kept;
        w.sorted.clearRetainingCapacity();
        try w.sorted.ensureTotalCapacity(std.heap.page_allocator, w.out_fps.items.len);
        for (w.out_fps.items, 0..) |fp, i| {
            const key = v.keyOf(fp);
            if (w.sh.merges and key != w.out_keys.items[i]) continue;
            const end = if (i + 1 < w.offsets.items.len) w.offsets.items[i + 1] else w.out.items.len;
            w.sorted.appendAssumeCapacity(.{ .key = key, .bytes = w.out.items[w.offsets.items[i]..end], .fp = fp });
        }
        _ = w.sh.next_len.fetchSub(w.out_fps.items.len - w.sorted.items.len, .monotonic);
        std.sort.pdq(rt.KeyedState, w.sorted.items, {}, rt.KeyedState.lessThan);
    }

    fn expandAll(w: *Worker) void {
        const sh = w.sh;
        const chunk: usize = @max(1, @min(256, sh.frontier.len / (sh.opts.threads * 8) + 1));
        while (!sh.stop.load(.acquire)) {
            const start = sh.cursor.fetchAdd(chunk, .monotonic);
            if (start >= sh.frontier.len) break;
            // keyed: past the index of an error found, nothing smaller can come
            if (start > Key.index(sh.fail_key.load(.monotonic))) break;
            if (overBudget(sh.opts, sh.t_start)) {
                sh.budget_hit.store(true, .monotonic);
                sh.stop.store(true, .release);
                return;
            }
            if (sh.opts.max_states != null or sh.opts.deadline_ns != null or sh.opts.max_mem_bytes != null) if (w.overBound()) |b| {
                _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(b), .monotonic, .monotonic);
                sh.stop.store(true, .release);
                return;
            };
            const end = @min(start + chunk, sh.frontier.len);
            for (sh.frontier[start..end], start..) |s, idx| {
                if (idx > Key.index(sh.fail_key.load(.monotonic))) return;
                w.cur_idx = idx;
                w.expand(s) catch |e| {
                    // an evaluation error is among the fails; keyed, a smaller
                    // one may still come from another state
                    if (e == error.EvalFailed and sh.keyed) continue;
                    w.err = e;
                    sh.stop.store(true, .release);
                    return;
                };
                w.expanded += 1;
                if (sh.stop.load(.acquire)) return;
            }
        }
    }

    /// Inserts fp into the visited table (TRUE if new), growing the target
    /// shard when it approaches its 80% load limit.
    fn insert(w: *Worker, fp: u64) !Visited.Found {
        const sh = w.sh;
        if (!sh.keyed) {
            const v = sh.visited;
            if (v.needsGrow(fp, 1)) try v.growOverloaded(1);
            return if (v.insert(fp, w.cur_fp)) .new else .old;
        }
        while (true) {
            // through the gate: no grower may move the table while we probe it
            w.in_insert.store(true, .seq_cst);
            if (sh.growing.load(.seq_cst)) {
                w.in_insert.store(false, .seq_cst);
                while (sh.growing.load(.acquire)) std.atomic.spinLoopHint();
                continue;
            }
            const v = sh.visited;
            if (!v.needsGrow(fp, 1)) {
                defer w.in_insert.store(false, .release);
                return v.insertKeyed(fp, w.emitKey());
            }
            w.in_insert.store(false, .seq_cst);
            try w.grow();
        }
    }

    fn grow(w: *Worker) !void {
        const sh = w.sh;
        if (sh.growing.cmpxchgStrong(false, true, .seq_cst, .seq_cst) != null) return; // another worker grows it
        defer sh.growing.store(false, .seq_cst);
        for (sh.workers) |*o| while (o.in_insert.load(.seq_cst)) std.atomic.spinLoopHint();
        try sh.visited.growOverloaded(32);
    }
};

pub fn run(p: *const E.Program, opts: Options) !Result {
    if (!opts.collect_all and p.por != null and opts.live == null and !opts.coverage) {
        return runPor(p, opts);
    }
    if (!opts.collect_all and !opts.no_vm and !opts.coverage) {
        if (vm.compileLive(std.heap.page_allocator, p, opts.live)) |prog| {
            defer prog.deinit();
            if (prog.run(opts)) |vres| {
                return vres;
            } else |e| switch (e) {
                error.VmBailout => {},
                error.OutOfMemory => return error.OutOfMemory,
            }
        }
    }
    var run_opts = opts;
    if (opts.collect_all) run_opts.threads = 1;
    return runOnce(p, run_opts, false) catch |e| switch (e) {
        // a fairness action assigns only some variables (WF_x(A)): rare, and
        // matching its steps needs each successor's variable hashes
        error.NeedVarHashes => runOnce(p, run_opts, true),
        else => e,
    };
}

/// Sound Partial Order Reduction BFS (Peled C0-C3 singleton Ample-Set +
/// Godefroid Sleep-Set) for safety & deadlock checking (#54).
fn runPor(p: *const E.Program, opts: Options) !Result {
    const por = p.por.?;
    const nacts = por.actions.len;
    const all_mask: u64 = if (nacts == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(nacts)) - 1;
    const nvars = p.m.variables.len;
    const pa = std.heap.page_allocator;
    const t_start = nowNs(opts.io);

    var res = Result{};
    var visited = try Visited.init(1 << 16);
    visited.max_mem_bytes = opts.max_mem_bytes orelse 0;
    defer visited.deinit();
    var sleep_map: std.AutoHashMapUnmanaged(u64, u64) = .empty;
    defer sleep_map.deinit(pa);
    defer E.deinitThreadScratch();

    const PorEntry = struct { off: usize, end: usize, sleep: u64, todo: u64 };
    var cur_buf: std.ArrayList(u8) = .empty;
    defer cur_buf.deinit(pa);
    var next_buf: std.ArrayList(u8) = .empty;
    defer next_buf.deinit(pa);
    var cur_q: std.ArrayList(PorEntry) = .empty;
    defer cur_q.deinit(pa);
    var next_q: std.ArrayList(PorEntry) = .empty;
    defer next_q.deinit(pa);

    var arena = std.heap.ArenaAllocator.init(pa);
    defer arena.deinit();
    const cur_h = try pa.alloc(u64, nvars);
    defer pa.free(cur_h);
    const trail = try pa.alloc(u32, nvars + 1);
    defer pa.free(trail);
    const same = try pa.alloc(bool, nvars);
    defer pa.free(same);

    const PorSink = struct {
        p: *const E.Program,
        visited: *Visited,
        sleep_map: *std.AutoHashMapUnmanaged(u64, u64),
        next_buf: *std.ArrayList(u8),
        next_q: *std.ArrayList(PorEntry),
        cur_h: []const u64,
        cur_fp: u64 = 0,
        child_sleep: u64 = 0,
        all_mask: u64,
        probe_only: bool = false,
        generated: u64 = 0,
        action_succs: u64 = 0,
        action_fresh: u64 = 0,
        distinct_added: u64 = 0,
        stop: bool = false,
        res: *Result,

        fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
            const s: *@This() = @ptrCast(@alignCast(ctx));
            if (s.stop) return;
            if (s.probe_only) {
                // Only testing whether a sleeping action is enabled (for deadlock check)
                if (s.p.constraints.len > 0) {
                    const vals = try c.a.alloc(Value, c.next.len);
                    for (vals, c.next) |*v, nv| v.* = nv orelse return error.EvalFailed;
                    for (s.p.constraints) |cn| {
                        var ic = E.Ctx{ .p = s.p, .a = c.a, .cur = vals, .next = &.{}, .level = c.level };
                        if (!try ic.evalBool(cn, null)) return;
                    }
                }
                s.action_succs += 1;
                return;
            }
            s.generated += 1;
            s.action_succs += 1;
            const nvs = c.next.len;
            const vals = try c.a.alloc(Value, nvs);
            var fp: u64 = fp_seed;
            for (c.next, vals, 0..) |nv, *dst, i| {
                const v = nv orelse {
                    c.err_msg = std.fmt.allocPrint(c.a, "variable {s} not assigned", .{s.p.var_names[i]}) catch "";
                    return error.EvalFailed;
                };
                dst.* = v;
                const h = if (!c.init_mode and c.same[i]) s.cur_h[i] else V.hash(var_seed, v);
                fp = V.mix(fp, h);
            }
            fp = normFp(fp);

            // Check CONSTRAINT
            var in_model = true;
            for (s.p.constraints) |cn| {
                var ic = E.Ctx{ .p = s.p, .a = c.a, .cur = vals, .next = &.{}, .level = c.level };
                if (!try ic.evalBool(cn, null)) {
                    in_model = false;
                    break;
                }
            }
            if (!in_model) {
                for (s.p.invariants, s.p.invariant_names) |inv, name| {
                    var ic = E.Ctx{ .p = s.p, .a = c.a, .cur = vals, .next = &.{}, .level = c.level };
                    if (!try ic.evalBool(inv, null)) {
                        s.recordFail(.invariant, vals, name, fp, true);
                        return;
                    }
                }
                return;
            }

            if (s.visited.needsGrow(fp, 1)) try s.visited.growOverloaded(1);
            if (s.visited.insert(fp, s.cur_fp)) {
                s.action_fresh += 1;
                s.distinct_added += 1;
                for (s.p.invariants, s.p.invariant_names) |inv, name| {
                    var ic = E.Ctx{ .p = s.p, .a = c.a, .cur = vals, .next = &.{}, .level = c.level };
                    if (!(ic.evalBool(inv, null) catch |e| {
                        if (e == error.EvalFailed) {
                            s.res.outcome = .eval_error;
                            s.res.err_msg = pa.dupe(u8, ic.err_msg) catch "";
                            s.res.err_line = ic.err_line;
                            s.res.err_fp = s.cur_fp;
                            s.stop = true;
                            return e;
                        }
                        return e;
                    })) {
                        s.recordFail(.invariant, vals, name, fp, false);
                        return;
                    }
                }
                if (s.child_sleep != 0) try s.sleep_map.put(pa, fp, s.child_sleep);
                const off = s.next_buf.items.len;
                for (vals) |v| try V.serialize(s.next_buf, pa, v);
                try s.next_q.append(pa, .{
                    .off = off,
                    .end = s.next_buf.items.len,
                    .sleep = s.child_sleep,
                    .todo = s.all_mask & ~s.child_sleep,
                });
            } else {
                // Sleep-set revisit check: if this path wakes up any action that was
                // sleeping on the previous visit, enqueue a partial re-expansion.
                if (s.sleep_map.getPtr(fp)) |old_ptr| {
                    const old_s = old_ptr.*;
                    const merged = old_s & s.child_sleep;
                    if (merged != old_s) {
                        const awaken = old_s & ~merged;
                        old_ptr.* = merged;
                        const off = s.next_buf.items.len;
                        for (vals) |v| try V.serialize(s.next_buf, pa, v);
                        try s.next_q.append(pa, .{
                            .off = off,
                            .end = s.next_buf.items.len,
                            .sleep = merged,
                            .todo = awaken,
                        });
                    }
                }
            }
        }

        fn recordFail(s: *@This(), what: Outcome, vals: []const Value, name: []const u8, fp: u64, outside: bool) void {
            const alloc = std.heap.smp_allocator;
            const copy: ?[]Value = blk: {
                const out = alloc.alloc(Value, vals.len) catch break :blk null;
                for (vals, out) |v, *o| o.* = V.copyTo(alloc, v) catch break :blk null;
                break :blk out;
            };
            s.res.outcome = what;
            s.res.bad_invariant = name;
            s.res.bad_fp = fp;
            s.res.bad_parent = s.cur_fp;
            s.res.bad_out = outside;
            s.res.bad_state = copy;
            s.stop = true;
        }
    };

    var sink = PorSink{
        .p = p,
        .visited = &visited,
        .sleep_map = &sleep_map,
        .next_buf = &next_buf,
        .next_q = &next_q,
        .cur_h = cur_h,
        .all_mask = all_mask,
        .res = &res,
    };

    // 1. Initial states
    {
        const a = arena.allocator();
        const next = try a.alloc(?Value, nvars);
        @memset(next, null);
        var c = E.Ctx{ .p = p, .a = a, .next = next, .init_mode = true, .trail = trail, .same = same, .level = 1 };
        c.act(p.init, null, null, .{ .ctx = &sink, .emit = PorSink.emit }) catch |e| {
            if (e == error.EvalFailed) {
                if (res.outcome == .ok) {
                    res.outcome = .eval_error;
                    res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                    res.err_line = c.err_line;
                }
            } else return e;
        };
        res.generated += sink.generated;
        res.distinct += sink.distinct_added;
        sink.generated = 0;
        sink.distinct_added = 0;
        if (res.outcome != .ok) {
            if (res.outcome == .invariant and res.bad_state != null) {
                const one = try pa.alloc([]const Value, 1);
                one[0] = res.bad_state.?;
                res.trace = one;
            }
            return res;
        }
    }

    // 2. Level-by-level POR BFS
    while (true) {
        std.mem.swap(std.ArrayList(u8), &cur_buf, &next_buf);
        next_buf.clearRetainingCapacity();
        std.mem.swap(std.ArrayList(PorEntry), &cur_q, &next_q);
        next_q.clearRetainingCapacity();

        const level_count = cur_q.items.len;
        if (level_count > 0) res.depth += 1;
        if (res.outcome != .ok or level_count == 0) {
            res.queue_left = level_count;
            break;
        }
        if (opts.progress) |pr| pr.f(pr.ctx, .{ .depth = res.depth, .generated = res.generated, .distinct = res.distinct, .queue = level_count });
        if (overBudget(opts, t_start)) {
            res.outcome = .budget;
            res.queue_left = level_count;
            break;
        }
        const stop_at: Bound = if (opts.max_depth != null and res.depth >= opts.max_depth.?)
            .maxdepth
        else if (opts.max_states != null and res.distinct >= opts.max_states.?)
            .maxstates
        else if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?)
            .timeout
        else if (rt.overMaxMem(opts.max_mem_bytes, 0))
            .maxmem
        else
            .none;
        if (stop_at != .none) {
            res.outcome = .bound;
            res.bound = stop_at;
            if (stop_at == .maxmem) {
                res.peak_rss_bytes = rt.currentRssBytes();
                res.max_mem_bytes = opts.max_mem_bytes orelse 0;
            }
            res.queue_left = level_count;
            break;
        }

        const level_u32: u32 = @intCast(res.depth);
        for (cur_q.items, 0..) |entry, qi| {
            if ((qi & 255) == 0 and (opts.max_states != null or opts.deadline_ns != null or opts.max_mem_bytes != null)) {
                const b: Bound = if (opts.max_states != null and res.distinct + sink.distinct_added >= opts.max_states.?)
                    .maxstates
                else if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?)
                    .timeout
                else if (rt.overMaxMem(opts.max_mem_bytes, 0))
                    .maxmem
                else
                    .none;
                if (b != .none) {
                    res.outcome = .bound;
                    res.bound = b;
                    if (b == .maxmem) {
                        res.peak_rss_bytes = rt.currentRssBytes();
                        res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                    }
                    res.generated += sink.generated;
                    res.distinct += sink.distinct_added;
                    res.queue_left = (level_count - qi) + next_q.items.len;
                    return res;
                }
            }

            _ = arena.reset(.retain_capacity);
            const a = arena.allocator();
            const cur = try a.alloc(Value, nvars);
            var rd = V.Reader{ .b = cur_buf.items[entry.off..entry.end] };
            for (cur) |*v| v.* = try rd.read(a);
            var cfp: u64 = fp_seed;
            for (cur, cur_h) |v, *h| {
                h.* = V.hash(var_seed, v);
                cfp = V.mix(cfp, h.*);
            }
            sink.cur_fp = normFp(cfp);

            const next = try a.alloc(?Value, nvars);
            const is_full = (entry.todo == (all_mask & ~entry.sleep));
            var any_enabled = false;
            var todo = entry.todo;
            var ample_hit = false;

            // Phase A: Singleton Ample-Set (Peled C0-C3) when fresh un-slept state
            if (is_full and entry.sleep == 0 and por.ample_ok != 0) {
                var cand_bits = por.ample_ok & todo;
                while (cand_bits != 0) : (cand_bits &= cand_bits - 1) {
                    const k: usize = @ctz(cand_bits);
                    const kbit: u64 = @as(u64, 1) << @intCast(k);
                    @memset(next, null);
                    sink.child_sleep = 0;
                    sink.action_succs = 0;
                    sink.action_fresh = 0;
                    sink.probe_only = false;
                    var c = E.Ctx{ .p = p, .a = a, .cur = cur, .next = next, .trail = trail, .same = same, .level = level_u32 };
                    c.act(por.actions[k], null, null, .{ .ctx = &sink, .emit = PorSink.emit }) catch |e| {
                        if (e == error.MaxMemExceeded) {
                            res.outcome = .bound;
                            res.bound = .maxmem;
                            res.peak_rss_bytes = rt.currentRssBytes();
                            res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                            sink.stop = true;
                            break;
                        }
                        if (e == error.EvalFailed) {
                            if (res.outcome == .ok) {
                                res.outcome = .eval_error;
                                res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                                res.err_line = c.err_line;
                                res.err_fp = sink.cur_fp;
                            }
                            sink.stop = true;
                            break;
                        }
                        return e;
                    };
                    if (sink.stop) break;
                    todo &= ~kbit;
                    if (sink.action_succs > 0) {
                        any_enabled = true;
                        // C3 satisfied: at least one fresh state outside Visited
                        if (sink.action_fresh > 0) {
                            ample_hit = true;
                            break;
                        }
                    }
                }
            }

            // Phase B: Sleep-Set expansion of remaining `todo` actions
            if (!sink.stop and !ample_hit) {
                var cur_sleep = entry.sleep | (entry.todo & ~todo);
                var rem = todo;
                while (rem != 0) : (rem &= rem - 1) {
                    const k: usize = @ctz(rem);
                    const kbit: u64 = @as(u64, 1) << @intCast(k);
                    @memset(next, null);
                    sink.child_sleep = if (is_full) (cur_sleep & por.indep[k]) else 0;
                    sink.action_succs = 0;
                    sink.action_fresh = 0;
                    sink.probe_only = false;
                    var c = E.Ctx{ .p = p, .a = a, .cur = cur, .next = next, .trail = trail, .same = same, .level = level_u32 };
                    c.act(por.actions[k], null, null, .{ .ctx = &sink, .emit = PorSink.emit }) catch |e| {
                        if (e == error.MaxMemExceeded) {
                            res.outcome = .bound;
                            res.bound = .maxmem;
                            res.peak_rss_bytes = rt.currentRssBytes();
                            res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                            sink.stop = true;
                            break;
                        }
                        if (e == error.EvalFailed) {
                            if (res.outcome == .ok) {
                                res.outcome = .eval_error;
                                res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                                res.err_line = c.err_line;
                                res.err_fp = sink.cur_fp;
                            }
                            sink.stop = true;
                            break;
                        }
                        return e;
                    };
                    if (sink.stop) break;
                    if (sink.action_succs > 0) any_enabled = true;
                    if (is_full) cur_sleep |= kbit;
                }
            }

            // Phase C: Sound deadlock verification (probe sleeping actions only if none enabled)
            if (!sink.stop and opts.check_deadlock and is_full and !any_enabled) {
                var slept_enabled = false;
                var sm = entry.sleep;
                while (sm != 0 and !slept_enabled) : (sm &= sm - 1) {
                    const k: usize = @ctz(sm);
                    @memset(next, null);
                    sink.action_succs = 0;
                    sink.probe_only = true;
                    var c = E.Ctx{ .p = p, .a = a, .cur = cur, .next = next, .trail = trail, .same = same, .level = level_u32 };
                    c.act(por.actions[k], null, null, .{ .ctx = &sink, .emit = PorSink.emit }) catch |e| {
                        if (e == error.MaxMemExceeded) {
                            res.outcome = .bound;
                            res.bound = .maxmem;
                            res.peak_rss_bytes = rt.currentRssBytes();
                            res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                            sink.stop = true;
                            break;
                        }
                        if (e == error.EvalFailed) {
                            if (res.outcome == .ok) {
                                res.outcome = .eval_error;
                                res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                                res.err_line = c.err_line;
                                res.err_fp = sink.cur_fp;
                            }
                            sink.stop = true;
                            break;
                        }
                        return e;
                    };
                    if (sink.action_succs > 0) slept_enabled = true;
                }
                sink.probe_only = false;
                if (!sink.stop and !slept_enabled) {
                    sink.recordFail(.deadlock, cur, "", sink.cur_fp, false);
                }
            }

            if (sink.stop) break;
        }

        res.generated += sink.generated;
        res.distinct += sink.distinct_added;
        sink.generated = 0;
        sink.distinct_added = 0;
        if (sink.stop) break;
    }

    // 3. Rebuild counterexample trace via existing replayL
    if (res.bad_out and res.outcome == .invariant) {
        if (res.bad_parent == 0) {
            if (pa.alloc([]const Value, 1)) |one| {
                one[0] = res.bad_state.?;
                res.trace = one;
            } else |_| {}
        } else if (visited.path(pa, res.bad_parent)) |fps| {
            const all = try pa.alloc(u64, fps.len + 1);
            @memcpy(all[0..fps.len], fps);
            all[fps.len] = normFp(res.bad_fp);
            var labs: []u32 = &.{};
            res.trace = replayLOut(p, all, pa, &labs) catch null;
            if (res.trace != null) res.trace_labels = labs;
        } else |_| {}
    } else if (res.outcome == .invariant or res.outcome == .deadlock) {
        if (visited.path(pa, res.bad_fp)) |fps| {
            var labs: []u32 = &.{};
            res.trace = replayL(p, fps, pa, &labs) catch null;
            if (res.trace != null) res.trace_labels = labs;
        } else |_| {}
    } else if (res.outcome == .eval_error and res.err_fp != 0) {
        if (visited.path(pa, res.err_fp)) |fps| {
            var labs: []u32 = &.{};
            res.trace = replayL(p, fps, pa, &labs) catch null;
            if (res.trace != null) res.trace_labels = labs;
        } else |_| {}
    }
    return res;
}

fn runOnce(p: *const E.Program, opts: Options, keep_h: bool) !Result {
    var res = Result{};
    const t_start = nowNs(opts.io);
    var visited = try Visited.init(1 << 16);
    visited.max_mem_bytes = opts.max_mem_bytes orelse 0;
    const nvars = p.m.variables.len;
    const pa = std.heap.page_allocator;

    const workers = try pa.alloc(Worker, opts.threads);
    defer pa.free(workers);
    var bc_arena = std.heap.ArenaAllocator.init(pa);
    defer bc_arena.deinit();
    const inv_bc = try bc_arena.allocator().alloc(?guard_vm.Code, p.invariants.len);
    for (p.invariants, inv_bc) |inv, *dst| dst.* = guard_vm.compilePred(bc_arena.allocator(), p, inv);

    var sh = Shared{ .p = p, .visited = &visited, .frontier = &.{}, .opts = opts, .nvars = nvars, .result = &res, .live = opts.live, .inv_bc = inv_bc };
    sh.t_start = t_start;
    sh.constrained = p.constraints.len > 0 or p.action_constraints.len > 0;
    sh.cov_on = opts.coverage;
    sh.merges = reduced(p);
    sh.cov_root = E.coverageRoot(p);
    sh.workers = workers;
    sh.collect_all = opts.collect_all;
    sh.max_violations = opts.max_violations;
    sh.total_invs = p.invariants.len + (if (opts.live) |lv| lv.invs.len else 0);
    defer sh.seen_viol.deinit(pa);
    defer sh.collected.deinit(pa);
    const npw: usize = if (opts.live) |lv| (lv.preds.len + 63) / 64 else 0;
    for (workers) |*w| w.* = .{
        .sh = &sh,
        .arena = .init(pa),
        .cur_h = try pa.alloc(u64, nvars),
        .trail = try pa.alloc(u32, nvars + 1),
        .same = try pa.alloc(bool, nvars),
        .pbits = try pa.alloc(u64, npw),
        .keep_h = keep_h,
    };

    // Initial states, on one worker.
    {
        const w = &workers[0];
        const a = w.arena.allocator();
        const next = try a.alloc(?Value, nvars);
        @memset(next, null);
        var c = E.Ctx{ .p = p, .a = a, .next = next, .init_mode = true, .trail = w.trail, .same = w.same, .level = 1 };
        c.act(p.init, null, null, .{ .ctx = w, .emit = Worker.emit }) catch |e| {
            if (e == error.EvalFailed) {
                // an invariant of an initial state failed: the fails have the details
                if (settle(workers, &res).key != Key.none) {
                    if (res.outcome == .invariant) {
                        // an earlier initial state broke an invariant
                        const one = try pa.alloc([]const Value, 1);
                        one[0] = res.bad_state.?;
                        res.trace = one;
                        res.generated = w.generated;
                    }
                    return res;
                }
                res.outcome = .eval_error;
                res.err_msg = c.err_msg;
                res.err_line = c.err_line;
                return res;
            }
            return e;
        };
        _ = settle(workers, &res);
        res.generated += w.generated;
        w.generated = 0;
        if (opts.live) |lv| if (lv.graph and res.outcome == .ok) {
            try sh.order.appendSlice(pa, w.out_fps.items);
        };
    }
    var frontier: std.ArrayList([]const u8) = .empty;
    var prev_bufs: std.ArrayList(std.ArrayList(u8)) = .empty;
    sh.lists = try pa.alloc([]const rt.KeyedState, opts.threads);
    defer E.deinitThreadScratch();
    defer sh.next.deinit(pa);
    defer sh.next_fps.deinit(pa);
    defer sh.order.deinit(pa);
    for (workers, 0..) |*w, i| w.part = i;
    // Lazily spawn persistent worker threads only once a level is wide enough
    // (>= 256 states) to amortize thread creation and keyed fresh bitmaps.
    const pool: []std.Thread = if (opts.threads > 1) try pa.alloc(std.Thread, opts.threads - 1) else &.{};
    defer if (opts.threads > 1) pa.free(pool);
    errdefer {
        visited.deinit();
        for (prev_bufs.items) |*b| b.deinit(pa);
        prev_bufs.deinit(pa);
        frontier.deinit(pa);
        pa.free(sh.lists);
        pa.free(sh.level_fps);
        pa.free(sh.gen_at);
        for (workers) |*w| w.deinit();
    }
    var pool_live = false;
    defer if (pool_live) {
        pool_live = false;
        sh.pool_stop.store(true, .release);
        sh.level_barrier.wait(opts.io, opts.threads);
        for (pool) |t| t.join();
    };
    // Early liveness: when the stored states have doubled since the last time,
    // look for a violation among the states expanded so far (see liveCheck).
    var next_live_check: usize = 20000;
    while (true) {
        // Collect the states the last step produced.
        for (prev_bufs.items) |*b| b.deinit(pa);
        prev_bufs.clearRetainingCapacity();
        if (sh.keyed) {
            // a keyed level: the workers merged its states in the order one
            // worker finds them
            std.mem.swap(std.ArrayList([]const u8), &frontier, &sh.next);
            frontier.shrinkRetainingCapacity(sh.next_len.load(.monotonic));
        } else {
            frontier.clearRetainingCapacity();
            for (workers) |*w| {
                for (w.offsets.items, 0..) |off, i| {
                    const end = if (i + 1 < w.offsets.items.len) w.offsets.items[i + 1] else w.out.items.len;
                    try frontier.append(pa, w.out.items[off..end]);
                }
            }
        }
        for (workers) |*w| {
            try prev_bufs.append(pa, w.out);
            w.out = .empty;
            w.offsets.clearRetainingCapacity();
            w.out_fps.clearRetainingCapacity();
            w.out_keys.clearRetainingCapacity();
            w.sorted.clearRetainingCapacity();
        }
        res.distinct += frontier.items.len;
        if (frontier.items.len > 0) res.depth += 1;
        if (res.outcome != .ok or frontier.items.len == 0) {
            res.queue_left = frontier.items.len;
            break;
        }
        if (overBudget(opts, t_start)) {
            res.outcome = .budget;
            res.queue_left = frontier.items.len;
            break;
        }
        if (opts.progress) |pg| pg.f(pg.ctx, .{ .depth = res.depth, .generated = res.generated, .distinct = res.distinct, .queue = frontier.items.len });
        const stop_at: Bound = if (opts.max_depth != null and res.depth >= opts.max_depth.?)
            .maxdepth
        else if (opts.max_states != null and res.distinct >= opts.max_states.?)
            .maxstates
        else if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?)
            .timeout
        else if (rt.overMaxMem(opts.max_mem_bytes, 0))
            .maxmem
        else
            .none;
        if (stop_at != .none) {
            res.outcome = .bound;
            res.bound = stop_at;
            if (stop_at == .maxmem) {
                res.peak_rss_bytes = rt.currentRssBytes();
                res.max_mem_bytes = opts.max_mem_bytes orelse 0;
            }
            res.queue_left = frontier.items.len;
            break;
        }

        visited.growOverloaded(32) catch |e| switch (e) {
            error.MaxMemExceeded => {
                res.outcome = .bound;
                res.bound = .maxmem;
                res.peak_rss_bytes = rt.currentRssBytes();
                res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                res.queue_left = frontier.items.len;
                break;
            },
            else => return e,
        };
        sh.frontier = frontier.items;
        sh.level = @intCast(res.depth);
        sh.cursor.store(0, .monotonic);
        sh.fail_key.store(Key.none, .monotonic);
        sh.next_len.store(0, .monotonic);
        if (!pool_live and opts.threads > 1 and frontier.items.len >= 256) {
            try visited.keyed();
            for (pool, workers[1..]) |*t, *w| t.* = try std.Thread.spawn(.{}, Worker.poolLoop, .{w});
            pool_live = true;
        }
        sh.keyed = pool_live;
        if (sh.keyed) {
            pa.free(sh.level_fps);
            pa.free(sh.gen_at);
            sh.level_fps = try pa.alloc(u64, frontier.items.len);
            sh.gen_at = try pa.alloc(u32, frontier.items.len);
            @memset(sh.level_fps, 0);
            @memset(sh.gen_at, 0);
        }
        for (workers) |*w| w.expanded = 0;
        if (!pool_live) {
            workers[0].run();
        } else {
            sh.level_barrier.wait(opts.io, opts.threads);
            workers[0].run();
            sh.level_barrier.wait(opts.io, opts.threads);
        }
        const won = settle(workers, &res);
        var hit_maxmem = false;
        for (workers) |*w| if (w.err) |e| {
            if (e == error.MaxMemExceeded) {
                hit_maxmem = true;
                continue;
            }
            if (res.outcome == .ok or e == error.NeedVarHashes) return e;
        };
        if (hit_maxmem and res.outcome == .ok) {
            _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(Bound.maxmem), .monotonic, .monotonic);
        }
        // the part of a level that ended the search that one worker does
        if (sh.keyed and sh.cov_on) for (workers) |*w| try w.covLevel(won.cut);
        if (sh.keyed and won.key != Key.none) {
            // what one worker would have done up to the error: the states
            // before it, and the one it is in up to `cut`
            res.generated += won.generated(sh.gen_at);
            for (workers) |*w| {
                w.generated = 0;
                for (w.sorted.items) |o| {
                    if (o.key <= won.cut) res.distinct += 1;
                }
            }
            break;
        }
        for (workers) |*w| {
            res.generated += w.generated;
            w.generated = 0;
        }
        const over_budget = sh.budget_hit.load(.monotonic);
        if (res.outcome == .ok and (over_budget or sh.bound_hit.load(.monotonic) != 0)) {
            res.outcome = if (over_budget) .budget else .bound;
            if (!over_budget) res.bound = @fromBackingInt(@intCast(sh.bound_hit.load(.monotonic)));
            if (res.bound == .maxmem) {
                res.peak_rss_bytes = rt.currentRssBytes();
                res.max_mem_bytes = opts.max_mem_bytes orelse 0;
            }
            // what is left: the unexpanded part of this level and the next level so far
            var done: u64 = 0;
            for (workers) |*w| done += w.expanded;
            res.queue_left = frontier.items.len - done;
            for (workers) |*w| {
                res.distinct += w.nStored();
                res.queue_left += w.nStored();
            }
            break;
        }
        if (res.outcome != .ok) {
            // count what this level added before stopping
            for (workers) |*w| res.distinct += w.nStored();
            break;
        }
        if (opts.live) |lv| {
            if (lv.graph) {
                if (sh.keyed) {
                    try sh.order.appendSlice(pa, sh.next_fps.items[0..sh.next_len.load(.monotonic)]);
                } else {
                    for (workers) |*w| try sh.order.appendSlice(pa, w.out_fps.items);
                }
            }
            // a [][A]_v violation seen while expanding is a real one: stop now
            // (liveCheck reports it)
            const stored = visited.count.load(.monotonic);
            const early = sh.act_viol != null or (lv.graph and stored >= next_live_check);
            if (early) {
                next_live_check = stored * 2;
                const hit = liveCheck(p, lv, &visited, &sh, workers, npw, &res, true) catch |e| switch (e) {
                    error.OutOfMemory => return e,
                    else => false, // the final check will report real trouble
                };
                if (hit) {
                    for (workers) |*w| res.distinct += w.nStored();
                    break;
                }
            }
        }
    }
    if (res.outcome == .budget) {
        // the caller may carry on (compile and run): join pool first, then free all search memory
        if (pool_live) {
            pool_live = false;
            sh.pool_stop.store(true, .release);
            sh.level_barrier.wait(opts.io, opts.threads);
            for (pool) |t| t.join();
        }
        visited.deinit();
        for (prev_bufs.items) |*b| b.deinit(pa);
        prev_bufs.deinit(pa);
        frontier.deinit(pa);
        pa.free(sh.lists);
        pa.free(sh.level_fps);
        pa.free(sh.gen_at);
        for (workers) |*w| w.deinit();
        return res;
    }
    if (opts.coverage) {
        var rows: std.ArrayList(CovRow) = .empty;
        for (workers) |*w| {
            var it = w.cov.iterator();
            while (it.next()) |kv| {
                const row = for (rows.items) |*x| {
                    if (x.label == kv.key_ptr.*) break x;
                } else blk: {
                    try rows.append(pa, .{ .label = kv.key_ptr.*, .generated = 0, .distinct = 0 });
                    break :blk &rows.items[rows.items.len - 1];
                };
                row.generated += kv.value_ptr[0];
                row.distinct += kv.value_ptr[1];
            }
        }
        res.cov = rows.items;
    }
    if (opts.collect_all and sh.collected.items.len > 0) {
        const first = sh.collected.items[0];
        res.outcome = .invariant;
        res.bad_invariant = first.name;
        res.bad_fp = first.bad_fp;
        res.bad_parent = first.bad_parent;
        res.bad_out = first.outside;
        res.bad_state = first.state;
        res.trace = null;
        res.trace_labels = null;
        if (sh.collected.items.len > 1) {
            const extras = try pa.alloc(Violation, sh.collected.items.len - 1);
            for (sh.collected.items[1..], 0..) |cf, idx| {
                var tr: ?[]const []const Value = null;
                var lb: ?[]const u32 = null;
                var labs: []u32 = &.{};
                if (cf.outside) {
                    if (cf.bad_parent == 0) {
                        if (cf.state) |st| if (pa.alloc([]const Value, 1)) |one| {
                            one[0] = st;
                            tr = one;
                        } else |_| {};
                    } else if (visited.path(pa, cf.bad_parent)) |fps| {
                        const all = try pa.alloc(u64, fps.len + 1);
                        @memcpy(all[0..fps.len], fps);
                        all[fps.len] = normFp(cf.bad_fp);
                        tr = replayLOut(p, all, pa, &labs) catch null;
                        if (tr != null) lb = labs;
                    } else |_| {}
                } else if (visited.path(pa, cf.bad_fp)) |fps| {
                    tr = replayL(p, fps, pa, &labs) catch null;
                    if (tr != null) lb = labs;
                } else |_| {}
                extras[idx] = .{ .name = cf.name, .trace = tr, .labels = lb };
            }
            res.extra_violations = extras;
        }
    }
    if (res.outcome == .invariant or res.outcome == .deadlock) {
        // Rebuild the counterexample: parent fingerprints back to an initial
        // state, then replay forwards.
        var labs: []u32 = &.{};
        if (res.bad_out) {
            // outside the model: not stored; the trace is the parent's, then this state
            if (res.bad_parent == 0) {
                const one = pa.alloc([]const Value, 1) catch null;
                if (one) |o| {
                    o[0] = res.bad_state.?;
                    res.trace = o;
                }
            } else if (visited.path(pa, res.bad_parent)) |fps| {
                const all = try pa.alloc(u64, fps.len + 1);
                @memcpy(all[0..fps.len], fps);
                all[fps.len] = normFp(res.bad_fp);
                res.trace = replayLOut(p, all, pa, &labs) catch null;
                if (res.trace != null) res.trace_labels = labs;
            } else |_| {}
        } else if (visited.path(pa, res.bad_fp)) |fps| {
            res.trace = replayL(p, fps, pa, &labs) catch null;
            if (res.trace != null) res.trace_labels = labs;
        } else |_| {}
    }
    if (res.outcome == .eval_error and res.err_fp != 0) {
        // the path to the state whose expansion failed
        var labs: []u32 = &.{};
        if (visited.path(pa, res.err_fp)) |fps| {
            res.trace = replayL(p, fps, pa, &labs) catch null;
            if (res.trace != null) res.trace_labels = labs;
        } else |_| {}
    }
    if (opts.live) |lv| if (res.outcome == .ok) {
        for (prev_bufs.items) |*b| b.deinit(pa);
        prev_bufs.deinit(pa);
        prev_bufs = .empty;
        frontier.deinit(pa);
        frontier = .empty;
        sh.next.deinit(pa);
        sh.next = .empty;
        sh.next_fps.deinit(pa);
        sh.next_fps = .empty;
        pa.free(sh.level_fps);
        sh.level_fps = &.{};
        pa.free(sh.gen_at);
        sh.gen_at = &.{};
        for (workers) |*w| {
            _ = w.arena.reset(.free_all);
            w.out.deinit(pa);
            w.out = .empty;
            w.offsets.deinit(pa);
            w.offsets = .empty;
            w.out_fps.deinit(pa);
            w.out_fps = .empty;
            w.out_keys.deinit(pa);
            w.out_keys = .empty;
            w.sorted.deinit(pa);
            w.sorted = .empty;
            w.succ.deinit(pa);
            w.succ = .empty;
            w.masks.deinit(pa);
            w.masks = .empty;
        }
        _ = liveCheck(p, lv, &visited, &sh, workers, npw, &res, false) catch |e| switch (e) {
            error.OutOfMemory => return e,
            else => {
                res.outcome = .eval_error;
                res.err_msg = @errorName(e);
            },
        };
    };
    if (p.postcondition) |pn| if (res.outcome == .ok) {
        var pc_arena = std.heap.ArenaAllocator.init(pa);
        defer pc_arena.deinit();
        var pc = E.Ctx{ .p = p, .a = pc_arena.allocator(), .next = &.{} };
        const ok = pc.evalBool(pn, null) catch |e| switch (e) {
            error.EvalFailed => {
                res.outcome = .eval_error;
                res.err_msg = pa.dupe(u8, pc.err_msg) catch "";
                res.err_line = pc.err_line;
                return res;
            },
            else => return e,
        };
        if (!ok) {
            res.outcome = .invariant;
            res.bad_invariant = p.postcondition_name;
        }
    };
    return res;
}

// --------------------------------------------------------------- liveness

/// Builds the state graph from the workers' records and checks the properties.
/// With `partial` (in the middle of the search), only the states expanded so
/// far are used, nothing is freed, and TRUE means a violation was found and
/// put in `res`; with a full graph the result is always TRUE or the property holds.
fn liveCheck(p: *const E.Program, lv: *const L.Live, visited: *Visited, sh: *Shared, workers: []Worker, npw: usize, res: *Result, partial: bool) !bool {
    const pa = std.heap.page_allocator;
    var res_labs: []u32 = &.{};
    // [][A]_v violations were seen while searching
    if (sh.act_viol) |av| {
        const fps = try visited.path(pa, av.from);
        const all = try pa.alloc(u64, fps.len + 1);
        @memcpy(all[0..fps.len], fps);
        all[fps.len] = av.to;
        res.trace = try replayLOut(p, all, pa, &res_labs);
        res.trace_labels = res_labs;
        res.outcome = .property;
        res.prop_kind = .action_box;
        res.bad_invariant = for (lv.props) |pr| {
            if (pr.kind == .action_box and pr.act == av.act) break pr.name;
        } else "";
        return true;
    }
    if (!lv.graph) return false;
    const n: usize = visited.count.load(.monotonic);
    const recs = try pa.alloc(*G.Records, workers.len);
    defer pa.free(recs);
    for (recs, workers) |*x, *w| x.* = &w.rec;
    var shard_views: [Visited.num_shards]G.ShardSlice = undefined;
    const ord: ?[]const u64 = if (sh.order.items.len == n) sh.order.items else null;
    var built = G.buildSharded(visited.shardViews(&shard_views), n, recs, npw, p.view != null, ord, !partial) catch |e| {
        if (partial and e == error.BrokenGraph) return false;
        return e;
    };
    defer if (partial) built.free();
    const g = &built.g;
    if (!partial) {
        sh.order.deinit(pa);
        sh.order = .empty;
    }

    const strong = try pa.alloc(bool, lv.fair.len);
    defer pa.free(strong);
    for (lv.fair, strong) |f, *x| x.* = f.strong;
    const verdict = try G.analyzeAll(g, strong, lv.cond_mask, lv.props, lv.auts, if (partial) built.expanded else null);
    switch (verdict) {
        .ok => return false,
        .bad => |b| {
            const fps = try visited.path(pa, g.fps[b.node]);
            res.trace = try replayL(p, fps, pa, &res_labs);
            res.trace_labels = res_labs;
            res.outcome = .property;
            res.prop_kind = lv.props[b.prop].kind;
            res.bad_invariant = lv.props[b.prop].name;
        },
        .lasso => |x| {
            const base = try visited.path(pa, g.fps[x.l.via[0]]);
            var all: std.ArrayList(u64) = .empty;
            try all.appendSlice(pa, base);
            for (x.l.via[1..]) |u| try all.append(pa, g.fps[u]);
            for (x.l.cycle[1..]) |u| try all.append(pa, g.fps[u]);
            if (!x.l.stutter and !x.l.finite) res.back_to = base.len - 1 + x.l.via.len - 1;
            res.trace = try replayLasso(p, visited, all.items, res.back_to, pa, &res_labs, &res.jumped);
            res.trace_labels = res_labs;
            res.outcome = .property;
            res.prop_kind = lv.props[x.prop].kind;
            res.bad_invariant = lv.props[x.prop].name;
            res.stutter = x.l.stutter;
        },
    }
    return true;
}
