//! Breadth-first search, level by level, on all cores.
//!
//! A state is stored as its serialized values; the 64-bit hash of those bytes
//! is its fingerprint (like TLC). Workers expand states into a per-worker
//! scratch arena that is reset after each state, and append new states to
//! their own output buffer, which becomes part of the next frontier.

const std = @import("std");
const V = @import("value.zig");
const Sym = @import("symmetry.zig");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const L = @import("liveness.zig");
const G = @import("graph.zig");
const Value = V.Value;

pub const Options = struct {
    threads: usize,
    check_deadlock: bool,
    io: std.Io,
    stats: bool = false,
    /// give up (outcome .budget) once a level ends after this many seconds
    budget_s: ?f64 = null,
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
    /// called after each level
    progress: ?Progress = null,
};

/// The counts so far, for progress reports.
pub const Stats = struct { depth: u64, generated: u64, distinct: u64, queue: u64 };

pub const Progress = struct {
    ctx: *anyopaque,
    f: *const fn (ctx: *anyopaque, st: Stats) void,
};

/// Why a search stopped early (outcome .bound).
pub const Bound = enum { none, maxstates, maxdepth, timeout };

fn nowNs(io: std.Io) i96 {
    return std.Io.Timestamp.now(io, .awake).nanoseconds;
}

pub const Outcome = enum { ok, invariant, deadlock, eval_error, budget, property, bound };

/// Coverage of one action label (see eval.labelName).
pub const CovRow = struct { label: u32, generated: u64, distinct: u64 };

pub const Result = struct {
    outcome: Outcome = .ok,
    generated: u64 = 0,
    distinct: u64 = 0,
    depth: u64 = 0,
    queue_left: u64 = 0,
    bad_state: ?[]const Value = null,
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
    /// .eval_error: the state being expanded when it happened (0: an initial state)
    err_fp: u64 = 0,
};

// ------------------------------------------------------------ visited set

pub fn normFp(fp: u64) u64 {
    return if (fp == 0) 1 else fp;
}

/// Open-addressing table of fingerprints plus a parallel array of parent
/// fingerprints (0 for initial states). The parent is written right after the
/// CAS that claims the slot and only read once the search threads are joined;
/// keeping it apart keeps the hot probing loop as dense as without parents.
const Visited = struct {
    slots: []u64,
    parents: []u64,
    count: std.atomic.Value(usize) = .init(0),

    fn init(n: usize) !Visited {
        const s = try std.heap.page_allocator.alloc(u64, n);
        const p = try std.heap.page_allocator.alloc(u64, n);
        @memset(s, 0);
        return .{ .slots = s, .parents = p };
    }

    /// TRUE if fp was not there before. `parent` is normalised (or 0).
    fn insert(v: *Visited, fp0: u64, parent: u64) bool {
        const fp = normFp(fp0);
        const mask = v.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = @atomicLoad(u64, &v.slots[i], .monotonic);
            if (cur == fp) return false;
            if (cur == 0) {
                if (@cmpxchgStrong(u64, &v.slots[i], 0, fp, .monotonic, .monotonic)) |actual| {
                    if (actual == fp) return false;
                } else {
                    v.parents[i] = parent;
                    _ = v.count.fetchAdd(1, .monotonic);
                    return true;
                }
            }
            i = (i + 1) & mask;
        }
    }

    /// The parent fingerprint of a stored state (0: initial), null if absent.
    fn parentOf(v: *const Visited, fp0: u64) ?u64 {
        const fp = normFp(fp0);
        const mask = v.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = v.slots[i];
            if (cur == fp) return v.parents[i];
            if (cur == 0) return null;
            i = (i + 1) & mask;
        }
    }

    fn slotOf(v: *const Visited, fp0: u64) ?usize {
        const fp = normFp(fp0);
        const mask = v.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = v.slots[i];
            if (cur == fp) return i;
            if (cur == 0) return null;
            i = (i + 1) & mask;
        }
    }

    /// Doubles the table when more than half of it could be used by the next
    /// level. Single-threaded, between levels.
    fn reserve(v: *Visited, extra: usize) !void {
        while ((v.count.load(.monotonic) + extra) * 2 > v.slots.len) {
            const old = v.slots;
            const old_p = v.parents;
            v.* = try init(old.len * 2);
            for (old, old_p) |fp, par| if (fp != 0) {
                _ = v.insert(fp, par);
            };
            std.heap.page_allocator.free(old);
            std.heap.page_allocator.free(old_p);
        }
    }

    /// Fingerprints from an initial state to `fp`, oldest first.
    fn path(v: *const Visited, a: std.mem.Allocator, fp: u64) ![]u64 {
        var rev: std.ArrayList(u64) = .empty;
        var cur = normFp(fp);
        while (true) {
            try rev.append(a, cur);
            const par = v.parentOf(cur) orelse return error.BrokenTrace;
            if (par == 0) break;
            cur = par;
            if (rev.items.len > v.slots.len) return error.BrokenTrace;
        }
        std.mem.reverse(u64, rev.items);
        return rev.items;
    }
};

// ----------------------------------------------------------------- replay

/// Sink for replaying one step: keeps the first generated state whose
/// fingerprint is `target`. Fingerprints are computed exactly as in Worker.emit.
const Replay = struct {
    target: u64,
    cur_h: []const u64,
    keep: std.mem.Allocator,
    found: ?[]Value = null,
    label: u32 = 0,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const r: *Replay = @ptrCast(@alignCast(ctx));
        if (r.found != null) return;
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
            fp = try reducedFp(c.p, c.a, vals, c.level, &ec);
        }
        if (normFp(fp) != r.target) return;
        var buf: std.ArrayList(u8) = .empty;
        defer buf.deinit(std.heap.page_allocator);
        for (c.next) |nv| try V.serialize(&buf, std.heap.page_allocator, nv.?);
        var rd = V.Reader{ .b = buf.items };
        const out = try r.keep.alloc(Value, c.next.len);
        for (out) |*v| v.* = try rd.read(r.keep);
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
        @memset(next, null);
        var sink = Replay{ .target = normFp(fp), .cur_h = cur_h, .keep = a };
        if (k == 0) {
            var c = E.Ctx{ .p = p, .a = sa, .next = next, .init_mode = true, .trail = trail, .same = same };
            try c.act(p.init, null, null, .{ .ctx = &sink, .emit = Replay.emit });
        } else {
            const cur = states[k - 1];
            for (cur, cur_h) |v, *h| h.* = V.hash(var_seed, v);
            var c = E.Ctx{ .p = p, .a = sa, .cur = cur, .next = next, .trail = trail, .same = same, .cov_on = true, .cov_root = root };
            try c.act(p.next, null, null, .{ .ctx = &sink, .emit = Replay.emit });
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
    // first failure wins
    fail_lock: std.atomic.Value(bool) = .init(false),
    result: *Result,
    live: ?*const L.Live = null,
    act_lock: std.atomic.Value(bool) = .init(false),
    act_viol: ?ActViol = null,
    /// level of the states being expanded (TLCGet("level"); initial states: 1)
    level: u32 = 0,
    constrained: bool = false,
    cov_on: bool = false,
    cov_root: ?*ast.Def = null,
    /// set by a worker that hit -maxstates or -timeout (a Bound)
    bound_hit: std.atomic.Value(u8) = .init(0),
    /// the visited table grows when half full, at any time: an insert goes
    /// through a gate (each worker's in_insert) that a grower closes
    growing: std.atomic.Value(bool) = .init(false),
    workers: []Worker = &.{},
};

const ActViol = struct { from: u64, to: u64, act: u32 };

const fp_seed: u64 = 0x5eed_7a1a;
const var_seed: u64 = 0x7a1a_5eed;

/// VIEW or SYMMETRY in the cfg: a state's fingerprint is not that of its values.
fn reduced(p: *const E.Program) bool {
    return p.view != null or p.sym.len > 0;
}

/// The fingerprint under VIEW / SYMMETRY: that of the view's value, or of the
/// state's smallest image under the symmetry group (symmetry.zig).
fn reducedFp(p: *const E.Program, a: std.mem.Allocator, vals: []const Value, level: u32, err: *E.Ctx) !u64 {
    var s = vals;
    if (p.sym.len > 0) s = try Sym.canonical(a, vals, p.sym);
    if (p.view) |vn| {
        err.* = E.Ctx{ .p = p, .a = a, .cur = s, .next = &.{}, .level = level };
        const k = try err.eval(vn, null);
        return V.mix(fp_seed, V.hash(var_seed, k));
    }
    var fp: u64 = fp_seed;
    for (s) |v| fp = V.mix(fp, V.hash(var_seed, v));
    return fp;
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
            if (fp == w.cur_fp) return;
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
    // liveness graph: per state [fp, enabled, preds.., n, (succ fp, mask)*n]
    rec: std.ArrayList(u64) = .empty,
    succ: std.ArrayList(u64) = .empty,
    /// per successor (in emission order) the hash of each variable, and per
    /// distinct successor in `succ` (after sorting) its index into it
    succ_h: std.ArrayList(u64) = .empty,
    /// per successor (as succ): the edge bits of the property's actions
    succ_bits: std.ArrayList(u64) = .empty,
    /// VIEW / SYMMETRY: the reduced fingerprint of each state seen, by its
    /// plain fingerprint (a state is reached, expanded and fairness-stepped
    /// to many times; its smallest image under the group costs |group| copies)
    rcache: std.AutoHashMapUnmanaged(u64, u64) = .empty,

    succ_hidx: std.ArrayList(u32) = .empty,
    /// fill succ_h: there are fairness conditions
    keep_h: bool = false,
    masks: std.ArrayList(u64) = .empty,
    pbits: []u64 = &.{},
    cov: std.AutoHashMapUnmanaged(u32, [2]u64) = .empty,
    cur_label: u32 = 0,
    /// states of the current level expanded by this worker
    expanded: u64 = 0,
    /// the rest of a chunk left when the visited table filled up
    in_insert: std.atomic.Value(bool) align(64) = .init(false),

    fn reduce(w: *Worker, raw: u64, vals: []const Value, a: std.mem.Allocator, level: u32, ec: *E.Ctx) !u64 {
        const g = try w.rcache.getOrPut(std.heap.page_allocator, raw);
        if (g.found_existing) return g.value_ptr.*;
        const fp = reducedFp(w.sh.p, a, vals, level, ec) catch |e| {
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
        if (reduced(c.p)) {
            var ec: E.Ctx = undefined;
            fp = w.reduce(fp, vals, c.a, w.sh.level + 1, &ec) catch |e| {
                if (e == error.EvalFailed) w.failEval(&ec);
                return e;
            };
        }
        if (w.sh.live) |lv| if (!c.init_mode) {
            try w.succ.append(std.heap.page_allocator, normFp(fp));
            if (lv.acts.len > 0) try w.checkActs(c, lv, fp);
            if (lv.atoms.len > 0) try w.succ_bits.append(std.heap.page_allocator, try atomBits(c, lv));
        };
        if (w.sh.cov_on) try w.covAdd(if (c.init_mode) E.init_label else c.cov_label, 0);
        if (w.sh.constrained) return w.emitConstrained(c, vals, fp);
        try w.admit(vals, fp, c.a);
    }

    fn covAdd(w: *Worker, label: u32, which: usize) !void {
        w.cur_label = label;
        const g = try w.cov.getOrPut(std.heap.page_allocator, label);
        if (!g.found_existing) g.value_ptr.* = .{ 0, 0 };
        g.value_ptr[which] += 1;
    }

    /// CONSTRAINT / ACTION_CONSTRAINT (TLC): a successor outside the model is
    /// not stored and so never expanded; invariants are still checked on it.
    /// Counted as generated either way.
    fn emitConstrained(w: *Worker, c: *E.Ctx, vals: []const Value, fp: u64) !void {
        const sh = w.sh;
        var in_model = true;
        if (!c.init_mode) for (sh.p.action_constraints) |n| {
            const ok = c.evalBool(n, null) catch |e| {
                w.failEval(c);
                return e;
            };
            if (!ok) {
                in_model = false;
                break;
            }
        };
        if (in_model and sh.p.constraints.len > 0) {
            var ic = E.Ctx{ .p = sh.p, .a = c.a, .cur = vals, .next = &.{}, .level = sh.level + 1 };
            for (sh.p.constraints) |n| {
                const ok = ic.evalBool(n, null) catch |e| {
                    w.failEval(&ic);
                    return e;
                };
                if (!ok) {
                    in_model = false;
                    break;
                }
            }
        }
        if (in_model) return w.admit(vals, fp, c.a);
        _ = try w.checkInv(vals, fp, c.a, true);
    }

    /// [][A]_v properties: every step must satisfy A or leave v alone.
    fn checkActs(w: *Worker, c: *E.Ctx, lv: *const L.Live, fp: u64) !void {
        for (lv.acts, 0..) |ap, k| {
            if (ap.all_vars) {
                if (normFp(fp) == w.cur_fp) continue;
            } else if (try subUnchanged(c, ap.sub, ap.env)) continue;
            if (try c.evalBool(ap.a, ap.env)) continue;
            if (!w.sh.act_lock.swap(true, .acq_rel)) w.sh.act_viol = .{ .from = w.cur_fp, .to = normFp(fp), .act = @intCast(k) };
        }
    }

    /// Keeps a complete state if its fingerprint is new.
    fn admit(w: *Worker, vals: []const Value, fp: u64, scratch: std.mem.Allocator) !void {
        if (!try w.insert(fp)) return;
        if (w.sh.cov_on) try w.covAdd(w.cur_label, 1);
        w.tmp.clearRetainingCapacity();
        for (vals) |v| try V.serialize(&w.tmp, std.heap.page_allocator, v);
        if (try w.checkInv(vals, fp, scratch, false)) return;
        try w.offsets.append(std.heap.page_allocator, w.out.items.len);
        try w.out.appendSlice(std.heap.page_allocator, w.tmp.items);
    }

    /// The invariants (and the state predicates of PROPERTIES that are
    /// invariants) on a state; TRUE, with the failure recorded, if one is violated.
    fn checkInv(w: *Worker, vals: []const Value, fp: u64, scratch: std.mem.Allocator, out: bool) !bool {
        var ic = E.Ctx{ .p = w.sh.p, .a = scratch, .cur = vals, .next = &.{}, .level = w.sh.level + 1 };
        for (w.sh.p.invariants, w.sh.p.invariant_names) |inv, name| {
            const ok = ic.evalBool(inv, null) catch |e| {
                w.failEval(&ic);
                return e;
            };
            if (!ok) {
                w.fail(.invariant, vals, name, fp, out);
                return true;
            }
        }
        if (w.sh.live) |lv| for (lv.invs) |pi| {
            const pr = lv.props[pi];
            const pd = lv.preds[pr.p];
            const ok = ic.evalBool(pd.node, pd.env) catch |e| {
                w.failEval(&ic);
                return e;
            };
            if (!ok) {
                w.fail(.invariant, vals, pr.name, fp, out);
                return true;
            }
        };
        return false;
    }

    fn fail(w: *Worker, what: Outcome, vals: []const Value, name: []const u8, fp: u64, outside: bool) void {
        if (w.sh.fail_lock.swap(true, .acq_rel)) return;
        const r = w.sh.result;
        r.bad_out = outside;
        r.bad_parent = w.cur_fp;
        r.outcome = what;
        r.bad_invariant = name;
        r.bad_fp = normFp(fp);
        // copy the state out of the scratch arena
        var buf: std.ArrayList(u8) = .empty;
        for (vals) |v| V.serialize(&buf, std.heap.page_allocator, v) catch {};
        var rd = V.Reader{ .b = buf.items };
        const out = std.heap.page_allocator.alloc(Value, vals.len) catch return;
        for (out) |*v| v.* = rd.read(std.heap.page_allocator) catch return;
        r.bad_state = out;
        w.sh.stop.store(true, .release);
    }

    fn failEval(w: *Worker, c: *const E.Ctx) void {
        if (w.sh.fail_lock.swap(true, .acq_rel)) return;
        const r = w.sh.result;
        r.outcome = .eval_error;
        r.err_msg = std.heap.page_allocator.dupe(u8, c.err_msg) catch "";
        r.err_line = c.err_line;
        r.err_fp = w.cur_fp;
        w.sh.stop.store(true, .release);
    }

    fn expand(w: *Worker, bytes: []const u8) !void {
        w.succ.clearRetainingCapacity();
        w.succ_bits.clearRetainingCapacity();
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
                if (e == error.EvalFailed) w.failEval(&ec);
                return e;
            };
        }
        w.cur_fp = normFp(cfp);
        const next = try a.alloc(?Value, sh.nvars);
        @memset(next, null);
        var c = E.Ctx{ .p = sh.p, .a = a, .cur = cur, .next = next, .trail = w.trail, .same = w.same, .level = sh.level, .cov_on = sh.cov_on, .cov_root = sh.cov_root };
        w.successors = 0;
        c.act(sh.p.next, null, null, .{ .ctx = w, .emit = emit }) catch |e| {
            w.failEval(&c);
            return e;
        };
        if (sh.opts.check_deadlock and w.successors == 0) w.fail(.deadlock, cur, "", w.cur_fp, false);
        if (sh.live) |lv| w.record(&c, cur, lv) catch |e| {
            if (e != error.NeedVarHashes) w.failEval(&c);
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
                for (abits[0..n]) |b| if (b & abit != 0) {
                    enabled |= bit;
                    break;
                };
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
        try w.rec.append(pg, w.cur_fp);
        try w.rec.append(pg, enabled);
        try w.rec.appendSlice(pg, w.pbits);
        try w.rec.append(pg, n);
        for (w.succ.items, w.masks.items) |sfp, m| {
            try w.rec.append(pg, sfp);
            try w.rec.append(pg, m);
        }
    }

    /// -maxstates / -timeout, checked once per chunk of states.
    fn overBound(w: *Worker) ?Bound {
        const o = w.sh.opts;
        if (o.max_states) |m| if (w.sh.visited.count.load(.monotonic) >= m) return .maxstates;
        if (o.deadline_ns) |d| if (nowNs(o.io) >= d) return .timeout;
        return null;
    }

    fn run(w: *Worker) void {
        const sh = w.sh;
        const chunk = 256;
        while (!sh.stop.load(.acquire)) {
            const start = sh.cursor.fetchAdd(chunk, .monotonic);
            if (start >= sh.frontier.len) break;
            if (sh.opts.max_states != null or sh.opts.deadline_ns != null) if (w.overBound()) |b| {
                _ = sh.bound_hit.cmpxchgStrong(0, @intFromEnum(b), .monotonic, .monotonic);
                sh.stop.store(true, .release);
                return;
            };
            const end = @min(start + chunk, sh.frontier.len);
            for (sh.frontier[start..end]) |s| {
                w.expand(s) catch |e| {
                    w.err = e;
                    sh.stop.store(true, .release);
                    return;
                };
                w.expanded += 1;
                if (sh.stop.load(.acquire)) return;
            }
        }
    }

    /// Inserts fp into the visited table (TRUE if new), growing the table
    /// first when it is half full.
    fn insert(w: *Worker, fp: u64) !bool {
        const sh = w.sh;
        while (true) {
            // through the gate: no grower may move the table while we probe it
            w.in_insert.store(true, .seq_cst);
            if (sh.growing.load(.seq_cst)) {
                w.in_insert.store(false, .seq_cst);
                while (sh.growing.load(.acquire)) std.atomic.spinLoopHint();
                continue;
            }
            const v = sh.visited;
            if (v.count.load(.monotonic) * 2 < v.slots.len) {
                defer w.in_insert.store(false, .release);
                return v.insert(fp, w.cur_fp);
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
        const v = sh.visited;
        if (v.count.load(.monotonic) * 2 >= v.slots.len) try v.reserve(v.slots.len / 2);
    }
};

pub fn run(p: *const E.Program, opts: Options) !Result {
    return runOnce(p, opts, false) catch |e| switch (e) {
        // a fairness action assigns only some variables (WF_x(A)): rare, and
        // matching its steps needs each successor's variable hashes
        error.NeedVarHashes => runOnce(p, opts, true),
        else => e,
    };
}

fn runOnce(p: *const E.Program, opts: Options, keep_h: bool) !Result {
    var res = Result{};
    const t_start = nowNs(opts.io);
    var visited = try Visited.init(1 << 20);
    const nvars = p.m.variables.len;
    const pa = std.heap.page_allocator;

    const workers = try pa.alloc(Worker, opts.threads);
    defer pa.free(workers);
    var sh = Shared{ .p = p, .visited = &visited, .frontier = &.{}, .opts = opts, .nvars = nvars, .result = &res, .live = opts.live };
    sh.constrained = p.constraints.len > 0 or p.action_constraints.len > 0;
    sh.cov_on = opts.coverage;
    sh.cov_root = E.coverageRoot(p);
    sh.workers = workers;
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
                // an invariant of an initial state failed: failEval has the details
                if (res.outcome == .eval_error) return res;
                res.outcome = .eval_error;
                res.err_msg = c.err_msg;
                res.err_line = c.err_line;
                return res;
            }
            return e;
        };
        res.generated += w.generated;
        w.generated = 0;
    }

    var frontier: std.ArrayList([]const u8) = .empty;
    var prev_bufs: std.ArrayList(std.ArrayList(u8)) = .empty;
    // Early liveness: when the stored states have doubled since the last time,
    // look for a violation among the states expanded so far (see liveCheck).
    var next_live_check: usize = 20000;
    var last_frontier: usize = 0;
    var last_generated: usize = 0;
    while (true) {
        // Collect the states the last step produced.
        frontier.clearRetainingCapacity();
        for (prev_bufs.items) |*b| b.deinit(pa);
        prev_bufs.clearRetainingCapacity();
        for (workers) |*w| {
            for (w.offsets.items, 0..) |off, i| {
                const end = if (i + 1 < w.offsets.items.len) w.offsets.items[i + 1] else w.out.items.len;
                try frontier.append(pa, w.out.items[off..end]);
            }
            try prev_bufs.append(pa, w.out);
            w.out = .empty;
            w.offsets.clearRetainingCapacity();
        }
        res.distinct += frontier.items.len;
        if (frontier.items.len > 0) res.depth += 1;
        if (res.outcome != .ok or frontier.items.len == 0) {
            res.queue_left = frontier.items.len;
            break;
        }
        if (opts.budget_s) |b| if (@as(f64, @floatFromInt(nowNs(opts.io) - t_start)) / 1e9 > b) {
            res.outcome = .budget;
            res.queue_left = frontier.items.len;
            break;
        };
        if (opts.progress) |pg| pg.f(pg.ctx, .{ .depth = res.depth, .generated = res.generated, .distinct = res.distinct, .queue = frontier.items.len });
        const stop_at: Bound = if (opts.max_depth != null and res.depth >= opts.max_depth.?)
            .maxdepth
        else if (opts.max_states != null and res.distinct >= opts.max_states.?)
            .maxstates
        else if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?)
            .timeout
        else
            .none;
        if (stop_at != .none) {
            res.outcome = .bound;
            res.bound = stop_at;
            res.queue_left = frontier.items.len;
            break;
        }

        const t_res0 = nowNs(opts.io);
        // room for what the level may add, from the successors per state of
        // the last one (when it adds more, the workers pause while it grows)
        const per_state: usize = if (last_frontier > 0) @min(16, last_generated / last_frontier + 1) else 2;
        try visited.reserve(frontier.items.len * per_state);
        const t_res1 = nowNs(opts.io);
        var fbytes: usize = 0;
        for (prev_bufs.items) |b| fbytes += b.items.len;
        const gen_before = res.generated;
        sh.frontier = frontier.items;
        sh.level = @intCast(res.depth);
        sh.cursor.store(0, .monotonic);
        for (workers) |*w| w.expanded = 0;
        if (opts.threads == 1) {
            workers[0].run();
        } else {
            const ts = try pa.alloc(std.Thread, opts.threads);
            defer pa.free(ts);
            for (ts, workers) |*t, *w| t.* = try std.Thread.spawn(.{}, Worker.run, .{w});
            for (ts) |t| t.join();
        }
        last_frontier = frontier.items.len;
        last_generated = res.generated - gen_before;
        for (workers) |*w| {
            res.generated += w.generated;
            w.generated = 0;
            if (w.err) |e| {
                if (res.outcome == .ok or e == error.NeedVarHashes) return e;
            }
        }
        if (opts.stats) {
            const t_end = nowNs(opts.io);
            std.debug.print("level {d:>3}: frontier {d:>10} ({d:>6} MiB, {d:>4} B/state)  generated {d:>11}  expand {d:>7.2} s  resize {d:>6.2} s  visited {d:>10}/{d} slots ({d} MiB)\n", .{
                res.depth,                                          frontier.items.len,
                fbytes >> 20,                                       if (frontier.items.len > 0) fbytes / frontier.items.len else 0,
                res.generated - gen_before,                         @as(f64, @floatFromInt(t_end - t_res1)) / 1e9,
                @as(f64, @floatFromInt(t_res1 - t_res0)) / 1e9,     visited.count.load(.monotonic),
                visited.slots.len,                                  (visited.slots.len * 16) >> 20,
            });
        }
        if (res.outcome == .ok and sh.bound_hit.load(.monotonic) != 0) {
            res.outcome = .bound;
            res.bound = @enumFromInt(sh.bound_hit.load(.monotonic));
            // what is left: the unexpanded part of this level and the next level so far
            var done: u64 = 0;
            for (workers) |*w| done += w.expanded;
            res.queue_left = frontier.items.len - done;
            for (workers) |*w| {
                res.distinct += w.offsets.items.len;
                res.queue_left += w.offsets.items.len;
            }
            break;
        }
        if (res.outcome != .ok) {
            // count what this level added before stopping
            for (workers) |*w| res.distinct += w.offsets.items.len;
            break;
        }
        if (opts.live) |lv| {
            // a [][A]_v violation seen while expanding is a real one: stop now
            // (liveCheck reports it)
            const stored = visited.count.load(.monotonic);
            const early = sh.act_viol != null or stored >= next_live_check;
            if (early) {
                next_live_check = stored * 2;
                const hit = liveCheck(p, lv, &visited, &sh, workers, npw, &res, true) catch |e| switch (e) {
                    error.OutOfMemory => return e,
                    else => false, // the final check will report real trouble
                };
                if (hit) {
                    for (workers) |*w| res.distinct += w.offsets.items.len;
                    break;
                }
            }
        }
    }
    if (res.outcome == .budget) {
        // the caller may carry on (compile and run): give the memory back
        pa.free(visited.slots);
        pa.free(visited.parents);
        for (prev_bufs.items) |*b| b.deinit(pa);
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
                res.trace = replayL(p, all, pa, &labs) catch null;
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
        _ = liveCheck(p, lv, &visited, &sh, workers, npw, &res, false) catch |e| switch (e) {
            error.OutOfMemory => return e,
            else => {
                res.outcome = .eval_error;
                res.err_msg = @errorName(e);
            },
        };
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
        res.trace = try replayL(p, all, pa, &res_labs);
        res.trace_labels = res_labs;
        res.outcome = .property;
        res.prop_kind = .action_box;
        res.bad_invariant = for (lv.props) |pr| {
            if (pr.kind == .action_box and pr.act == av.act) break pr.name;
        } else "";
        return true;
    }
    const n: usize = visited.count.load(.monotonic);
    const bufs = try pa.alloc([]const u64, workers.len);
    defer pa.free(bufs);
    for (bufs, workers) |*x, *w| x.* = w.rec.items;
    var built = G.build(visited.slots, visited.parents, n, bufs, npw) catch |e| {
        if (partial and e == error.BrokenGraph) return false;
        return e;
    };
    defer if (partial) built.free();
    const g = &built.g;
    if (!partial) for (workers) |*w| {
        w.rec.deinit(pa);
        w.rec = .empty;
    };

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
            res.trace = try replayL(p, all.items, pa, &res_labs);
            res.trace_labels = res_labs;
            res.outcome = .property;
            res.prop_kind = lv.props[x.prop].kind;
            res.bad_invariant = lv.props[x.prop].name;
            res.stutter = x.l.stutter;
            if (!x.l.stutter) res.back_to = base.len - 1 + x.l.via.len - 1;
        },
    }
    return true;
}
