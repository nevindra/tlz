//! The explicit state graph of a liveness check, as plain data (no syntax
//! tree, no interpreter): shared by the interpreter's search (check.zig) and
//! the generated checkers (rt.zig).
//!
//! `build` turns the workers' per-state records and the table of stored
//! fingerprints into a `Graph`. `Searcher` + `analyze` look for a fair
//! behaviour violating a property: restrict the graph to the states a
//! violation may use, run an iterative Tarjan SCC, and accept an SCC (or a lone
//! state that stutters forever) that satisfies every fairness condition
//! (Emerson-Lei: SCCs failing only a strong-fairness condition are refined by
//! dropping the states where the action is enabled).
//!
//! A record is: [fp, enabled bits, npw predicate words, n, succ fp * n], with
//! the edge masks apart (see Records and MaskCol).

const std = @import("std");

const pa = std.heap.page_allocator;

pub const Kind = enum {
    leadsto, // p ~> q
    eventually, // <>q, from the initial states
    inf_often, // []<>q
    eventually_always, // <>[]p
    invariant, // []p
    init_pred, // p, in the initial states
    action_box, // [][A]_v
    tableau, // any other formula: the automaton auts[aut] of its negation
    recoverable, // AG EF p: every reachable state can still reach a p-state (#91)
    within_leadsto, // within(bound): p ~> q in <= bound non-stuttering steps (#91)
    within_eventually, // within(bound): <>q from init in <= bound non-stuttering steps (#91)
};

pub const Prop = struct {
    name: []const u8,
    kind: Kind,
    p: u32 = 0,
    q: u32 = 0,
    act: u32 = 0,
    aut: u32 = 0,
    bound: u32 = 0,
};

/// A literal of an automaton node: state predicate `idx` (in the state), bit
/// `idx` of the edge mask (on the step leaving the state), or the enabled bit
/// `idx` (ENABLED <<A>>_v in the state). `atom` is resolved to `step` before
/// the search.
pub const LitKind = enum(u8) { pred, step, atom, en };
pub const Lit = struct { kind: LitKind, idx: u32, neg: bool };

/// A generalised Büchi automaton: a run must visit a node of each acceptance
/// set (bit j of `acc`) infinitely often.
pub const ANode = struct { lits: []const Lit, succ: []const u32, acc: u64 };
pub const Aut = struct { nodes: []const ANode, init: []const u32, nacc: u32 };

pub const max_fair = 64;

/// The edge masks of a list of edges, to read. A graph has many edges and few
/// distinct masks, so an edge has an index into `table`, of `width` bytes: 0
/// when every edge has the same mask (no fairness, say), 1 or 2; or 8, the
/// mask itself, when there are more distinct masks than that.
pub const Masks = struct {
    width: u8 = 0,
    table: []const u64 = &.{},
    data: []const u8 = &.{},

    pub inline fn at(m: *const Masks, e: usize) u64 {
        return if (m.width == 8) readAt(u64, m.data, e) else m.table[m.index(e)];
    }

    /// The edge's index into `table` (width < 8).
    inline fn index(m: *const Masks, e: usize) usize {
        return switch (m.width) {
            0 => 0,
            1 => m.data[e],
            else => readAt(u16, m.data, e),
        };
    }

    fn widthFor(distinct: usize) u8 {
        return if (distinct <= 1) 0 else if (distinct <= 1 << 8) 1 else if (distinct <= 1 << 16) 2 else 8;
    }
};

inline fn readAt(comptime T: type, data: []const u8, i: usize) T {
    return std.mem.readInt(T, data[i * @sizeOf(T) ..][0..@sizeOf(T)], .little);
}

inline fn writeAt(comptime T: type, data: []u8, i: usize, x: T) void {
    std.mem.writeInt(T, data[i * @sizeOf(T) ..][0..@sizeOf(T)], x, .little);
}

/// Masks being collected: the width grows with the number of distinct masks.
pub const MaskCol = struct {
    width: u8 = 0,
    len: usize = 0,
    table: std.ArrayList(u64) = .empty,
    map: std.AutoHashMapUnmanaged(u64, u32) = .empty,
    data: std.ArrayList(u8) = .empty,
    /// the index + 1 of masks looked up lately (0: none), by hash
    recent: [64]struct { mask: u64 = 0, idx1: u32 = 0 } = @splat(.{}),

    pub fn deinit(c: *MaskCol) void {
        c.table.deinit(pa);
        c.map.deinit(pa);
        c.data.deinit(pa);
        c.* = .{};
    }

    pub fn view(c: *const MaskCol) Masks {
        return .{ .width = c.width, .table = c.table.items, .data = c.data.items };
    }

    pub fn append(c: *MaskCol, mask: u64) !void {
        const idx = if (c.width == 8) 0 else try c.intern(mask);
        switch (c.width) {
            0 => {},
            1 => try c.data.append(pa, @intCast(idx)),
            2 => writeAt(u16, try c.data.addManyAsSlice(pa, 2), 0, @intCast(idx)),
            else => writeAt(u64, try c.data.addManyAsSlice(pa, 8), 0, mask),
        }
        c.len += 1;
    }

    /// The index of `mask` in the table, added if new; widens the column when
    /// its indices no longer fit (past 2 bytes there is no table any more).
    fn intern(c: *MaskCol, mask: u64) !u32 {
        const r = &c.recent[(mask *% 0x9e3779b97f4a7c15) >> 58];
        if (r.idx1 != 0 and r.mask == mask) return r.idx1 - 1;
        const g = try c.map.getOrPut(pa, mask);
        if (!g.found_existing) {
            g.value_ptr.* = @intCast(c.table.items.len);
            try c.table.append(pa, mask);
            const w = Masks.widthFor(c.table.items.len);
            if (w != c.width) {
                try c.widen(w);
                if (w == 8) return 0;
            }
        }
        r.* = .{ .mask = mask, .idx1 = g.value_ptr.* + 1 };
        return g.value_ptr.*;
    }

    fn widen(c: *MaskCol, width: u8) !void {
        const old = c.view();
        var data: std.ArrayList(u8) = .empty;
        try data.resize(pa, c.len * width);
        for (0..c.len) |e| switch (width) {
            1 => data.items[e] = @intCast(old.index(e)),
            2 => writeAt(u16, data.items, e, @intCast(old.index(e))),
            else => writeAt(u64, data.items, e, old.at(e)),
        };
        c.data.deinit(pa);
        c.data = data;
        c.width = width;
        if (width == 8) {
            c.table.clearAndFree(pa);
            c.map.clearAndFree(pa);
        }
    }
};

/// One chunk of recorded states for a worker; segmented so records never
/// trigger whole-buffer reallocations and can be freed chunk-by-chunk as the
/// CSR graph is populated (reducing peak RSS during graph.build).
pub const RecordChunk = struct {
    words: std.ArrayList(u64) = .empty,
    masks: MaskCol = .{},

    pub fn deinit(c: *RecordChunk) void {
        c.words.deinit(pa);
        c.words = .empty;
        c.masks.deinit();
    }
};

/// What a worker records of the states it expands.
pub const Records = struct {
    chunks: std.ArrayList(RecordChunk) = .empty,
    /// Target chunk size: 512K u64s = 4 MiB per chunk.
    pub const chunk_words: usize = 512 * 1024;

    pub fn deinit(r: *Records) void {
        for (r.chunks.items) |*ch| ch.deinit();
        r.chunks.deinit(pa);
        r.chunks = .empty;
    }

    /// A state, its enabled bits and predicates, and its successors with the
    /// mask of each edge.
    pub fn add(r: *Records, fp: u64, enabled: u64, preds: []const u64, succ: []const u64, masks: []const u64) !void {
        std.debug.assert(succ.len == masks.len);
        const need = 3 + preds.len + succ.len;
        if (r.chunks.items.len == 0 or
            (r.chunks.items[r.chunks.items.len - 1].words.items.len > 0 and
                r.chunks.items[r.chunks.items.len - 1].words.items.len + need > chunk_words))
        {
            try r.chunks.append(pa, .{});
        }
        const ch = &r.chunks.items[r.chunks.items.len - 1];
        if (ch.words.capacity == 0) {
            try ch.words.ensureTotalCapacity(pa, @max(need, 4096));
        }
        try ch.words.ensureUnusedCapacity(pa, need);
        ch.words.appendAssumeCapacity(fp);
        ch.words.appendAssumeCapacity(enabled);
        ch.words.appendSliceAssumeCapacity(preds);
        ch.words.appendAssumeCapacity(succ.len);
        ch.words.appendSliceAssumeCapacity(succ);
        for (masks) |m| try ch.masks.append(m);
    }
};

pub const Graph = struct {
    n: u32,
    npw: usize,
    fps: []u64,
    offsets: []u32, // n + 1
    targets: []u32,
    masks: Masks, // per edge: the fairness actions it is a step of
    enabled: []u64, // per state: the fairness actions with a step from it
    preds: []u64, // n * npw words: state predicate truth
    init: []bool,
    /// per state: the one it was found from (`unreached` for an initial state);
    /// empty when not wanted (see build)
    parent: []u32 = &.{},
    /// a product graph: the state of each node (`parent` is the state graph's)
    base: []const u32 = &.{},

    /// The search found w from u.
    inline fn foundFrom(g: *const Graph, w: u32, u: u32) bool {
        if (g.parent.len == 0) return false;
        if (g.base.len == 0) return g.parent[w] == u;
        return g.parent[g.base[w]] == g.base[u];
    }

    pub inline fn pred(g: *const Graph, u: usize, i: u32) bool {
        return (g.preds[u * g.npw + i / 64] >> @intCast(i % 64)) & 1 != 0;
    }
};

pub const Lasso = struct {
    /// states from the one the search started at to the cycle's entry (both included)
    via: []u32,
    /// the cycle, starting at the entry state (not repeated at the end)
    cycle: []u32,
    /// the cycle is the entry state stuttering forever
    stutter: bool,
    /// finite counterexample trace (e.g. step-bounded deadline exceeded; no loop)
    finite: bool = false,
};

pub const Verdict = union(enum) {
    ok,
    lasso: struct { prop: u32, l: Lasso },
    bad: struct { prop: u32, node: u32 },
};

const unreached = std.math.maxInt(u32);

fn zeros(comptime T: type, n: usize) ![]T {
    const s = try pa.alloc(T, n);
    @memset(s, std.mem.zeroes(T));
    return s;
}

pub const Searcher = struct {
    g: *const Graph,
    strong: []const bool,
    idx: []u32,
    low: []u32,
    mark: []u32,
    cmark: []u32,
    bmark: []u32,
    bpar: []u32,
    dist: []u32,
    par: []u32,
    onstk: []bool,
    stamp: u32 = 0,
    cstamp: u32 = 0,
    bstamp: u32 = 0,
    queue: std.ArrayList(u32) = .empty,
    cs_node: std.ArrayList(u32) = .empty,
    cs_pos: std.ArrayList(u32) = .empty,
    scc: std.ArrayList(u32) = .empty,
    bq: std.ArrayList(u32) = .empty,
    pending: std.ArrayList([]u32) = .empty,
    require: ?[]const bool = null,
    /// several sets an accepted component must meet (generalised Büchi)
    requires: []const []const bool = &.{},
    /// a lone state is a cycle only with an edge to itself (product graphs,
    /// where stuttering is an explicit edge)
    need_self: bool = false,
    /// the bits of the fairness conditions (other bits are a property's)
    cond: u64 = ~@as(u64, 0),
    found: ?Lasso = null,

    pub fn deinit(s: *Searcher) void {
        inline for (.{ "idx", "low", "mark", "cmark", "dist", "par", "onstk" }) |f| pa.free(@field(s, f));
        if (s.bmark.len > 0) pa.free(s.bmark);
        if (s.bpar.len > 0) pa.free(s.bpar);
        s.queue.deinit(pa);
        s.cs_node.deinit(pa);
        s.cs_pos.deinit(pa);
        s.scc.deinit(pa);
        s.bq.deinit(pa);
        s.pending.deinit(pa);
    }

    pub fn init(g: *const Graph, strong: []const bool) !Searcher {
        const n: usize = g.n;
        return .{
            .g = g,
            .strong = strong,
            .idx = try zeros(u32, n),
            .low = try zeros(u32, n),
            .mark = try zeros(u32, n),
            .cmark = try zeros(u32, n),
            .bmark = &.{},
            .bpar = &.{},
            .dist = try zeros(u32, n),
            .par = try zeros(u32, n),
            .onstk = try zeros(bool, n),
        };
    }

    /// Breadth-first from `starts` through `allowed` states; fills dist/par and
    /// leaves the reached states in `queue`, nearest first. Of the shortest
    /// paths to a state, one by which the search found it is preferred.
    pub fn reach(s: *Searcher, starts: []const u32, allowed: []const bool) !void {
        const g = s.g;
        @memset(s.dist, unreached);
        s.queue.clearRetainingCapacity();
        for (starts) |u| if (s.dist[u] == unreached) {
            s.dist[u] = 0;
            s.par[u] = u;
            try s.queue.append(pa, u);
        };
        var h: usize = 0;
        while (h < s.queue.items.len) : (h += 1) {
            const u = s.queue.items[h];
            for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |w| {
                if (!allowed[w]) continue;
                if (s.dist[w] == unreached) {
                    s.dist[w] = s.dist[u] + 1;
                    s.par[w] = u;
                    try s.queue.append(pa, w);
                } else if (s.dist[w] == s.dist[u] + 1 and g.foundFrom(w, u)) s.par[w] = u;
            }
        }
    }

    /// A fair cycle (or stuttering state) among the states reachable from
    /// `starts` inside `allowed`; with `require`, one that contains such a state.
    pub fn findFair(s: *Searcher, starts: []const u32, allowed: []const bool, require: ?[]const bool) !?Lasso {
        s.require = require;
        s.found = null;
        try s.reach(starts, allowed);
        if (s.queue.items.len == 0) return null;
        s.pending.clearRetainingCapacity();
        try s.pending.append(pa, try pa.dupe(u32, s.queue.items));
        while (s.pending.pop()) |nodes| {
            defer pa.free(nodes);
            try s.subset(nodes);
            if (s.found) |f| {
                for (s.pending.items) |x| pa.free(x);
                s.pending.clearRetainingCapacity();
                return f;
            }
        }
        return null;
    }

    fn subset(s: *Searcher, nodes: []const u32) !void {
        const g = s.g;
        s.stamp += 1;
        const stamp = s.stamp;
        for (nodes) |v| {
            s.mark[v] = stamp;
            s.idx[v] = 0;
            s.onstk[v] = false;
        }
        s.scc.clearRetainingCapacity();
        s.cs_node.clearRetainingCapacity();
        s.cs_pos.clearRetainingCapacity();
        var counter: u32 = 0;
        for (nodes) |root| {
            if (s.idx[root] != 0) continue;
            counter += 1;
            s.idx[root] = counter;
            s.low[root] = counter;
            try s.scc.append(pa, root);
            s.onstk[root] = true;
            try s.cs_node.append(pa, root);
            try s.cs_pos.append(pa, g.offsets[root]);
            while (s.cs_node.items.len > 0) {
                const top = s.cs_node.items.len - 1;
                const v = s.cs_node.items[top];
                const pos = s.cs_pos.items[top];
                if (pos < g.offsets[v + 1]) {
                    s.cs_pos.items[top] = pos + 1;
                    const w = g.targets[pos];
                    if (s.mark[w] != stamp) continue;
                    if (s.idx[w] == 0) {
                        counter += 1;
                        s.idx[w] = counter;
                        s.low[w] = counter;
                        try s.scc.append(pa, w);
                        s.onstk[w] = true;
                        try s.cs_node.append(pa, w);
                        try s.cs_pos.append(pa, g.offsets[w]);
                    } else if (s.onstk[w]) {
                        s.low[v] = @min(s.low[v], s.idx[w]);
                    }
                } else {
                    s.cs_node.items.len -= 1;
                    s.cs_pos.items.len -= 1;
                    if (s.low[v] == s.idx[v]) {
                        var st = s.scc.items.len;
                        while (true) {
                            st -= 1;
                            if (s.scc.items[st] == v) break;
                        }
                        const comp = s.scc.items[st..];
                        for (comp) |x| s.onstk[x] = false;
                        try s.component(comp);
                        s.scc.items.len = st;
                        if (s.found != null) return;
                    }
                    if (s.cs_node.items.len > 0) {
                        const parent = s.cs_node.items[s.cs_node.items.len - 1];
                        s.low[parent] = @min(s.low[parent], s.low[v]);
                    }
                }
            }
        }
    }

    fn viaPath(s: *Searcher, entry: u32) ![]u32 {
        var rev: std.ArrayList(u32) = .empty;
        var u = entry;
        while (true) {
            try rev.append(pa, u);
            if (s.par[u] == u) break;
            u = s.par[u];
        }
        std.mem.reverse(u32, rev.items);
        return rev.items;
    }

    /// Checks one strongly connected component of the current subset.
    fn component(s: *Searcher, comp: []const u32) !void {
        const g = s.g;
        for (s.requires) |rq| {
            const meets = for (comp) |u| {
                if (rq[u]) break true;
            } else false;
            if (!meets) return;
        }
        if (comp.len == 1) {
            const u = comp[0];
            if (g.enabled[u] & s.cond != 0) return;
            if (s.require) |rq| if (!rq[u]) return;
            if (s.need_self and std.mem.indexOfScalar(u32, g.targets[g.offsets[u]..g.offsets[u + 1]], u) == null) return;
            const cyc = try pa.alloc(u32, 1);
            cyc[0] = u;
            s.found = .{ .via = try s.viaPath(u), .cycle = cyc, .stutter = true };
            return;
        }
        if (s.require) |rq| {
            var any = false;
            for (comp) |u| if (rq[u]) {
                any = true;
                break;
            };
            if (!any) return;
        }
        s.cstamp += 1;
        const cs = s.cstamp;
        for (comp) |u| s.cmark[u] = cs;
        var seen: u64 = 0;
        var en_any: u64 = 0;
        var en_all: u64 = ~@as(u64, 0);
        var eu: [max_fair]u32 = undefined;
        var ew: [max_fair]u32 = undefined;
        for (comp) |u| {
            en_any |= g.enabled[u] & s.cond;
            en_all &= g.enabled[u] & s.cond;
            var e = g.offsets[u];
            while (e < g.offsets[u + 1]) : (e += 1) {
                const w = g.targets[e];
                if (s.cmark[w] != cs) continue;
                var fresh = g.masks.at(e) & s.cond & ~seen;
                if (fresh == 0) continue;
                seen |= fresh;
                while (fresh != 0) {
                    const k = @ctz(fresh);
                    fresh &= fresh - 1;
                    eu[k] = u;
                    ew[k] = w;
                }
            }
        }
        var wf_fail = false;
        var refine: u64 = 0;
        for (s.strong, 0..) |strong, k| {
            const bit = @as(u64, 1) << @intCast(k);
            if (seen & bit != 0) continue;
            if (!strong) {
                if (en_all & bit != 0) wf_fail = true;
            } else if (en_any & bit != 0) refine |= bit;
        }
        if (wf_fail) return;
        if (refine != 0) {
            var keep: std.ArrayList(u32) = .empty;
            for (comp) |u| if (g.enabled[u] & refine == 0) try keep.append(pa, u);
            if (keep.items.len == 0) return;
            try s.pending.append(pa, try keep.toOwnedSlice(pa));
            return;
        }
        // Fair: build a closed walk through the whole component that takes an
        // A-step for every satisfied-by-step condition and visits a state where
        // A is disabled for every WF condition satisfied that way.
        var entry = comp[0];
        for (comp) |u| if (s.dist[u] < s.dist[entry]) {
            entry = u;
        };
        var cyc: std.ArrayList(u32) = .empty;
        try cyc.append(pa, entry);
        var cur = entry;
        var took_edge = false;
        var last_eu: u32 = unreached;
        var last_ew: u32 = unreached;
        for (s.strong, 0..) |strong, k| {
            const bit = @as(u64, 1) << @intCast(k);
            if (seen & bit != 0) {
                if (eu[k] == last_eu and ew[k] == last_ew) continue;
                try s.walk(comp, &cyc, &cur, eu[k]);
                try cyc.append(pa, ew[k]);
                cur = ew[k];
                last_eu = eu[k];
                last_ew = ew[k];
                took_edge = true;
            } else if (!strong) {
                // satisfied by a state where A is disabled
                for (comp) |u| if (g.enabled[u] & bit == 0) {
                    try s.walk(comp, &cyc, &cur, u);
                    break;
                };
            }
        }
        // the cycle shows the violation: it passes a node of every set required
        for (s.requires) |rq| {
            if (rq[cur]) continue;
            for (comp) |u| if (rq[u]) {
                try s.walk(comp, &cyc, &cur, u);
                took_edge = true;
                break;
            };
        }
        if (s.require) |rq| if (!rq[cur]) for (comp) |u| if (rq[u]) {
            try s.walk(comp, &cyc, &cur, u);
            took_edge = true;
            break;
        };
        if (!took_edge) {
            // make sure the cycle moves at all
            var e = g.offsets[cur];
            var w: u32 = unreached;
            while (e < g.offsets[cur + 1]) : (e += 1) if (s.cmark[g.targets[e]] == cs and g.targets[e] != cur) {
                w = g.targets[e];
                break;
            };
            if (w != unreached) {
                try cyc.append(pa, w);
                cur = w;
            }
        }
        try s.walk(comp, &cyc, &cur, entry);
        // cyc ends with the entry again; drop it
        cyc.items.len -= 1;
        s.found = .{ .via = try s.viaPath(entry), .cycle = cyc.items, .stutter = false };
    }

    /// Appends a shortest path inside the component (cmark == cstamp) from
    /// `cur` to `to`, not repeating `cur`; leaves cur == to.
    fn walk(s: *Searcher, comp: []const u32, out: *std.ArrayList(u32), cur: *u32, to: u32) !void {
        _ = comp;
        if (cur.* == to) return;
        const g = s.g;
        s.bstamp += 1;
        const bs = s.bstamp;
        s.bq.clearRetainingCapacity();
        if (s.bmark.len == 0) {
            s.bmark = try zeros(u32, s.g.n);
            s.bpar = try zeros(u32, s.g.n);
        }
        s.bmark[cur.*] = bs;
        s.bpar[cur.*] = cur.*;
        try s.bq.append(pa, cur.*);
        var h: usize = 0;
        search: while (h < s.bq.items.len) : (h += 1) {
            const u = s.bq.items[h];
            for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |w| {
                if (s.cmark[w] != s.cstamp or s.bmark[w] == bs) continue;
                s.bmark[w] = bs;
                s.bpar[w] = u;
                try s.bq.append(pa, w);
                if (w == to) break :search;
            }
        }
        const start = out.items.len;
        var u = to;
        while (u != cur.*) : (u = s.bpar[u]) try out.append(pa, u);
        std.mem.reverse(u32, out.items[start..]);
        cur.* = to;
    }
};

/// Checks every property on the graph; the first violation wins.
///
/// With `expanded`, only those states are used: the graph may be partial, with
/// states whose successors are not known (edges into them are ignored; their
/// own edges, enabledness and predicates are not filled in). Every state of a
/// behaviour found this way has its complete successor set, so a violation is
/// a real one; the converse does not hold (absence proves nothing).
///
/// `strong[k]`: fairness condition k is strong (else weak).
pub fn analyze(g: *const Graph, strong: []const bool, props: []const Prop, expanded: ?[]const bool) !Verdict {
    return analyzeAll(g, strong, ~@as(u64, 0), props, &.{}, expanded);
}

/// analyze, with fairness entries that are not conditions (`cond`: the bits
/// that are) and general properties (kind .tableau, automata `auts`).
pub fn analyzeAll(g: *const Graph, strong: []const bool, cond: u64, props: []const Prop, auts: []const Aut, expanded: ?[]const bool) !Verdict {
    const n: usize = g.n;
    var s = try Searcher.init(g, strong);
    s.cond = cond;
    defer s.deinit();
    const allowed = try pa.alloc(bool, n);
    const require = try pa.alloc(bool, n);
    defer pa.free(allowed);
    defer pa.free(require);
    var starts: std.ArrayList(u32) = .empty;
    var inits: std.ArrayList(u32) = .empty;
    defer starts.deinit(pa);
    defer inits.deinit(pa);
    for (g.init, 0..) |b, i| if (b and (expanded == null or expanded.?[i])) try inits.append(pa, @intCast(i));
    @memset(require, false);

    for (props, 0..) |pr, pi| {
        const prop: u32 = @intCast(pi);
        switch (pr.kind) {
            .action_box => {},
            .init_pred => for (inits.items) |u| if (!g.pred(u, pr.p)) return .{ .bad = .{ .prop = prop, .node = u } },
            .invariant => {}, // checked during the search
            .leadsto, .eventually, .inf_often => {
                starts.clearRetainingCapacity();
                for (0..n) |u| {
                    allowed[u] = (expanded == null or expanded.?[u]) and !g.pred(u, pr.q);
                    const st = switch (pr.kind) {
                        .leadsto => allowed[u] and g.pred(u, pr.p),
                        .eventually => allowed[u] and g.init[u],
                        else => allowed[u],
                    };
                    if (st) try starts.append(pa, @intCast(u));
                }
                if (try s.findFair(starts.items, allowed, null)) |l| return .{ .lasso = .{ .prop = prop, .l = l } };
            },
            .eventually_always => {
                for (0..n) |u| {
                    allowed[u] = expanded == null or expanded.?[u];
                    require[u] = allowed[u] and !g.pred(u, pr.p);
                }
                if (try s.findFair(inits.items, allowed, require)) |l| return .{ .lasso = .{ .prop = prop, .l = l } };
            },
            .tableau => if (try product(g, strong, cond, &auts[pr.aut], expanded)) |l| return .{ .lasso = .{ .prop = prop, .l = l } },
            .recoverable => {
                if (expanded != null) continue; // branching-time AG EF requires the complete state graph
                if (try checkRecoverable(g, pr.p)) |bad_u| return .{ .bad = .{ .prop = prop, .node = bad_u } };
            },
            .within_leadsto, .within_eventually => {
                if (expanded != null) continue; // step-bounded deadline requires the complete state graph
                if (try checkWithin(g, pr.kind, pr.p, pr.q, pr.bound)) |l| return .{ .lasso = .{ .prop = prop, .l = l } };
            },
        }
    }
    return .ok;
}

/// Branching-time recoverability (`AG EF P`) in $O(|V| + |E|)$ over the explored graph.
/// Returns the reachable unrecoverable state closest to `init`, or null if all states can reach `P`.
fn checkRecoverable(g: *const Graph, p_idx: u32) !?u32 {
    const n: usize = g.n;
    if (n == 0) return null;

    // 1. Build reverse adjacency list in O(|V| + |E|).
    const rev_off = try zeros(u32, n + 1);
    defer pa.free(rev_off);
    for (0..n) |u| {
        for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |v| {
            rev_off[v + 1] += 1;
        }
    }
    for (0..n) |i| rev_off[i + 1] += rev_off[i];
    const rev_src = try pa.alloc(u32, rev_off[n]);
    defer pa.free(rev_src);
    const cur_pos = try pa.dupe(u32, rev_off[0..n]);
    defer pa.free(cur_pos);
    for (0..n) |u| {
        for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |v| {
            rev_src[cur_pos[v]] = @intCast(u);
            cur_pos[v] += 1;
        }
    }

    // 2. Reverse BFS from all states satisfying P.
    const can_recover = try zeros(bool, n);
    defer pa.free(can_recover);
    var q: std.ArrayList(u32) = .empty;
    defer q.deinit(pa);
    for (0..n) |u| {
        if (g.pred(u, p_idx)) {
            can_recover[u] = true;
            try q.append(pa, @intCast(u));
        }
    }
    var head: usize = 0;
    while (head < q.items.len) : (head += 1) {
        const v = q.items[head];
        for (rev_src[rev_off[v]..rev_off[v + 1]]) |u| {
            if (!can_recover[u]) {
                can_recover[u] = true;
                try q.append(pa, u);
            }
        }
    }

    // 3. Forward BFS from init to pick the shortest-trace unrecoverable witness.
    const seen = try zeros(bool, n);
    defer pa.free(seen);
    q.clearRetainingCapacity();
    for (g.init, 0..) |b, u| if (b) {
        if (!can_recover[u]) return @intCast(u);
        seen[u] = true;
        try q.append(pa, @intCast(u));
    };
    head = 0;
    while (head < q.items.len) : (head += 1) {
        const u = q.items[head];
        for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |v| {
            if (seen[v]) continue;
            if (!can_recover[v]) return v;
            seen[v] = true;
            try q.append(pa, v);
        }
    }
    return null;
}

/// Step-bounded deadline (`within(k): P ~> Q` / `within(k): eventually Q`) over
/// non-stuttering transitions in $O(k \cdot |E|)$ with zero extra bytes in `State`.
fn checkWithin(g: *const Graph, kind: Kind, p_idx: u32, q_idx: u32, k: u32) !?Lasso {
    const n: usize = g.n;
    if (n == 0) return null;

    // 1. Forward BFS from init to order all reachable states by distance from init.
    const reach_order = try pa.alloc(u32, n);
    defer pa.free(reach_order);
    const seen = try zeros(bool, n);
    defer pa.free(seen);
    var rlen: usize = 0;
    for (g.init, 0..) |b, u| if (b) {
        seen[u] = true;
        reach_order[rlen] = @intCast(u);
        rlen += 1;
    };
    var head: usize = 0;
    while (head < rlen) : (head += 1) {
        const u = reach_order[head];
        for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |v| {
            if (!seen[v]) {
                seen[v] = true;
                reach_order[rlen] = v;
                rlen += 1;
            }
        }
    }

    // 2. Identify states avoiding Q (`avoid`) and stuck states (avoiding Q with no non-stuttering exit).
    const avoid = try zeros(bool, n);
    defer pa.free(avoid);
    const has_nonstutter = try zeros(bool, n);
    defer pa.free(has_nonstutter);
    for (0..n) |u| {
        avoid[u] = !g.pred(u, q_idx);
        for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |v| {
            if (v != u) {
                has_nonstutter[u] = true;
                break;
            }
        }
    }

    // 3. Reverse bounded DP (k passes):
    //    `layers[d]` bit u = 1 iff there is a non-stuttering path of length d from u staying inside `avoid`.
    //    `within(k)` is violated iff a start state u0 has a non-stuttering path u0 -> u1 -> ... -> u_k
    //    of length k where all k+1 states avoid Q (or reaches a stuck ~Q state in < k steps).
    const words = (n + 63) / 64;
    const layers = try zeros(u64, (@as(usize, k) + 1) * words);
    defer pa.free(layers);

    // Layer 0: every avoid state has a 0-step path avoiding Q.
    for (0..n) |u| {
        if (avoid[u]) layers[u / 64] |= @as(u64, 1) << @intCast(u % 64);
    }

    const stuck_next = try pa.alloc(u32, n);
    defer pa.free(stuck_next);
    @memset(stuck_next, unreached);
    const stuck_layer = try zeros(bool, n);
    defer pa.free(stuck_layer);
    for (0..n) |u| {
        if (avoid[u] and !has_nonstutter[u]) stuck_layer[u] = true;
    }

    // Propagate stuck reachability backward up to k steps so we catch dead-end avoiding Q before k steps.
    const stuck_prev = try zeros(bool, n);
    defer pa.free(stuck_prev);
    for (0..@as(usize, k)) |_| {
        @memcpy(stuck_prev, stuck_layer);
        for (0..n) |u| {
            if (!avoid[u] or stuck_layer[u]) continue;
            for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |v| {
                if (v != u and stuck_prev[v]) {
                    stuck_layer[u] = true;
                    stuck_next[u] = v;
                    break;
                }
            }
        }
    }

    // Propagate length-k avoiding paths.
    var d: usize = 1;
    while (d <= @as(usize, k)) : (d += 1) {
        const prev_off = (d - 1) * words;
        const cur_off = d * words;
        for (0..n) |u| {
            if (!avoid[u]) continue;
            for (g.targets[g.offsets[u]..g.offsets[u + 1]]) |v| {
                if (v == u) continue;
                if ((layers[prev_off + v / 64] >> @intCast(v % 64)) & 1 != 0) {
                    layers[cur_off + u / 64] |= @as(u64, 1) << @intCast(u % 64);
                    break;
                }
            }
        }
    }

    // 4. Find the reachable start state closest to init that violates the deadline.
    const top_off = @as(usize, k) * words;
    for (reach_order[0..rlen]) |start_u| {
        const is_start = switch (kind) {
            .within_leadsto => g.pred(start_u, p_idx),
            .within_eventually => g.init[start_u],
            else => false,
        };
        if (!is_start or !avoid[start_u]) continue;

        const exceeds_k = (layers[top_off + start_u / 64] >> @intCast(start_u % 64)) & 1 != 0;
        if (exceeds_k) {
            const via = try pa.alloc(u32, @as(usize, k) + 1);
            via[0] = start_u;
            var cur = start_u;
            var rem: usize = @as(usize, k);
            var pos: usize = 1;
            while (rem > 0) : ({
                rem -= 1;
                pos += 1;
            }) {
                const need_off = (rem - 1) * words;
                var next_u: u32 = cur;
                for (g.targets[g.offsets[cur]..g.offsets[cur + 1]]) |v| {
                    if (v != cur and ((layers[need_off + v / 64] >> @intCast(v % 64)) & 1 != 0)) {
                        next_u = v;
                        break;
                    }
                }
                via[pos] = next_u;
                cur = next_u;
            }
            const cyc = try pa.alloc(u32, 1);
            cyc[0] = cur;
            return .{ .via = via, .cycle = cyc, .stutter = false, .finite = true };
        }

        if (stuck_layer[start_u]) {
            var path: std.ArrayList(u32) = .empty;
            try path.append(pa, start_u);
            var cur = start_u;
            var guard: usize = 0;
            while (stuck_next[cur] != unreached and guard <= @as(usize, k)) : (guard += 1) {
                cur = stuck_next[cur];
                try path.append(pa, cur);
            }
            const cyc = try pa.alloc(u32, 1);
            cyc[0] = cur;
            return .{ .via = try path.toOwnedSlice(pa), .cycle = cyc, .stutter = true, .finite = false };
        }
    }
    return null;
}

inline fn holds(g: *const Graph, u: usize, l: Lit, edge_mask: ?u64) bool {
    const v = switch (l.kind) {
        .pred => g.pred(u, l.idx),
        .en => (g.enabled[u] >> @intCast(l.idx)) & 1 != 0,
        .step, .atom => (edge_mask.? >> @intCast(l.idx)) & 1 != 0,
    };
    return v != l.neg;
}

/// The literals of an automaton node about the state (not the step) hold in u.
fn stateLits(g: *const Graph, u: usize, nd: *const ANode) bool {
    for (nd.lits) |l| if (l.kind != .step and l.kind != .atom and !holds(g, u, l, null)) return false;
    return true;
}

fn stepLits(g: *const Graph, u: usize, nd: *const ANode, mask: u64) bool {
    for (nd.lits) |l| if ((l.kind == .step or l.kind == .atom) and !holds(g, u, l, mask)) return false;
    return true;
}

/// A fair behaviour of g accepted by the automaton (the negation of a
/// property), as a lasso of g's states: search the product of g (whose
/// states each have a stuttering edge) and the automaton.
fn product(g: *const Graph, strong: []const bool, cond: u64, au: *const Aut, expanded: ?[]const bool) !?Lasso {
    const nq = au.nodes.len;
    if (nq == 0) return null;
    const n: usize = g.n;
    if (@as(u64, n) * nq > std.math.maxInt(u32)) return error.GraphTooLarge;
    // product states (s, q) as s * nq + q, numbered as reached
    const id = try pa.alloc(u32, n * nq);
    defer pa.free(id);
    @memset(id, unreached);
    var base: std.ArrayList(u32) = .empty;
    defer base.deinit(pa);
    var aq: std.ArrayList(u32) = .empty;
    defer aq.deinit(pa);
    var init: std.ArrayList(bool) = .empty;
    defer init.deinit(pa);
    for (0..n) |u| if (g.init[u] and (expanded == null or expanded.?[u])) for (au.init) |q| if (stateLits(g, u, &au.nodes[q])) {
        const k = u * nq + q;
        if (id[k] != unreached) continue;
        id[k] = @intCast(base.items.len);
        try base.append(pa, @intCast(u));
        try aq.append(pa, q);
        try init.append(pa, true);
    };
    var offsets: std.ArrayList(u32) = .empty;
    defer offsets.deinit(pa);
    var targets: std.ArrayList(u32) = .empty;
    defer targets.deinit(pa);
    // an edge keeps its mask's index in g (the searcher ignores the bits
    // outside `cond`)
    const mw: usize = g.masks.width;
    var masks: std.ArrayList(u8) = .empty;
    defer masks.deinit(pa);
    try offsets.append(pa, 0);
    var h: usize = 0;
    while (h < base.items.len) : (h += 1) {
        const u = base.items[h];
        const nd = &au.nodes[aq.items[h]];
        var e = g.offsets[u];
        while (e < g.offsets[u + 1]) : (e += 1) {
            const t = g.targets[e];
            if (expanded) |x| if (!x[t]) continue;
            if (!stepLits(g, u, nd, g.masks.at(e))) continue;
            for (nd.succ) |q2| {
                if (!stateLits(g, t, &au.nodes[q2])) continue;
                const k = @as(usize, t) * nq + q2;
                if (id[k] == unreached) {
                    id[k] = @intCast(base.items.len);
                    try base.append(pa, t);
                    try aq.append(pa, q2);
                    try init.append(pa, false);
                }
                try targets.append(pa, id[k]);
                try masks.appendSlice(pa, g.masks.data[e * mw ..][0..mw]);
            }
        }
        try offsets.append(pa, @intCast(targets.items.len));
    }
    const m = base.items.len;
    if (m == 0) return null;
    const enabled = try pa.alloc(u64, m);
    defer pa.free(enabled);
    for (enabled, base.items) |*x, u| x.* = g.enabled[u] & cond;
    const pg = Graph{
        .n = @intCast(m),
        .npw = 0,
        .fps = &.{},
        .offsets = offsets.items,
        .targets = targets.items,
        .masks = .{ .width = g.masks.width, .table = g.masks.table, .data = masks.items },
        .enabled = enabled,
        .preds = &.{},
        .init = init.items,
        .parent = g.parent,
        .base = base.items,
    };
    var s = try Searcher.init(&pg, strong);
    defer s.deinit();
    s.cond = cond;
    s.need_self = true;
    const sets = try pa.alloc([]bool, au.nacc);
    defer {
        for (sets) |x| pa.free(x);
        pa.free(sets);
    }
    for (sets, 0..) |*x, j| {
        x.* = try pa.alloc(bool, m);
        for (x.*, aq.items) |*b, q| b.* = (au.nodes[q].acc >> @intCast(j)) & 1 != 0;
    }
    s.requires = sets;
    const allowed = try pa.alloc(bool, m);
    defer pa.free(allowed);
    @memset(allowed, true);
    var starts: std.ArrayList(u32) = .empty;
    defer starts.deinit(pa);
    for (init.items, 0..) |b, i| if (b) try starts.append(pa, @intCast(i));
    const l = (try s.findFair(starts.items, allowed, null)) orelse return null;
    // back to g's states; a stuttering step repeats a state: drop it
    var via: std.ArrayList(u32) = .empty;
    for (l.via) |x| {
        const u = base.items[x];
        if (via.items.len == 0 or via.items[via.items.len - 1] != u) try via.append(pa, u);
    }
    var cyc: std.ArrayList(u32) = .empty;
    for (l.cycle) |x| {
        const u = base.items[x];
        if (cyc.items.len == 0 or cyc.items[cyc.items.len - 1] != u) try cyc.append(pa, u);
    }
    while (cyc.items.len > 1 and cyc.items[cyc.items.len - 1] == cyc.items[0]) cyc.items.len -= 1;
    return .{ .via = via.items, .cycle = cyc.items, .stutter = l.stutter or cyc.items.len == 1 };
}

// ------------------------------------------------------------------- build

/// Where each stored state sits in a dense numbering, and the graph over it.
pub const Built = struct {
    g: Graph,
    /// states whose record has been seen (those have their edges and data)
    expanded: []bool,

    pub fn free(b: *Built) void {
        pa.free(b.g.fps);
        pa.free(b.g.offsets);
        pa.free(b.g.enabled);
        pa.free(b.g.preds);
        pa.free(b.g.init);
        if (b.g.parent.len > 0) pa.free(b.g.parent);
        pa.free(b.expanded);
        if (b.g.targets.len > 0) pa.free(b.g.targets);
        if (b.g.masks.table.len > 0) pa.free(b.g.masks.table);
        if (b.g.masks.data.len > 0) pa.free(b.g.masks.data);
    }
};

pub const ShardSlice = struct {
    slots: []const u64,
    parents: []const u64,
};

/// The index of the stored state with fingerprint `fp0`.
fn stateIndex(shards: []const ShardSlice, shard_off: []const usize, slot_idx: []const u32, fp0: u64) ?u32 {
    const fp = if (fp0 == 0) 1 else fp0;
    const si: usize = if (shards.len == 1) 0 else @intCast(fp >> 56);
    const slots = shards[si].slots;
    const base = shard_off[si];
    const mask = slots.len - 1;
    var i: usize = @intCast(fp & mask);
    while (true) {
        const cur = slots[i];
        if (cur == fp) return slot_idx[base + i];
        if (cur == 0) return null;
        i = (i + 1) & mask;
    }
}

/// Sorts the outgoing edges `targets[start..end]` and their corresponding
/// entries in `out_masks` by ascending target state index, so adjacency lists
/// are independent of fingerprint values.
fn sortEdges(targets: []u32, out_masks: []u8, start: usize, len: usize, width: u8) void {
    if (len <= 1) return;
    const ts = targets[start..][0..len];
    if (len <= 32) {
        var i: usize = 1;
        while (i < len) : (i += 1) {
            const key = ts[i];
            switch (width) {
                0 => {
                    var j = i;
                    while (j > 0 and ts[j - 1] > key) : (j -= 1) ts[j] = ts[j - 1];
                    ts[j] = key;
                },
                1 => {
                    const mv = out_masks[start + i];
                    var j = i;
                    while (j > 0 and ts[j - 1] > key) : (j -= 1) {
                        ts[j] = ts[j - 1];
                        out_masks[start + j] = out_masks[start + j - 1];
                    }
                    ts[j] = key;
                    out_masks[start + j] = mv;
                },
                2 => {
                    const mv = readAt(u16, out_masks, start + i);
                    var j = i;
                    while (j > 0 and ts[j - 1] > key) : (j -= 1) {
                        ts[j] = ts[j - 1];
                        writeAt(u16, out_masks, start + j, readAt(u16, out_masks, start + j - 1));
                    }
                    ts[j] = key;
                    writeAt(u16, out_masks, start + j, mv);
                },
                else => {
                    const mv = readAt(u64, out_masks, start + i);
                    var j = i;
                    while (j > 0 and ts[j - 1] > key) : (j -= 1) {
                        ts[j] = ts[j - 1];
                        writeAt(u64, out_masks, start + j, readAt(u64, out_masks, start + j - 1));
                    }
                    ts[j] = key;
                    writeAt(u64, out_masks, start + j, mv);
                },
            }
        }
        return;
    }
    // Heapsort in place for large out-degrees (O(d log d), zero allocation).
    const swapEdge = struct {
        fn f(t: []u32, m: []u8, s: usize, w: u8, a: usize, b: usize) void {
            std.mem.swap(u32, &t[a], &t[b]);
            switch (w) {
                0 => {},
                1 => std.mem.swap(u8, &m[s + a], &m[s + b]),
                2 => {
                    const va = readAt(u16, m, s + a);
                    writeAt(u16, m, s + a, readAt(u16, m, s + b));
                    writeAt(u16, m, s + b, va);
                },
                else => {
                    const va = readAt(u64, m, s + a);
                    writeAt(u64, m, s + a, readAt(u64, m, s + b));
                    writeAt(u64, m, s + b, va);
                },
            }
        }
        fn sift(t: []u32, m: []u8, s: usize, w: u8, root0: usize, end: usize) void {
            var root = root0;
            while (root * 2 + 1 < end) {
                var child = root * 2 + 1;
                if (child + 1 < end and t[child] < t[child + 1]) child += 1;
                if (t[root] >= t[child]) return;
                f(t, m, s, w, root, child);
                root = child;
            }
        }
    };
    var i = len / 2;
    while (i > 0) {
        i -= 1;
        swapEdge.sift(ts, out_masks, start, width, i, len);
    }
    var end = len;
    while (end > 1) {
        end -= 1;
        swapEdge.f(ts, out_masks, start, width, 0, end);
        swapEdge.sift(ts, out_masks, start, width, 0, end);
    }
}

const BuildJob = struct {
    shards: []const ShardSlice,
    shard_off: []const usize,
    slot_idx: []const u32,
    rec: *Records,
    /// per-chunk remap tables from chunk mask indices to the graph's mask table
    remaps: [][]u32 = &.{},
    out: []u8 = &.{},
    npw: usize,
    g: *Graph,
    expanded: []bool,
    consume: bool = false,
    err: ?anyerror = null,

    fn lookup(j: *const BuildJob, fp: u64) ?u32 {
        return stateIndex(j.shards, j.shard_off, j.slot_idx, fp);
    }

    /// Fills the per-state data and the out-degree (in offsets[idx + 1]) of
    /// each recorded state. The records are left as they are.
    fn pass1(j: *BuildJob) void {
        const h = 3 + j.npw;
        for (j.rec.chunks.items) |*ch| {
            const buf = ch.words.items;
            var pos: usize = 0;
            while (pos < buf.len) {
                const idx = j.lookup(buf[pos]) orelse {
                    j.err = error.BrokenGraph;
                    return;
                };
                j.expanded[idx] = true;
                j.g.enabled[idx] = buf[pos + 1];
                @memcpy(j.g.preds[@as(usize, idx) * j.npw ..][0..j.npw], buf[pos + 2 ..][0..j.npw]);
                const n: usize = @intCast(buf[pos + h - 1]);
                j.g.offsets[idx + 1] = @intCast(n);
                pos += h + n;
            }
        }
    }

    fn pass2(j: *BuildJob) void {
        const h = 3 + j.npw;
        const width = j.g.masks.width;
        for (j.rec.chunks.items, 0..) |*ch, ci| {
            const buf = ch.words.items;
            const masks = ch.masks.view();
            const remap = if (ci < j.remaps.len) j.remaps[ci] else &.{};
            var pos: usize = 0;
            var e: usize = 0;
            while (pos < buf.len) {
                const idx: usize = j.lookup(buf[pos]) orelse {
                    j.err = error.BrokenGraph;
                    return;
                };
                const n: usize = @intCast(buf[pos + h - 1]);
                const start: usize = j.g.offsets[idx];
                var off: usize = start;
                for (buf[pos + h ..][0..n]) |sfp| {
                    j.g.targets[off] = j.lookup(sfp) orelse {
                        j.err = error.BrokenGraph;
                        return;
                    };
                    switch (width) {
                        0 => {},
                        1 => j.out[off] = @intCast(remap[masks.index(e)]),
                        2 => writeAt(u16, j.out, off, @intCast(remap[masks.index(e)])),
                        else => writeAt(u64, j.out, off, masks.at(e)),
                    }
                    off += 1;
                    e += 1;
                }
                sortEdges(j.g.targets, j.out, start, n, width);
                pos += h + n;
            }
            // Release each 4 MiB chunk back to the OS immediately once its edges
            // have been written into the demand-paged CSR graph (#7).
            if (j.consume) ch.deinit();
        }
        if (j.consume) {
            j.rec.chunks.deinit(pa);
            j.rec.chunks = .empty;
        }
    }
};

fn runJobs(jobs: []BuildJob, comptime f: fn (*BuildJob) void) !void {
    if (jobs.len == 1) {
        f(&jobs[0]);
    } else {
        const ts = try pa.alloc(std.Thread, jobs.len);
        defer pa.free(ts);
        for (ts, jobs) |*t, *j| t.* = try std.Thread.spawn(.{}, f, .{j});
        for (ts) |t| t.join();
    }
    for (jobs) |j| if (j.err) |e| return e;
}

/// Builds the state graph from the visited table (`slots`: fingerprints, 0 =
/// empty; `parents`: 0 for an initial state) and the workers' records `recs`.
/// When `order` is provided (`order.len == n`), states are numbered in that
/// discovery order instead of hash-table slot order (so liveness counterexamples
/// do not depend on fingerprints). When `consume` is true, record chunks are
/// freed as pass2 populates the CSR graph to lower peak RSS.
pub fn build(slots: []const u64, parents: []const u64, n: usize, recs: []*Records, npw: usize, view: bool, order: ?[]const u64, consume: bool) !Built {
    const one = [_]ShardSlice{.{ .slots = slots, .parents = parents }};
    return buildSharded(&one, n, recs, npw, view, order, consume);
}

pub fn buildSharded(shards: []const ShardSlice, n: usize, recs: []*Records, npw: usize, view: bool, order: ?[]const u64, consume: bool) !Built {
    const shard_off = try pa.alloc(usize, shards.len);
    defer pa.free(shard_off);
    var total_slots: usize = 0;
    for (shards, 0..) |sd, si| {
        shard_off[si] = total_slots;
        total_slots += sd.slots.len;
    }
    const slot_idx = try pa.alloc(u32, total_slots);
    defer pa.free(slot_idx);
    var b = Built{
        .g = .{
            .n = @intCast(n),
            .npw = npw,
            .fps = try pa.alloc(u64, n),
            .offsets = try pa.alloc(u32, n + 1),
            .targets = &.{},
            .masks = .{},
            .enabled = try pa.alloc(u64, n),
            .preds = try pa.alloc(u64, n * npw),
            .init = try pa.alloc(bool, n),
        },
        .expanded = try pa.alloc(bool, n),
    };
    errdefer b.free();
    @memset(b.expanded, false);
    if (order) |ord| {
        if (ord.len != n) return error.BrokenGraph;
        for (ord, 0..) |fp0, k| {
            const fp = if (fp0 == 0) 1 else fp0;
            const si: usize = if (shards.len == 1) 0 else @intCast(fp >> 56);
            const slots = shards[si].slots;
            const mask = slots.len - 1;
            var i: usize = @intCast(fp & mask);
            while (true) {
                const cur = slots[i];
                if (cur == fp) break;
                if (cur == 0) return error.BrokenGraph;
                i = (i + 1) & mask;
            }
            slot_idx[shard_off[si] + i] = @intCast(k);
            b.g.fps[k] = fp;
            b.g.init[k] = shards[si].parents[i] == 0;
        }
    } else {
        var k: u32 = 0;
        for (shards, 0..) |sd, si| {
            const base = shard_off[si];
            for (sd.slots, sd.parents, 0..) |fp, par, i| if (fp != 0) {
                if (k >= n) return error.BrokenGraph;
                slot_idx[base + i] = k;
                b.g.fps[k] = fp;
                b.g.init[k] = par == 0;
                k += 1;
            };
        }
        if (k != n) return error.BrokenGraph;
    }
    if (view) {
        b.g.parent = try pa.alloc(u32, n);
        for (shards, 0..) |sd, si| {
            const base = shard_off[si];
            for (sd.slots, sd.parents, 0..) |fp, par, i| if (fp != 0) {
                b.g.parent[slot_idx[base + i]] = if (par == 0) unreached else stateIndex(shards, shard_off, slot_idx, par) orelse return error.BrokenGraph;
            };
        }
    }
    @memset(b.g.offsets, 0);
    const jobs = try pa.alloc(BuildJob, recs.len);
    defer pa.free(jobs);
    for (jobs, recs) |*j, r| j.* = .{ .shards = shards, .shard_off = shard_off, .slot_idx = slot_idx, .rec = r, .npw = npw, .g = &b.g, .expanded = b.expanded, .consume = consume };
    defer for (jobs) |j| {
        for (j.remaps) |rm| if (rm.len > 0) pa.free(rm);
        if (j.remaps.len > 0) pa.free(j.remaps);
    };
    try runJobs(jobs, BuildJob.pass1);
    var total: u64 = 0;
    for (1..n + 1) |i| {
        total += b.g.offsets[i];
        if (total > std.math.maxInt(u32)) return error.GraphTooLarge;
        b.g.offsets[i] = @intCast(total);
    }
    b.g.targets = try pa.alloc(u32, total);
    const width = try mergeTables(jobs, &b.g.masks);
    if (width > 0) {
        const data = try pa.alloc(u8, total * width);
        b.g.masks.data = data;
        for (jobs) |*j| j.out = data;
    }
    b.g.masks.width = width;
    try runJobs(jobs, BuildJob.pass2);
    return b;
}

/// One table with the masks of every worker's record chunks, and where each
/// chunk's masks are in it. Returns the width of the graph's indices.
fn mergeTables(jobs: []BuildJob, out: *Masks) !u8 {
    for (jobs) |j| for (j.rec.chunks.items) |*ch| if (ch.masks.width == 8) return 8;
    var map: std.AutoHashMapUnmanaged(u64, u32) = .empty;
    defer map.deinit(pa);
    var table: std.ArrayList(u64) = .empty;
    errdefer table.deinit(pa);
    for (jobs) |*j| {
        const nch = j.rec.chunks.items.len;
        if (nch == 0) continue;
        j.remaps = try pa.alloc([]u32, nch);
        @memset(j.remaps, &.{});
        for (j.rec.chunks.items, 0..) |*ch, ci| {
            const tbl = ch.masks.table.items;
            if (tbl.len == 0) continue;
            const rm = try pa.alloc(u32, tbl.len);
            for (rm, tbl) |*r, m| {
                const g = try map.getOrPut(pa, m);
                if (!g.found_existing) {
                    g.value_ptr.* = @intCast(table.items.len);
                    try table.append(pa, m);
                }
                r.* = g.value_ptr.*;
            }
            j.remaps[ci] = rm;
        }
    }
    const width = Masks.widthFor(table.items.len);
    if (width == 8) table.clearAndFree(pa) else out.table = try table.toOwnedSlice(pa);
    return width;
}

test "mask column: every width, and the widths of the merged table" {
    // edge e has mask e % d: d distinct masks
    for ([_]struct { usize, u8 }{ .{ 1, 0 }, .{ 2, 1 }, .{ 256, 1 }, .{ 257, 2 }, .{ 65536, 2 }, .{ 65537, 8 } }) |t| {
        const d, const width = t;
        var c = MaskCol{};
        defer c.deinit();
        const n = d * 2 + 3;
        for (0..n) |e| try c.append((e % d) *% 0x9e3779b97f4a7c15);
        const m = c.view();
        try std.testing.expectEqual(width, m.width);
        try std.testing.expectEqual(n * width, m.data.len);
        for (0..n) |e| try std.testing.expectEqual((e % d) *% 0x9e3779b97f4a7c15, m.at(e));
    }
}

test "build: the graph has the masks of the records, at every width" {
    // two workers, states 1..n in a table of their fingerprints; state i steps
    // to 1 + i % n and 1 + 7i % n. The workers see different masks, in
    // different orders, so that their tables differ.
    const n = 70000;
    const size = 1 << 18;
    const slots = try zeros(u64, size);
    defer pa.free(slots);
    const parents = try zeros(u64, size);
    defer pa.free(parents);
    for (1..n + 1) |i| slots[i] = i;
    for ([_]struct { u64, u8 }{ .{ 1, 0 }, .{ 2, 1 }, .{ 256, 1 }, .{ 300, 2 }, .{ 60000, 2 }, .{ 70000, 8 } }) |t| {
        const d, const width = t;
        var recs = [_]Records{ .{}, .{} };
        defer for (&recs) |*r| r.deinit();
        for (1..n + 1) |k| {
            const i = n + 1 - k;
            const w = &recs[if (i % 3 == 0) 1 else 0];
            try w.add(i, i & 1, &.{i}, &.{ 1 + i % n, 1 + 7 * i % n }, &.{ i % d, (i / 2) % d });
        }
        var rec_ptrs = [_]*Records{ &recs[0], &recs[1] };
        var b = try build(slots, parents, n, &rec_ptrs, 1, false, null, true);
        defer b.free();
        try std.testing.expectEqual(width, b.g.masks.width);
        try std.testing.expectEqual(@as(usize, 0), recs[0].chunks.items.len);
        try std.testing.expectEqual(@as(usize, 0), recs[1].chunks.items.len);
        for (1..n + 1) |i| {
            const u = i - 1;
            try std.testing.expectEqual(i, b.g.fps[u]);
            try std.testing.expectEqual(i, b.g.preds[u]);
            const o = b.g.offsets[u];
            try std.testing.expectEqual(o + 2, b.g.offsets[u + 1]);
            const t0: u32 = @intCast(i % n);
            const t1: u32 = @intCast(7 * i % n);
            const m0: u64 = i % d;
            const m1: u64 = (i / 2) % d;
            if (t0 <= t1) {
                try std.testing.expectEqual(t0, b.g.targets[o]);
                try std.testing.expectEqual(t1, b.g.targets[o + 1]);
                try std.testing.expectEqual(m0, b.g.masks.at(o));
                try std.testing.expectEqual(m1, b.g.masks.at(o + 1));
            } else {
                try std.testing.expectEqual(t1, b.g.targets[o]);
                try std.testing.expectEqual(t0, b.g.targets[o + 1]);
                try std.testing.expectEqual(m1, b.g.masks.at(o));
                try std.testing.expectEqual(m0, b.g.masks.at(o + 1));
            }
        }
    }
}
