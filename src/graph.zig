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
//! A record is: [fp, enabled bits, npw predicate words, n, (succ fp, edge mask) * n].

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
};

pub const Prop = struct {
    name: []const u8,
    kind: Kind,
    p: u32 = 0,
    q: u32 = 0,
    act: u32 = 0,
    aut: u32 = 0,
};

/// A literal of an automaton node: state predicate `idx` (in the state), bit
/// `idx` of the edge mask (on the step leaving the state), or the enabled bit
/// `idx` (ENABLED <<A>>_v in the state). `atom` is resolved to `step` before
/// the search.
pub const LitKind = enum(u8) { pred, step, atom, en };
pub const Lit = struct { kind: LitKind, idx: u32, neg: bool };

/// A generalised Büchi automaton: a run must visit a node of each acceptance
/// set (bit j of `acc`) infinitely often.
pub const ANode = struct { lits: []Lit, succ: []const u32, acc: u64 };
pub const Aut = struct { nodes: []const ANode, init: []const u32, nacc: u32 };

pub const max_fair = 64;

pub const Graph = struct {
    n: u32,
    npw: usize,
    fps: []u64,
    offsets: []u32, // n + 1
    targets: []u32,
    masks: []u64, // per edge: the fairness actions it is a step of
    enabled: []u64, // per state: the fairness actions with a step from it
    preds: []u64, // n * npw words: state predicate truth
    init: []bool,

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
        inline for (.{ "idx", "low", "mark", "cmark", "bmark", "bpar", "dist", "par", "onstk" }) |f| pa.free(@field(s, f));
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
            .bmark = try zeros(u32, n),
            .bpar = try zeros(u32, n),
            .dist = try zeros(u32, n),
            .par = try zeros(u32, n),
            .onstk = try zeros(bool, n),
        };
    }

    /// Breadth-first from `starts` through `allowed` states; fills dist/par and
    /// leaves the reached states in `queue`, nearest first.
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
                if (allowed[w] and s.dist[w] == unreached) {
                    s.dist[w] = s.dist[u] + 1;
                    s.par[w] = u;
                    try s.queue.append(pa, w);
                }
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
                var fresh = g.masks[e] & s.cond & ~seen;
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
        }
    }
    return .ok;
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
    var masks: std.ArrayList(u64) = .empty;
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
            if (!stepLits(g, u, nd, g.masks[e])) continue;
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
                try masks.append(pa, g.masks[e] & cond);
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
        .masks = masks.items,
        .enabled = enabled,
        .preds = &.{},
        .init = init.items,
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
    /// the state index of each occupied slot of the visited table
    slot_idx: []u32,

    pub fn free(b: *Built) void {
        pa.free(b.g.fps);
        pa.free(b.g.offsets);
        pa.free(b.g.enabled);
        pa.free(b.g.preds);
        pa.free(b.g.init);
        pa.free(b.expanded);
        pa.free(b.slot_idx);
        if (b.g.targets.len > 0) pa.free(b.g.targets);
        if (b.g.masks.len > 0) pa.free(b.g.masks);
    }
};

const BuildJob = struct {
    slots: []const u64,
    slot_idx: []const u32,
    buf: []const u64,
    npw: usize,
    g: *Graph,
    expanded: []bool,
    err: ?anyerror = null,

    fn lookup(j: *const BuildJob, fp0: u64) ?u32 {
        const fp = if (fp0 == 0) 1 else fp0;
        const mask = j.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = j.slots[i];
            if (cur == fp) return j.slot_idx[i];
            if (cur == 0) return null;
            i = (i + 1) & mask;
        }
    }

    /// Fills the per-state data and the out-degree (in offsets[idx + 1]) of
    /// each recorded state. The records are left as they are.
    fn pass1(j: *BuildJob) void {
        const h = 3 + j.npw;
        var pos: usize = 0;
        while (pos < j.buf.len) {
            const idx = j.lookup(j.buf[pos]) orelse {
                j.err = error.BrokenGraph;
                return;
            };
            j.expanded[idx] = true;
            j.g.enabled[idx] = j.buf[pos + 1];
            @memcpy(j.g.preds[@as(usize, idx) * j.npw ..][0..j.npw], j.buf[pos + 2 ..][0..j.npw]);
            const n: usize = @intCast(j.buf[pos + h - 1]);
            j.g.offsets[idx + 1] = @intCast(n);
            pos += h + 2 * n;
        }
    }

    fn pass2(j: *BuildJob) void {
        const h = 3 + j.npw;
        var pos: usize = 0;
        while (pos < j.buf.len) {
            const idx: usize = j.lookup(j.buf[pos]) orelse {
                j.err = error.BrokenGraph;
                return;
            };
            const n: usize = @intCast(j.buf[pos + h - 1]);
            var off: usize = j.g.offsets[idx];
            var q = pos + h;
            for (0..n) |_| {
                j.g.targets[off] = j.lookup(j.buf[q]) orelse {
                    j.err = error.BrokenGraph;
                    return;
                };
                j.g.masks[off] = j.buf[q + 1];
                off += 1;
                q += 2;
            }
            pos += h + 2 * n;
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
/// empty; `parents`: 0 for an initial state) and the workers' records `bufs`.
/// Fails with error.BrokenGraph when a record names a state that is not stored
/// (the table and the records are out of step), error.GraphTooLarge past 2^32
/// edges.
pub fn build(slots: []const u64, parents: []const u64, n: usize, bufs: []const []const u64, npw: usize) !Built {
    // states in a dense numbering: the occupied slots, in table order
    const slot_idx = try pa.alloc(u32, slots.len);
    var b = Built{
        .g = .{
            .n = @intCast(n),
            .npw = npw,
            .fps = try pa.alloc(u64, n),
            .offsets = try pa.alloc(u32, n + 1),
            .targets = &.{},
            .masks = &.{},
            .enabled = try pa.alloc(u64, n),
            .preds = try pa.alloc(u64, n * npw),
            .init = try pa.alloc(bool, n),
        },
        .expanded = try pa.alloc(bool, n),
        .slot_idx = slot_idx,
    };
    errdefer b.free();
    @memset(b.expanded, false);
    {
        var k: u32 = 0;
        for (slots, parents, 0..) |fp, par, i| if (fp != 0) {
            if (k >= n) return error.BrokenGraph;
            slot_idx[i] = k;
            b.g.fps[k] = fp;
            b.g.init[k] = par == 0;
            k += 1;
        };
        if (k != n) return error.BrokenGraph;
    }
    @memset(b.g.offsets, 0);
    const jobs = try pa.alloc(BuildJob, bufs.len);
    defer pa.free(jobs);
    for (jobs, bufs) |*j, buf| j.* = .{ .slots = slots, .slot_idx = slot_idx, .buf = buf, .npw = npw, .g = &b.g, .expanded = b.expanded };
    try runJobs(jobs, BuildJob.pass1);
    var total: u64 = 0;
    for (1..n + 1) |i| {
        total += b.g.offsets[i];
        if (total > std.math.maxInt(u32)) return error.GraphTooLarge;
        b.g.offsets[i] = @intCast(total);
    }
    b.g.targets = try pa.alloc(u32, total);
    b.g.masks = try pa.alloc(u64, total);
    try runJobs(jobs, BuildJob.pass2);
    return b;
}
