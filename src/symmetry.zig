//! SYMMETRY and VIEW (cfg): which states the search counts as the same.
//!
//! - SYMMETRY Perms: Perms is a set of permutations of model values. Two
//!   states are the same when a permutation of the group they generate maps
//!   one onto the other; each state stands for its smallest image (as
//!   everystate does), so the distinct count is the number of orbits.
//! - VIEW V: two states are the same when V has the same value in both.
//!
//! The state kept, expanded and shown in traces is the one reached; only its
//! fingerprint changes.

const std = @import("std");
const V = @import("value.zig");
const Value = V.Value;

/// A permutation: (from, to) pairs of model value ids, sorted, identity left out.
pub const Perm = []const [2]u32;

/// A permutation as a table: map[m] is the image of model value m (m past
/// the end: itself).
pub const Map = []const u32;

pub const Error = error{ OutOfMemory, NotAPermutation, TooLarge };

/// The group the permutations in `set` (a set of functions between model
/// values) generate, without the identity, as tables.
pub fn group(a: std.mem.Allocator, set: Value) Error![]const Map {
    const perms = try groupPerms(a, set);
    const maps = try a.alloc(Map, perms.len);
    for (perms, maps) |p, *m| {
        var top: u32 = 0;
        for (p) |pq| top = @max(top, pq[0] + 1);
        const t = try a.alloc(u32, top);
        for (t, 0..) |*x, i| x.* = @intCast(i);
        for (p) |pq| t[pq[0]] = pq[1];
        m.* = t;
    }
    return maps;
}

fn groupPerms(a: std.mem.Allocator, set: Value) Error![]const Perm {
    if (set != .set) return error.NotAPermutation;
    var gens: std.ArrayList(Perm) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (set.set) |f| {
        const p = try toPerm(a, f);
        if (p.len == 0) continue;
        const gop = try seen.getOrPut(a, std.mem.sliceAsBytes(p));
        if (!gop.found_existing) try gens.append(a, p);
    }
    var all: std.ArrayList(Perm) = .empty;
    try all.appendSlice(a, gens.items);
    var start: usize = 0;
    while (start < all.items.len) {
        const end = all.items.len;
        for (gens.items) |g| for (start..end) |i| {
            const p = try compose(a, g, all.items[i]);
            if (p.len == 0) continue;
            const gop = try seen.getOrPut(a, std.mem.sliceAsBytes(p));
            if (!gop.found_existing) {
                try all.append(a, p);
                if (all.items.len > 1_000_000) return error.TooLarge;
            }
        };
        start = end;
    }
    return all.items;
}

fn toPerm(a: std.mem.Allocator, f: Value) Error!Perm {
    const ks: []const Value, const vs: []const Value = switch (f) {
        .func => |fp| .{ fp.keys, fp.vals },
        .seq => |xs| if (xs.len == 0) .{ &.{}, &.{} } else return error.NotAPermutation,
        else => return error.NotAPermutation,
    };
    const dom = try a.alloc(u32, ks.len);
    const rng = try a.alloc(u32, vs.len);
    var out: std.ArrayList([2]u32) = .empty;
    for (ks, vs, dom, rng) |k, v, *dk, *rv| {
        if (k != .model or v != .model) return error.NotAPermutation;
        dk.* = k.model;
        rv.* = v.model;
        if (k.model != v.model) try out.append(a, .{ k.model, v.model });
    }
    // Validate bijection: sorted range must equal sorted domain (and domain has unique keys).
    std.mem.sort(u32, dom, {}, std.sort.asc(u32));
    std.mem.sort(u32, rng, {}, std.sort.asc(u32));
    if (!std.mem.eql(u32, dom, rng)) return error.NotAPermutation;
    sortPairs(out.items);
    return out.items;
}

fn sortPairs(ps: [][2]u32) void {
    std.sort.insertion([2]u32, ps, {}, struct {
        fn lt(_: void, x: [2]u32, y: [2]u32) bool {
            return x[0] < y[0];
        }
    }.lt);
}

fn image(p: Perm, m: u32) u32 {
    for (p) |pq| if (pq[0] == m) return pq[1];
    return m;
}

/// g after h: m -> g(h(m)).
fn compose(a: std.mem.Allocator, g: Perm, h: Perm) Error!Perm {
    var out: std.ArrayList([2]u32) = .empty;
    for (h) |pq| {
        const to = image(g, pq[1]);
        if (to != pq[0]) try out.append(a, .{ pq[0], to });
    }
    for (g) |pq| {
        if (image(h, pq[0]) != pq[0]) continue; // moved by h: done above
        if (pq[1] != pq[0]) try out.append(a, pq);
    }
    sortPairs(out.items);
    return out.items;
}

fn indexOf(ps: []const Perm, p: Perm) ?usize {
    for (ps, 0..) |q, i| {
        if (q.len != p.len) continue;
        if (std.mem.eql(u8, std.mem.sliceAsBytes(q), std.mem.sliceAsBytes(p))) return i;
    }
    return null;
}

inline fn mapImage(p: Map, m: u32) u32 {
    return if (m < p.len) p[m] else m;
}

/// v with every model value m replaced by p(m). A value p leaves alone is
/// returned as it is, without copying (most of a state usually is).
pub fn permute(a: std.mem.Allocator, v: Value, p: Map) error{OutOfMemory}!Value {
    switch (v) {
        .boolean, .int, .str => return v,
        .model => |m| return .{ .model = mapImage(p, m) },
        .seq, .set => |xs| {
            const out = (try permuteAll(a, xs, p)) orelse return v;
            return if (v == .seq) .{ .seq = out } else .{ .set = V.normalize(out) };
        },
        .func => |f| {
            const vs = try permuteAll(a, f.vals, p);
            const ks = (try permuteAll(a, f.keys, p)) orelse {
                // same keys (a record, say): same order, same shape
                const nv = vs orelse return v;
                const g = try a.create(V.Func);
                g.* = .{ .keys = f.keys, .vals = nv, .shape = f.shape };
                return .{ .func = g };
            };
            const vals = vs orelse try a.dupe(Value, f.vals);
            // keys back in order, values along
            var i: usize = 1;
            while (i < ks.len) : (i += 1) {
                var j = i;
                while (j > 0 and V.cmp(ks[j - 1], ks[j]) == .gt) : (j -= 1) {
                    std.mem.swap(Value, &ks[j - 1], &ks[j]);
                    std.mem.swap(Value, &vals[j - 1], &vals[j]);
                }
            }
            const g = try a.create(V.Func);
            g.* = .{ .keys = ks, .vals = vals };
            V.shaped(g);
            return .{ .func = g };
        },
    }
}

/// The images of xs, or null when p leaves every one alone.
fn permuteAll(a: std.mem.Allocator, xs: []const Value, p: Map) error{OutOfMemory}!?[]Value {
    for (xs, 0..) |x, i| {
        const y = try permute(a, x, p);
        if (same(x, y)) continue;
        const out = try a.alloc(Value, xs.len);
        @memcpy(out[0..i], xs[0..i]);
        out[i] = y;
        for (xs[i + 1 ..], out[i + 1 ..]) |z, *o| o.* = try permute(a, z, p);
        return out;
    }
    return null;
}

/// y is x itself (permute returned it unchanged).
fn same(x: Value, y: Value) bool {
    return switch (x) {
        .boolean, .int, .str => true,
        .model => |m| y.model == m,
        .seq => |xs| xs.ptr == y.seq.ptr,
        .set => |xs| xs.ptr == y.set.ptr,
        .func => |f| f == y.func,
    };
}

/// The smallest image of a single value under the group (used for SYMMETRY + VIEW).
pub fn canonicalValue(a: std.mem.Allocator, val: Value, perms: []const Map) error{OutOfMemory}!Value {
    var best = val;
    for (perms) |p| {
        const cand = try permute(a, val, p);
        if (V.cmp(cand, best) == .lt) best = cand;
    }
    return best;
}

/// The smallest image of a state (its variables in order) under the group.
pub fn canonical(a: std.mem.Allocator, state: []const Value, perms: []const Map) error{OutOfMemory}![]const Value {
    var best: []const Value = state;
    var cand = try a.alloc(Value, state.len);
    for (perms) |p| {
        var order: std.math.Order = .eq;
        for (state, 0..) |x, i| {
            cand[i] = try permute(a, x, p);
            if (order == .eq) order = V.cmp(cand[i], best[i]);
            if (order == .gt) break;
        }
        if (order == .lt) {
            best = cand;
            cand = try a.alloc(Value, state.len);
        }
    }
    return best;
}

test "group of two transpositions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p = try compose(a, &.{ .{ 1, 2 }, .{ 2, 1 } }, &.{ .{ 2, 3 }, .{ 3, 2 } });
    // (1 2) after (2 3): 1->2, 2->3->3? 2 -> h -> 3 -> g -> 3; 3 -> 2 -> 1
    try std.testing.expectEqual(@as(usize, 3), p.len);
}
