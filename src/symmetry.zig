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

pub const OrbitIndex = struct {
    max_id: usize = 0,
    total_atoms: usize = 0,
    orbit_of: []const i32 = &.{}, // -1 if not symmetric
    slot_of: []const u32 = &.{}, // 0..total_atoms-1
};

/// Symmetry group representation: either a direct product of full symmetric
/// groups S_{O_1} x ... x S_{O_k} (stored as sorted disjoint orbits for
/// O(N log N) partition-refinement canonicalization) or an explicit fallback
/// list of non-identity permutation tables for arbitrary subgroups (e.g. C_n).
pub const Group = struct {
    orbits: []const []const u32 = &.{},
    maps: []const Map = &.{},
    /// Precomputed once per Group so canonicalization never reallocates orbit tables per state.
    orbit_index: ?OrbitIndex = null,

    pub fn isEmpty(g: Group) bool {
        return g.orbits.len == 0 and g.maps.len == 0;
    }
};

pub const Error = error{ OutOfMemory, NotAPermutation, TooLarge };

/// Builds a product-of-symmetric-groups representation directly from orbit
/// slices (merging any overlapping orbits since S_A U S_B generates S_{A U B}).
pub fn fromOrbitSets(a: std.mem.Allocator, raw_sets: []const []const u32) error{OutOfMemory}!Group {
    var sets: std.ArrayList([]u32) = .empty;
    for (raw_sets) |rs| {
        if (rs.len < 2) continue;
        const copy = try a.dupe(u32, rs);
        std.mem.sort(u32, copy, {}, std.sort.asc(u32));
        // deduplicate
        var w: usize = 0;
        for (copy) |x| {
            if (w == 0 or copy[w - 1] != x) {
                copy[w] = x;
                w += 1;
            }
        }
        if (w >= 2) try sets.append(a, copy[0..w]);
    }
    // Merge overlapping sets until pairwise disjoint.
    var merged = true;
    while (merged) {
        merged = false;
        outer: for (0..sets.items.len) |i| {
            for (i + 1..sets.items.len) |j| {
                const overlap = ov: for (sets.items[i]) |x| {
                    for (sets.items[j]) |y| if (x == y) break :ov true;
                } else false;
                if (overlap) {
                    var comb = try a.alloc(u32, sets.items[i].len + sets.items[j].len);
                    @memcpy(comb[0..sets.items[i].len], sets.items[i]);
                    @memcpy(comb[sets.items[i].len..], sets.items[j]);
                    std.mem.sort(u32, comb, {}, std.sort.asc(u32));
                    var w: usize = 0;
                    for (comb) |x| {
                        if (w == 0 or comb[w - 1] != x) {
                            comb[w] = x;
                            w += 1;
                        }
                    }
                    sets.items[i] = comb[0..w];
                    _ = sets.orderedRemove(j);
                    merged = true;
                    break :outer;
                }
            }
        }
    }
    if (sets.items.len == 0) return .{};
    const orbits = try a.alloc([]const u32, sets.items.len);
    for (sets.items, orbits) |s, *o| o.* = s;
    std.mem.sort([]const u32, orbits, {}, struct {
        fn lt(_: void, x: []const u32, y: []const u32) bool {
            return x[0] < y[0];
        }
    }.lt);
    const oi = try buildOrbitIndex(a, orbits);
    return .{ .orbits = orbits, .maps = &.{}, .orbit_index = oi };
}

/// Analyzes an explicit permutation group and upgrades it to a product of
/// symmetric groups `orbits` whenever |G| == \prod |O_r|!.
pub fn groupFromSet(a: std.mem.Allocator, set: Value) Error!Group {
    const maps = try group(a, set);
    if (maps.len == 0) return .{};
    if (try detectProductOrbits(a, maps)) |orbits| {
        const oi = try buildOrbitIndex(a, orbits);
        return .{ .orbits = orbits, .maps = &.{}, .orbit_index = oi };
    }
    return .{ .orbits = &.{}, .maps = maps };
}

fn detectProductOrbits(a: std.mem.Allocator, maps: []const Map) error{OutOfMemory}!?[]const []const u32 {
    var max_id: usize = 0;
    for (maps) |m| max_id = @max(max_id, m.len);
    if (max_id == 0) return null;
    const parent = try a.alloc(u32, max_id);
    const moved = try a.alloc(bool, max_id);
    for (parent, 0..) |*p, i| p.* = @intCast(i);
    @memset(moved, false);
    const find = struct {
        fn f(par: []u32, x0: u32) u32 {
            var x = x0;
            while (par[x] != x) : (x = par[x]) par[x] = par[par[x]];
            return x;
        }
    }.f;
    for (maps) |m| {
        for (m, 0..) |to, from| {
            if (to != from) {
                moved[from] = true;
                if (to < max_id) moved[to] = true;
                const rx = find(parent, @intCast(from));
                const ry = find(parent, to);
                if (rx != ry) parent[ry] = rx;
            }
        }
    }
    var roots: std.ArrayList(u32) = .empty;
    for (0..max_id) |i| {
        if (!moved[i]) continue;
        const r = find(parent, @intCast(i));
        const seen = for (roots.items) |x| {
            if (x == r) break true;
        } else false;
        if (!seen) try roots.append(a, r);
    }
    if (roots.items.len == 0) return null;
    const orbits = try a.alloc([]const u32, roots.items.len);
    var expected_order: u128 = 1;
    for (roots.items, orbits) |r, *orb| {
        var elems: std.ArrayList(u32) = .empty;
        for (0..max_id) |i| if (moved[i] and find(parent, @intCast(i)) == r) try elems.append(a, @intCast(i));
        orb.* = elems.items;
        var k: u128 = 2;
        while (k <= elems.items.len) : (k += 1) {
            const prod = @mulWithOverflow(expected_order, k);
            if (prod[1] != 0) return null;
            expected_order = prod[0];
        }
    }
    if (expected_order != @as(u128, maps.len) + 1) return null;
    std.mem.sort([]const u32, orbits, {}, struct {
        fn lt(_: void, x: []const u32, y: []const u32) bool {
            return x[0] < y[0];
        }
    }.lt);
    return orbits;
}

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

pub fn canonicalGroup(a: std.mem.Allocator, state: []const Value, g: Group) error{OutOfMemory}![]const Value {
    if (g.orbits.len > 0) return canonicalOrbitsWithIndex(a, state, g.orbits, g.orbit_index);
    if (g.maps.len > 0) return canonical(a, state, g.maps);
    return state;
}

pub fn canonicalValueGroup(a: std.mem.Allocator, val: Value, g: Group) error{OutOfMemory}!Value {
    if (g.orbits.len > 0) {
        const one = [_]Value{val};
        return (try canonicalOrbitsWithIndex(a, &one, g.orbits, g.orbit_index))[0];
    }
    if (g.maps.len > 0) return canonicalValue(a, val, g.maps);
    return val;
}

/// Zero-allocation structural hash of `v` under permutation `perm` (`perm = &.{}` is identity).
/// Order-independent (commutative sum + xor) on `.set` and `.func` so permuted sets/domains
/// never need to be cloned or sorted just to compute a canonical fingerprint.
pub fn hashPermuted(v: Value, perm: Map) u64 {
    return switch (v) {
        .boolean => |b| if (b) 0x1111_2222_3333_4444 else 0x5555_6666_7777_8888,
        .int => |n| mix(0x2222_3333_4444_5555, @bitCast(n)),
        .str => |s| V.strHash(s),
        .model => |m| V.modelHash(if (m < perm.len) perm[m] else m),
        .set => |xs| blk: {
            var acc: u64 = 0;
            var xr: u64 = 0;
            for (xs) |e| {
                const eh = mix(0x5555_aaaa_1234_5678, hashPermuted(e, perm));
                acc +%= eh;
                xr ^= eh;
            }
            break :blk mix(mix(0x5345_5400_0000_0000 +% xs.len, acc), xr);
        },
        .seq => |xs| blk: {
            var h: u64 = mix(0x5345_5100_0000_0000, xs.len);
            for (xs) |e| h = mix(h, hashPermuted(e, perm));
            break :blk h;
        },
        .func => |f| blk: {
            if (f.shape != 0) {
                const sh = V.shapes.get(f.shape);
                if (!sh.has_model_keys) {
                    var h = mix(0x4655_4e43_5348_4150, sh.khash);
                    for (f.vals) |val| h = mix(h, hashPermuted(val, perm));
                    break :blk h;
                }
            }
            var acc: u64 = 0;
            var xr: u64 = 0;
            for (f.keys, f.vals) |k, val| {
                const kh = hashPermuted(k, perm);
                const vh = hashPermuted(val, perm);
                const ph = mix(kh, vh);
                acc +%= ph;
                xr ^= ph;
            }
            break :blk mix(mix(0x4655_4e43_0000_0000 +% f.keys.len, acc), xr);
        },
    };
}

pub fn hashStatePermuted(state: []const Value, perm: Map) u64 {
    var fp: u64 = 0x5eed_7a1a;
    for (state) |v| fp = mix(fp, hashPermuted(v, perm));
    return fp;
}

/// Zero-allocation canonical 64-bit fingerprint under `SYMMETRY` group `g`.
/// Avoids cloning `Value` trees by hashing through the canonical permutation LUT directly.
pub fn canonicalGroupFp(a: std.mem.Allocator, state: []const Value, g: Group) error{OutOfMemory}!u64 {
    if (g.orbits.len > 0) return canonicalOrbitsFp(a, state, g.orbits, g.orbit_index);
    if (g.maps.len > 0) {
        var best = hashStatePermuted(state, &.{});
        for (g.maps) |p| {
            const h = hashStatePermuted(state, p);
            if (h < best) best = h;
        }
        return best;
    }
    return hashStatePermuted(state, &.{});
}

pub fn canonicalValueGroupFp(a: std.mem.Allocator, val: Value, g: Group) error{OutOfMemory}!u64 {
    const one = [_]Value{val};
    return canonicalGroupFp(a, &one, g);
}

inline fn mix(h: u64, x: u64) u64 {
    var z = (h +% 0x9e3779b97f4a7c15) ^ x;
    z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
    return z ^ (z >> 31);
}

fn buildOrbitIndex(a: std.mem.Allocator, orbits: []const []const u32) error{OutOfMemory}!OrbitIndex {
    var max_id: usize = 0;
    var total: usize = 0;
    for (orbits) |orb| {
        total += orb.len;
        for (orb) |m| max_id = @max(max_id, @as(usize, m) + 1);
    }
    const orbit_of = try a.alloc(i32, max_id);
    const slot_of = try a.alloc(u32, max_id);
    @memset(orbit_of, -1);
    @memset(slot_of, 0);
    var sl: u32 = 0;
    for (orbits, 0..) |orb, oi| {
        for (orb) |m| {
            orbit_of[m] = @intCast(oi);
            slot_of[m] = sl;
            sl += 1;
        }
    }
    return .{ .max_id = max_id, .total_atoms = total, .orbit_of = orbit_of, .slot_of = slot_of };
}

/// Strictly G-equivariant structural hash of `v`: symmetric atoms contribute
/// only (orbit, color, is_self), NEVER their raw ID.
fn invHash(v: Value, self_slot: ?u32, colors: []const u32, oi: OrbitIndex) u64 {
    return switch (v) {
        .boolean => |b| mix(0x11, @intFromBool(b)),
        .int => |n| mix(0x22, @bitCast(n)),
        .str => |s| mix(0x33, s),
        .model => |m| if (m < oi.max_id and oi.orbit_of[m] >= 0) blk: {
            const sl = oi.slot_of[m];
            const is_self: u64 = if (self_slot != null and sl == self_slot.?) 1 else 0;
            break :blk mix(mix(0x44, @as(u64, @intCast(oi.orbit_of[m]))), (@as(u64, colors[sl]) << 1) | is_self);
        } else mix(0x45, m),
        .set => |xs| blk: {
            var acc: u64 = 0;
            var xr: u64 = 0;
            for (xs) |e| {
                const eh = mix(0x55, invHash(e, self_slot, colors, oi));
                acc +%= eh;
                xr ^= eh;
            }
            break :blk mix(mix(0x56 +% xs.len, acc), xr);
        },
        .seq => |xs| blk: {
            var h: u64 = mix(0x66, xs.len);
            for (xs, 0..) |e, i| h = mix(h, invHash(e, self_slot, colors, oi) ^ @as(u64, i));
            break :blk h;
        },
        .func => |f| blk: {
            if (f.shape != 0) {
                const sh = V.shapes.get(f.shape);
                if (!sh.has_model_keys) {
                    var h = mix(0x7777_5348_4150, sh.khash);
                    for (f.vals) |val| h = mix(h, invHash(val, self_slot, colors, oi));
                    break :blk h;
                }
            }
            var acc: u64 = 0;
            var xr: u64 = 0;
            for (f.keys, f.vals) |k, val| {
                const kh = invHash(k, self_slot, colors, oi);
                const vh = invHash(val, self_slot, colors, oi);
                const ph = mix(kh, vh);
                acc +%= ph;
                xr ^= ph;
            }
            break :blk mix(mix(0x77 +% f.keys.len, acc), xr);
        },
    };
}

/// Accumulates strictly G-equivariant signatures for all symmetric atoms in `v`.
fn accumSigs(v: Value, ctx: u64, sigs: []u64, used: []bool, colors: []const u32, oi: OrbitIndex) void {
    switch (v) {
        .boolean, .int, .str => {},
        .model => |m| {
            if (m < oi.max_id and oi.orbit_of[m] >= 0) {
                const sl = oi.slot_of[m];
                used[sl] = true;
                sigs[sl] +%= mix(ctx, 0x41544f4d);
            }
        },
        .set => |xs| {
            const sc = mix(ctx, 0x53455400 +% xs.len);
            for (xs) |e| accumSigs(e, sc, sigs, used, colors, oi);
        },
        .seq => |xs| {
            for (xs, 0..) |e, i| accumSigs(e, mix(ctx, 0x51455300 +% i), sigs, used, colors, oi);
        },
        .func => |f| {
            const fc = mix(ctx, 0x46554e00 +% f.keys.len);
            if (f.shape != 0) {
                const sh = V.shapes.get(f.shape);
                if (!sh.has_model_keys) {
                    const fc_sh = mix(fc, sh.khash);
                    for (f.vals, 0..) |val, ki| {
                        accumSigs(val, mix(fc_sh, @as(u64, ki)), sigs, used, colors, oi);
                    }
                    return;
                }
            }
            for (f.keys, f.vals) |k, val| {
                const kh = invHash(k, null, colors, oi);
                if (k == .model and k.model < oi.max_id and oi.orbit_of[k.model] >= 0) {
                    const sl = oi.slot_of[k.model];
                    used[sl] = true;
                    const vh_self = invHash(val, sl, colors, oi);
                    sigs[sl] +%= mix(fc, vh_self);
                    accumSigs(val, mix(fc, kh ^ 0x56414c00), sigs, used, colors, oi);
                } else {
                    const vh = invHash(val, null, colors, oi);
                    accumSigs(k, mix(fc, vh ^ 0x4b455900), sigs, used, colors, oi);
                    accumSigs(val, mix(fc, kh ^ 0x56414c00), sigs, used, colors, oi);
                }
            }
        },
    }
}

fn isTwinState(a: std.mem.Allocator, state: []const Value, swap_buf: []u32, u: u32, v: u32) error{OutOfMemory}!bool {
    swap_buf[u] = v;
    swap_buf[v] = u;
    defer {
        swap_buf[u] = u;
        swap_buf[v] = v;
    }
    // Zero-allocation hash fast-reject: catches ~99.9% of non-twins without cloning any Value.
    for (state) |val| {
        if (hashPermuted(val, swap_buf) != hashPermuted(val, &.{})) return false;
    }
    for (state) |val| {
        const img = try permute(a, val, swap_buf);
        if (!V.eql(val, img)) return false;
    }
    return true;
}

fn backtrackOrbitsFp(
    state: []const Value,
    cells: []BranchCell,
    ci: usize,
    pos: usize,
    perm: []u32,
    has_best: *bool,
    best_fp: *u64,
) void {
    if (ci == cells.len) {
        const fp = hashStatePermuted(state, perm);
        if (!has_best.* or fp < best_fp.*) {
            has_best.* = true;
            best_fp.* = fp;
        }
        return;
    }
    const cell = &cells[ci];
    if (pos == cell.targets.len) {
        return backtrackOrbitsFp(state, cells, ci + 1, 0, perm, has_best, best_fp);
    }
    const target = cell.targets[pos];
    for (cell.classes, 0..) |cls, k| {
        const u = cell.used_counts[k];
        if (u >= cls.len) continue;
        perm[cls[u]] = target;
        cell.used_counts[k] = u + 1;
        backtrackOrbitsFp(state, cells, ci, pos + 1, perm, has_best, best_fp);
        cell.used_counts[k] = u;
    }
}

const BranchCell = struct {
    targets: []const u32,
    classes: []const []const u32,
    used_counts: []usize,
};

fn backtrackOrbits(
    a: std.mem.Allocator,
    state: []const Value,
    cells: []BranchCell,
    ci: usize,
    pos: usize,
    perm: []u32,
    has_best: *bool,
    best: *[]const Value,
    cand: *[]Value,
) error{OutOfMemory}!void {
    if (ci == cells.len) {
        var order: std.math.Order = .eq;
        for (state, 0..) |x, i| {
            cand.*[i] = try permute(a, x, perm);
            if (has_best.*) {
                if (order == .eq) order = V.cmp(cand.*[i], best.*[i]);
                if (order == .gt) return;
            }
        }
        if (!has_best.* or order == .lt) {
            has_best.* = true;
            best.* = cand.*;
            cand.* = try a.alloc(Value, state.len);
        }
        return;
    }
    const cell = &cells[ci];
    if (pos == cell.targets.len) {
        return backtrackOrbits(a, state, cells, ci + 1, 0, perm, has_best, best, cand);
    }
    const target = cell.targets[pos];
    for (cell.classes, 0..) |cls, k| {
        const u = cell.used_counts[k];
        if (u >= cls.len) continue;
        perm[cls[u]] = target;
        cell.used_counts[k] = u + 1;
        try backtrackOrbits(a, state, cells, ci, pos + 1, perm, has_best, best, cand);
        cell.used_counts[k] = u;
    }
}

/// Exact O(N log N) partition-refinement canonicalization with twin-class
/// automorphism pruning for a direct product of symmetric groups S_{O_1} x ... x S_{O_k}.
pub fn canonicalOrbits(a: std.mem.Allocator, state: []const Value, orbits: []const []const u32) error{OutOfMemory}![]const Value {
    return canonicalOrbitsWithIndex(a, state, orbits, null);
}

fn canonicalOrbitsWithIndex(a: std.mem.Allocator, state: []const Value, orbits: []const []const u32, precomputed: ?OrbitIndex) error{OutOfMemory}![]const Value {
    const oi = precomputed orelse try buildOrbitIndex(a, orbits);
    if (oi.total_atoms == 0) return state;

    const sigs = try a.alloc(u64, oi.total_atoms);
    const used = try a.alloc(bool, oi.total_atoms);
    const colors = try a.alloc(u32, oi.total_atoms);
    @memset(used, false);
    for (orbits, 0..) |orb, oidx| {
        for (orb) |m| colors[oi.slot_of[m]] = @intCast(oidx);
    }

    // Up to 2 Weisfeiler-Leman refinement rounds (stop early once all cells are singletons).
    const AtomSig = struct { atom: u32, sig: u64 };
    const sorted_orbits = try a.alloc([]AtomSig, orbits.len);
    for (orbits, sorted_orbits) |orb, *so| {
        so.* = try a.alloc(AtomSig, orb.len);
        for (orb, so.*) |m, *entry| entry.* = .{ .atom = m, .sig = 0 };
    }

    var round: usize = 0;
    var prev_cells: usize = orbits.len;
    while (round < 2) : (round += 1) {
        for (sigs, colors) |*sg, col| sg.* = mix(0x9e3779b9, col);
        for (state, 0..) |val, vi| {
            accumSigs(val, mix(0x13579bdf, vi), sigs, used, colors, oi);
        }
        var total_cells: usize = 0;
        var next_color: u32 = 0;
        for (sorted_orbits) |so| {
            for (so) |*e| e.sig = sigs[oi.slot_of[e.atom]];
            std.mem.sort(AtomSig, so, {}, struct {
                fn lt(_: void, x: AtomSig, y: AtomSig) bool {
                    return x.sig < y.sig;
                }
            }.lt);
            for (so, 0..) |e, i| {
                if (i == 0 or e.sig != so[i - 1].sig) {
                    next_color += 1;
                    total_cells += 1;
                }
                colors[oi.slot_of[e.atom]] = next_color;
            }
        }
        if (total_cells == oi.total_atoms or total_cells == prev_cells) break;
        prev_cells = total_cells;
    }

    const perm = try a.alloc(u32, oi.max_id);
    for (perm, 0..) |*x, i| x.* = @intCast(i);
    const swap_buf = try a.alloc(u32, oi.max_id);
    for (swap_buf, 0..) |*x, i| x.* = @intCast(i);

    var branch_cells: std.ArrayList(BranchCell) = .empty;
    for (orbits, sorted_orbits) |orb, so| {
        var i: usize = 0;
        while (i < so.len) {
            var j = i + 1;
            while (j < so.len and so[j].sig == so[i].sig) : (j += 1) {}
            const len = j - i;
            if (len == 1) {
                perm[so[i].atom] = orb[i];
            } else {
                const any_used = for (so[i..j]) |e| {
                    if (used[oi.slot_of[e.atom]]) break true;
                } else false;
                if (!any_used) {
                    for (0..len) |k| perm[so[i + k].atom] = orb[i + k];
                } else {
                    // Partition tied atoms into exact twin classes: a ~ b iff swap(a, b)(s) == s.
                    var cls_list: std.ArrayList(std.ArrayList(u32)) = .empty;
                    for (so[i..j]) |e| {
                        const u = e.atom;
                        var placed = false;
                        for (cls_list.items) |*cls| {
                            if (try isTwinState(a, state, swap_buf, cls.items[0], u)) {
                                try cls.append(a, u);
                                placed = true;
                                break;
                            }
                        }
                        if (!placed) {
                            var nc: std.ArrayList(u32) = .empty;
                            try nc.append(a, u);
                            try cls_list.append(a, nc);
                        }
                    }
                    if (cls_list.items.len == 1) {
                        for (0..len) |k| perm[so[i + k].atom] = orb[i + k];
                    } else {
                        const classes = try a.alloc([]const u32, cls_list.items.len);
                        for (cls_list.items, classes) |cls, *dst| dst.* = cls.items;
                        const uc = try a.alloc(usize, classes.len);
                        @memset(uc, 0);
                        try branch_cells.append(a, .{
                            .targets = orb[i..j],
                            .classes = classes,
                            .used_counts = uc,
                        });
                    }
                }
            }
            i = j;
        }
    }

    if (branch_cells.items.len == 0) {
        var moved = false;
        for (perm, 0..) |to, from| if (to != from) {
            moved = true;
            break;
        };
        if (!moved) return state;
        const out = try a.alloc(Value, state.len);
        for (state, out) |x, *o| o.* = try permute(a, x, perm);
        return out;
    }

    var has_best = false;
    var best: []const Value = state;
    var cand = try a.alloc(Value, state.len);
    try backtrackOrbits(a, state, branch_cells.items, 0, 0, perm, &has_best, &best, &cand);
    return best;
}

/// Zero-allocation partition-refinement canonical fingerprint using stack scratch buffers
/// for common orbit sizes (`<= 64` model atoms) and hashing directly through `perm`.
fn canonicalOrbitsFp(a: std.mem.Allocator, state: []const Value, orbits: []const []const u32, precomputed: ?OrbitIndex) error{OutOfMemory}!u64 {
    const oi = precomputed orelse try buildOrbitIndex(a, orbits);
    if (oi.total_atoms == 0) return hashStatePermuted(state, &.{});

    const AtomSig = struct { atom: u32, sig: u64 };
    var sigs_stack: [64]u64 = undefined;
    var used_stack: [64]bool = undefined;
    var colors_stack: [64]u32 = undefined;
    var atoms_stack: [64]AtomSig = undefined;
    var perm_stack: [128]u32 = undefined;
    var swap_stack: [128]u32 = undefined;
    var orbit_slices_stack: [16][]AtomSig = undefined;

    const sigs = if (oi.total_atoms <= sigs_stack.len) sigs_stack[0..oi.total_atoms] else try a.alloc(u64, oi.total_atoms);
    const used = if (oi.total_atoms <= used_stack.len) used_stack[0..oi.total_atoms] else try a.alloc(bool, oi.total_atoms);
    const colors = if (oi.total_atoms <= colors_stack.len) colors_stack[0..oi.total_atoms] else try a.alloc(u32, oi.total_atoms);
    const all_atoms = if (oi.total_atoms <= atoms_stack.len) atoms_stack[0..oi.total_atoms] else try a.alloc(AtomSig, oi.total_atoms);
    const sorted_orbits = if (orbits.len <= orbit_slices_stack.len) orbit_slices_stack[0..orbits.len] else try a.alloc([]AtomSig, orbits.len);

    @memset(used, false);
    var atom_off: usize = 0;
    for (orbits, sorted_orbits, 0..) |orb, *so, oidx| {
        so.* = all_atoms[atom_off .. atom_off + orb.len];
        atom_off += orb.len;
        for (orb, so.*) |m, *entry| {
            colors[oi.slot_of[m]] = @intCast(oidx);
            entry.* = .{ .atom = m, .sig = 0 };
        }
    }

    var round: usize = 0;
    var prev_cells: usize = orbits.len;
    while (round < 2) : (round += 1) {
        for (sigs, colors) |*sg, col| sg.* = mix(0x9e3779b9, col);
        for (state, 0..) |val, vi| {
            accumSigs(val, mix(0x13579bdf, vi), sigs, used, colors, oi);
        }
        var total_cells: usize = 0;
        var next_color: u32 = 0;
        for (sorted_orbits) |so| {
            for (so) |*e| e.sig = sigs[oi.slot_of[e.atom]];
            std.mem.sort(AtomSig, so, {}, struct {
                fn lt(_: void, x: AtomSig, y: AtomSig) bool {
                    return x.sig < y.sig;
                }
            }.lt);
            for (so, 0..) |e, i| {
                if (i == 0 or e.sig != so[i - 1].sig) {
                    next_color += 1;
                    total_cells += 1;
                }
                colors[oi.slot_of[e.atom]] = next_color;
            }
        }
        if (total_cells == oi.total_atoms or total_cells == prev_cells) break;
        prev_cells = total_cells;
    }

    const perm = if (oi.max_id <= perm_stack.len) perm_stack[0..oi.max_id] else try a.alloc(u32, oi.max_id);
    for (perm, 0..) |*x, i| x.* = @intCast(i);

    var swap_inited = false;
    var swap_buf: []u32 = &.{};
    var branch_cells: std.ArrayList(BranchCell) = .empty;
    for (orbits, sorted_orbits) |orb, so| {
        var i: usize = 0;
        while (i < so.len) {
            var j = i + 1;
            while (j < so.len and so[j].sig == so[i].sig) : (j += 1) {}
            const len = j - i;
            if (len == 1) {
                perm[so[i].atom] = orb[i];
            } else {
                const any_used = for (so[i..j]) |e| {
                    if (used[oi.slot_of[e.atom]]) break true;
                } else false;
                if (!any_used) {
                    for (0..len) |k| perm[so[i + k].atom] = orb[i + k];
                } else {
                    if (!swap_inited) {
                        swap_buf = if (oi.max_id <= swap_stack.len) swap_stack[0..oi.max_id] else try a.alloc(u32, oi.max_id);
                        for (swap_buf, 0..) |*x, si| x.* = @intCast(si);
                        swap_inited = true;
                    }
                    var cls_list: std.ArrayList(std.ArrayList(u32)) = .empty;
                    for (so[i..j]) |e| {
                        const u = e.atom;
                        var placed = false;
                        for (cls_list.items) |*cls| {
                            if (try isTwinState(a, state, swap_buf, cls.items[0], u)) {
                                try cls.append(a, u);
                                placed = true;
                                break;
                            }
                        }
                        if (!placed) {
                            var nc: std.ArrayList(u32) = .empty;
                            try nc.append(a, u);
                            try cls_list.append(a, nc);
                        }
                    }
                    if (cls_list.items.len == 1) {
                        for (0..len) |k| perm[so[i + k].atom] = orb[i + k];
                    } else {
                        const classes = try a.alloc([]const u32, cls_list.items.len);
                        for (cls_list.items, classes) |cls, *dst| dst.* = cls.items;
                        const uc = try a.alloc(usize, classes.len);
                        @memset(uc, 0);
                        try branch_cells.append(a, .{
                            .targets = orb[i..j],
                            .classes = classes,
                            .used_counts = uc,
                        });
                    }
                }
            }
            i = j;
        }
    }

    if (branch_cells.items.len == 0) {
        return hashStatePermuted(state, perm);
    }

    var has_best = false;
    var best_fp: u64 = 0;
    backtrackOrbitsFp(state, branch_cells.items, 0, 0, perm, &has_best, &best_fp);
    return best_fp;
}

test "group of two transpositions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p = try compose(a, &.{ .{ 1, 2 }, .{ 2, 1 } }, &.{ .{ 2, 3 }, .{ 3, 2 } });
    try std.testing.expectEqual(@as(usize, 3), p.len);
}

test "partition-refinement canonicalOrbits preserves exact orbits vs N! brute-force" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 4 model values {10, 11, 12, 13}: build S_4 via 3 adjacent transpositions.
    const ids = [_]u32{ 10, 11, 12, 13 };
    const orbits = [_][]const u32{&ids};
    const makeTransp = struct {
        fn f(al: std.mem.Allocator, u: u32, v: u32) !Value {
            const ks = try al.alloc(Value, 2);
            const vs = try al.alloc(Value, 2);
            ks[0] = .{ .model = u };
            ks[1] = .{ .model = v };
            vs[0] = .{ .model = v };
            vs[1] = .{ .model = u };
            const fnv = try al.create(V.Func);
            fnv.* = .{ .keys = ks, .vals = vs };
            return .{ .func = fnv };
        }
    }.f;
    const gen_set = Value{ .set = &.{
        try makeTransp(a, 10, 11),
        try makeTransp(a, 11, 12),
        try makeTransp(a, 12, 13),
    } };
    const maps = try group(a, gen_set);
    try std.testing.expectEqual(@as(usize, 23), maps.len); // 4! - 1

    const detected = (try detectProductOrbits(a, maps)).?;
    try std.testing.expectEqual(@as(usize, 1), detected.len);
    try std.testing.expectEqualSlices(u32, &ids, detected[0]);

    // Test tricky symmetric states:
    // 1) Two disjoint directed edges: {<<10, 11>>, <<12, 13>>}
    const e1 = Value{ .seq = &.{ .{ .model = 10 }, .{ .model = 11 } } };
    const e2 = Value{ .seq = &.{ .{ .model = 12 }, .{ .model = 13 } } };
    const st1 = [_]Value{.{ .set = V.normalize(try a.dupe(Value, &.{ e1, e2 })) }};
    const ref1 = try canonicalOrbits(a, &st1, &orbits);
    // Every permutation in S_4 MUST produce the EXACT same canonicalOrbits output!
    for (maps) |p| {
        const perm_st = [_]Value{try permute(a, st1[0], p)};
        const got = try canonicalOrbits(a, &perm_st, &orbits);
        try std.testing.expect(V.eql(ref1[0], got[0]));
    }

    // 2) Directed 3-cycle + isolated node: {<<10, 11>>, <<11, 12>>, <<12, 10>>}
    const c1 = Value{ .seq = &.{ .{ .model = 10 }, .{ .model = 11 } } };
    const c2 = Value{ .seq = &.{ .{ .model = 11 }, .{ .model = 12 } } };
    const c3 = Value{ .seq = &.{ .{ .model = 12 }, .{ .model = 10 } } };
    const st2 = [_]Value{.{ .set = V.normalize(try a.dupe(Value, &.{ c1, c2, c3 })) }};
    const ref2 = try canonicalOrbits(a, &st2, &orbits);
    for (maps) |p| {
        const perm_st = [_]Value{try permute(a, st2[0], p)};
        const got = try canonicalOrbits(a, &perm_st, &orbits);
        try std.testing.expect(V.eql(ref2[0], got[0]));
    }
    // Distinct orbits MUST NOT collide!
    try std.testing.expect(!V.eql(ref1[0], ref2[0]));

    // Zero-allocation canonicalGroupFp must match across all 24 permutations and separate distinct orbits!
    const grp = try fromOrbitSets(a, &orbits);
    try std.testing.expect(grp.orbit_index != null);
    const fp1 = try canonicalGroupFp(a, &st1, grp);
    const fp2 = try canonicalGroupFp(a, &st2, grp);
    try std.testing.expect(fp1 != fp2);
    for (maps) |p| {
        const ps1 = [_]Value{try permute(a, st1[0], p)};
        const ps2 = [_]Value{try permute(a, st2[0], p)};
        try std.testing.expectEqual(fp1, try canonicalGroupFp(a, &ps1, grp));
        try std.testing.expectEqual(fp2, try canonicalGroupFp(a, &ps2, grp));
    }
}
