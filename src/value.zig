//! TLA+ values. Sets and function domains are kept sorted under one total
//! order, so equal values have equal representations: that makes equality a
//! structural compare and lets a state's serialized bytes be its fingerprint.

const std = @import("std");

pub const Value = union(enum) {
    boolean: bool,
    int: i64,
    str: u32, // interned string
    model: u32, // model value from the cfg (interned name)
    set: []const Value, // sorted, no duplicates
    func: *const Func, // records too (string keys)
    seq: []const Value, // tuples and sequences

    pub const empty_set: Value = .{ .set = &.{} };
};

pub const Func = struct {
    keys: []const Value, // sorted, no duplicates
    vals: []const Value,
    /// interned key list (see `shapes`), 0 = not interned. Equal non-zero
    /// shapes mean equal keys; `keys` then points at the shared copy.
    shape: u32 = 0,
    /// lazily cached 64-bit structural hash of (keys, vals); 0 = not yet computed.
    val_hash: u64 = 0,
};

// ------------------------------------------------------------------ shapes
//
// Records and small functions of one shape share a single key array: a
// state stores a shape id instead of the keys, equal shapes skip the key
// compare, and the keys' hash is computed once.

pub const Shape = struct { keys: []const Value, khash: u64, has_model_keys: bool = false };

fn valueHasModel(v: Value) bool {
    return switch (v) {
        .model => true,
        .boolean, .int, .str => false,
        .set, .seq => |xs| blk: {
            for (xs) |x| if (valueHasModel(x)) break :blk true;
            break :blk false;
        },
        .func => |f| blk: {
            for (f.keys) |k| if (valueHasModel(k)) break :blk true;
            for (f.vals) |val| if (valueHasModel(val)) break :blk true;
            break :blk false;
        },
    };
}

const shape_cap = 1 << 16; // ids; slots below are twice that
const max_shape_keys = 64;

pub const shapes = struct {
    var list: [shape_cap]Shape = undefined;
    var slots: [2 * shape_cap]u32 = @splat(0);
    var len: u32 = 1; // id 0 = none
    var lock: std.atomic.Value(bool) = .init(false);
    var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);

    pub inline fn get(id: u32) Shape {
        return list[id];
    }

    fn find(ks: []const Value, kh: u64) struct { id: u32, slot: usize } {
        var i: usize = @intCast(kh & (2 * shape_cap - 1));
        while (true) : (i = (i + 1) & (2 * shape_cap - 1)) {
            const id = @atomicLoad(u32, &slots[i], .acquire);
            if (id == 0) return .{ .id = 0, .slot = i };
            const sh = list[id];
            if (sh.khash == kh and cmpSlices(sh.keys, ks) == .eq) return .{ .id = id, .slot = i };
        }
    }

    /// The shape id of this sorted key list, interning it if new; 0 when
    /// it is too long or the table is full. Lock-free when it exists.
    pub fn intern(ks: []const Value) u32 {
        if (ks.len > max_shape_keys) return 0;
        const kh = keysHash(ks);
        const hit = find(ks, kh).id;
        if (hit != 0) return hit;
        while (lock.swap(true, .acquire)) std.atomic.spinLoopHint();
        defer lock.store(false, .release);
        const r = find(ks, kh);
        if (r.id != 0) return r.id;
        if (len == shape_cap) return 0;
        // keys may live in a per-state arena: copy them into the shared shape arena
        const sa = arena.allocator();
        const copy = sa.alloc(Value, ks.len) catch return 0;
        var has_mk = false;
        for (copy, ks) |*d, k| {
            d.* = copyTo(sa, k) catch return 0;
            if (!has_mk and valueHasModel(d.*)) has_mk = true;
        }
        const id = len;
        list[id] = .{ .keys = copy, .khash = kh, .has_model_keys = has_mk };
        len += 1;
        @atomicStore(u32, &slots[r.slot], id, .release);
        return id;
    }
};

/// v with everything it points at copied to the page allocator (values
/// otherwise live in a scratch arena).
pub fn deepCopy(v: Value) !Value {
    return copyTo(std.heap.page_allocator, v);
}

/// v with everything it points at copied to a.
pub fn copyTo(a: std.mem.Allocator, v: Value) !Value {
    return switch (v) {
        .boolean, .int, .str, .model => v,
        .set, .seq => |xs| blk: {
            const ys = try a.alloc(Value, xs.len);
            for (ys, xs) |*y, x| y.* = try copyTo(a, x);
            break :blk if (v == .set) .{ .set = ys } else .{ .seq = ys };
        },
        .func => |f| blk: {
            const g = try a.create(Func);
            // interned keys are shared and live as long as the program
            const ks = if (f.shape != 0) f.keys else ks: {
                const k = try a.alloc(Value, f.keys.len);
                for (k, f.keys) |*y, x| y.* = try copyTo(a, x);
                break :ks k;
            };
            const vs = try a.alloc(Value, f.vals.len);
            for (vs, f.vals) |*y, x| y.* = try copyTo(a, x);
            g.* = .{ .keys = ks, .vals = vs, .shape = f.shape, .val_hash = f.val_hash };
            break :blk .{ .func = g };
        },
    };
}

pub fn keysHash(ks: []const Value) u64 {
    var h = mix(0x6b65797368617065, ks.len);
    for (ks) |k| h = hash(h, k);
    return h;
}

/// A function value on shared keys: interns `ks` (sorted) when it can.
pub fn shaped(f: *Func) void {
    const id = shapes.intern(f.keys);
    if (id != 0) {
        f.keys = shapes.get(id).keys;
        f.shape = id;
    }
}

/// Index of record field `k` (a str) in f's keys.
pub fn fieldIndex(f: *const Func, k: Value) ?usize {
    if (f.keys.len <= 16) {
        for (f.keys, 0..) |key, i| if (key == .str and key.str == k.str) return i;
        return null;
    }
    return indexOf(f.keys, k);
}

fn tagRank(v: Value) u8 {
    return @backingInt(std.meta.activeTag(v));
}

pub fn cmp(a: Value, b: Value) std.math.Order {
    if (a == .str and b == .str) return std.math.order(a.str, b.str);
    if (a == .int and b == .int) return std.math.order(a.int, b.int);
    const ta = tagRank(a);
    const tb = tagRank(b);
    if (ta != tb) return std.math.order(ta, tb);
    return switch (a) {
        .boolean => |x| std.math.order(@intFromBool(x), @intFromBool(b.boolean)),
        .int => |x| std.math.order(x, b.int),
        .str => |x| std.math.order(x, b.str),
        .model => |x| std.math.order(x, b.model),
        .set => |x| cmpSlices(x, b.set),
        .seq => |x| cmpSlices(x, b.seq),
        .func => |f| blk: {
            const g = b.func;
            if (f == g) break :blk .eq;
            if (f.shape == 0 or f.shape != g.shape) {
                const o = cmpSlices(f.keys, g.keys);
                if (o != .eq) break :blk o;
            }
            break :blk cmpSlices(f.vals, g.vals);
        },
    };
}

fn cmpSlices(a: []const Value, b: []const Value) std.math.Order {
    if (a.len != b.len) return std.math.order(a.len, b.len);
    if (a.ptr == b.ptr) return .eq;
    for (a, b) |x, y| {
        const o = cmp(x, y);
        if (o != .eq) return o;
    }
    return .eq;
}

pub fn eql(a: Value, b: Value) bool {
    return cmp(a, b) == .eq;
}

fn lessThan(_: void, a: Value, b: Value) bool {
    return cmp(a, b) == .lt;
}

/// Sorts and dedups in place; returns the canonical prefix.
pub fn normalize(items: []Value) []Value {
    if (items.len < 2) return items;
    var sorted = true;
    for (items[1..], 0..) |x, i| {
        if (cmp(items[i], x) != .lt) {
            sorted = false;
            break;
        }
    }
    if (sorted) return items;
    std.sort.pdq(Value, items, {}, lessThan);
    var w: usize = 1;
    for (items[1..]) |x| {
        if (cmp(items[w - 1], x) != .eq) {
            items[w] = x;
            w += 1;
        }
    }
    return items[0..w];
}

pub fn indexOf(sorted: []const Value, x: Value) ?usize {
    var lo: usize = 0;
    var hi: usize = sorted.len;
    while (lo < hi) {
        const mid = (lo + hi) / 2;
        switch (cmp(sorted[mid], x)) {
            .eq => return mid,
            .lt => lo = mid + 1,
            .gt => hi = mid,
        }
    }
    return null;
}

pub fn member(set: []const Value, x: Value) bool {
    return indexOf(set, x) != null;
}

pub fn setUnion(a: std.mem.Allocator, x: []const Value, y: []const Value) ![]const Value {
    if (x.len == 0) return y;
    if (y.len == 0) return x;
    const out = try a.alloc(Value, x.len + y.len);
    var i: usize = 0;
    var j: usize = 0;
    var k: usize = 0;
    while (i < x.len and j < y.len) {
        switch (cmp(x[i], y[j])) {
            .lt => {
                out[k] = x[i];
                i += 1;
            },
            .gt => {
                out[k] = y[j];
                j += 1;
            },
            .eq => {
                out[k] = x[i];
                i += 1;
                j += 1;
            },
        }
        k += 1;
    }
    while (i < x.len) : (i += 1) {
        out[k] = x[i];
        k += 1;
    }
    while (j < y.len) : (j += 1) {
        out[k] = y[j];
        k += 1;
    }
    return out[0..k];
}

pub fn setMinus(a: std.mem.Allocator, x: []const Value, y: []const Value) ![]const Value {
    if (y.len == 0 or x.len == 0) return x;
    if (y.len == 1) {
        // S \ {e}: a slice of S when e is absent, first or last
        const i = indexOf(x, y[0]) orelse return x;
        if (i == 0) return x[1..];
        if (i == x.len - 1) return x[0..i];
        const out = try a.alloc(Value, x.len - 1);
        @memcpy(out[0..i], x[0..i]);
        @memcpy(out[i..], x[i + 1 ..]);
        return out;
    }
    const out = try a.alloc(Value, x.len);
    var i: usize = 0;
    var j: usize = 0;
    var k: usize = 0;
    while (i < x.len and j < y.len) switch (cmp(x[i], y[j])) {
        .lt => {
            out[k] = x[i];
            k += 1;
            i += 1;
        },
        .gt => j += 1,
        .eq => {
            i += 1;
            j += 1;
        },
    };
    if (i < x.len) {
        const rem = x.len - i;
        @memcpy(out[k .. k + rem], x[i..]);
        k += rem;
    }
    return out[0..k];
}

pub fn setInter(a: std.mem.Allocator, x: []const Value, y: []const Value) ![]const Value {
    if (x.len == 0 or y.len == 0) return &.{};
    const out = try a.alloc(Value, @min(x.len, y.len));
    var i: usize = 0;
    var j: usize = 0;
    var k: usize = 0;
    while (i < x.len and j < y.len) switch (cmp(x[i], y[j])) {
        .lt => i += 1,
        .gt => j += 1,
        .eq => {
            out[k] = x[i];
            k += 1;
            i += 1;
            j += 1;
        },
    };
    return out[0..k];
}

pub fn subseteq(x: []const Value, y: []const Value) bool {
    if (x.len > y.len) return false;
    if (x.len == 0 or x.ptr == y.ptr) return true;
    var i: usize = 0;
    var j: usize = 0;
    while (i < x.len and j < y.len) {
        if (x.len - i > y.len - j) return false;
        switch (cmp(x[i], y[j])) {
            .lt => return false,
            .gt => j += 1,
            .eq => {
                i += 1;
                j += 1;
            },
        }
    }
    return i == x.len;
}

/// f[k], or null when k is outside the domain.
pub fn apply(f: *const Func, k: Value) ?Value {
    // records and small int-keyed functions: a linear scan beats cmp calls
    if (k == .str and f.keys.len <= 16) {
        for (f.keys, f.vals) |key, v| if (key == .str and key.str == k.str) return v;
        return null;
    }
    const i = indexOf(f.keys, k) orelse return null;
    return f.vals[i];
}

// ---------------------------------------------------------------- hashing
//
// A structural 64-bit hash, equal for equal values (sets and domains are
// canonical), so a state's fingerprint needs no serialization.

pub inline fn mix(h: u64, x: u64) u64 {
    var z = (h +% 0x9e3779b97f4a7c15) ^ x;
    z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
    return z ^ (z >> 31);
}

const scalar_lut_len = 2048;

const str_hash_lut: [scalar_lut_len]u64 = blk: {
    @setEvalBranchQuota(100_000);
    var t: [scalar_lut_len]u64 = undefined;
    for (0..scalar_lut_len) |i| t[i] = mix(0x5354_5231_9e37_79b9, @as(u64, i));
    break :blk t;
};

const model_hash_lut: [scalar_lut_len]u64 = blk: {
    @setEvalBranchQuota(100_000);
    var t: [scalar_lut_len]u64 = undefined;
    for (0..scalar_lut_len) |i| t[i] = mix(0x4d4f_4431_bf58_476d, @as(u64, i));
    break :blk t;
};

pub inline fn strHash(id: u32) u64 {
    return if (id < scalar_lut_len) str_hash_lut[id] else mix(0x5354_5231_9e37_79b9, id);
}

pub inline fn modelHash(id: u32) u64 {
    return if (id < scalar_lut_len) model_hash_lut[id] else mix(0x4d4f_4431_bf58_476d, id);
}

/// Cached structural 64-bit hash of an immutable `Func` (keys + vals).
/// Race-free across worker threads because `Func` is immutable and every thread
/// computes the identical non-zero hash.
pub fn funcHash(f: *const Func) u64 {
    const mf: *Func = @constCast(f);
    const cached = @atomicLoad(u64, &mf.val_hash, .monotonic);
    if (cached != 0) return cached;
    var h = mix(0x4655_4e43_94d0_49bb, if (f.shape != 0) shapes.get(f.shape).khash else keysHash(f.keys));
    for (f.vals) |x| h = hash(h, x);
    const res = if (h == 0) 1 else h;
    @atomicStore(u64, &mf.val_hash, res, .monotonic);
    return res;
}

pub fn hash(h0: u64, v: Value) u64 {
    switch (v) {
        .boolean => |b| return mix(h0, if (b) 0x1111_2222_3333_4444 else 0x5555_6666_7777_8888),
        .int => |x| return mix(mix(h0, 0x2222_3333_4444_5555), @bitCast(x)),
        .str => |x| return mix(h0, strHash(x)),
        .model => |x| return mix(h0, modelHash(x)),
        .set => |xs| {
            var h = mix(h0, 0x5345_5400_0000_0000 +% xs.len);
            for (xs) |x| h = hash(h, x);
            return h;
        },
        .seq => |xs| {
            var h = mix(h0, 0x5345_5100_0000_0000 +% xs.len);
            for (xs) |x| h = hash(h, x);
            return h;
        },
        .func => |f| return mix(h0, funcHash(f)),
    }
}

// ------------------------------------------------------------- serialization
//
// Compact varint + ZigZag encoding: tag byte, then varint-encoded payload.
// A func with an interned shape is `shaped_tag`, varint shape id, then vals.

const shaped_tag: u8 = 0xF0;

inline fn zig(x: i64) u64 {
    return @bitCast((x << 1) ^ (x >> 63));
}

inline fn unzig(z: u64) i64 {
    return @bitCast((z >> 1) ^ (0 -% (z & 1)));
}

fn varLen(x0: u64) usize {
    var x = x0;
    var n: usize = 1;
    while (x >= 0x80) : (x >>= 7) n += 1;
    return n;
}

fn putVar(out: *std.ArrayList(u8), x0: u64) void {
    var x = x0;
    while (x >= 0x80) {
        out.appendAssumeCapacity(@as(u8, @truncate(x)) | 0x80);
        x >>= 7;
    }
    out.appendAssumeCapacity(@truncate(x));
}

pub fn serialize(out: *std.ArrayList(u8), a: std.mem.Allocator, v: Value) !void {
    try out.ensureUnusedCapacity(a, encodedLen(v));
    writeAssume(out, v);
}

pub fn encodedLen(v: Value) usize {
    return 1 + switch (v) {
        .boolean => @as(usize, 1),
        .int => |x| varLen(zig(x)),
        .str, .model => |x| varLen(x),
        .set, .seq => |xs| blk: {
            var n: usize = varLen(xs.len);
            for (xs) |x| n += encodedLen(x);
            break :blk n;
        },
        .func => |f| blk: {
            if (f.shape != 0) {
                var n: usize = varLen(f.shape);
                for (f.vals) |x| n += encodedLen(x);
                break :blk n;
            }
            var n: usize = varLen(f.keys.len);
            for (f.keys) |k| n += encodedLen(k);
            for (f.vals) |x| n += encodedLen(x);
            break :blk n;
        },
    };
}

fn writeAssume(out: *std.ArrayList(u8), v: Value) void {
    if (v == .func and v.func.shape != 0) {
        out.appendAssumeCapacity(shaped_tag);
        putVar(out, v.func.shape);
        for (v.func.vals) |x| writeAssume(out, x);
        return;
    }
    out.appendAssumeCapacity(@backingInt(std.meta.activeTag(v)));
    switch (v) {
        .boolean => |b| out.appendAssumeCapacity(@intFromBool(b)),
        .int => |x| putVar(out, zig(x)),
        .str, .model => |x| putVar(out, x),
        .set, .seq => |xs| {
            putVar(out, xs.len);
            for (xs) |x| writeAssume(out, x);
        },
        .func => |f| {
            putVar(out, f.keys.len);
            for (f.keys, f.vals) |k, x| {
                writeAssume(out, k);
                writeAssume(out, x);
            }
        },
    }
}

pub const Reader = struct {
    b: []const u8,
    i: usize = 0,

    fn getVar(r: *Reader) u64 {
        var x: u64 = 0;
        var shift: u6 = 0;
        while (true) {
            const byte = r.b[r.i];
            r.i += 1;
            x |= @as(u64, byte & 0x7f) << shift;
            if (byte < 0x80) return x;
            shift += 7;
        }
    }

    pub fn read(r: *Reader, a: std.mem.Allocator) !Value {
        if (r.b[r.i] == shaped_tag) {
            r.i += 1;
            const id: u32 = @intCast(r.getVar());
            const ks = shapes.get(id).keys;
            const vs = try a.alloc(Value, ks.len);
            for (vs) |*x| x.* = try r.read(a);
            const f = try a.create(Func);
            f.* = .{ .keys = ks, .vals = vs, .shape = id };
            return .{ .func = f };
        }
        const tag: std.meta.Tag(Value) = @fromBackingInt(@intCast(r.b[r.i]));
        r.i += 1;
        switch (tag) {
            .boolean => {
                r.i += 1;
                return .{ .boolean = r.b[r.i - 1] != 0 };
            },
            .int => return .{ .int = unzig(r.getVar()) },
            .str => return .{ .str = @intCast(r.getVar()) },
            .model => return .{ .model = @intCast(r.getVar()) },
            .set, .seq => {
                const n: usize = @intCast(r.getVar());
                const xs = try a.alloc(Value, n);
                for (xs) |*x| x.* = try r.read(a);
                return if (tag == .set) .{ .set = xs } else .{ .seq = xs };
            },
            .func => {
                const n: usize = @intCast(r.getVar());
                const ks = try a.alloc(Value, n);
                const vs = try a.alloc(Value, n);
                for (ks, vs) |*k, *x| {
                    k.* = try r.read(a);
                    x.* = try r.read(a);
                }
                const f = try a.create(Func);
                f.* = .{ .keys = ks, .vals = vs };
                return .{ .func = f };
            },
        }
    }
};

// ------------------------------------------------------------------ printing

pub fn format(v: Value, names: []const []const u8, w: *std.Io.Writer) !void {
    switch (v) {
        .boolean => |b| try w.writeAll(if (b) "TRUE" else "FALSE"),
        .int => |x| try w.print("{d}", .{x}),
        .str => |x| {
            try w.writeByte('"');
            for (names[x]) |ch| switch (ch) {
                '"' => try w.writeAll("\\\""),
                '\\' => try w.writeAll("\\\\"),
                '\n' => try w.writeAll("\\n"),
                '\t' => try w.writeAll("\\t"),
                '\r' => try w.writeAll("\\r"),
                else => try w.writeByte(ch),
            };
            try w.writeByte('"');
        },
        .model => |x| try w.writeAll(names[x]),
        .set => |xs| {
            try w.writeAll("{");
            for (xs, 0..) |x, i| {
                if (i > 0) try w.writeAll(", ");
                try format(x, names, w);
            }
            try w.writeAll("}");
        },
        .seq => |xs| {
            try w.writeAll("<<");
            for (xs, 0..) |x, i| {
                if (i > 0) try w.writeAll(", ");
                try format(x, names, w);
            }
            try w.writeAll(">>");
        },
        .func => |f| {
            // TLC prints a function on 1..n as a sequence
            const is_seq = for (f.keys, 0..) |k, i| {
                if (k != .int or k.int != @as(i64, @intCast(i + 1))) break false;
            } else true;
            if (is_seq) {
                try w.writeAll("<<");
                for (f.vals, 0..) |x, i| {
                    if (i > 0) try w.writeAll(", ");
                    try format(x, names, w);
                }
                try w.writeAll(">>");
                return;
            }
            const is_record = f.keys.len > 0 and for (f.keys) |k| {
                if (k != .str) break false;
            } else true;
            if (is_record) {
                try w.writeAll("[");
                for (f.keys, f.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeAll(", ");
                    try w.print("{s} |-> ", .{names[k.str]});
                    try format(x, names, w);
                }
                try w.writeAll("]");
            } else {
                try w.writeAll("(");
                for (f.keys, f.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeAll(" @@ ");
                    try format(k, names, w);
                    try w.writeAll(" :> ");
                    try format(x, names, w);
                }
                try w.writeAll(")");
            }
        },
    }
}

test "value: normalize, total order, serialize round-trip, and shapes interning" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const raw = try a.dupe(Value, &.{ .{ .int = 3 }, .{ .int = 1 }, .{ .int = 2 }, .{ .int = 1 } });
    const s = normalize(raw);
    try std.testing.expectEqual(@as(usize, 3), s.len);
    try std.testing.expectEqual(@as(i64, 1), s[0].int);
    try std.testing.expectEqual(@as(i64, 3), s[2].int);

    const ks = try a.dupe(Value, &.{ .{ .str = 0 }, .{ .str = 1 } });
    const id1 = shapes.intern(ks);
    const id2 = shapes.intern(ks);
    try std.testing.expect(id1 != 0 and id1 == id2);

    const f = try a.create(Func);
    f.* = .{ .keys = shapes.get(id1).keys, .vals = &.{ .{ .int = 42 }, .{ .boolean = true } }, .shape = id1 };
    const st = [_]Value{ .{ .set = s }, .{ .func = f }, .{ .seq = &.{ .{ .model = 0 }, .{ .str = 1 } } } };

    var buf: std.ArrayList(u8) = .empty;
    for (st) |v| try serialize(&buf, a, v);
    var r = Reader{ .b = buf.items };
    for (st) |orig| {
        const got = try r.read(a);
        try std.testing.expect(eql(orig, got));
        try std.testing.expectEqual(hash(0x1234, orig), hash(0x1234, got));
    }
    try std.testing.expectEqual(buf.items.len, r.i);
}
