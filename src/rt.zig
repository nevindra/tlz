//! Runtime for specs compiled to Zig by `tlz --emit-zig`: typed values,
//! one total order (the same as the interpreter's, so CHOOSE agrees), a
//! structural hash, a compact state encoding, set operations, and the
//! level-synchronous multithreaded breadth-first search.
//!
//! Values are plain Zig data: bool, i64, Str/Model (interned ids), records
//! as structs, tuples as @Tuple, sets and sequences as sorted / ordered
//! slices, functions as Fn(K, V). Slices live in a per-state arena.

const std = @import("std");
const builtin = @import("builtin");
pub const G = @import("graph.zig");

/// The tlz version, and the version of the JSON result format (`schema`).
pub const version = "0.7.0";
pub const schema = 2;

pub const Str = enum(u32) { _ };

/// High bit of a `Str` value marks a model value (disjoint from string IDs).
pub const model_bit: u32 = 1 << 31;

pub inline fn isModel(s: Str) bool {
    return (@backingInt(s) & model_bit) != 0;
}

pub inline fn strId(s: Str) u32 {
    return @backingInt(s) & ~model_bit;
}

/// Packs `(id, is_model)` with the model bit in LSB so small IDs encode in 1 byte.
pub inline fn encodeAtom(raw: u32) u64 {
    return (@as(u64, raw & ~model_bit) << 1) | (raw >> 31);
}

pub inline fn decodeAtom(v: u64) u32 {
    return @as(u32, @intCast(v >> 1)) | (@as(u32, @intCast(v & 1)) << 31);
}

pub fn Fn(comptime K: type, comptime V: type) type {
    return struct {
        keys: []const K, // sorted
        vals: []const V,
        pub const is_fn = true;
    };
}

/// Compact bitset specialized to a small static sorted domain (1..64 elements).
/// Uses the smallest power-of-2 word (`u8`/`u16`/`u32`/`u64`) that fits `N` bits.
/// Value-typed (isFixedState == true), zero heap allocations, 1-instruction set ops.
pub fn BitSet(comptime E: type, comptime dom_ptr: *const []const E, comptime N: usize) type {
    return struct {
        pub const Bits = if (N <= 8) u8 else if (N <= 16) u16 else if (N <= 32) u32 else u64;
        bits: Bits = 0,
        pub const is_bitset = true;
        pub const Elem = E;
        pub inline fn domain() []const E {
            return dom_ptr.*;
        }
        pub inline fn empty() @This() {
            return .{ .bits = 0 };
        }
        pub inline fn full() @This() {
            const n = dom_ptr.*.len;
            return .{ .bits = if (n >= @bitSizeOf(Bits)) ~@as(Bits, 0) else (@as(Bits, 1) << @intCast(n)) - 1 };
        }
        pub inline fn bit(idx: usize) @This() {
            return .{ .bits = @as(Bits, 1) << @intCast(idx) };
        }
        pub inline fn hasBit(self: @This(), idx: usize) bool {
            return (self.bits & (@as(Bits, 1) << @intCast(idx))) != 0;
        }
        pub inline fn has(self: @This(), x: E) bool {
            const idx = indexOf(E, dom_ptr.*, x) orelse return false;
            return self.hasBit(idx);
        }
        pub inline fn cup(self: @This(), other: @This()) @This() {
            return .{ .bits = self.bits | other.bits };
        }
        pub inline fn cap(self: @This(), other: @This()) @This() {
            return .{ .bits = self.bits & other.bits };
        }
        pub inline fn minus(self: @This(), other: @This()) @This() {
            return .{ .bits = self.bits & ~other.bits };
        }
        pub inline fn subseteq(self: @This(), other: @This()) bool {
            return (self.bits & ~other.bits) == 0;
        }
        pub inline fn isEmpty(self: @This()) bool {
            return self.bits == 0;
        }
        pub inline fn intersects(self: @This(), other: @This()) bool {
            return (self.bits & other.bits) != 0;
        }
        pub inline fn card(self: @This()) i64 {
            return @intCast(@popCount(self.bits));
        }
        pub fn toSlice(self: @This(), a: std.mem.Allocator) std.mem.Allocator.Error![]const E {
            const dom = dom_ptr.*;
            const out = try a.alloc(E, @popCount(self.bits));
            var m = self.bits;
            var i: usize = 0;
            while (m != 0) : (m &= m - 1) {
                out[i] = dom[@ctz(m)];
                i += 1;
            }
            return out;
        }
        pub fn fromSlice(xs: []const E) @This() {
            const dom = dom_ptr.*;
            var bits: Bits = 0;
            for (xs) |x| {
                if (indexOf(E, dom, x)) |idx| bits |= @as(Bits, 1) << @intCast(idx);
            }
            return .{ .bits = bits };
        }
        pub inline fn addChecked(self: @This(), x: E) error{BitSetOverflow}!@This() {
            const idx = indexOf(E, dom_ptr.*, x) orelse return error.BitSetOverflow;
            return .{ .bits = self.bits | (@as(Bits, 1) << @intCast(idx)) };
        }
        pub inline fn removeElem(self: @This(), x: E) @This() {
            const idx = indexOf(E, dom_ptr.*, x) orelse return self;
            return .{ .bits = self.bits & ~(@as(Bits, 1) << @intCast(idx)) };
        }
        pub fn fromSliceChecked(xs: []const E) error{BitSetOverflow}!@This() {
            const dom = dom_ptr.*;
            var bits: Bits = 0;
            for (xs) |x| {
                const idx = indexOf(E, dom, x) orelse return error.BitSetOverflow;
                bits |= @as(Bits, 1) << @intCast(idx);
            }
            return .{ .bits = bits };
        }
    };
}

/// 1-byte index representation for a `Str` value from a small static sorted domain (<= 256).
pub fn EnumStr(comptime dom_ptr: *const []const Str, comptime has_models: bool) type {
    return struct {
        idx: u8 = 0,
        pub const is_enum_str = true;
        pub const may_have_models = has_models;
        pub inline fn domain() []const Str {
            return dom_ptr.*;
        }
        pub inline fn toStr(self: @This()) Str {
            return dom_ptr.*[self.idx];
        }
        pub inline fn fromStrChecked(s: Str) error{BitSetOverflow}!@This() {
            const i = indexOf(Str, dom_ptr.*, s) orelse return error.BitSetOverflow;
            return .{ .idx = @intCast(i) };
        }
    };
}

/// Inline fixed-capacity sequence for bounded `Seq[T, max: N]` / `Len(v) <= N`
/// state variables so they stay on the flat zero-allocation fixed-state fast path.
pub fn BoundedSeq(comptime Elem: type, comptime max_len: usize) type {
    const LenT = if (max_len <= 255) u8 else u16;
    return struct {
        len: LenT = 0,
        items: [max_len]Elem = @splat(zero(Elem)),
        pub const is_bounded_seq = true;
        pub const ElemT = Elem;
        pub const cap: usize = max_len;
        pub inline fn slice(self: *const @This()) []const Elem {
            return self.items[0..self.len];
        }
        pub inline fn fromSliceChecked(s: anytype) error{BitSetOverflow}!@This() {
            if (s.len > max_len) return error.BitSetOverflow;
            var out: @This() = .{};
            out.len = @intCast(s.len);
            for (s, 0..) |e, i| out.items[i] = try packVal(Elem, e);
            return out;
        }
    };
}

pub inline fn asStrVal(v: anytype) Str {
    if (comptime isEnumStr(@TypeOf(v))) return v.toStr();
    return v;
}

/// What a value did not fit in, for the parent process (see `main`): 0 for
/// nothing yet, else twice the number of a set's domain, or twice the number of
/// a state variable plus one, plus 1. The first one found stays.
var spilled: std.atomic.Value(u32) = .init(0);

noinline fn noteSpill(code: u32) void {
    @branchHint(.cold);
    _ = spilled.cmpxchgStrong(0, code + 1, .monotonic, .monotonic);
}

/// `r`, noting the domain (its number in the compiler) that a value is not in.
pub inline fn inDom(comptime id: u32, r: anytype) @TypeOf(r) {
    return r catch |e| {
        noteSpill(id * 2);
        return e;
    };
}

/// `r`, noting the state variable whose compact field a value does not fit in.
pub inline fn inVar(comptime id: u32, r: anytype) @TypeOf(r) {
    return r catch |e| {
        noteSpill(id * 2 + 1);
        return e;
    };
}

pub fn outOfVar(comptime id: u32) error{BitSetOverflow} {
    noteSpill(id * 2 + 1);
    return error.BitSetOverflow;
}

/// Checked narrowing conversion from wide expression types to compact `State` field storage.
pub inline fn packVal(comptime Dst: type, v: anytype) error{BitSetOverflow}!Dst {
    const Src = @TypeOf(v);
    if (comptime Src == Dst) return v;
    if (comptime @typeInfo(Dst) == .int and @typeInfo(Src) == .int) {
        return std.math.cast(Dst, v) orelse return error.BitSetOverflow;
    }
    if (comptime isEnumStr(Dst) and Src == Str) {
        return Dst.fromStrChecked(v);
    }
    if (comptime isBoundedSeq(Dst) and @typeInfo(Src) == .pointer) {
        return Dst.fromSliceChecked(v);
    }
    if (comptime isDomFn(Dst) and isDomFn(Src)) {
        var out: Dst = undefined;
        inline for (0..Dst.dom_len) |i| out.vals[i] = try packVal(Dst.ValT, v.vals[i]);
        return out;
    }
    if (comptime @typeInfo(Dst) == .@"struct" and @typeInfo(Src) == .@"struct") {
        if (comptime @hasDecl(Dst, "fixed_has_mask") and @hasField(Src, "$has")) {
            if (@as(u64, v.@"$has") != Dst.fixed_has_mask) return error.BitSetOverflow;
        }
        const ds = @typeInfo(Dst).@"struct";
        var out: Dst = undefined;
        inline for (ds.field_names, ds.field_types) |f, FT| {
            @field(out, f) = try packVal(FT, @field(v, f));
        }
        return out;
    }
    @compileError("cannot pack " ++ @typeName(Src) ++ " to " ++ @typeName(Dst));
}

/// Widening conversion from compact `State` field storage to expression types.
pub inline fn unpackVal(comptime Dst: type, v: anytype) Dst {
    const Src = @TypeOf(v);
    if (comptime Src == Dst) return v;
    if (comptime @typeInfo(Dst) == .int and @typeInfo(Src) == .int) {
        return @intCast(v);
    }
    if (comptime Dst == Str and isEnumStr(Src)) {
        return v.toStr();
    }
    if (comptime isDomFn(Dst) and isDomFn(Src)) {
        var out: Dst = undefined;
        inline for (0..Dst.dom_len) |i| out.vals[i] = unpackVal(Dst.ValT, v.vals[i]);
        return out;
    }
    if (comptime @typeInfo(Dst) == .@"struct" and @typeInfo(Src) == .@"struct") {
        if (comptime @hasDecl(Src, "fixed_has_mask") and @hasField(Dst, "$has")) {
            var out: Dst = zero(Dst);
            out.@"$has" = @intCast(Src.fixed_has_mask);
            const ss = @typeInfo(Src).@"struct";
            inline for (ss.field_names) |f| {
                @field(out, f) = unpackVal(@FieldType(Dst, f), @field(v, f));
            }
            return out;
        }
        const ds = @typeInfo(Dst).@"struct";
        var out: Dst = undefined;
        inline for (ds.field_names, ds.field_types) |f, FT| {
            @field(out, f) = unpackVal(FT, @field(v, f));
        }
        return out;
    }
    @compileError("cannot unpack " ++ @typeName(Src) ++ " to " ++ @typeName(Dst));
}

/// Like `unpackVal`, but supports `BoundedSeq` fields nested inside `DomFn`/structs by
/// copying their active elements into scratch arena `a`.
pub inline fn unpackValAlloc(comptime Dst: type, a: std.mem.Allocator, v: anytype) std.mem.Allocator.Error!Dst {
    const Src = @TypeOf(v);
    if (comptime Src == Dst) return v;
    if (comptime isBoundedSeq(Src) and @typeInfo(Dst) == .pointer) {
        const ElemDst = @typeInfo(Dst).pointer.child;
        const out = try a.alloc(ElemDst, v.len);
        for (v.items[0..v.len], 0..) |e, i| out[i] = try unpackValAlloc(ElemDst, a, e);
        return out;
    }
    if (comptime isDomFn(Dst) and isDomFn(Src)) {
        var out: Dst = undefined;
        inline for (0..Dst.dom_len) |i| out.vals[i] = try unpackValAlloc(Dst.ValT, a, v.vals[i]);
        return out;
    }
    if (comptime @typeInfo(Dst) == .@"struct" and @typeInfo(Src) == .@"struct" and !isEnumStr(Src) and !isBitSet(Src) and !isWideBitSet(Src)) {
        if (comptime @hasDecl(Src, "fixed_has_mask") and @hasField(Dst, "$has")) {
            var out: Dst = zero(Dst);
            out.@"$has" = @intCast(Src.fixed_has_mask);
            const ss = @typeInfo(Src).@"struct";
            inline for (ss.field_names) |f| {
                @field(out, f) = try unpackValAlloc(@FieldType(Dst, f), a, @field(v, f));
            }
            return out;
        }
        const ds = @typeInfo(Dst).@"struct";
        var out: Dst = undefined;
        inline for (ds.field_names, ds.field_types) |f, FT| {
            @field(out, f) = try unpackValAlloc(FT, a, @field(v, f));
        }
        return out;
    }
    return unpackVal(Dst, v);
}

/// Zero-copy slice borrow from a `*const BoundedSeq` when element types match, else
/// unpacks the active prefix into scratch arena `a`.
pub inline fn unpackBoundedSlice(comptime ElemDst: type, a: std.mem.Allocator, ptr: anytype) std.mem.Allocator.Error![]const ElemDst {
    const BS = @typeInfo(@TypeOf(ptr)).pointer.child;
    if (comptime BS.ElemT == ElemDst) return ptr.slice();
    const out = try a.alloc(ElemDst, ptr.len);
    for (ptr.items[0..ptr.len], 0..) |e, i| out[i] = unpackVal(ElemDst, e);
    return out;
}

/// Fixed-size multi-word bitset (`[W]u64`, up to 256 elements) for small static
/// finite universes including record/tuple sets (e.g. PaxosCommit's `Message`).
/// Value-typed (`isFixedState == true`), zero heap allocation, with an L1-resident
/// O(1) open-addressing lookup table initialized once in `setup()`.
pub fn WideBitSet(comptime E: type, comptime dom_ptr: *const []const E, comptime W: usize) type {
    return struct {
        words: [W]u64 = @splat(0),
        pub const is_wide_bitset = true;
        pub const Elem = E;
        pub const num_words = W;

        const table_cap = 1024;
        const table_mask = table_cap - 1;
        var idx_table: [table_cap]u16 = @splat(0xffff);

        inline fn fastKeyHash(x: E) u64 {
            const ti = @typeInfo(E);
            if (comptime ti == .@"struct") {
                const s = ti.@"struct";
                comptime var all_scalar = true;
                inline for (s.field_types) |FT| {
                    const fti = @typeInfo(FT);
                    if (fti != .bool and fti != .int and fti != .@"enum") all_scalar = false;
                }
                if (comptime all_scalar) {
                    const primes = [_]u64{
                        0x9e3779b97f4a7c15, 0xbf58476d1ce4e5b9, 0x94d049bb133111eb, 0x517cc1b727220a95,
                        0x2545f4914f6cdd1d, 0xd6e8feb86659fd93, 0xa0761d6478bd642f, 0xe7037ed1a0b428db,
                    };
                    var acc: u64 = 0;
                    if (comptime @hasField(E, "$has")) {
                        acc ^= @as(u64, x.@"$has") *% primes[0];
                        inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                            if (comptime i == 0) continue;
                            if (present(E, x, i)) {
                                const fv: u64 = switch (@typeInfo(FT)) {
                                    .bool => @intFromBool(@field(x, f)),
                                    .int => |ii| if (ii.signedness == .signed) @bitCast(@as(i64, @field(x, f))) else @as(u64, @field(x, f)),
                                    .@"enum" => @backingInt(@field(x, f)),
                                    else => unreachable,
                                };
                                acc ^= fv *% primes[i % primes.len];
                            }
                        }
                    } else {
                        inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                            const fv: u64 = switch (@typeInfo(FT)) {
                                .bool => @intFromBool(@field(x, f)),
                                .int => |ii| if (ii.signedness == .signed) @bitCast(@as(i64, @field(x, f))) else @as(u64, @field(x, f)),
                                .@"enum" => @backingInt(@field(x, f)),
                                else => unreachable,
                            };
                            acc ^= fv *% primes[i % primes.len];
                        }
                    }
                    return ((acc ^ (acc >> 32)) *% 0x9e3779b97f4a7c15) >> 32;
                }
            }
            return hash(E, 0x517cc1b7, x);
        }

        pub fn initIndex() void {
            @memset(&idx_table, 0xffff);
            const dom = dom_ptr.*;
            for (dom, 0..) |x, i| {
                var slot: usize = @intCast(fastKeyHash(x) & table_mask);
                while (idx_table[slot] != 0xffff) slot = (slot + 1) & table_mask;
                idx_table[slot] = @intCast(i);
            }
        }

        pub inline fn domain() []const E {
            return dom_ptr.*;
        }
        pub inline fn empty() @This() {
            return .{ .words = @splat(0) };
        }
        pub inline fn full() @This() {
            var out: @This() = .{ .words = @splat(0) };
            const n = dom_ptr.*.len;
            for (0..n) |i| out.words[i >> 6] |= @as(u64, 1) << @intCast(i & 63);
            return out;
        }
        pub inline fn isEmpty(self: @This()) bool {
            inline for (self.words) |w| if (w != 0) return false;
            return true;
        }
        pub inline fn bit(idx: usize) @This() {
            var out: @This() = .{ .words = @splat(0) };
            out.words[idx >> 6] = @as(u64, 1) << @intCast(idx & 63);
            return out;
        }
        pub inline fn lookup(x: E) ?usize {
            const dom = dom_ptr.*;
            var slot: usize = @intCast(fastKeyHash(x) & table_mask);
            while (true) : (slot = (slot + 1) & table_mask) {
                const id = idx_table[slot];
                if (id == 0xffff) return null;
                if (eql(E, dom[id], x)) return id;
            }
        }
        pub inline fn hasBit(self: @This(), idx: usize) bool {
            return (self.words[idx >> 6] & (@as(u64, 1) << @intCast(idx & 63))) != 0;
        }
        pub inline fn has(self: @This(), x: E) bool {
            const idx = lookup(x) orelse return false;
            return self.hasBit(idx);
        }
        pub inline fn addChecked(self: @This(), x: E) error{BitSetOverflow}!@This() {
            const idx = lookup(x) orelse return error.BitSetOverflow;
            var out = self;
            out.words[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
            return out;
        }
        pub inline fn removeElem(self: @This(), x: E) @This() {
            const idx = lookup(x) orelse return self;
            var out = self;
            out.words[idx >> 6] &= ~(@as(u64, 1) << @intCast(idx & 63));
            return out;
        }
        pub inline fn cup(self: @This(), other: @This()) @This() {
            var out: @This() = undefined;
            inline for (0..W) |i| out.words[i] = self.words[i] | other.words[i];
            return out;
        }
        pub inline fn cap(self: @This(), other: @This()) @This() {
            var out: @This() = undefined;
            inline for (0..W) |i| out.words[i] = self.words[i] & other.words[i];
            return out;
        }
        pub inline fn minus(self: @This(), other: @This()) @This() {
            var out: @This() = undefined;
            inline for (0..W) |i| out.words[i] = self.words[i] & ~other.words[i];
            return out;
        }
        pub inline fn subseteq(self: @This(), other: @This()) bool {
            inline for (0..W) |i| if ((self.words[i] & ~other.words[i]) != 0) return false;
            return true;
        }
        pub inline fn intersects(self: @This(), other: @This()) bool {
            inline for (0..W) |i| if ((self.words[i] & other.words[i]) != 0) return true;
            return false;
        }
        pub inline fn card(self: @This()) i64 {
            var n: i64 = 0;
            inline for (self.words) |w| n += @intCast(@popCount(w));
            return n;
        }
        pub fn toSlice(self: @This(), a: std.mem.Allocator) std.mem.Allocator.Error![]const E {
            const dom = dom_ptr.*;
            const out = try a.alloc(E, @intCast(self.card()));
            var k: usize = 0;
            inline for (0..W) |wi| {
                var m = self.words[wi];
                while (m != 0) : (m &= m - 1) {
                    out[k] = dom[wi * 64 + @ctz(m)];
                    k += 1;
                }
            }
            return out;
        }
        pub fn fromSlice(xs: []const E) @This() {
            var out: @This() = .{ .words = @splat(0) };
            for (xs) |x| {
                if (lookup(x)) |idx| out.words[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
            }
            return out;
        }
        pub fn fromSliceChecked(xs: []const E) error{BitSetOverflow}!@This() {
            var out: @This() = .{ .words = @splat(0) };
            for (xs) |x| {
                const idx = lookup(x) orelse return error.BitSetOverflow;
                out.words[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
            }
            return out;
        }
    };
}

/// Fixed-domain inline flat function `[D -> V]` for a static domain `D` of size `N`.
/// Stores `vals: [N]V` inline with zero heap allocation on copy or EXCEPT, and keeps
/// `isFixedState == true` whenever `V` is fixed-size.
pub fn DomFn(comptime K: type, comptime dom_ptr: *const []const K, comptime N: usize, comptime V: type) type {
    return struct {
        vals: [N]V,
        pub const is_dom_fn = true;
        pub const Key = K;
        pub const ValT = V;
        pub const dom_len = N;
        pub inline fn keys() []const K {
            return dom_ptr.*;
        }
        pub inline fn applyKey(self: @This(), k: K) ?V {
            const idx = indexOf(K, dom_ptr.*, k) orelse return null;
            return self.vals[idx];
        }
        pub inline fn setAt(self: @This(), idx: usize, v: V) @This() {
            var out = self;
            out.vals[idx] = v;
            return out;
        }
        pub fn toFn(self: @This(), a: std.mem.Allocator) std.mem.Allocator.Error!Fn(K, V) {
            return .{ .keys = dom_ptr.*, .vals = try a.dupe(V, &self.vals) };
        }
        pub const CmpOp = enum { eq, neq, lt, le, gt, ge };
        inline fn cmpVec(self: @This(), comptime op: CmpOp, v: V) @Vector(N, bool) {
            const Raw = if (@typeInfo(V) == .@"enum") @typeInfo(V).@"enum".tag_type else V;
            const vec: @Vector(N, Raw) = @bitCast(self.vals);
            const raw_v: Raw = if (@typeInfo(V) == .@"enum") @backingInt(v) else v;
            const spl: @Vector(N, Raw) = @splat(raw_v);
            return switch (op) {
                .eq => vec == spl,
                .neq => vec != spl,
                .lt => vec < spl,
                .le => vec <= spl,
                .gt => vec > spl,
                .ge => vec >= spl,
            };
        }
        pub inline fn allCmp(self: @This(), comptime op: CmpOp, v: V) bool {
            if (comptime N == 0) return true;
            if (comptime N == 1) return switch (op) {
                .eq => self.vals[0] == v,
                .neq => self.vals[0] != v,
                .lt => self.vals[0] < v,
                .le => self.vals[0] <= v,
                .gt => self.vals[0] > v,
                .ge => self.vals[0] >= v,
            };
            return @reduce(.And, self.cmpVec(op, v));
        }
        pub inline fn anyCmp(self: @This(), comptime op: CmpOp, v: V) bool {
            if (comptime N == 0) return false;
            if (comptime N == 1) return switch (op) {
                .eq => self.vals[0] == v,
                .neq => self.vals[0] != v,
                .lt => self.vals[0] < v,
                .le => self.vals[0] <= v,
                .gt => self.vals[0] > v,
                .ge => self.vals[0] >= v,
            };
            return @reduce(.Or, self.cmpVec(op, v));
        }
        /// Direct SIMD comparison on packed `EnumStr` / narrowed integer `DomFn` without unpacking.
        pub inline fn allCmpVal(self: @This(), comptime op: CmpOp, v: anytype) bool {
            if (comptime @TypeOf(v) == V) return self.allCmp(op, v);
            if (comptime N == 0) return true;
            if (comptime isEnumStr(V) and @TypeOf(v) == Str) {
                const idx = indexOf(Str, V.domain(), v) orelse return (op == .neq);
                const raw: u8 = @intCast(idx);
                if (comptime N == 1) return switch (op) {
                    .eq => self.vals[0].idx == raw,
                    .neq => self.vals[0].idx != raw,
                    else => unreachable,
                };
                var raw_vals: [N]u8 = undefined;
                inline for (0..N) |i| raw_vals[i] = self.vals[i].idx;
                const vec: @Vector(N, u8) = raw_vals;
                const spl: @Vector(N, u8) = @splat(raw);
                return switch (op) {
                    .eq => @reduce(.And, vec == spl),
                    .neq => @reduce(.And, vec != spl),
                    else => unreachable,
                };
            }
            if (comptime @typeInfo(V) == .int and @typeInfo(@TypeOf(v)) == .int) {
                if (std.math.cast(V, v)) |nv| return self.allCmp(op, nv);
                const too_lo = v < @as(@TypeOf(v), std.math.minInt(V));
                return switch (op) {
                    .eq => false,
                    .neq => true,
                    .lt, .le => !too_lo,
                    .gt, .ge => too_lo,
                };
            }
            @compileError("unsupported allCmpVal types");
        }
        pub inline fn anyCmpVal(self: @This(), comptime op: CmpOp, v: anytype) bool {
            if (comptime @TypeOf(v) == V) return self.anyCmp(op, v);
            if (comptime N == 0) return false;
            if (comptime isEnumStr(V) and @TypeOf(v) == Str) {
                const idx = indexOf(Str, V.domain(), v) orelse return (op == .neq);
                const raw: u8 = @intCast(idx);
                if (comptime N == 1) return switch (op) {
                    .eq => self.vals[0].idx == raw,
                    .neq => self.vals[0].idx != raw,
                    else => unreachable,
                };
                var raw_vals: [N]u8 = undefined;
                inline for (0..N) |i| raw_vals[i] = self.vals[i].idx;
                const vec: @Vector(N, u8) = raw_vals;
                const spl: @Vector(N, u8) = @splat(raw);
                return switch (op) {
                    .eq => @reduce(.Or, vec == spl),
                    .neq => @reduce(.Or, vec != spl),
                    else => unreachable,
                };
            }
            if (comptime @typeInfo(V) == .int and @typeInfo(@TypeOf(v)) == .int) {
                if (std.math.cast(V, v)) |nv| return self.anyCmp(op, nv);
                const too_lo = v < @as(@TypeOf(v), std.math.minInt(V));
                return switch (op) {
                    .eq => false,
                    .neq => true,
                    .lt, .le => !too_lo,
                    .gt, .ge => too_lo,
                };
            }
            @compileError("unsupported anyCmpVal types");
        }
    };
}

pub fn bitsetPowerset(comptime BS: type, a: std.mem.Allocator, s: BS) ![]const BS {
    const k = @popCount(s.bits);
    if (k > 20) return error.SubsetTooLarge;
    const total = @as(usize, 1) << @intCast(k);
    const out = try a.alloc(BS, total);
    var sub_mask: BS.Bits = s.bits;
    var i: usize = 0;
    while (true) : (i += 1) {
        out[i] = .{ .bits = sub_mask };
        if (sub_mask == 0) break;
        sub_mask = (sub_mask -% 1) & s.bits;
    }
    return normalize(BS, out);
}

pub fn bitsetBigUnion(comptime BS: type, s: []const BS) BS {
    var u: BS.Bits = 0;
    for (s) |x| u |= x.bits;
    return .{ .bits = u };
}

pub fn wideBitsetPowerset(comptime WBS: type, a: std.mem.Allocator, s: WBS) ![]const WBS {
    const k: usize = @intCast(s.card());
    if (k > 20) return error.SubsetTooLarge;
    var active: [20]usize = undefined;
    var ai: usize = 0;
    inline for (0..WBS.num_words) |wi| {
        var m = s.words[wi];
        while (m != 0) : (m &= m - 1) {
            active[ai] = wi * 64 + @ctz(m);
            ai += 1;
        }
    }
    const total = @as(usize, 1) << @intCast(k);
    const out = try a.alloc(WBS, total);
    for (0..total) |mask| {
        var subset = WBS.empty();
        var mm = mask;
        while (mm != 0) : (mm &= mm - 1) {
            const idx = active[@ctz(mm)];
            subset.words[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
        }
        out[mask] = subset;
    }
    return normalize(WBS, out);
}

pub fn wideBitsetBigUnion(comptime WBS: type, s: []const WBS) WBS {
    var out = WBS.empty();
    for (s) |x| {
        inline for (0..WBS.num_words) |i| out.words[i] |= x.words[i];
    }
    return out;
}

pub fn domFuncSet(comptime DF: type, a: std.mem.Allocator, rng: []const DF.ValT) ![]const DF {
    const N = DF.dom_len;
    if (rng.len == 0) return &.{};
    var total: usize = 1;
    for (0..N) |_| {
        const prod = @mulWithOverflow(total, rng.len);
        if (prod[1] != 0 or prod[0] > 4_000_000) return error.OutOfMemory;
        total = prod[0];
    }
    const out = try a.alloc(DF, total);
    var idx: [N]usize = @splat(0);
    for (out) |*dst| {
        for (0..N) |j| dst.vals[j] = rng[idx[j]];
        var k: usize = N;
        while (k > 0) {
            k -= 1;
            idx[k] += 1;
            if (idx[k] < rng.len) break;
            idx[k] = 0;
        }
    }
    return out;
}

pub fn funcSet(comptime K: type, comptime V: type, a: std.mem.Allocator, dom: []const K, rng: []const V) ![]const Fn(K, V) {
    if (dom.len == 0) {
        const out = try a.alloc(Fn(K, V), 1);
        out[0] = .{ .keys = &.{}, .vals = &.{} };
        return out;
    }
    if (rng.len == 0) return &.{};
    var total: usize = 1;
    for (0..dom.len) |_| {
        const prod = @mulWithOverflow(total, rng.len);
        if (prod[1] != 0 or prod[0] > 4_000_000) return error.OutOfMemory;
        total = prod[0];
    }
    const out = try a.alloc(Fn(K, V), total);
    const idx = try a.alloc(usize, dom.len);
    @memset(idx, 0);
    for (out) |*dst| {
        const vs = try a.alloc(V, dom.len);
        for (0..dom.len) |j| vs[j] = rng[idx[j]];
        dst.* = .{ .keys = dom, .vals = vs };
        var k: usize = dom.len;
        while (k > 0) {
            k -= 1;
            idx[k] += 1;
            if (idx[k] < rng.len) break;
            idx[k] = 0;
        }
    }
    return out;
}

/// Dynamic tagged-union fallback for heterogeneous slots (e.g. Int | STRING,
/// "none" | Rec, mixed tuple elements, recursive variants) so specs with
/// heterogeneous fields still compile to native Zig instead of falling back to
/// the interpreter.
pub const Val = union(enum) {
    boolean: bool,
    int: i64,
    str: Str,
    set: []const Val,
    seq: []const Val,
    func: Fn(Val, Val),
};

fn findStrId(names: []const []const u8, s: []const u8) u32 {
    for (names, 0..) |nm, i| if (std.mem.eql(u8, nm, s)) return @intCast(i);
    return 0;
}

/// Normalizes a `Val` function: empty or `1..n` integer domain becomes `.seq`
/// so sequences and `1..n` functions share one canonical `Val` representation.
fn canonValFunc(f: Fn(Val, Val)) Val {
    if (f.keys.len == 0) return .{ .seq = &.{} };
    for (f.keys, 1..) |k, i| if (k != .int or k.int != @as(i64, @intCast(i))) return .{ .func = f };
    return .{ .seq = f.vals };
}

/// Builds a `Fn(K, V)` by sorting `(keys, vals)` in lockstep by `cmp(K, ...)`.
pub fn makeFn(comptime K: type, comptime V: type, a: std.mem.Allocator, keys: []K, vals: []V) !Fn(K, V) {
    _ = a;
    var i: usize = 1;
    while (i < keys.len) : (i += 1) {
        var j = i;
        while (j > 0 and cmp(K, keys[j - 1], keys[j]) == .gt) : (j -= 1) {
            std.mem.swap(K, &keys[j - 1], &keys[j]);
            std.mem.swap(V, &vals[j - 1], &vals[j]);
        }
    }
    return .{ .keys = keys, .vals = vals };
}

/// Boxes a statically typed compiled value into `Val`, using `sh` (from
/// `compile.Compiler.shape`) to distinguish sequences (`Q`) from sets (`S`).
pub fn toValS(comptime T: type, comptime sh: []const u8, a: std.mem.Allocator, names: []const []const u8, v: T) std.mem.Allocator.Error!Val {
    if (T == Val) return v;
    return switch (@typeInfo(T)) {
        .bool => .{ .boolean = v },
        .int => .{ .int = @intCast(v) },
        .@"enum" => .{ .str = v },
        .pointer => |p| blk: {
            const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
            const out = try a.alloc(Val, v.len);
            for (v, out) |e, *o| o.* = try toValS(p.child, esh, a, names, e);
            break :blk if (sh[0] == 'Q') .{ .seq = out } else .{ .set = normalize(Val, out) };
        },
        .@"struct" => |s| blk: {
            if (comptime isWideBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const out = try a.alloc(Val, @intCast(v.card()));
                var idx: usize = 0;
                inline for (0..T.num_words) |wi| {
                    var m = v.words[wi];
                    while (m != 0) : (m &= m - 1) {
                        out[idx] = try toValS(T.Elem, esh, a, names, dom[wi * 64 + @ctz(m)]);
                        idx += 1;
                    }
                }
                break :blk .{ .set = out };
            } else if (comptime isEnumStr(T)) {
                break :blk .{ .str = v.toStr() };
            } else if (comptime isBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const out = try a.alloc(Val, @popCount(v.bits));
                var m = v.bits;
                var idx: usize = 0;
                while (m != 0) : (m &= m - 1) {
                    out[idx] = try toValS(T.Elem, esh, a, names, dom[@ctz(m)]);
                    idx += 1;
                }
                break :blk .{ .set = out };
            } else if (comptime isDomFn(T)) {
                break :blk try toValS(Fn(T.Key, T.ValT), sh, a, names, .{ .keys = T.keys(), .vals = &v.vals });
            } else if (comptime isBoundedSeq(T)) {
                break :blk try toValS([]const T.ElemT, sh, a, names, v.slice());
            } else if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                const ks = try a.alloc(Val, v.keys.len);
                const vs = try a.alloc(Val, v.vals.len);
                for (v.keys, v.vals, ks, vs) |k, x, *ko, *vo| {
                    ko.* = try toValS(KT, ksh, a, names, k);
                    vo.* = try toValS(VT, vsh, a, names, x);
                }
                break :blk canonValFunc(try makeFn(Val, Val, a, ks, vs));
            } else if (s.is_tuple) {
                const out = try a.alloc(Val, s.field_names.len);
                comptime var off: usize = 1;
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    const fsh = comptime sh[off..][0..shapeEnd(sh[off..])];
                    off += fsh.len;
                    out[i] = try toValS(FT, fsh, a, names, @field(v, f));
                }
                break :blk .{ .seq = out };
            } else {
                var n: usize = 0;
                inline for (s.field_names, 0..) |f, i| {
                    if (comptime std.mem.eql(u8, f, "$has")) continue;
                    if (present(T, v, i)) n += 1;
                }
                const ks = try a.alloc(Val, n);
                const vs = try a.alloc(Val, n);
                var idx: usize = 0;
                comptime var off: usize = 1;
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (comptime std.mem.eql(u8, f, "$has")) continue;
                    const fsh = comptime sh[off..][0..shapeEnd(sh[off..])];
                    off += fsh.len;
                    if (present(T, v, i)) {
                        ks[idx] = .{ .str = @fromBackingInt(@intCast(findStrId(names, f))) };
                        vs[idx] = try toValS(FT, fsh, a, names, @field(v, f));
                        idx += 1;
                    }
                }
                break :blk canonValFunc(try makeFn(Val, Val, a, ks, vs));
            }
        },
        else => @compileError("cannot box " ++ @typeName(T)),
    };
}

pub fn boxSlice(comptime T: type, comptime esh: []const u8, comptime is_seq: bool, a: std.mem.Allocator, names: []const []const u8, xs: []const T) ![]const Val {
    if (T == Val) return xs;
    const out = try a.alloc(Val, xs.len);
    for (xs, out) |e, *o| o.* = try toValS(T, esh, a, names, e);
    return if (is_seq) out else normalize(Val, out);
}

pub fn boxFn(comptime K: type, comptime ksh: []const u8, comptime V: type, comptime vsh: []const u8, a: std.mem.Allocator, names: []const []const u8, f: Fn(K, V)) !Fn(Val, Val) {
    if (K == Val and V == Val) return f;
    const ks = try a.alloc(Val, f.keys.len);
    const vs = try a.alloc(Val, f.vals.len);
    for (f.keys, f.vals, ks, vs) |k, v, *ko, *vo| {
        ko.* = try toValS(K, ksh, a, names, k);
        vo.* = try toValS(V, vsh, a, names, v);
    }
    return makeFn(Val, Val, a, ks, vs);
}

pub inline fn asBool(c: *Ctx, line: u32, v: Val) error{EvalFailed}!bool {
    return if (v == .boolean) v.boolean else c.fail(line, "expected a Boolean");
}

pub inline fn asInt(c: *Ctx, line: u32, v: Val) error{EvalFailed}!i64 {
    return if (v == .int) v.int else c.fail(line, "expected an integer");
}

pub inline fn asStr(c: *Ctx, line: u32, v: Val) error{EvalFailed}!Str {
    return if (v == .str) v.str else c.fail(line, "expected a string");
}

pub inline fn asSet(c: *Ctx, line: u32, v: Val) error{EvalFailed}![]const Val {
    return if (v == .set) v.set else c.fail(line, "expected a set");
}

pub inline fn asSeq(c: *Ctx, line: u32, v: Val) error{EvalFailed}![]const Val {
    return switch (v) {
        .seq => |xs| xs,
        .func => |f| blk: {
            for (f.keys, 1..) |k, i| if (k != .int or k.int != @as(i64, @intCast(i))) break :blk c.fail(line, "expected a sequence");
            break :blk f.vals;
        },
        else => c.fail(line, "expected a sequence"),
    };
}

pub fn valField(c: *Ctx, line: u32, v: Val, id: u32) error{EvalFailed}!Val {
    if (v != .func) return c.fail(line, "field access on a non-record");
    return apply(Val, Val, v.func, .{ .str = @fromBackingInt(@intCast(id)) }) orelse c.fail(line, "record has no such field");
}

pub fn valApply(c: *Ctx, line: u32, f: Val, k: Val) error{EvalFailed}!Val {
    return switch (f) {
        .func => |fnv| apply(Val, Val, fnv, k) orelse c.fail(line, "argument outside the function's domain"),
        .seq => |xs| blk: {
            if (k != .int or k.int < 1 or k.int > @as(i64, @intCast(xs.len))) break :blk c.fail(line, "sequence index out of range");
            break :blk xs[@intCast(k.int - 1)];
        },
        else => c.fail(line, "applied a non-function"),
    };
}

pub fn valExcept(c: *Ctx, line: u32, f: Val, k: Val, nv: Val) !Val {
    return switch (f) {
        .func => |fnv| blk: {
            const idx = indexOf(Val, fnv.keys, k) orelse break :blk f;
            break :blk .{ .func = try fnSet(Val, Val, c.a, fnv, idx, nv) };
        },
        .seq => |xs| blk: {
            if (k != .int or k.int < 1 or k.int > @as(i64, @intCast(xs.len))) break :blk f;
            const out = try c.a.dupe(Val, xs);
            out[@intCast(k.int - 1)] = nv;
            break :blk .{ .seq = out };
        },
        else => c.fail(line, "EXCEPT on a non-function"),
    };
}

pub fn valDomain(c: *Ctx, line: u32, f: Val) ![]const Val {
    return switch (f) {
        .func => |fnv| fnv.keys,
        .seq => |xs| blk: {
            const out = try c.a.alloc(Val, xs.len);
            for (out, 1..) |*o, i| o.* = .{ .int = @intCast(i) };
            break :blk out;
        },
        else => c.fail(line, "DOMAIN of a non-function"),
    };
}

pub fn valMerge(c: *Ctx, line: u32, a: Val, b: Val) !Val {
    const fa: Fn(Val, Val) = switch (a) {
        .func => |f| f,
        .seq => |xs| blk: {
            const ks = try c.a.alloc(Val, xs.len);
            for (ks, 1..) |*k, i| k.* = .{ .int = @intCast(i) };
            break :blk .{ .keys = ks, .vals = xs };
        },
        else => return c.fail(line, "@@ on a non-function"),
    };
    const fb: Fn(Val, Val) = switch (b) {
        .func => |f| f,
        .seq => |xs| blk: {
            const ks = try c.a.alloc(Val, xs.len);
            for (ks, 1..) |*k, i| k.* = .{ .int = @intCast(i) };
            break :blk .{ .keys = ks, .vals = xs };
        },
        else => return c.fail(line, "@@ on a non-function"),
    };
    return canonValFunc(try fnMerge(Val, Val, c.a, fa, fb));
}

pub fn valBigUnion(c: *Ctx, line: u32, v: Val) !Val {
    const s = try asSet(c, line, v);
    var n: usize = 0;
    for (s) |x| n += (try asSet(c, line, x)).len;
    const out = try c.a.alloc(Val, n);
    n = 0;
    for (s) |x| {
        const xs = try asSet(c, line, x);
        @memcpy(out[n..][0..xs.len], xs);
        n += xs.len;
    }
    return .{ .set = normalize(Val, out) };
}

pub fn valPowerset(c: *Ctx, line: u32, v: Val) !Val {
    const s = try asSet(c, line, v);
    const ps = try powerset(Val, c.a, s);
    const out = try c.a.alloc(Val, ps.len);
    for (ps, out) |elem, *o| o.* = .{ .set = elem };
    return .{ .set = normalize(Val, out) };
}

pub fn valCup(c: *Ctx, line: u32, a: Val, b: Val) !Val {
    return .{ .set = try cup(Val, c.a, try asSet(c, line, a), try asSet(c, line, b)) };
}

pub fn valCap(c: *Ctx, line: u32, a: Val, b: Val) !Val {
    return .{ .set = try cap(Val, c.a, try asSet(c, line, a), try asSet(c, line, b)) };
}

pub fn valMinus(c: *Ctx, line: u32, a: Val, b: Val) !Val {
    return .{ .set = try minus(Val, c.a, try asSet(c, line, a), try asSet(c, line, b)) };
}

pub fn valCard(c: *Ctx, line: u32, v: Val) error{EvalFailed}!i64 {
    return @intCast((try asSet(c, line, v)).len);
}

pub fn valLen(c: *Ctx, line: u32, v: Val) error{EvalFailed}!i64 {
    return @intCast((try asSeq(c, line, v)).len);
}

pub fn valHead(c: *Ctx, line: u32, v: Val) error{EvalFailed}!Val {
    const q = try asSeq(c, line, v);
    if (q.len == 0) return c.fail(line, "Head of <<>>");
    return q[0];
}

pub fn valTail(c: *Ctx, line: u32, v: Val) error{EvalFailed}!Val {
    const q = try asSeq(c, line, v);
    if (q.len == 0) return c.fail(line, "Tail of <<>>");
    return .{ .seq = q[1..] };
}

pub fn valAppend(c: *Ctx, line: u32, v: Val, x: Val) !Val {
    return .{ .seq = try append(Val, c.a, try asSeq(c, line, v), x) };
}

pub fn valSubseq(c: *Ctx, line: u32, v: Val, lo: i64, hi: i64) error{EvalFailed}!Val {
    const q = try asSeq(c, line, v);
    return .{ .seq = subSeq(Val, q, lo, hi) orelse return c.fail(line, "SubSeq out of range") };
}

pub fn valConcat(c: *Ctx, line: u32, a: Val, b: Val) !Val {
    return .{ .seq = try std.mem.concat(c.a, Val, &.{ try asSeq(c, line, a), try asSeq(c, line, b) }) };
}

/// Marks a generated local as used (Zig rejects unused locals).
pub inline fn touch(_: anytype) void {}

pub const Ctx = struct {
    a: std.mem.Allocator,
    /// always TRUE at run time; lets generated code write `if (c.on) return`
    /// in statement position without Zig seeing unreachable code after it
    on: bool = true,
    err_msg: []const u8 = "",
    err_line: u32 = 0,

    pub fn fail(c: *Ctx, line: u32, msg: []const u8) error{EvalFailed} {
        c.err_msg = msg;
        c.err_line = line;
        return error.EvalFailed;
    }
};

// ------------------------------------------------------------------- order

fn isFn(comptime T: type) bool {
    return @typeInfo(T) == .@"struct" and @hasDecl(T, "is_fn");
}

fn isBitSet(comptime T: type) bool {
    return @typeInfo(T) == .@"struct" and @hasDecl(T, "is_bitset");
}

fn isEnumStr(comptime T: type) bool {
    return @typeInfo(T) == .@"struct" and @hasDecl(T, "is_enum_str");
}

fn isWideBitSet(comptime T: type) bool {
    return @typeInfo(T) == .@"struct" and @hasDecl(T, "is_wide_bitset");
}

fn isDomFn(comptime T: type) bool {
    return @typeInfo(T) == .@"struct" and @hasDecl(T, "is_dom_fn");
}

fn isBoundedSeq(comptime T: type) bool {
    return @typeInfo(T) == .@"struct" and @hasDecl(T, "is_bounded_seq");
}

pub fn cmp(comptime T: type, a: T, b: T) std.math.Order {
    switch (@typeInfo(T)) {
        .bool => return std.math.order(@intFromBool(a), @intFromBool(b)),
        .int => return std.math.order(a, b),
        .@"enum" => return std.math.order(@backingInt(a), @backingInt(b)),
        .array => |arr| {
            for (a, b) |x, y| {
                const o = cmp(arr.child, x, y);
                if (o != .eq) return o;
            }
            return .eq;
        },
        .pointer => |p| {
            if (a.len != b.len) return std.math.order(a.len, b.len);
            if (a.ptr == b.ptr) return .eq;
            for (a, b) |x, y| {
                const o = cmp(p.child, x, y);
                if (o != .eq) return o;
            }
            return .eq;
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                const ca = a.card();
                const cb = b.card();
                if (ca != cb) return std.math.order(ca, cb);
                inline for (0..T.num_words) |wi| {
                    const diff = a.words[wi] ^ b.words[wi];
                    if (diff != 0) {
                        const lowest = diff & (~diff +% 1);
                        return if ((a.words[wi] & lowest) != 0) .lt else .gt;
                    }
                }
                return .eq;
            }
            if (comptime isEnumStr(T)) return std.math.order(a.idx, b.idx);
            if (comptime isBitSet(T)) {
                const ca = @popCount(a.bits);
                const cb = @popCount(b.bits);
                if (ca != cb) return std.math.order(ca, cb);
                const diff = a.bits ^ b.bits;
                if (diff == 0) return .eq;
                const lowest = diff & (~diff +% 1);
                return if ((a.bits & lowest) != 0) .lt else .gt;
            }
            if (comptime isDomFn(T)) {
                for (a.vals, b.vals) |x, y| {
                    const o = cmp(T.ValT, x, y);
                    if (o != .eq) return o;
                }
                return .eq;
            }
            if (comptime isBoundedSeq(T)) {
                return cmp([]const T.ElemT, a.slice(), b.slice());
            }
            inline for (s.field_names, s.field_types) |f, FT| {
                const o = cmp(FT, @field(a, f), @field(b, f));
                if (o != .eq) return o;
            }
            return .eq;
        },
        .@"union" => {
            const ta = @backingInt(std.meta.activeTag(a));
            const tb = @backingInt(std.meta.activeTag(b));
            if (ta != tb) return std.math.order(ta, tb);
            return switch (a) {
                .boolean => |x| cmp(bool, x, b.boolean),
                .int => |x| cmp(i64, x, b.int),
                .str => |x| cmp(Str, x, b.str),
                .set => |x| cmp([]const Val, x, b.set),
                .seq => |x| cmp([]const Val, x, b.seq),
                .func => |x| cmp(Fn(Val, Val), x, b.func),
            };
        },
        else => @compileError("no order on " ++ @typeName(T)),
    }
}

pub fn eql(comptime T: type, a: T, b: T) bool {
    switch (@typeInfo(T)) {
        .bool, .int, .@"enum" => return a == b,
        .array => |arr| {
            switch (@typeInfo(arr.child)) {
                .bool, .int, .@"enum" => return std.mem.eql(arr.child, &a, &b),
                else => {
                    for (a, b) |x, y| if (!eql(arr.child, x, y)) return false;
                    return true;
                },
            }
        },
        .pointer => |p| {
            if (a.len != b.len) return false;
            if (a.ptr == b.ptr) return true;
            switch (@typeInfo(p.child)) {
                .bool, .int, .@"enum" => return std.mem.eql(p.child, a, b),
                else => {
                    for (a, b) |x, y| if (!eql(p.child, x, y)) return false;
                    return true;
                },
            }
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) return std.mem.eql(u64, &a.words, &b.words);
            if (comptime isEnumStr(T)) return a.idx == b.idx;
            if (comptime isBitSet(T)) return a.bits == b.bits;
            if (comptime isDomFn(T)) {
                for (a.vals, b.vals) |x, y| if (!eql(T.ValT, x, y)) return false;
                return true;
            }
            if (comptime isBoundedSeq(T)) {
                return eql([]const T.ElemT, a.slice(), b.slice());
            }
            inline for (s.field_names, s.field_types) |f, FT| {
                if (!eql(FT, @field(a, f), @field(b, f))) return false;
            }
            return true;
        },
        .@"union" => {
            if (std.meta.activeTag(a) != std.meta.activeTag(b)) return false;
            return switch (a) {
                .boolean => |x| x == b.boolean,
                .int => |x| x == b.int,
                .str => |x| x == b.str,
                .set => |x| eql([]const Val, x, b.set),
                .seq => |x| eql([]const Val, x, b.seq),
                .func => |x| eql(Fn(Val, Val), x, b.func),
            };
        },
        else => @compileError("no equality on " ++ @typeName(T)),
    }
}

/// A value of type T with nothing in it: the fields a variant record lacks.
/// Lines of modules the spec extends are numbered from k * line_stride (k: the
/// k-th -file); see ast.line_stride.
const line_stride: u32 = 1_000_000;

pub fn zero(comptime T: type) T {
    switch (@typeInfo(T)) {
        .bool => return false,
        .int => return 0,
        .@"enum" => return @fromBackingInt(@intCast(0)),
        .array => |arr| {
            var v: T = undefined;
            for (&v) |*e| e.* = zero(arr.child);
            return v;
        },
        .pointer => return &.{},
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) return .{ .words = @splat(0) };
            if (comptime isEnumStr(T)) return .{ .idx = 0 };
            if (comptime isBitSet(T)) return .{ .bits = 0 };
            if (comptime isBoundedSeq(T)) return .{};
            var v: T = undefined;
            inline for (s.field_names, s.field_types) |f, FT| @field(v, f) = zero(FT);
            return v;
        },
        .@"union" => return .{ .int = 0 },
        else => @compileError("no zero of " ++ @typeName(T)),
    }
}

/// Field i of a record is there: always, except in a variant (a struct with
/// the mask `$has` first, whose bit i-1 is field i).
inline fn present(comptime T: type, v: T, comptime i: usize) bool {
    if (comptime !@hasField(T, "$has")) return true;
    const HT = @FieldType(T, "$has");
    return (v.@"$has" & (@as(HT, 1) << @intCast(i - 1))) != 0;
}

fn lessThan(comptime T: type) fn (void, T, T) bool {
    return struct {
        fn lt(_: void, x: T, y: T) bool {
            return cmp(T, x, y) == .lt;
        }
    }.lt;
}

// -------------------------------------------------------------------- hash

pub inline fn mix(h: u64, x: u64) u64 {
    var z = (h +% 0x9e3779b97f4a7c15) ^ x;
    z = (z ^ (z >> 30)) *% 0xbf58476d1ce4e5b9;
    z = (z ^ (z >> 27)) *% 0x94d049bb133111eb;
    return z ^ (z >> 31);
}

fn isFlatHashable(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .bool, .int, .@"enum" => true,
        .array => |arr| isFlatHashable(arr.child) and @sizeOf(T) == arr.len * @sizeOf(arr.child),
        .@"struct" => |s| blk: {
            if (isBoundedSeq(T) or @hasField(T, "$has")) break :blk false;
            var sum: usize = 0;
            for (s.field_types) |FT| {
                if (!isFlatHashable(FT)) break :blk false;
                sum += @sizeOf(FT);
            }
            break :blk sum == @sizeOf(T);
        },
        else => false,
    };
}

inline fn hashFlatBytes(h: u64, bytes: []const u8) u64 {
    var x = h;
    var i: usize = 0;
    while (i + 8 <= bytes.len) : (i += 8) {
        x = mix(x, std.mem.readInt(u64, bytes[i..][0..8], .little));
    }
    if (i < bytes.len) {
        var tail: u64 = 0;
        var sh: u6 = 0;
        while (i < bytes.len) : (i += 1) {
            tail |= @as(u64, bytes[i]) << sh;
            sh +%= 8;
        }
        x = mix(x, tail);
    }
    return x;
}

pub fn hash(comptime T: type, h: u64, v: T) u64 {
    switch (@typeInfo(T)) {
        .bool => return mix(h, @intFromBool(v)),
        .int => |ii| return mix(h, if (ii.signedness == .signed) @bitCast(@as(i64, v)) else @as(u64, v)),
        .@"enum" => return mix(h, @backingInt(v)),
        .array => |arr| {
            var x = mix(h, arr.len);
            for (v) |e| x = hash(arr.child, x, e);
            return x;
        },
        .pointer => |p| {
            var x = mix(h, v.len);
            for (v) |e| x = hash(p.child, x, e);
            return x;
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                var x = h ^ 0x9e3779b97f4a7c15;
                inline for (v.words) |w| x = mix(x, w);
                return x;
            }
            if (comptime isEnumStr(T)) return mix(h, v.idx);
            if (comptime isBitSet(T)) return mix(h, @as(u64, v.bits) ^ 0x9e3779b97f4a7c15);
            if (comptime isDomFn(T)) {
                if (comptime isFlatHashable(T)) {
                    return hashFlatBytes(mix(h, T.dom_len), std.mem.asBytes(&v));
                }
                var x = mix(h, T.dom_len);
                for (v.vals) |e| x = hash(T.ValT, x, e);
                return x;
            }
            if (comptime isBoundedSeq(T)) {
                return hash([]const T.ElemT, h, v.slice());
            }
            var x = h;
            if (comptime @hasField(T, "$has")) {
                x = hash(@FieldType(T, "$has"), x, v.@"$has");
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (comptime i == 0) continue;
                    if (present(T, v, i)) x = hash(FT, x, @field(v, f));
                }
            } else {
                inline for (s.field_names, s.field_types) |f, FT| x = hash(FT, x, @field(v, f));
            }
            return x;
        },
        .@"union" => {
            const x = mix(h, @as(u64, @backingInt(std.meta.activeTag(v))) + 0x51);
            return switch (v) {
                .boolean => |b| hash(bool, x, b),
                .int => |n| hash(i64, x, n),
                .str => |s| hash(Str, x, s),
                .set => |xs| hash([]const Val, x, xs),
                .seq => |xs| hash([]const Val, x, xs),
                .func => |f| hash(Fn(Val, Val), x, f),
            };
        },
        else => @compileError("no hash on " ++ @typeName(T)),
    }
}

/// Lock-free intern table for Fn(K, V) domain key slices, so frontier states
/// store a compact varint shape ID instead of repeating domain keys.
fn FnShapes(comptime K: type) type {
    return struct {
        const shape_cap = 4096;
        const max_keys = 64;
        const Entry = struct { keys: []const K, kh: u64 };
        var entries: [shape_cap]Entry = undefined;
        var slots: [2 * shape_cap]u32 = @splat(0);
        var len: u32 = 1; // 0 = not interned
        var lock: std.atomic.Value(bool) = .init(false);
        var arena = std.heap.ArenaAllocator.init(std.heap.smp_allocator);

        fn find(ks: []const K, kh: u64) struct { id: u32, slot: usize } {
            var i: usize = @intCast(kh & (2 * shape_cap - 1));
            while (true) : (i = (i + 1) & (2 * shape_cap - 1)) {
                const id = @atomicLoad(u32, &slots[i], .acquire);
                if (id == 0) return .{ .id = 0, .slot = i };
                const e = entries[id];
                if (e.kh == kh and eql([]const K, e.keys, ks)) return .{ .id = id, .slot = i };
            }
        }

        fn intern(ks: []const K) u32 {
            if (ks.len > max_keys) return 0;
            const kh = hash([]const K, 0x6b65797368617065, ks);
            const hit = find(ks, kh).id;
            if (hit != 0) return hit;
            while (lock.swap(true, .acquire)) std.atomic.spinLoopHint();
            defer lock.store(false, .release);
            const r = find(ks, kh);
            if (r.id != 0) return r.id;
            if (len == shape_cap) return 0;
            const sa = arena.allocator();
            const copy = copyVal([]const K, sa, ks) catch return 0;
            const id = len;
            entries[id] = .{ .keys = copy, .kh = kh };
            len += 1;
            @atomicStore(u32, &slots[r.slot], id, .release);
            return id;
        }

        inline fn get(id: u32) []const K {
            return entries[id].keys;
        }
    };
}

// ---------------------------------------------------------------- encoding

fn putVar(out: *std.ArrayList(u8), x0: u64) void {
    var x = x0;
    while (x >= 0x80) {
        out.appendAssumeCapacity(@as(u8, @truncate(x)) | 0x80);
        x >>= 7;
    }
    out.appendAssumeCapacity(@truncate(x));
}

fn varLen(x0: u64) usize {
    var x = x0;
    var n: usize = 1;
    while (x >= 0x80) : (x >>= 7) n += 1;
    return n;
}

inline fn zig(x: i64) u64 {
    return @bitCast((x << 1) ^ (x >> 63));
}

/// TRUE when T has no slices/pointers and can be stored directly as flat struct
/// bytes in the BFS frontier (zero varint encoding/decoding overhead).
pub fn isFixedState(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .bool, .int, .@"enum" => true,
        .array => |a| isFixedState(a.child),
        .@"struct" => |s| inline for (s.field_types) |FT| {
            if (!isFixedState(FT)) break false;
        } else true,
        else => false,
    };
}

pub fn encodedLen(comptime T: type, v: T) usize {
    return encodedLenImpl(T, v, false);
}

pub fn stateLen(comptime T: type, v: T) usize {
    return encodedLenImpl(T, v, true);
}

fn encodedLenImpl(comptime T: type, v: T, comptime compact: bool) usize {
    switch (@typeInfo(T)) {
        .bool => return 1,
        .int => |ii| return varLen(if (ii.signedness == .signed) zig(@as(i64, v)) else @as(u64, v)),
        .@"enum" => return varLen(encodeAtom(@backingInt(v))),
        .array => |arr| {
            var n: usize = 0;
            for (v) |e| n += encodedLenImpl(arr.child, e, compact);
            return n;
        },
        .pointer => |p| {
            var n = varLen(v.len);
            for (v) |e| n += encodedLenImpl(p.child, e, compact);
            return n;
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                var n: usize = 0;
                inline for (v.words) |w| n += varLen(w);
                return n;
            }
            if (comptime isEnumStr(T)) return 1;
            if (comptime isBitSet(T)) return varLen(v.bits);
            if (comptime isDomFn(T)) {
                var n: usize = 0;
                for (v.vals) |e| n += encodedLenImpl(T.ValT, e, compact);
                return n;
            }
            if (comptime isBoundedSeq(T)) {
                return encodedLenImpl([]const T.ElemT, v.slice(), compact);
            }
            if (comptime compact and isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                const sid = FnShapes(KT).intern(v.keys);
                var n = varLen(sid);
                if (sid == 0) n += encodedLenImpl([]const KT, v.keys, true);
                for (v.vals) |e| n += encodedLenImpl(VT, e, true);
                return n;
            }
            if (comptime compact and @hasField(T, "$has")) {
                var n = encodedLenImpl(@FieldType(T, "$has"), v.@"$has", true);
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (comptime i == 0) continue;
                    if (present(T, v, i)) n += encodedLenImpl(FT, @field(v, f), true);
                }
                return n;
            }
            var n: usize = 0;
            inline for (s.field_names, s.field_types) |f, FT| n += encodedLenImpl(FT, @field(v, f), compact);
            return n;
        },
        .@"union" => return 1 + switch (v) {
            .boolean => |b| encodedLenImpl(bool, b, compact),
            .int => |x| encodedLenImpl(i64, x, compact),
            .str => |s| encodedLenImpl(Str, s, compact),
            .set => |xs| encodedLenImpl([]const Val, xs, compact),
            .seq => |xs| encodedLenImpl([]const Val, xs, compact),
            .func => |f| encodedLenImpl(Fn(Val, Val), f, compact),
        },
        else => @compileError("cannot encode " ++ @typeName(T)),
    }
}

pub fn write(comptime T: type, out: *std.ArrayList(u8), v: T) void {
    writeImpl(T, out, v, false);
}

pub fn writeState(comptime T: type, out: *std.ArrayList(u8), v: T) void {
    writeImpl(T, out, v, true);
}

fn writeImpl(comptime T: type, out: *std.ArrayList(u8), v: T, comptime compact: bool) void {
    switch (@typeInfo(T)) {
        .bool => out.appendAssumeCapacity(@intFromBool(v)),
        .int => |ii| putVar(out, if (ii.signedness == .signed) zig(@as(i64, v)) else @as(u64, v)),
        .@"enum" => putVar(out, encodeAtom(@backingInt(v))),
        .array => |arr| {
            for (v) |e| writeImpl(arr.child, out, e, compact);
        },
        .pointer => |p| {
            putVar(out, v.len);
            for (v) |e| writeImpl(p.child, out, e, compact);
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                inline for (v.words) |w| putVar(out, w);
                return;
            }
            if (comptime isEnumStr(T)) {
                out.appendAssumeCapacity(v.idx);
                return;
            }
            if (comptime isBitSet(T)) {
                putVar(out, v.bits);
                return;
            }
            if (comptime isDomFn(T)) {
                for (v.vals) |e| writeImpl(T.ValT, out, e, compact);
                return;
            }
            if (comptime isBoundedSeq(T)) {
                writeImpl([]const T.ElemT, out, v.slice(), compact);
                return;
            }
            if (comptime compact and isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                const sid = FnShapes(KT).intern(v.keys);
                putVar(out, sid);
                if (sid == 0) writeImpl([]const KT, out, v.keys, true);
                for (v.vals) |e| writeImpl(VT, out, e, true);
                return;
            }
            if (comptime compact and @hasField(T, "$has")) {
                writeImpl(@FieldType(T, "$has"), out, v.@"$has", true);
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (comptime i == 0) continue;
                    if (present(T, v, i)) writeImpl(FT, out, @field(v, f), true);
                }
                return;
            }
            inline for (s.field_names, s.field_types) |f, FT| writeImpl(FT, out, @field(v, f), compact);
        },
        .@"union" => {
            out.appendAssumeCapacity(@backingInt(std.meta.activeTag(v)));
            switch (v) {
                .boolean => |b| writeImpl(bool, out, b, compact),
                .int => |x| writeImpl(i64, out, x, compact),
                .str => |s| writeImpl(Str, out, s, compact),
                .set => |xs| writeImpl([]const Val, out, xs, compact),
                .seq => |xs| writeImpl([]const Val, out, xs, compact),
                .func => |f| writeImpl(Fn(Val, Val), out, f, compact),
            }
        },
        else => @compileError("cannot encode " ++ @typeName(T)),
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

    pub fn read(r: *Reader, comptime T: type, a: std.mem.Allocator) !T {
        return r.readImpl(T, a, false);
    }

    pub fn readState(r: *Reader, comptime T: type, a: std.mem.Allocator) !T {
        return r.readImpl(T, a, true);
    }

    fn readImpl(r: *Reader, comptime T: type, a: std.mem.Allocator, comptime compact: bool) std.mem.Allocator.Error!T {
        switch (@typeInfo(T)) {
            .bool => {
                r.i += 1;
                return r.b[r.i - 1] != 0;
            },
            .int => |ii| {
                const z = r.getVar();
                if (ii.signedness == .signed) {
                    const s64: i64 = @bitCast((z >> 1) ^ (0 -% (z & 1)));
                    return @intCast(s64);
                }
                return @intCast(z);
            },
            .@"enum" => return @fromBackingInt(@intCast(decodeAtom(r.getVar()))),
            .array => |arr| {
                var res: T = undefined;
                for (&res) |*x| x.* = try r.readImpl(arr.child, a, compact);
                return res;
            },
            .pointer => |p| {
                const n = r.getVar();
                const xs = try a.alloc(p.child, n);
                for (xs) |*x| x.* = try r.readImpl(p.child, a, compact);
                return xs;
            },
            .@"struct" => |s| {
                if (comptime isWideBitSet(T)) {
                    var res: T = undefined;
                    inline for (&res.words) |*w| w.* = r.getVar();
                    return res;
                }
                if (comptime isEnumStr(T)) {
                    r.i += 1;
                    return .{ .idx = r.b[r.i - 1] };
                }
                if (comptime isBitSet(T)) return .{ .bits = @intCast(r.getVar()) };
                if (comptime isDomFn(T)) {
                    var res: T = undefined;
                    for (&res.vals) |*x| x.* = try r.readImpl(T.ValT, a, compact);
                    return res;
                }
                if (comptime isBoundedSeq(T)) {
                    var res: T = .{};
                    const n: usize = @intCast(r.getVar());
                    res.len = @intCast(n);
                    for (0..n) |i| res.items[i] = try r.readImpl(T.ElemT, a, compact);
                    return res;
                }
                if (comptime compact and isFn(T)) {
                    const KT = @typeInfo(@FieldType(T, "keys")).pointer.child;
                    const VT = @typeInfo(@FieldType(T, "vals")).pointer.child;
                    const sid: u32 = @intCast(r.getVar());
                    const ks = if (sid != 0) FnShapes(KT).get(sid) else try r.readImpl([]const KT, a, true);
                    const vs = try a.alloc(VT, ks.len);
                    for (vs) |*x| x.* = try r.readImpl(VT, a, true);
                    return .{ .keys = ks, .vals = vs };
                }
                if (comptime compact and @hasField(T, "$has")) {
                    var v: T = undefined;
                    v.@"$has" = try r.readImpl(@FieldType(T, "$has"), a, true);
                    inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                        if (comptime i == 0) continue;
                        @field(v, f) = if (present(T, v, i)) try r.readImpl(FT, a, true) else zero(FT);
                    }
                    return v;
                }
                var v: T = undefined;
                inline for (s.field_names, s.field_types) |f, FT| @field(v, f) = try r.readImpl(FT, a, compact);
                return v;
            },
            .@"union" => {
                const tag: std.meta.Tag(Val) = @fromBackingInt(@intCast(r.b[r.i]));
                r.i += 1;
                return switch (tag) {
                    .boolean => .{ .boolean = try r.readImpl(bool, a, compact) },
                    .int => .{ .int = try r.readImpl(i64, a, compact) },
                    .str => .{ .str = try r.readImpl(Str, a, compact) },
                    .set => .{ .set = try r.readImpl([]const Val, a, compact) },
                    .seq => .{ .seq = try r.readImpl([]const Val, a, compact) },
                    .func => .{ .func = try r.readImpl(Fn(Val, Val), a, compact) },
                };
            },
            else => @compileError("cannot decode " ++ @typeName(T)),
        }
    }
};

// -------------------------------------------------------------------- sets

/// Sorts and dedups in place.
pub fn normalize(comptime T: type, items: []T) []T {
    if (items.len < 2) return items;
    var sorted = true;
    for (items[1..], 0..) |x, i| if (cmp(T, items[i], x) != .lt) {
        sorted = false;
        break;
    };
    if (sorted) return items;
    std.sort.pdq(T, items, {}, lessThan(T));
    var w: usize = 1;
    for (items[1..]) |x| if (cmp(T, items[w - 1], x) != .eq) {
        items[w] = x;
        w += 1;
    };
    return items[0..w];
}

pub fn setOf(comptime T: type, a: std.mem.Allocator, items: []const T) ![]const T {
    if (items.len == 1) return a.dupe(T, items);
    return normalize(T, try a.dupe(T, items));
}

pub fn indexOf(comptime T: type, s: []const T, x: T) ?usize {
    if (s.len <= 8) {
        for (s, 0..) |y, i| if (eql(T, x, y)) return i;
        return null;
    }
    var lo: usize = 0;
    var hi: usize = s.len;
    while (lo < hi) {
        const mid = (lo + hi) / 2;
        switch (cmp(T, s[mid], x)) {
            .eq => return mid,
            .lt => lo = mid + 1,
            .gt => hi = mid,
        }
    }
    return null;
}

pub inline fn member(comptime T: type, s: []const T, x: T) bool {
    return indexOf(T, s, x) != null;
}

pub fn cup(comptime T: type, a: std.mem.Allocator, x: []const T, y: []const T) ![]const T {
    if (x.len == 0) return y;
    if (y.len == 0) return x;
    const out = try a.alloc(T, x.len + y.len);
    var i: usize = 0;
    var j: usize = 0;
    var k: usize = 0;
    while (i < x.len and j < y.len) : (k += 1) switch (cmp(T, x[i], y[j])) {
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
    };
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

pub fn minus(comptime T: type, a: std.mem.Allocator, x: []const T, y: []const T) ![]const T {
    if (x.len == 0 or y.len == 0) return x;
    const out = try a.alloc(T, x.len);
    var i: usize = 0;
    var j: usize = 0;
    var k: usize = 0;
    while (i < x.len and j < y.len) switch (cmp(T, x[i], y[j])) {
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

pub fn cap(comptime T: type, a: std.mem.Allocator, x: []const T, y: []const T) ![]const T {
    if (x.len == 0 or y.len == 0) return &.{};
    const out = try a.alloc(T, @min(x.len, y.len));
    var i: usize = 0;
    var j: usize = 0;
    var k: usize = 0;
    while (i < x.len and j < y.len) switch (cmp(T, x[i], y[j])) {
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

pub inline fn add(c: *Ctx, line: u32, a: i64, b: i64) error{EvalFailed}!i64 {
    const r = @addWithOverflow(a, b);
    if (r[1] != 0) return c.fail(line, "integer overflow in +");
    return r[0];
}

pub inline fn sub(c: *Ctx, line: u32, a: i64, b: i64) error{EvalFailed}!i64 {
    const r = @subWithOverflow(a, b);
    if (r[1] != 0) return c.fail(line, "integer overflow in -");
    return r[0];
}

pub inline fn mul(c: *Ctx, line: u32, a: i64, b: i64) error{EvalFailed}!i64 {
    const r = @mulWithOverflow(a, b);
    if (r[1] != 0) return c.fail(line, "integer overflow in *");
    return r[0];
}

pub inline fn neg(c: *Ctx, line: u32, a: i64) error{EvalFailed}!i64 {
    const r = @subWithOverflow(@as(i64, 0), a);
    if (r[1] != 0) return c.fail(line, "integer overflow in unary -");
    return r[0];
}

pub inline fn divFloor(c: *Ctx, line: u32, a: i64, b: i64) error{EvalFailed}!i64 {
    if (b == 0) return c.fail(line, "division by zero");
    if (a == std.math.minInt(i64) and b == -1) return c.fail(line, "integer overflow in \\div");
    return @divFloor(a, b);
}

pub inline fn modPos(c: *Ctx, line: u32, a: i64, b: i64) error{EvalFailed}!i64 {
    if (b <= 0) return c.fail(line, "modulus must be positive");
    return @mod(a, b);
}

pub fn range(a: std.mem.Allocator, lo: i64, hi: i64) ![]const i64 {
    if (hi < lo) return &.{};
    const span: i128 = @as(i128, hi) - @as(i128, lo) + 1;
    if (span > std.math.maxInt(usize)) return error.OutOfMemory;
    const xs = try a.alloc(i64, @intCast(span));
    for (xs, 0..) |*x, i| x.* = @intCast(@as(i128, lo) + @as(i128, i));
    return xs;
}

/// UNION s.
pub fn bigUnion(comptime T: type, a: std.mem.Allocator, s: []const []const T) ![]const T {
    var n: usize = 0;
    for (s) |x| n += x.len;
    const out = try a.alloc(T, n);
    n = 0;
    for (s) |x| {
        @memcpy(out[n..][0..x.len], x);
        n += x.len;
    }
    return normalize(T, out);
}

pub fn powerset(comptime T: type, a: std.mem.Allocator, s: []const T) ![]const []const T {
    if (s.len > 20) return error.SubsetTooLarge;
    const total = @as(usize, 1) << @intCast(s.len);
    const out = try a.alloc([]const T, total);
    for (out, 0..) |*o, mask| {
        const xs = try a.alloc(T, @popCount(mask));
        var k: usize = 0;
        for (s, 0..) |v, i| if ((mask >> @intCast(i)) & 1 != 0) {
            xs[k] = v;
            k += 1;
        };
        o.* = xs;
    }
    return normalize([]const T, out);
}

// --------------------------------------------------------------- functions

pub fn apply(comptime K: type, comptime V: type, f: Fn(K, V), k: K) ?V {
    const i = indexOf(K, f.keys, k) orelse return null;
    return f.vals[i];
}

/// The error for f[k] with k outside the domain of f, a function on integers:
/// as the interpreter's, which holds a function on 1..n as a sequence.
pub fn domainMsg(keys: []const i64) []const u8 {
    for (keys, 1..) |k, i| if (k != i) return "argument outside the function's domain";
    return "sequence index out of range";
}

pub fn fnSet(comptime K: type, comptime V: type, a: std.mem.Allocator, f: Fn(K, V), i: usize, v: V) !Fn(K, V) {
    const vs = try a.dupe(V, f.vals);
    vs[i] = v;
    return .{ .keys = f.keys, .vals = vs };
}

/// SubSeq(s, lo, hi), or null when it reaches outside s.
pub fn subSeq(comptime T: type, s: []const T, lo: i64, hi: i64) ?[]const T {
    if (hi < lo) return &.{};
    if (lo < 1 or hi > s.len) return null;
    return s[@intCast(lo - 1)..@intCast(hi)];
}

/// A function on integers as the sequence it is, or null (its domain is not 1..n).
pub fn fnSeq(comptime V: type, f: Fn(i64, V)) ?[]const V {
    for (f.keys, 1..) |k, i| if (k != i) return null;
    return f.vals;
}

/// A tuple whose elements have one type, as a sequence.
pub fn tupleSeq(comptime T: type, a: std.mem.Allocator, t: anytype) ![]const T {
    const out = try a.alloc(T, t.len);
    inline for (0..t.len) |i| out[i] = t[i];
    return out;
}

pub fn append(comptime T: type, a: std.mem.Allocator, s: []const T, x: T) ![]const T {
    const out = try a.alloc(T, s.len + 1);
    @memcpy(out[0..s.len], s);
    out[s.len] = x;
    return out;
}

/// a :> b — singleton function mapping k to v.
pub fn fnSingle(comptime K: type, comptime V: type, a: std.mem.Allocator, k: K, v: V) !Fn(K, V) {
    const ks = try a.alloc(K, 1);
    const vs = try a.alloc(V, 1);
    ks[0] = k;
    vs[0] = v;
    return .{ .keys = ks, .vals = vs };
}

/// Sequence as a function on 1..len (for @@ on sequences).
pub fn seqFn(comptime V: type, a: std.mem.Allocator, s: []const V) !Fn(i64, V) {
    const ks = try a.alloc(i64, s.len);
    for (ks, 1..) |*k, i| k.* = @intCast(i);
    return .{ .keys = ks, .vals = s };
}

/// f @@ g — left-biased function merge (TLC semantics: f wins on duplicate keys).
pub fn fnMerge(comptime K: type, comptime V: type, a: std.mem.Allocator, f: Fn(K, V), g: Fn(K, V)) !Fn(K, V) {
    if (f.keys.len == 0) return g;
    if (g.keys.len == 0) return f;
    const ks = try a.alloc(K, f.keys.len + g.keys.len);
    const vs = try a.alloc(V, f.keys.len + g.keys.len);
    var i: usize = 0;
    var j: usize = 0;
    var k: usize = 0;
    while (i < f.keys.len and j < g.keys.len) : (k += 1) switch (cmp(K, f.keys[i], g.keys[j])) {
        .lt => {
            ks[k] = f.keys[i];
            vs[k] = f.vals[i];
            i += 1;
        },
        .gt => {
            ks[k] = g.keys[j];
            vs[k] = g.vals[j];
            j += 1;
        },
        .eq => {
            ks[k] = f.keys[i];
            vs[k] = f.vals[i];
            i += 1;
            j += 1;
        },
    };
    while (i < f.keys.len) : (i += 1) {
        ks[k] = f.keys[i];
        vs[k] = f.vals[i];
        k += 1;
    }
    while (j < g.keys.len) : (j += 1) {
        ks[k] = g.keys[j];
        vs[k] = g.vals[j];
        k += 1;
    }
    return .{ .keys = ks[0..k], .vals = vs[0..k] };
}

/// Assert(ok, msg): returns TRUE if ok, else fails with TLC's Assert error message.
pub fn assertCond(c: *Ctx, line: u32, comptime M: type, ok: bool, msg: M, names: []const []const u8) !bool {
    if (ok) return true;
    var aw: std.Io.Writer.Allocating = .init(c.a);
    try aw.writer.writeAll("The first argument of Assert evaluated to FALSE; the second argument was: ");
    if (M == Str and !isModel(msg)) {
        try aw.writer.writeAll(names[strId(msg)]);
    } else {
        try print(M, msg, names, &aw.writer);
    }
    return c.fail(line, aw.written());
}

// ---------------------------------------------------------------- printing

fn writeTlaStr(w: *std.Io.Writer, s: []const u8) !void {
    try w.writeByte('"');
    for (s) |ch| switch (ch) {
        '"' => try w.writeAll("\\\""),
        '\\' => try w.writeAll("\\\\"),
        '\n' => try w.writeAll("\\n"),
        '\t' => try w.writeAll("\\t"),
        '\r' => try w.writeAll("\\r"),
        else => try w.writeByte(ch),
    };
    try w.writeByte('"');
}

/// A function whose keys are all strings is printed as a record, as TLC does.
fn strKeys(keys: []const Str) bool {
    return for (keys) |k| {
        if (isModel(k)) break false;
    } else true;
}

pub fn print(comptime T: type, v: T, names: []const []const u8, w: *std.Io.Writer) std.Io.Writer.Error!void {
    switch (@typeInfo(T)) {
        .bool => try w.writeAll(if (v) "TRUE" else "FALSE"),
        .int => try w.print("{d}", .{v}),
        .@"enum" => if (T == Str and !isModel(v)) try writeTlaStr(w, names[strId(v)]) else try w.writeAll(names[strId(v)]),
        .pointer => |p| {
            try w.writeAll("{");
            for (v, 0..) |e, i| {
                if (i > 0) try w.writeAll(", ");
                try print(p.child, e, names, w);
            }
            try w.writeAll("}");
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                const dom = T.domain();
                try w.writeAll("{");
                var first = true;
                inline for (0..T.num_words) |wi| {
                    var m = v.words[wi];
                    while (m != 0) : (m &= m - 1) {
                        if (!first) try w.writeAll(", ");
                        first = false;
                        try print(T.Elem, dom[wi * 64 + @ctz(m)], names, w);
                    }
                }
                try w.writeAll("}");
                return;
            } else if (comptime isEnumStr(T)) {
                return print(Str, v.toStr(), names, w);
            } else if (comptime isBitSet(T)) {
                const dom = T.domain();
                try w.writeAll("{");
                var m = v.bits;
                var first = true;
                while (m != 0) : (m &= m - 1) {
                    if (!first) try w.writeAll(", ");
                    first = false;
                    try print(T.Elem, dom[@ctz(m)], names, w);
                }
                try w.writeAll("}");
                return;
            } else if (comptime isDomFn(T)) {
                return print(Fn(T.Key, T.ValT), .{ .keys = T.keys(), .vals = &v.vals }, names, w);
            } else if (comptime isBoundedSeq(T)) {
                try w.writeAll("<<");
                for (v.slice(), 0..) |e, i| {
                    if (i > 0) try w.writeAll(", ");
                    try print(T.ElemT, e, names, w);
                }
                try w.writeAll(">>");
                return;
            } else if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                // the empty function is <<>>
                if (v.keys.len == 0) return w.writeAll("<<>>");
                const is_seq = comptime @typeInfo(KT) == .int;
                if (is_seq) {
                    // TLC prints a function on 1..n as a sequence
                    var seq = true;
                    for (v.keys, 0..) |k, i| {
                        if (@as(i64, @intCast(k)) != @as(i64, @intCast(i + 1))) {
                            seq = false;
                            break;
                        }
                    }
                    if (seq) {
                        try w.writeAll("<<");
                        for (v.vals, 0..) |x, i| {
                            if (i > 0) try w.writeAll(", ");
                            try print(@typeInfo(@TypeOf(v.vals)).pointer.child, x, names, w);
                        }
                        try w.writeAll(">>");
                        return;
                    }
                }
                if (KT == Str) if (strKeys(v.keys)) {
                    try w.writeAll("[");
                    for (v.keys, v.vals, 0..) |k, x, i| {
                        if (i > 0) try w.writeAll(", ");
                        try w.print("{s} |-> ", .{names[strId(k)]});
                        try print(@typeInfo(@TypeOf(v.vals)).pointer.child, x, names, w);
                    }
                    return w.writeAll("]");
                };
                try w.writeAll("(");
                for (v.keys, v.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeAll(" @@ ");
                    try print(@typeInfo(@TypeOf(v.keys)).pointer.child, k, names, w);
                    try w.writeAll(" :> ");
                    try print(@typeInfo(@TypeOf(v.vals)).pointer.child, x, names, w);
                }
                try w.writeAll(")");
            } else if (s.is_tuple) {
                try w.writeAll("<<");
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (i > 0) try w.writeAll(", ");
                    try print(FT, @field(v, f), names, w);
                }
                try w.writeAll(">>");
            } else {
                try w.writeAll("[");
                var first = true;
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (comptime std.mem.eql(u8, f, "$has")) continue;
                    if (!present(T, v, i)) continue;
                    if (!first) try w.writeAll(", ");
                    first = false;
                    try w.print("{s} |-> ", .{f});
                    try print(FT, @field(v, f), names, w);
                }
                try w.writeAll("]");
            }
        },
        .@"union" => switch (v) {
            .boolean => |b| try print(bool, b, names, w),
            .int => |x| try print(i64, x, names, w),
            .str => |s| try print(Str, s, names, w),
            .set => |xs| {
                try w.writeAll("{");
                for (xs, 0..) |e, i| {
                    if (i > 0) try w.writeAll(", ");
                    try print(Val, e, names, w);
                }
                try w.writeAll("}");
            },
            .seq => |xs| {
                try w.writeAll("<<");
                for (xs, 0..) |e, i| {
                    if (i > 0) try w.writeAll(", ");
                    try print(Val, e, names, w);
                }
                try w.writeAll(">>");
            },
            .func => |f| {
                if (f.keys.len == 0) return w.writeAll("<<>>");
                var all_str = true;
                for (f.keys) |k| if (k != .str or isModel(k.str)) {
                    all_str = false;
                    break;
                };
                if (all_str) {
                    try w.writeAll("[");
                    for (f.keys, f.vals, 0..) |k, x, i| {
                        if (i > 0) try w.writeAll(", ");
                        try w.print("{s} |-> ", .{names[strId(k.str)]});
                        try print(Val, x, names, w);
                    }
                    return w.writeAll("]");
                }
                try w.writeAll("(");
                for (f.keys, f.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeAll(" @@ ");
                    try print(Val, k, names, w);
                    try w.writeAll(" :> ");
                    try print(Val, x, names, w);
                }
                try w.writeAll(")");
            },
        },
        else => @compileError("cannot print " ++ @typeName(T)),
    }
}

/// The length of the first shape in `sh` (see compile.Compiler.shape).
fn shapeEnd(comptime sh: []const u8) usize {
    comptime {
        return switch (sh[0]) {
            'S', 'Q' => 1 + shapeEnd(sh[1..]),
            'F' => blk: {
                const k = 1 + shapeEnd(sh[1..]);
                break :blk k + shapeEnd(sh[k..]);
            },
            'T', 'R' => blk: {
                var i: usize = 1;
                while (sh[i] != '.') i += shapeEnd(sh[i..]);
                break :blk i + 1;
            },
            else => 1,
        };
    }
}

// ---------------------------------------------------------------- symmetry

/// A value of type T can hold a model value (an id a permutation may move).
fn hasIds(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .@"enum", .@"union" => true,
        .array => |arr| hasIds(arr.child),
        .pointer => |p| hasIds(p.child),
        .@"struct" => |s| blk: {
            if (comptime isWideBitSet(T)) break :blk hasIds(T.Elem);
            if (comptime isEnumStr(T)) break :blk T.may_have_models;
            if (comptime isBitSet(T)) break :blk hasIds(T.Elem);
            if (comptime isDomFn(T)) break :blk hasIds(T.Key) or hasIds(T.ValT);
            if (comptime isBoundedSeq(T)) break :blk hasIds(T.ElemT);
            inline for (s.field_types) |FT| {
                if (hasIds(FT)) break :blk true;
            }
            break :blk false;
        },
        else => false,
    };
}

/// v with every model value m replaced by p[m] (m past the end: itself), as
/// symmetry.zig's permute. `sh` is T's shape, which tells the sets (sorted
/// again) from the sequences.
pub fn permute(comptime T: type, comptime sh: []const u8, a: std.mem.Allocator, v: T, p: []const u32) std.mem.Allocator.Error!T {
    if (comptime !hasIds(T)) return v;
    switch (@typeInfo(T)) {
        .@"enum" => {
            if (!isModel(v)) return v;
            const m = strId(v);
            return @fromBackingInt(@intCast((if (m < p.len) p[m] else m) | model_bit));
        },
        .pointer => |pt| {
            const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
            const out = try a.alloc(pt.child, v.len);
            for (v, out) |x, *o| o.* = try permute(pt.child, esh, a, x, p);
            return if (sh[0] == 'S') normalize(pt.child, out) else out;
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                var out = T.empty();
                inline for (0..T.num_words) |wi| {
                    var m = v.words[wi];
                    while (m != 0) : (m &= m - 1) {
                        const mapped = try permute(T.Elem, esh, a, dom[wi * 64 + @ctz(m)], p);
                        const new_idx = T.lookup(mapped).?;
                        out.words[new_idx >> 6] |= @as(u64, 1) << @intCast(new_idx & 63);
                    }
                }
                return out;
            }
            if (comptime isEnumStr(T)) {
                if (comptime !T.may_have_models) return v;
                const mapped = try permute(Str, "p", a, v.toStr(), p);
                return .{ .idx = @intCast(indexOf(Str, T.domain(), mapped).?) };
            }
            if (comptime isBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                var out: T.Bits = 0;
                var m = v.bits;
                while (m != 0) : (m &= m - 1) {
                    const mapped = try permute(T.Elem, esh, a, dom[@ctz(m)], p);
                    const new_idx = indexOf(T.Elem, dom, mapped).?;
                    out |= @as(T.Bits, 1) << @intCast(new_idx);
                }
                return .{ .bits = out };
            }
            if (comptime isDomFn(T)) {
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                var out: T = undefined;
                if (comptime !hasIds(T.Key)) {
                    for (0..T.dom_len) |i| out.vals[i] = try permute(T.ValT, vsh, a, v.vals[i], p);
                    return out;
                }
                const dom = T.keys();
                for (0..T.dom_len) |i| {
                    const nk = try permute(T.Key, ksh, a, dom[i], p);
                    const ni = indexOf(T.Key, dom, nk).?;
                    out.vals[ni] = try permute(T.ValT, vsh, a, v.vals[i], p);
                }
                return out;
            }
            if (comptime isBoundedSeq(T)) {
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                var out: T = .{};
                out.len = v.len;
                for (0..v.len) |i| out.items[i] = try permute(T.ElemT, esh, a, v.items[i], p);
                return out;
            }
            if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                const vals = try a.alloc(VT, v.vals.len);
                for (v.vals, vals) |x, *o| o.* = try permute(VT, vsh, a, x, p);
                if (comptime !hasIds(KT)) return .{ .keys = v.keys, .vals = vals };
                const keys = try a.alloc(KT, v.keys.len);
                for (v.keys, keys) |k, *o| o.* = try permute(KT, ksh, a, k, p);
                // keys back in order, values along
                var i: usize = 1;
                while (i < keys.len) : (i += 1) {
                    var j = i;
                    while (j > 0 and cmp(KT, keys[j - 1], keys[j]) == .gt) : (j -= 1) {
                        std.mem.swap(KT, &keys[j - 1], &keys[j]);
                        std.mem.swap(VT, &vals[j - 1], &vals[j]);
                    }
                }
                return .{ .keys = keys, .vals = vals };
            }
            // a tuple or a record; a variant's missing fields stay zero
            var out = v;
            comptime var off: usize = 1;
            inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                if (comptime std.mem.eql(u8, f, "$has")) continue;
                const fsh = comptime sh[off..][0..shapeEnd(sh[off..])];
                off += fsh.len;
                if (present(T, v, i)) @field(out, f) = try permute(FT, fsh, a, @field(v, f), p);
            }
            return out;
        },
        .@"union" => return switch (v) {
            .boolean, .int => v,
            .str => |s| .{ .str = try permute(Str, "p", a, s, p) },
            .set => |xs| blk: {
                const out = try a.alloc(Val, xs.len);
                for (xs, out) |x, *o| o.* = try permute(Val, "v", a, x, p);
                break :blk .{ .set = normalize(Val, out) };
            },
            .seq => |xs| blk: {
                const out = try a.alloc(Val, xs.len);
                for (xs, out) |x, *o| o.* = try permute(Val, "v", a, x, p);
                break :blk .{ .seq = out };
            },
            .func => |f| blk: {
                const ks = try a.alloc(Val, f.keys.len);
                const vs = try a.alloc(Val, f.vals.len);
                for (f.keys, f.vals, ks, vs) |k, x, *ko, *vo| {
                    ko.* = try permute(Val, "v", a, k, p);
                    vo.* = try permute(Val, "v", a, x, p);
                }
                break :blk .{ .func = try makeFn(Val, Val, a, ks, vs) };
            },
        },
        else => return v,
    }
}

const SymOrbitInfo = struct {
    max_id: usize,
    total_atoms: usize,
    orbit_of: []i32,
    slot_of: []u32,
};

fn buildOrbitInfo(a: std.mem.Allocator, orbits: []const []const u32) std.mem.Allocator.Error!SymOrbitInfo {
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
    for (orbits, 0..) |orb, oidx| {
        for (orb) |m| {
            orbit_of[m] = @intCast(oidx);
            slot_of[m] = sl;
            sl += 1;
        }
    }
    return .{ .max_id = max_id, .total_atoms = total, .orbit_of = orbit_of, .slot_of = slot_of };
}

fn invHashT(comptime T: type, comptime sh: []const u8, v: T, self_slot: ?u32, colors: []const u32, oi: SymOrbitInfo) u64 {
    if (comptime !hasIds(T)) return hash(T, 0x1111, v);
    switch (@typeInfo(T)) {
        .bool => return mix(0x11, @intFromBool(v)),
        .int => |ii| return mix(0x22, if (ii.signedness == .signed) @bitCast(@as(i64, v)) else @as(u64, v)),
        .@"enum" => {
            if (!isModel(v)) return mix(0x33, strId(v));
            const m = strId(v);
            if (m < oi.max_id and oi.orbit_of[m] >= 0) {
                const sl = oi.slot_of[m];
                const is_self: u64 = if (self_slot != null and sl == self_slot.?) 1 else 0;
                return mix(mix(0x44, @as(u64, @intCast(oi.orbit_of[m]))), (@as(u64, colors[sl]) << 1) | is_self);
            }
            return mix(0x45, m);
        },
        .pointer => |p| {
            const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
            if (sh[0] == 'Q') {
                var h: u64 = mix(0x66, v.len);
                for (v, 0..) |e, i| h = mix(h, invHashT(p.child, esh, e, self_slot, colors, oi) ^ @as(u64, i));
                return h;
            }
            var acc: u64 = 0;
            var xr: u64 = 0;
            for (v) |e| {
                const eh = mix(0x55, invHashT(p.child, esh, e, self_slot, colors, oi));
                acc +%= eh;
                xr ^= eh;
            }
            return mix(mix(0x56 +% v.len, acc), xr);
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                var acc: u64 = 0;
                var xr: u64 = 0;
                inline for (0..T.num_words) |wi| {
                    var m = v.words[wi];
                    while (m != 0) : (m &= m - 1) {
                        const eh = mix(0x55, invHashT(T.Elem, esh, dom[wi * 64 + @ctz(m)], self_slot, colors, oi));
                        acc +%= eh;
                        xr ^= eh;
                    }
                }
                return mix(mix(@as(u64, 0x56) +% @as(u64, @intCast(v.card())), acc), xr);
            }
            if (comptime isEnumStr(T)) return invHashT(Str, "p", v.toStr(), self_slot, colors, oi);
            if (comptime isBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                var acc: u64 = 0;
                var xr: u64 = 0;
                var m = v.bits;
                while (m != 0) : (m &= m - 1) {
                    const eh = mix(0x55, invHashT(T.Elem, esh, dom[@ctz(m)], self_slot, colors, oi));
                    acc +%= eh;
                    xr ^= eh;
                }
                return mix(mix(@as(u64, 0x56) +% @as(u64, @popCount(v.bits)), acc), xr);
            }
            if (comptime isDomFn(T)) {
                const dom = T.keys();
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                var acc: u64 = 0;
                var xr: u64 = 0;
                for (dom, v.vals) |k, val| {
                    const ph = mix(invHashT(T.Key, ksh, k, self_slot, colors, oi), invHashT(T.ValT, vsh, val, self_slot, colors, oi));
                    acc +%= ph;
                    xr ^= ph;
                }
                return mix(mix(0x77 +% T.dom_len, acc), xr);
            }
            if (comptime isBoundedSeq(T)) {
                return invHashT([]const T.ElemT, sh, v.slice(), self_slot, colors, oi);
            }
            if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                var acc: u64 = 0;
                var xr: u64 = 0;
                for (v.keys, v.vals) |k, val| {
                    const ph = mix(invHashT(KT, ksh, k, self_slot, colors, oi), invHashT(VT, vsh, val, self_slot, colors, oi));
                    acc +%= ph;
                    xr ^= ph;
                }
                return mix(mix(0x77 +% v.keys.len, acc), xr);
            }
            var h: u64 = 0x88;
            if (comptime @hasField(T, "$has")) h = mix(h, @as(u64, v.@"$has"));
            comptime var off: usize = 1;
            inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                if (comptime std.mem.eql(u8, f, "$has")) continue;
                const fsh = comptime sh[off..][0..shapeEnd(sh[off..])];
                off += fsh.len;
                if (present(T, v, i)) h = mix(h, invHashT(FT, fsh, @field(v, f), self_slot, colors, oi) ^ @as(u64, i));
            }
            return h;
        },
        .@"union" => return switch (v) {
            .boolean => |b| mix(0x11, @intFromBool(b)),
            .int => |n| mix(0x22, @bitCast(n)),
            .str => |st| invHashT(Str, "s", st, self_slot, colors, oi),
            .set => |xs| invHashT([]const Val, "Sv", xs, self_slot, colors, oi),
            .seq => |xs| invHashT([]const Val, "Qv", xs, self_slot, colors, oi),
            .func => |f| invHashT(Fn(Val, Val), "Fvv", f, self_slot, colors, oi),
        },
        else => return 0,
    }
}

fn symKeySlot(comptime KT: type, k: KT, oi: SymOrbitInfo) ?u32 {
    if (KT == Str) {
        if (!isModel(k)) return null;
        const m = strId(k);
        if (m < oi.max_id and oi.orbit_of[m] >= 0) return oi.slot_of[m];
    } else if (KT == Val) {
        if (k == .str and isModel(k.str)) {
            const m = strId(k.str);
            if (m < oi.max_id and oi.orbit_of[m] >= 0) return oi.slot_of[m];
        }
    }
    return null;
}

fn accumSigsT(comptime T: type, comptime sh: []const u8, v: T, ctx: u64, sigs: []u64, used: []bool, colors: []const u32, oi: SymOrbitInfo) void {
    if (comptime !hasIds(T)) return;
    switch (@typeInfo(T)) {
        .@"enum" => {
            if (!isModel(v)) return;
            const m = strId(v);
            if (m < oi.max_id and oi.orbit_of[m] >= 0) {
                const sl = oi.slot_of[m];
                used[sl] = true;
                sigs[sl] +%= mix(ctx, 0x41544f4d);
            }
        },
        .pointer => |p| {
            const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
            if (sh[0] == 'Q') {
                for (v, 0..) |e, i| accumSigsT(p.child, esh, e, mix(ctx, 0x51455300 +% i), sigs, used, colors, oi);
            } else {
                const sc = mix(ctx, 0x53455400 +% v.len);
                for (v) |e| accumSigsT(p.child, esh, e, sc, sigs, used, colors, oi);
            }
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const sc = mix(ctx, @as(u64, 0x53455400) +% @as(u64, @intCast(v.card())));
                inline for (0..T.num_words) |wi| {
                    var m = v.words[wi];
                    while (m != 0) : (m &= m - 1) accumSigsT(T.Elem, esh, dom[wi * 64 + @ctz(m)], sc, sigs, used, colors, oi);
                }
                return;
            }
            if (comptime isEnumStr(T)) {
                if (comptime T.may_have_models) accumSigsT(Str, "p", v.toStr(), ctx, sigs, used, colors, oi);
                return;
            }
            if (comptime isBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const sc = mix(ctx, @as(u64, 0x53455400) +% @as(u64, @popCount(v.bits)));
                var m = v.bits;
                while (m != 0) : (m &= m - 1) accumSigsT(T.Elem, esh, dom[@ctz(m)], sc, sigs, used, colors, oi);
                return;
            }
            if (comptime isDomFn(T)) {
                const dom = T.keys();
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                const fc = mix(ctx, 0x46554e00 +% T.dom_len);
                for (dom, v.vals) |k, val| {
                    const kh = invHashT(T.Key, ksh, k, null, colors, oi);
                    if (symKeySlot(T.Key, k, oi)) |sl| {
                        used[sl] = true;
                        const vh_self = invHashT(T.ValT, vsh, val, sl, colors, oi);
                        sigs[sl] +%= mix(fc, vh_self);
                        accumSigsT(T.ValT, vsh, val, mix(fc, kh ^ 0x56414c00), sigs, used, colors, oi);
                    } else {
                        const vh = invHashT(T.ValT, vsh, val, null, colors, oi);
                        accumSigsT(T.Key, ksh, k, mix(fc, vh ^ 0x4b455900), sigs, used, colors, oi);
                        accumSigsT(T.ValT, vsh, val, mix(fc, kh ^ 0x56414c00), sigs, used, colors, oi);
                    }
                }
                return;
            }
            if (comptime isBoundedSeq(T)) {
                accumSigsT([]const T.ElemT, sh, v.slice(), ctx, sigs, used, colors, oi);
                return;
            }
            if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                const fc = mix(ctx, 0x46554e00 +% v.keys.len);
                for (v.keys, v.vals) |k, val| {
                    const kh = invHashT(KT, ksh, k, null, colors, oi);
                    if (symKeySlot(KT, k, oi)) |sl| {
                        used[sl] = true;
                        const vh_self = invHashT(VT, vsh, val, sl, colors, oi);
                        sigs[sl] +%= mix(fc, vh_self);
                        accumSigsT(VT, vsh, val, mix(fc, kh ^ 0x56414c00), sigs, used, colors, oi);
                    } else {
                        const vh = invHashT(VT, vsh, val, null, colors, oi);
                        accumSigsT(KT, ksh, k, mix(fc, vh ^ 0x4b455900), sigs, used, colors, oi);
                        accumSigsT(VT, vsh, val, mix(fc, kh ^ 0x56414c00), sigs, used, colors, oi);
                    }
                }
                return;
            }
            comptime var off: usize = 1;
            inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                if (comptime std.mem.eql(u8, f, "$has")) continue;
                const fsh = comptime sh[off..][0..shapeEnd(sh[off..])];
                off += fsh.len;
                if (present(T, v, i)) accumSigsT(FT, fsh, @field(v, f), mix(ctx, 0x52454300 +% i), sigs, used, colors, oi);
            }
        },
        .@"union" => switch (v) {
            .boolean, .int => {},
            .str => |st| accumSigsT(Str, "s", st, ctx, sigs, used, colors, oi),
            .set => |xs| accumSigsT([]const Val, "Sv", xs, ctx, sigs, used, colors, oi),
            .seq => |xs| accumSigsT([]const Val, "Qv", xs, ctx, sigs, used, colors, oi),
            .func => |f| accumSigsT(Fn(Val, Val), "Fvv", f, ctx, sigs, used, colors, oi),
        },
        else => {},
    }
}

const RtBranchCell = struct {
    targets: []const u32,
    classes: []const []const u32,
    used_counts: []usize,
};

fn canonicalOrbitsGeneric(
    comptime Target: type,
    comptime ops: type,
    a: std.mem.Allocator,
    val: Target,
    orbits: []const []const u32,
) std.mem.Allocator.Error!Target {
    const oi = try buildOrbitInfo(a, orbits);
    if (oi.total_atoms == 0) return val;

    const sigs = try a.alloc(u64, oi.total_atoms);
    const used = try a.alloc(bool, oi.total_atoms);
    const colors = try a.alloc(u32, oi.total_atoms);
    @memset(used, false);
    for (orbits, 0..) |orb, oidx| {
        for (orb) |m| colors[oi.slot_of[m]] = @intCast(oidx);
    }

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
        ops.accum(val, sigs, used, colors, oi);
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

    var branch_cells: std.ArrayList(RtBranchCell) = .empty;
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
                    var cls_list: std.ArrayList(std.ArrayList(u32)) = .empty;
                    for (so[i..j]) |e| {
                        const u = e.atom;
                        var placed = false;
                        for (cls_list.items) |*cls| {
                            swap_buf[cls.items[0]] = u;
                            swap_buf[u] = cls.items[0];
                            const twin = try ops.isSwapFixed(a, val, swap_buf);
                            swap_buf[cls.items[0]] = cls.items[0];
                            swap_buf[u] = u;
                            if (twin) {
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
        if (!moved) return val;
        return ops.applyPerm(a, val, perm);
    }

    const BT = struct {
        fn run(al: std.mem.Allocator, v0: Target, cells: []RtBranchCell, ci: usize, pos: usize, p: []u32, has_best: *bool, best: *Target) std.mem.Allocator.Error!void {
            if (ci == cells.len) {
                try ops.tryBetter(al, v0, p, has_best, best);
                return;
            }
            const cell = &cells[ci];
            if (pos == cell.targets.len) return run(al, v0, cells, ci + 1, 0, p, has_best, best);
            const target = cell.targets[pos];
            for (cell.classes, 0..) |cls, k| {
                const u = cell.used_counts[k];
                if (u >= cls.len) continue;
                p[cls[u]] = target;
                cell.used_counts[k] = u + 1;
                try run(al, v0, cells, ci, pos + 1, p, has_best, best);
                cell.used_counts[k] = u;
            }
        }
    };
    var has_best = false;
    var best = val;
    try BT.run(a, val, branch_cells.items, 0, 0, perm, &has_best, &best);
    return best;
}

/// The smallest image of a single value under symmetry (used for VIEW + SYMMETRY).
pub fn canonicalVal(comptime T: type, comptime sh: []const u8, a: std.mem.Allocator, v: T, orbits: []const []const u32, maps: []const []const u32) !T {
    if (comptime !hasIds(T)) return v;
    if (orbits.len > 0) {
        const Ops = struct {
            fn accum(val: T, sigs: []u64, used: []bool, colors: []const u32, oi: SymOrbitInfo) void {
                accumSigsT(T, sh, val, 0x13579bdf, sigs, used, colors, oi);
            }
            fn isSwapFixed(al: std.mem.Allocator, val: T, p: []const u32) std.mem.Allocator.Error!bool {
                const img = try permute(T, sh, al, val, p);
                return eql(T, val, img);
            }
            fn applyPerm(al: std.mem.Allocator, val: T, p: []const u32) std.mem.Allocator.Error!T {
                return permute(T, sh, al, val, p);
            }
            fn tryBetter(al: std.mem.Allocator, val: T, p: []const u32, has_best: *bool, best: *T) std.mem.Allocator.Error!void {
                const cand = try permute(T, sh, al, val, p);
                if (!has_best.* or cmp(T, cand, best.*) == .lt) {
                    has_best.* = true;
                    best.* = cand;
                }
            }
        };
        return canonicalOrbitsGeneric(T, Ops, a, v, orbits);
    }
    var best = v;
    for (maps) |p| {
        const cand = try permute(T, sh, a, v, p);
        if (cmp(T, cand, best) == .lt) best = cand;
    }
    return best;
}

/// The canonical orbit representative of a state under the SYMMETRY group.
pub fn canonical(comptime S: type, a: std.mem.Allocator, st: S.State) !S.State {
    const fields = @typeInfo(S.State).@"struct";
    if (S.sym_orbits.len > 0) {
        const Ops = struct {
            fn accum(val: S.State, sigs: []u64, used: []bool, colors: []const u32, oi: SymOrbitInfo) void {
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    accumSigsT(FT, S.var_shapes[i], @field(val, f), mix(0x13579bdf, i), sigs, used, colors, oi);
                }
            }
            fn isSwapFixed(al: std.mem.Allocator, val: S.State, p: []const u32) std.mem.Allocator.Error!bool {
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    const img = try permute(FT, S.var_shapes[i], al, @field(val, f), p);
                    if (!eql(FT, @field(val, f), img)) return false;
                }
                return true;
            }
            fn applyPerm(al: std.mem.Allocator, val: S.State, p: []const u32) std.mem.Allocator.Error!S.State {
                var out: S.State = undefined;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    @field(out, f) = try permute(FT, S.var_shapes[i], al, @field(val, f), p);
                }
                return out;
            }
            fn tryBetter(al: std.mem.Allocator, val: S.State, p: []const u32, has_best: *bool, best: *S.State) std.mem.Allocator.Error!void {
                var cand: S.State = undefined;
                var order: std.math.Order = .eq;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    if (!has_best.* or order != .gt) {
                        @field(cand, f) = try permute(FT, S.var_shapes[i], al, @field(val, f), p);
                        if (has_best.* and order == .eq) order = cmp(FT, @field(cand, f), @field(best.*, f));
                    }
                }
                if (!has_best.* or order == .lt) {
                    has_best.* = true;
                    best.* = cand;
                }
            }
        };
        return canonicalOrbitsGeneric(S.State, Ops, a, st, S.sym_orbits);
    }
    var best = st;
    for (S.sym_maps) |p| {
        var cand: S.State = undefined;
        var order: std.math.Order = .eq;
        inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
            if (order != .gt) {
                @field(cand, f) = try permute(FT, S.var_shapes[i], a, @field(st, f), p);
                if (order == .eq) order = cmp(FT, @field(cand, f), @field(best, f));
            }
        }
        if (order == .lt) best = cand;
    }
    return best;
}

/// print, knowing from the type's shape which slices are sequences (<<...>>)
/// and which are sets ({...}).
pub fn printS(comptime T: type, comptime sh: []const u8, v: T, names: []const []const u8, w: *std.Io.Writer) std.Io.Writer.Error!void {
    switch (@typeInfo(T)) {
        .pointer => |p| {
            const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
            const seq = sh[0] == 'Q';
            try w.writeAll(if (seq) "<<" else "{");
            for (v, 0..) |e, i| {
                if (i > 0) try w.writeAll(", ");
                try printS(p.child, esh, e, names, w);
            }
            try w.writeAll(if (seq) ">>" else "}");
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                try w.writeAll("{");
                var first = true;
                inline for (0..T.num_words) |wi| {
                    var m = v.words[wi];
                    while (m != 0) : (m &= m - 1) {
                        if (!first) try w.writeAll(", ");
                        first = false;
                        try printS(T.Elem, esh, dom[wi * 64 + @ctz(m)], names, w);
                    }
                }
                try w.writeAll("}");
                return;
            }
            if (comptime isEnumStr(T)) {
                return print(Str, v.toStr(), names, w);
            }
            if (comptime isBitSet(T)) {
                const dom = T.domain();
                const esh = comptime sh[1..][0..shapeEnd(sh[1..])];
                try w.writeAll("{");
                var m = v.bits;
                var first = true;
                while (m != 0) : (m &= m - 1) {
                    if (!first) try w.writeAll(", ");
                    first = false;
                    try printS(T.Elem, esh, dom[@ctz(m)], names, w);
                }
                try w.writeAll("}");
                return;
            }
            if (comptime isDomFn(T)) {
                return printS(Fn(T.Key, T.ValT), sh, .{ .keys = T.keys(), .vals = &v.vals }, names, w);
            }
            if (comptime isBoundedSeq(T)) {
                return printS([]const T.ElemT, sh, v.slice(), names, w);
            }
            if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                const ksh = comptime sh[1..][0..shapeEnd(sh[1..])];
                const vsh = comptime sh[1 + ksh.len ..][0..shapeEnd(sh[1 + ksh.len ..])];
                if (v.keys.len == 0) return w.writeAll("<<>>");
                if (comptime @typeInfo(KT) == .int) {
                    const seq = for (v.keys, 0..) |k, i| {
                        if (@as(i64, @intCast(k)) != @as(i64, @intCast(i + 1))) break false;
                    } else true;
                    if (seq) {
                        try w.writeAll("<<");
                        for (v.vals, 0..) |x, i| {
                            if (i > 0) try w.writeAll(", ");
                            try printS(VT, vsh, x, names, w);
                        }
                        try w.writeAll(">>");
                        return;
                    }
                }
                if (KT == Str) if (strKeys(v.keys)) {
                    try w.writeAll("[");
                    for (v.keys, v.vals, 0..) |k, x, i| {
                        if (i > 0) try w.writeAll(", ");
                        try w.print("{s} |-> ", .{names[strId(k)]});
                        try printS(VT, vsh, x, names, w);
                    }
                    return w.writeAll("]");
                };
                try w.writeAll("(");
                for (v.keys, v.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeAll(" @@ ");
                    try printS(KT, ksh, k, names, w);
                    try w.writeAll(" :> ");
                    try printS(VT, vsh, x, names, w);
                }
                try w.writeAll(")");
                return;
            }
            try w.writeAll(if (s.is_tuple) "<<" else "[");
            comptime var off: usize = 1;
            var first = true;
            inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                if (comptime std.mem.eql(u8, f, "$has")) continue;
                const fsh = comptime sh[off..][0..shapeEnd(sh[off..])];
                off += fsh.len;
                if (present(T, v, i)) {
                    if (!first) try w.writeAll(", ");
                    first = false;
                    if (!s.is_tuple) try w.print("{s} |-> ", .{f});
                    try printS(FT, fsh, @field(v, f), names, w);
                }
            }
            try w.writeAll(if (s.is_tuple) ">>" else "]");
        },
        else => try print(T, v, names, w),
    }
}

/// Prints variable number `i` of a state of S (by its shape when S has them).
pub fn printVar(comptime S: type, comptime i: usize, comptime FT: type, v: FT, w: *std.Io.Writer) !void {
    if (comptime @hasDecl(S, "var_shapes")) return printS(FT, S.var_shapes[i], v, S.names, w);
    return print(FT, v, S.names, w);
}

/// A value as JSON, as the interpreter writes it (and `tlz conform` reads it):
/// sets and sequences are arrays, records and functions objects, strings and
/// model values JSON strings. A function's non-scalar keys are written as TLA+ text.
pub fn printJson(comptime T: type, v: T, names: []const []const u8, w: *std.Io.Writer) std.Io.Writer.Error!void {
    switch (@typeInfo(T)) {
        .bool => try w.writeAll(if (v) "true" else "false"),
        .int => try w.print("{d}", .{v}),
        .@"enum" => try jsonStr(w, names[strId(v)]),
        .pointer => |p| {
            try w.writeByte('[');
            for (v, 0..) |e, i| {
                if (i > 0) try w.writeByte(',');
                try printJson(p.child, e, names, w);
            }
            try w.writeByte(']');
        },
        .@"struct" => |s| {
            if (comptime isWideBitSet(T)) {
                const dom = T.domain();
                try w.writeByte('[');
                var first = true;
                inline for (0..T.num_words) |wi| {
                    var m = v.words[wi];
                    while (m != 0) : (m &= m - 1) {
                        if (!first) try w.writeByte(',');
                        first = false;
                        try printJson(T.Elem, dom[wi * 64 + @ctz(m)], names, w);
                    }
                }
                try w.writeByte(']');
                return;
            } else if (comptime isEnumStr(T)) {
                return printJson(Str, v.toStr(), names, w);
            } else if (comptime isBitSet(T)) {
                const dom = T.domain();
                try w.writeByte('[');
                var m = v.bits;
                var first = true;
                while (m != 0) : (m &= m - 1) {
                    if (!first) try w.writeByte(',');
                    first = false;
                    try printJson(T.Elem, dom[@ctz(m)], names, w);
                }
                try w.writeByte(']');
                return;
            } else if (comptime isDomFn(T)) {
                return printJson(Fn(T.Key, T.ValT), .{ .keys = T.keys(), .vals = &v.vals }, names, w);
            } else if (comptime isBoundedSeq(T)) {
                return printJson([]const T.ElemT, v.slice(), names, w);
            } else if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
                const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
                if (v.keys.len == 0) return w.writeAll("[]");
                if (comptime @typeInfo(KT) == .int) {
                    const seq = for (v.keys, 0..) |k, i| {
                        if (@as(i64, @intCast(k)) != @as(i64, @intCast(i + 1))) break false;
                    } else true;
                    if (seq) {
                        try w.writeByte('[');
                        for (v.vals, 0..) |x, i| {
                            if (i > 0) try w.writeByte(',');
                            try printJson(VT, x, names, w);
                        }
                        try w.writeByte(']');
                        return;
                    }
                }
                try w.writeByte('{');
                for (v.keys, v.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeByte(',');
                    switch (@typeInfo(KT)) {
                        .int => try w.print("\"{d}\"", .{k}),
                        .@"enum" => try jsonStr(w, names[strId(k)]),
                        else => {
                            var aw: std.Io.Writer.Allocating = .init(std.heap.smp_allocator);
                            defer aw.deinit();
                            try print(KT, k, names, &aw.writer);
                            try jsonStr(w, aw.written());
                        },
                    }
                    try w.writeByte(':');
                    try printJson(VT, x, names, w);
                }
                try w.writeByte('}');
            } else if (s.is_tuple) {
                try w.writeByte('[');
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (i > 0) try w.writeByte(',');
                    try printJson(FT, @field(v, f), names, w);
                }
                try w.writeByte(']');
            } else {
                try w.writeByte('{');
                var first = true;
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (comptime std.mem.eql(u8, f, "$has")) continue;
                    if (present(T, v, i)) {
                        if (!first) try w.writeByte(',');
                        first = false;
                        try jsonStr(w, f);
                        try w.writeByte(':');
                        try printJson(FT, @field(v, f), names, w);
                    }
                }
                try w.writeByte('}');
            }
        },
        .@"union" => switch (v) {
            .boolean => |b| try printJson(bool, b, names, w),
            .int => |x| try printJson(i64, x, names, w),
            .str => |s| try printJson(Str, s, names, w),
            .set, .seq => |xs| {
                try w.writeByte('[');
                for (xs, 0..) |e, i| {
                    if (i > 0) try w.writeByte(',');
                    try printJson(Val, e, names, w);
                }
                try w.writeByte(']');
            },
            .func => |f| {
                if (f.keys.len == 0) return w.writeAll("[]");
                var seq = true;
                for (f.keys, 1..) |k, i| if (k != .int or k.int != @as(i64, @intCast(i))) {
                    seq = false;
                    break;
                };
                if (seq) {
                    try w.writeByte('[');
                    for (f.vals, 0..) |x, i| {
                        if (i > 0) try w.writeByte(',');
                        try printJson(Val, x, names, w);
                    }
                    return w.writeByte(']');
                }
                try w.writeByte('{');
                for (f.keys, f.vals, 0..) |k, x, i| {
                    if (i > 0) try w.writeByte(',');
                    switch (k) {
                        .int => |n| try w.print("\"{d}\"", .{n}),
                        .str => |s| try jsonStr(w, names[strId(s)]),
                        else => {
                            var aw: std.Io.Writer.Allocating = .init(std.heap.smp_allocator);
                            defer aw.deinit();
                            try print(Val, k, names, &aw.writer);
                            try jsonStr(w, aw.written());
                        },
                    }
                    try w.writeByte(':');
                    try printJson(Val, x, names, w);
                }
                try w.writeByte('}');
            },
        },
        else => @compileError("cannot print " ++ @typeName(T)),
    }
}

/// Unwraps a `.tlz` `Table[K, V]` lowered function (`[__present |-> TRUE, __val |-> v]`)
/// into a clean sparse JSON object containing only present entries, matching `format.zig`.
pub fn printTableJson(comptime T: type, v: T, names: []const []const u8, w: *std.Io.Writer) std.Io.Writer.Error!void {
    if (comptime isDomFn(T)) {
        return printTableEntriesJson(T.Key, T.ValT, T.keys(), &v.vals, names, w);
    } else if (comptime isFn(T)) {
        const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
        const VT = @typeInfo(@TypeOf(v.vals)).pointer.child;
        return printTableEntriesJson(KT, VT, v.keys, v.vals, names, w);
    }
    return printJson(T, v, names, w);
}

fn printTableEntriesJson(
    comptime KT: type,
    comptime VT: type,
    keys: []const KT,
    vals: []const VT,
    names: []const []const u8,
    w: *std.Io.Writer,
) std.Io.Writer.Error!void {
    if (comptime @typeInfo(VT) == .@"struct" and @hasField(VT, "__present") and @hasField(VT, "__val")) {
        try w.writeByte('{');
        var first = true;
        for (keys, vals) |k, x| {
            if (!x.__present) continue;
            if (!first) try w.writeByte(',');
            first = false;
            switch (@typeInfo(KT)) {
                .int => try w.print("\"{d}\"", .{k}),
                .@"enum" => try jsonStr(w, names[strId(k)]),
                else => {
                    if (comptime isEnumStr(KT)) {
                        try jsonStr(w, names[strId(k.toStr())]);
                    } else {
                        var aw: std.Io.Writer.Allocating = .init(std.heap.smp_allocator);
                        defer aw.deinit();
                        try print(KT, k, names, &aw.writer);
                        try jsonStr(w, aw.written());
                    }
                },
            }
            try w.writeByte(':');
            try printJson(@FieldType(VT, "__val"), x.__val, names, w);
        }
        try w.writeByte('}');
        return;
    }
    return printJson(Fn(KT, VT), .{ .keys = keys, .vals = vals }, names, w);
}

// ------------------------------------------------------------------ search

pub const Prop = G.Prop;
pub const Kind = G.Kind;

pub const Outcome = enum { ok, invariant, deadlock, eval_error, property, bound };

/// Why a search stopped early (outcome .bound).
pub const Bound = enum { none, maxstates, maxdepth, timeout, maxmem };

/// Returns the current process resident set size (RSS) in bytes (0 if unavailable).
/// Zero-allocation, lock-free Linux `/proc/self/statm` fast path; falls back to
/// `getrusage` on other POSIX platforms.
pub fn currentRssBytes() u64 {
    if (builtin.os.tag == .linux) {
        const fd_rc = std.os.linux.open("/proc/self/statm", .{ .ACCMODE = .RDONLY }, 0);
        if (std.os.linux.errno(fd_rc) != .SUCCESS) return 0;
        const fd: std.os.linux.fd_t = @intCast(fd_rc);
        defer _ = std.os.linux.close(fd);
        var buf: [128]u8 = undefined;
        const n_rc = std.os.linux.read(fd, &buf, buf.len);
        if (std.os.linux.errno(n_rc) != .SUCCESS or n_rc == 0) return 0;
        const text = buf[0..@min(n_rc, buf.len)];
        var it = std.mem.tokenizeAny(u8, text, " \t\r\n");
        _ = it.next() orelse return 0; // total program size
        const rss_tok = it.next() orelse return 0; // resident pages
        const pages = std.fmt.parseInt(u64, rss_tok, 10) catch return 0;
        return pages *| @as(u64, std.heap.pageSize());
    }
    if (builtin.os.tag == .macos or builtin.os.tag == .freebsd or builtin.os.tag == .openbsd or builtin.os.tag == .netbsd) {
        if (@hasDecl(std.posix, "getrusage")) {
            const ru = std.posix.getrusage(std.posix.rusage.SELF);
            if (ru.maxrss > 0) {
                const raw: u64 = @intCast(ru.maxrss);
                return if (builtin.os.tag == .macos) raw else raw *| 1024;
            }
        }
    }
    return 0;
}

/// Reads an absolute small text file into `buf` using raw Linux syscalls (zero alloc).
fn readProcFileLinux(path: [*:0]const u8, buf: []u8) ?[]const u8 {
    if (builtin.os.tag != .linux) return null;
    const fd_rc = std.os.linux.open(path, .{ .ACCMODE = .RDONLY }, 0);
    if (std.os.linux.errno(fd_rc) != .SUCCESS) return null;
    const fd: std.os.linux.fd_t = @intCast(fd_rc);
    defer _ = std.os.linux.close(fd);
    const n_rc = std.os.linux.read(fd, buf.ptr, buf.len);
    if (std.os.linux.errno(n_rc) != .SUCCESS or n_rc == 0) return null;
    return buf[0..@min(n_rc, buf.len)];
}

/// A field of /proc/meminfo ("MemTotal:"), in bytes.
fn memInfoLinux(field: []const u8) ?u64 {
    var buf: [4096]u8 = undefined;
    const text = readProcFileLinux("/proc/meminfo", &buf) orelse return null;
    var lines = std.mem.splitScalar(u8, text, '\n');
    while (lines.next()) |line| {
        if (!std.mem.startsWith(u8, line, field)) continue;
        var it = std.mem.tokenizeAny(u8, line[field.len..], " \t\r");
        const kb = std.fmt.parseInt(u64, it.next() orelse return null, 10) catch return null;
        return kb *| 1024;
    }
    return null;
}

/// The smallest memory.max among this process's own cgroup and those around it
/// (a systemd slice or scope outside a container: /sys/fs/cgroup itself has none).
fn ownCgroupLimitLinux() ?u64 {
    var buf: [4096]u8 = undefined;
    const text = readProcFileLinux("/proc/self/cgroup", &buf) orelse return null;
    var lines = std.mem.splitScalar(u8, text, '\n');
    var rel = while (lines.next()) |l| {
        if (std.mem.startsWith(u8, l, "0::")) break l["0::".len..];
    } else return null;
    var min: ?u64 = null;
    while (rel.len > 1) : (rel = rel[0 .. std.mem.lastIndexOfScalar(u8, rel, '/') orelse 0]) {
        var pbuf: [4200]u8 = undefined;
        const path = std.fmt.bufPrintSentinel(&pbuf, "/sys/fs/cgroup{s}/memory.max", .{rel}, 0) catch return min;
        var vbuf: [64]u8 = undefined;
        const v = readProcFileLinux(path.ptr, &vbuf) orelse continue;
        const lim = std.fmt.parseInt(u64, std.mem.trim(u8, v, " \t\r\n"), 10) catch continue; // "max"
        if (lim > 0) min = if (min) |m| @min(m, lim) else lim;
    }
    return min;
}

/// Returns total system memory in bytes, respecting Linux cgroup v2/v1
/// memory limits when present.
pub fn totalMemBytes(_: std.Io) ?u64 {
    if (builtin.os.tag == .linux) {
        var host_bytes: ?u64 = memInfoLinux("MemTotal:");
        if (ownCgroupLimitLinux()) |lim| host_bytes = if (host_bytes) |hb| @min(hb, lim) else lim;
        var cbuf: [128]u8 = undefined;
        // cgroup v2 limit
        if (readProcFileLinux("/sys/fs/cgroup/memory.max", &cbuf)) |ctext| {
            const trimmed = std.mem.trim(u8, ctext, " \t\r\n");
            if (!std.mem.eql(u8, trimmed, "max")) {
                if (std.fmt.parseInt(u64, trimmed, 10)) |lim| {
                    if (lim > 0 and lim < (@as(u64, 1) << 58)) {
                        host_bytes = if (host_bytes) |hb| @min(hb, lim) else lim;
                    }
                } else |_| {}
            }
        } else if (readProcFileLinux("/sys/fs/cgroup/memory/memory.limit_in_bytes", &cbuf)) |ctext| {
            // cgroup v1 limit
            const trimmed = std.mem.trim(u8, ctext, " \t\r\n");
            if (std.fmt.parseInt(u64, trimmed, 10)) |lim| {
                if (lim > 0 and lim < (@as(u64, 1) << 58)) {
                    host_bytes = if (host_bytes) |hb| @min(hb, lim) else lim;
                }
            } else |_| {}
        }
        return host_bytes;
    }
    return null;
}

/// A percentage of total RAM, but no more than what other processes leave free:
/// 70% of a machine that is already half full would end in the OOM killer.
fn cappedByAvailable(limit: u64, available: ?u64) u64 {
    const av = available orelse return limit;
    const floor: u64 = 256 << 20;
    return @min(limit, @max(floor, av / 10 * 9));
}

/// Parses a memory limit string such as `"4G"`, `"2048M"`, `"512MiB"`, `"1.5G"`,
/// `"1073741824"`, or `"50%"` (percentage of total/cgroup RAM, at most 90% of
/// what is available right now; an absolute size is taken as given).
pub fn parseMemLimit(io: std.Io, raw0: []const u8) error{ InvalidMemLimit, UnknownTotalMem }!u64 {
    const raw = std.mem.trim(u8, raw0, " \t\r\n");
    if (raw.len == 0) return error.InvalidMemLimit;
    if (raw[raw.len - 1] == '%') {
        const pct = std.fmt.parseFloat(f64, raw[0 .. raw.len - 1]) catch return error.InvalidMemLimit;
        if (!std.math.isFinite(pct) or pct <= 0 or pct > 100.0) return error.InvalidMemLimit;
        const total = totalMemBytes(io) orelse return error.UnknownTotalMem;
        const computed = @as(f64, @floatFromInt(total)) * (pct / 100.0);
        if (!std.math.isFinite(computed) or computed < 1.0) return error.InvalidMemLimit;
        const limit = @max(@as(u64, 1), @as(u64, @intFromFloat(computed)));
        return cappedByAvailable(limit, if (builtin.os.tag == .linux) memInfoLinux("MemAvailable:") else null);
    }
    var split: usize = 0;
    while (split < raw.len and (std.ascii.isDigit(raw[split]) or raw[split] == '.')) split += 1;
    if (split == 0) return error.InvalidMemLimit;
    const num_s = raw[0..split];
    const suf = std.mem.trim(u8, raw[split..], " \t");
    var lower_buf: [8]u8 = undefined;
    if (suf.len > lower_buf.len) return error.InvalidMemLimit;
    for (suf, 0..) |ch, i| lower_buf[i] = std.ascii.toLower(ch);
    const lsuf = lower_buf[0..suf.len];
    const mult: f64 = if (lsuf.len == 0 or std.mem.eql(u8, lsuf, "b"))
        1.0
    else if (std.mem.eql(u8, lsuf, "k") or std.mem.eql(u8, lsuf, "kb") or std.mem.eql(u8, lsuf, "kib"))
        1024.0
    else if (std.mem.eql(u8, lsuf, "m") or std.mem.eql(u8, lsuf, "mb") or std.mem.eql(u8, lsuf, "mib"))
        1024.0 * 1024.0
    else if (std.mem.eql(u8, lsuf, "g") or std.mem.eql(u8, lsuf, "gb") or std.mem.eql(u8, lsuf, "gib"))
        1024.0 * 1024.0 * 1024.0
    else if (std.mem.eql(u8, lsuf, "t") or std.mem.eql(u8, lsuf, "tb") or std.mem.eql(u8, lsuf, "tib"))
        1024.0 * 1024.0 * 1024.0 * 1024.0
    else
        return error.InvalidMemLimit;
    const val = std.fmt.parseFloat(f64, num_s) catch return error.InvalidMemLimit;
    if (!std.math.isFinite(val) or val <= 0) return error.InvalidMemLimit;
    const bytes_f = val * mult;
    if (!std.math.isFinite(bytes_f) or bytes_f < 1.0 or bytes_f >= 1.8e19) return error.InvalidMemLimit;
    return @intFromFloat(bytes_f);
}

/// Formats a byte count into a human-readable IEC unit (e.g., `"4.0 GiB"`, `"512.0 MiB"`).
pub fn formatMemBytes(buf: []u8, bytes: u64) []const u8 {
    const f: f64 = @floatFromInt(bytes);
    if (bytes >= (@as(u64, 1) << 30)) {
        return std.fmt.bufPrint(buf, "{d:.1} GiB", .{f / @as(f64, @floatFromInt(@as(u64, 1) << 30))}) catch "?";
    } else if (bytes >= (@as(u64, 1) << 20)) {
        return std.fmt.bufPrint(buf, "{d:.1} MiB", .{f / @as(f64, @floatFromInt(@as(u64, 1) << 20))}) catch "?";
    } else if (bytes >= (@as(u64, 1) << 10)) {
        return std.fmt.bufPrint(buf, "{d:.1} KiB", .{f / 1024.0}) catch "?";
    }
    return std.fmt.bufPrint(buf, "{d} B", .{bytes}) catch "?";
}

/// Returns true if current RSS plus `extra_bytes` exceeds `max_mem_bytes`.
pub inline fn overMaxMem(max_mem_bytes: ?u64, extra_bytes: usize) bool {
    const lim = max_mem_bytes orelse return false;
    if (lim == 0) return false;
    return currentRssBytes() +| @as(u64, extra_bytes) > lim;
}

/// Limits and reports for a search.
pub const RunOpts = struct {
    threads: usize,
    io: std.Io,
    max_states: ?u64 = null,
    max_depth: ?u64 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    /// NDJSON progress lines on stdout (json) or text on stderr, at most once a second
    progress: bool = false,
    json: bool = false,
    /// Non-deterministic lock-free parallel BFS (skips keyed sort/merge/fixLevel)
    fast: bool = true,
    t0: std.Io.Timestamp = undefined,
};

fn nowNs(io: std.Io) i96 {
    return std.Io.Timestamp.now(io, .awake).nanoseconds;
}

pub fn Result(comptime S: type) type {
    return struct {
        outcome: Outcome = .ok,
        generated: u64 = 0,
        distinct: u64 = 0,
        depth: u64 = 0,
        queue_left: u64 = 0,
        bad_state: ?S.State = null,
        bad_fp: u64 = 0,
        /// States from an initial state to the bad one (invariant/deadlock), if rebuilt.
        trace: ?[]const S.State = null,
        bad_invariant: []const u8 = "",
        err_msg: []const u8 = "",
        err_line: u32 = 0,
        /// violated by a state outside the model (CONSTRAINT): not stored, so
        /// its trace is the parent's plus this state
        bad_out: bool = false,
        bad_parent: u64 = 0,
        /// .property: what kind of violation, where a lasso loops back to (an
        /// index into `trace`), and whether it ends in a state that stutters
        prop_kind: Kind = .leadsto,
        back_to: ?usize = null,
        stutter: bool = false,
        /// a step of the trace leads to a state with the same view as the
        /// next one, not to that state (see replayLasso)
        jumped: bool = false,
        /// the action label of each state of `trace` (see S.labelName)
        trace_labels: ?[]const u32 = null,
        /// .bound: which bound stopped the search
        bound: Bound = .none,
        /// .bound == .maxmem: observed RSS and configured memory ceiling in bytes
        peak_rss_bytes: u64 = 0,
        max_mem_bytes: u64 = 0,
        /// .eval_error: the state being expanded when it happened (0: initial)
        err_fp: u64 = 0,
    };
}

pub fn normFp(fp: u64) u64 {
    return if (fp == 0) 1 else fp;
}

// ------------------------------------------------- the order of a parallel level
//
// With one worker, the states of a level are expanded in frontier order, and a
// new state is stored with the first state that reaches it as its parent. The
// first error found ends the search; the states the next level expands are the
// new ones, in the order they were found. Several workers find the same states,
// but in an order that depends on timing. To report what one worker would, each
// state found while expanding a level gets the key (index of the state being
// expanded in the frontier, index of the successor among its successors): one
// worker finds them in increasing key order. A state keeps the smallest key it
// was found with, and its parent is the state that key names; the next frontier
// is sorted by key; and of the errors found, the one with the smallest key is
// reported (`Key`, `Visited.insertKeyed`, `Visited.fixLevel`).

/// Key of the n-th successor of frontier state i (see above).
pub const Key = struct {
    pub const succ_bits = 28;
    pub const max_succ: u64 = (1 << succ_bits) - 1;
    /// a deadlock: after every successor of the state
    pub const deadlock: u64 = max_succ - 1;
    /// an error recording the state for liveness: after the deadlock check
    pub const after: u64 = max_succ;
    pub const none: u64 = std.math.maxInt(u64);

    pub inline fn of(idx: usize, n: u64) u64 {
        return (@as(u64, idx) << succ_bits) | @min(n, max_succ);
    }
    pub inline fn index(k: u64) usize {
        return @intCast(k >> succ_bits);
    }
};

/// A state of the next frontier with its key, to sort a keyed level's states.
pub const KeyedState = struct {
    key: u64,
    bytes: []const u8,
    fp: u64 = 0,

    pub fn lessThan(_: void, a: KeyedState, b: KeyedState) bool {
        return a.key < b.key;
    }
};

/// Writes part `part` of `parts` of the merge of `lists` (each sorted by
/// key) into `out`, which has room for all their states: the states whose key
/// has a frontier index in the part's share of `0..n`, in key order. The
/// parts together give the order one worker finds the states in.
pub fn mergePart(lists: []const []const KeyedState, n: usize, part: usize, parts: usize, out: [][]const u8, out_fps: []u64) !void {
    const Head = struct {
        key: u64,
        list: u32,
        fn order(_: void, x: @This(), y: @This()) std.math.Order {
            return std.math.order(x.key, y.key);
        }
    };
    const lo = Key.of(n * part / parts, 0);
    const hi = if (part + 1 == parts) Key.none else Key.of(n * (part + 1) / parts, 0);
    const a = std.heap.smp_allocator;
    const segs = try a.alloc([]const KeyedState, lists.len);
    defer a.free(segs);
    var at: usize = 0;
    var heap = std.PriorityQueue(Head, void, Head.order).initContext({});
    defer heap.deinit(a);
    for (lists, segs, 0..) |l, *seg, i| {
        const b = lowerBound(l, lo);
        seg.* = l[b..lowerBound(l, hi)];
        at += b;
        if (seg.len > 0) try heap.push(a, .{ .key = seg.*[0].key, .list = @intCast(i) });
    }
    while (heap.pop()) |h| {
        const seg = &segs[h.list];
        out[at] = seg.*[0].bytes;
        if (out_fps.len > 0) out_fps[at] = seg.*[0].fp;
        at += 1;
        seg.* = seg.*[1..];
        if (seg.len > 0) try heap.push(a, .{ .key = seg.*[0].key, .list = h.list });
    }
}

/// The first state of `l` (sorted by key) whose key is at least `key`.
fn lowerBound(l: []const KeyedState, key: u64) usize {
    var lo: usize = 0;
    var hi = l.len;
    while (lo < hi) {
        const m = lo + (hi - lo) / 2;
        if (l[m].key < key) lo = m + 1 else hi = m;
    }
    return lo;
}

/// How a level ended: the smallest key of an error, and the key of the last
/// successor that one worker generates before it stops.
pub const Won = struct {
    key: u64 = Key.none,
    cut: u64 = Key.none,

    /// The successors one worker generates in the level (`gen_at`: of each
    /// state, when expanded as far as it goes).
    pub fn generated(won: Won, gen_at: []const u32) u64 {
        const last = Key.index(won.key);
        var n: u64 = @min(gen_at[last], (won.cut & Key.max_succ) + 1);
        for (gen_at[0..last]) |g| n += g;
        return n;
    }
};

/// The workers of a keyed level meet here between the steps that end it.
pub const Barrier = struct {
    count: std.atomic.Value(u32) = .init(0),
    gen: std.atomic.Value(u32) = .init(0),

    /// Spins a little, then sleeps: a worker that is descheduled (more
    /// workers than free cores) is not kept waiting by the others' spinning.
    pub fn wait(b: *Barrier, io: std.Io, n: usize) void {
        const g = b.gen.load(.acquire);
        if (b.count.fetchAdd(1, .acq_rel) + 1 == n) {
            b.count.store(0, .monotonic);
            b.gen.store(g +% 1, .release);
            io.futexWake(u32, &b.gen.raw, std.math.maxInt(u32));
            return;
        }
        var spins: u32 = 0;
        while (b.gen.load(.acquire) == g) : (spins +%= 1) {
            if (spins < 1024) std.atomic.spinLoopHint() else io.futexWaitUncancelable(u32, &b.gen.raw, g);
        }
    }
};

/// Open-addressing table of fingerprints plus a parallel array of parent
/// fingerprints (0 for initial states). The parent is written right after the
/// CAS that claims the slot and only read once the search threads are joined;
/// keeping it apart keeps the hot probing loop as dense as without parents.
///
/// While several workers expand a level (`keyed`), the parent slot of a state
/// that level found holds its key + 1 instead, `fresh` marks those slots, and
/// the workers turn the keys into parents (`fixLevel`) once every key is read.
pub const Visited = struct {
    pub const num_shards = 256;
    pub const shard_shift = 56;

    pub const compact_min_shift: u6 = 12; // >= 4096 buckets/shard (40,960 slots) -> 8 + 12 = 20 implicit bits, 44-bit rem + 4-bit disp in 6 bytes

    /// 64-byte cache-line associative bucket holding 10 exact quotiented 48-bit
    /// fingerprint slots + 4-byte atomic header (len, lock, overflowed).
    /// Lock-free reads for already-seen states; per-bucket 1-bit lock on insert.
    pub const CompactBucket = extern struct {
        hdr: u32 align(64) = 0,
        entries: [10][6]u8 = @splat(.{ 0, 0, 0, 0, 0, 0 }),

        pub const cap = 10;
        const len_mask: u32 = 0xF;
        const lock_bit: u32 = 1 << 4;
        const ovf_bit: u32 = 1 << 5;

        comptime {
            if (@sizeOf(@This()) != 64) @compileError("CompactBucket must be 64 bytes");
        }
    };

    /// Single-writer 64-byte cache-line SIMD bucket holding 10 exact quotiented
    /// 40-bit fingerprint slots + 10 SwissTable 7-bit tags (0 = empty, 0x80|h2 = occupied).
    /// Probes all 10 slots with one 16-byte `@Vector(16, u8)` comparison, zero atomics,
    /// and lossless 64-bit fingerprint reconstruction on shard growth.
    pub const SimdBucket = extern struct {
        tags: [10]u8 align(64) = @splat(0),
        len: u8 = 0,
        ovf: u8 = 0,
        _pad: [2]u8 = .{ 0, 0 },
        entries: [10][5]u8 = @splat(.{ 0, 0, 0, 0, 0 }),

        pub const cap = 10;

        comptime {
            if (@sizeOf(@This()) != 64) @compileError("SimdBucket must be 64 bytes");
        }
    };

    pub const Shard = struct {
        /// Cache line 0 (64B): read-only between resizes so shared-mode readers never suffer RFO stalls.
        pub const Ro = struct {
            slots: []u64 align(64) = &.{},
            /// Backing pointer for quotiented 64-byte buckets:
            /// `[*]SimdBucket` when `Visited.single_writer`, `[*]CompactBucket` otherwise.
            bucket_ptr: ?*anyopaque = null,
            bucket_len: usize = 0,
            limit: usize = 0,
            parents: []u64 = &.{},
            shift: u6 = 0,
        };
        /// Cache line 1 (64B): mutable per-insert count, overflow list, lock, and keyed fresh bits.
        pub const Rw = struct {
            count: std.atomic.Value(usize) align(64) = .init(0),
            overflow: std.ArrayList(u64) = .empty,
            fresh: []u64 = &.{},
            lock: std.atomic.Value(bool) = .init(false),
        };

        ro: Ro = .{},
        rw: Rw = .{},

        comptime {
            if (@sizeOf(Ro) != 64) @compileError("Visited.Shard.Ro must be 64 bytes");
            if (@sizeOf(Rw) != 64) @compileError("Visited.Shard.Rw must be 64 bytes");
            if (@sizeOf(@This()) != 128) @compileError("Visited.Shard must be 128 bytes");
        }

        pub inline fn compactBuckets(sd: *const Shard) []CompactBucket {
            if (sd.ro.bucket_len == 0) return &.{};
            const ptr: [*]CompactBucket = @ptrCast(@alignCast(sd.ro.bucket_ptr.?));
            return ptr[0..sd.ro.bucket_len];
        }

        pub inline fn simdBuckets(sd: *const Shard) []SimdBucket {
            if (sd.ro.bucket_len == 0) return &.{};
            const ptr: [*]SimdBucket = @ptrCast(@alignCast(sd.ro.bucket_ptr.?));
            return ptr[0..sd.ro.bucket_len];
        }

        pub inline fn capacity(sd: *const Shard) usize {
            return if (sd.ro.bucket_len > 0) sd.ro.bucket_len * CompactBucket.cap else sd.ro.slots.len;
        }
    };

    shards: [num_shards]Shard align(64) = @splat(.{}),
    keep_parents: bool = true,
    single_writer: bool = false,
    is_keyed: bool = false,
    max_mem_bytes: u64 = 0,
    count: std.atomic.Value(usize) = .init(0),

    inline fn shardLimit(n: usize) usize {
        const eighty = (n * 4) / 5;
        const safe = if (n > 1024) n - 1024 else n / 2;
        return @min(eighty, safe);
    }

    inline fn compactLimit(nbuckets: usize) usize {
        const total = nbuckets * CompactBucket.cap;
        const load88 = (total * 88) / 100;
        return @min(load88, total - 1024);
    }

    pub inline fn shardIdx(fp: u64) usize {
        return @intCast(fp >> shard_shift);
    }

    /// Exclusive owner worker index for shard `si` in partitioned-owner BFS (`threads <= 256`).
    pub inline fn shardOwner(si: usize, threads: usize) usize {
        return (si * threads) >> 8;
    }

    pub inline fn shardOf(v: *Visited, fp0: u64) *Shard {
        return &v.shards[shardIdx(normFp(fp0))];
    }

    pub fn init(n: usize) !Visited {
        return initOpts(n, true);
    }

    pub fn initOpts(n: usize, keep_parents: bool) !Visited {
        return initMode(n, keep_parents, false);
    }

    pub fn initMode(n: usize, keep_parents: bool, single_writer: bool) !Visited {
        const pa = std.heap.page_allocator;
        const want_per = @max(@as(usize, 256), (n + num_shards - 1) / num_shards);
        const per = std.math.ceilPowerOfTwoAssert(usize, want_per);
        var v = Visited{ .keep_parents = keep_parents, .single_writer = single_writer };
        errdefer v.deinit();
        const lim = shardLimit(per);
        const sh: u6 = @intCast(@ctz(per));
        const use_compact = !keep_parents and per >= (@as(usize, 1) << compact_min_shift) * CompactBucket.cap;
        const nbuckets = if (use_compact) std.math.ceilPowerOfTwoAssert(usize, (per + CompactBucket.cap - 1) / CompactBucket.cap) else 0;
        const bsh: u6 = if (use_compact) @intCast(@ctz(nbuckets)) else sh;
        for (&v.shards) |*sd| {
            if (use_compact) {
                if (single_writer) {
                    const bs = try pa.alloc(SimdBucket, nbuckets);
                    @memset(bs, .{});
                    sd.* = .{ .ro = .{ .bucket_ptr = @ptrCast(bs.ptr), .bucket_len = nbuckets, .limit = compactLimit(nbuckets), .shift = bsh } };
                } else {
                    const bs = try pa.alloc(CompactBucket, nbuckets);
                    @memset(bs, .{});
                    sd.* = .{ .ro = .{ .bucket_ptr = @ptrCast(bs.ptr), .bucket_len = nbuckets, .limit = compactLimit(nbuckets), .shift = bsh } };
                }
            } else {
                const s = try pa.alloc(u64, per);
                @memset(s, 0);
                const p: []u64 = if (keep_parents) blk: {
                    const buf = try pa.alloc(u64, per);
                    @memset(buf, 0);
                    break :blk buf;
                } else &.{};
                sd.* = .{ .ro = .{ .slots = s, .parents = p, .limit = lim, .shift = sh } };
            }
        }
        return v;
    }

    pub fn deinit(v: *Visited) void {
        const pa = std.heap.page_allocator;
        for (&v.shards) |*sd| {
            if (sd.ro.slots.len > 0) pa.free(sd.ro.slots);
            if (sd.ro.bucket_len > 0) {
                if (v.single_writer) pa.free(sd.simdBuckets()) else pa.free(sd.compactBuckets());
            }
            sd.rw.overflow.deinit(pa);
            if (sd.ro.parents.len > 0) pa.free(sd.ro.parents);
            if (sd.rw.fresh.len > 0) pa.free(sd.rw.fresh);
            sd.* = .{};
        }
        v.count.store(0, .monotonic);
    }

    pub fn totalSlots(v: *const Visited) usize {
        var tot: usize = 0;
        for (&v.shards) |*sd| tot += sd.capacity();
        return tot;
    }

    pub fn totalBytes(v: *const Visited) usize {
        var tot: usize = 0;
        for (&v.shards) |*sd| {
            tot += sd.ro.slots.len * @sizeOf(u64);
            tot += sd.ro.bucket_len * @sizeOf(CompactBucket);
            tot += sd.rw.overflow.capacity * @sizeOf(u64);
            tot += sd.ro.parents.len * @sizeOf(u64);
            tot += sd.rw.fresh.len * @sizeOf(u64);
        }
        return tot;
    }

    pub fn shardViews(v: *const Visited, out: *[num_shards]G.ShardSlice) []const G.ShardSlice {
        for (&v.shards, out) |*sd, *dst| {
            dst.* = .{ .slots = sd.ro.slots, .parents = sd.ro.parents };
        }
        return out;
    }

    /// Keep the keyed order (several workers): allocates `fresh` per shard.
    pub fn keyed(v: *Visited) !void {
        if (v.is_keyed) return;
        const pa = std.heap.page_allocator;
        for (&v.shards) |*sd| {
            if (sd.rw.fresh.len > 0) continue;
            sd.rw.fresh = try pa.alloc(u64, sd.ro.slots.len / 64);
            @memset(sd.rw.fresh, 0);
        }
        v.is_keyed = true;
    }

    pub inline fn needsGrow(v: *const Visited, fp0: u64, slack: usize) bool {
        const sd = &v.shards[shardIdx(normFp(fp0))];
        return sd.rw.count.load(.monotonic) + slack >= sd.ro.limit;
    }

    /// TRUE if fp was not there before. `parent` is normalised (or 0).
    pub fn insert(v: *Visited, fp0: u64, parent: u64) bool {
        if (!v.insertNoCount(fp0, parent)) return false;
        _ = v.count.fetchAdd(1, .monotonic);
        return true;
    }

    /// Lock-free insert without touching the global `count` cache line; caller
    /// batches global count updates once per chunk/batch to avoid multi-core RFO contention.
    pub fn insertNoCount(v: *Visited, fp0: u64, parent: u64) bool {
        const fp = normFp(fp0);
        const sd = &v.shards[shardIdx(fp)];
        if (sd.ro.bucket_len > 0) return insertCompactBucket(sd, fp);
        const mask = sd.ro.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = @atomicLoad(u64, &sd.ro.slots[i], .monotonic);
            if (cur == fp) return false;
            if (cur == 0) {
                if (@cmpxchgStrong(u64, &sd.ro.slots[i], 0, fp, .monotonic, .monotonic)) |actual| {
                    if (actual == fp) return false;
                } else {
                    if (sd.ro.parents.len > 0) sd.ro.parents[i] = parent;
                    _ = sd.rw.count.fetchAdd(1, .monotonic);
                    return true;
                }
            }
            i = (i + 1) & mask;
        }
    }

    /// Exact 64-bit quotiented insertion into 64-byte cache-line buckets.
    /// Already-seen fingerprints complete 100% lock-free with zero atomic writes.
    fn insertCompactBucket(sd: *Shard, fp: u64) bool {
        const sh = sd.ro.shift;
        const rem_bits: u6 = @intCast(56 - @as(u7, sh));
        const disp_bits: u6 = @intCast(@as(u7, sh) - 8);
        const max_disp: usize = (@as(usize, 1) << disp_bits) - 2;
        const rem_mask: u64 = (@as(u64, 1) << rem_bits) - 1;
        const rem: u48 = @intCast((fp >> sh) & rem_mask);
        const buckets = sd.compactBuckets();
        const mask = buckets.len - 1;
        var bi: usize = @intCast(fp & mask);
        var disp: usize = 0;
        while (disp <= max_disp) : ({
            disp += 1;
            bi = (bi + 1) & mask;
        }) {
            const want: u48 = (@as(u48, @intCast(disp + 1)) << rem_bits) | rem;
            const b = &buckets[bi];
            // 1. Lock-free fast-path scan of immutable published entries [0..n0]
            const h0 = @atomicLoad(u32, &b.hdr, .acquire);
            const n0: usize = h0 & CompactBucket.len_mask;
            for (0..n0) |k| {
                if (std.mem.readInt(u48, &b.entries[k], .little) == want) return false;
            }
            if (n0 == CompactBucket.cap and (h0 & CompactBucket.ovf_bit) != 0) continue;

            // 2. Acquire per-bucket 1-bit lock (same cache line) to insert or mark overflow
            var h = h0 & ~CompactBucket.lock_bit;
            while (true) {
                if (@cmpxchgWeak(u32, &b.hdr, h, h | CompactBucket.lock_bit, .acquire, .monotonic)) |actual| {
                    if ((actual & CompactBucket.lock_bit) != 0) {
                        std.atomic.spinLoopHint();
                        h = @atomicLoad(u32, &b.hdr, .monotonic) & ~CompactBucket.lock_bit;
                    } else {
                        h = actual;
                    }
                } else break;
            }
            const cur_n: usize = h & CompactBucket.len_mask;
            for (n0..cur_n) |k| {
                if (std.mem.readInt(u48, &b.entries[k], .little) == want) {
                    @atomicStore(u32, &b.hdr, h, .release);
                    return false;
                }
            }
            if (cur_n < CompactBucket.cap) {
                std.mem.writeInt(u48, &b.entries[cur_n], want, .little);
                @atomicStore(u32, &b.hdr, h + 1, .release);
                _ = sd.rw.count.fetchAdd(1, .monotonic);
                return true;
            }
            @atomicStore(u32, &b.hdr, h | CompactBucket.ovf_bit, .release);
        }
        while (sd.rw.lock.swap(true, .acquire)) std.atomic.spinLoopHint();
        defer sd.rw.lock.store(false, .release);
        for (sd.rw.overflow.items) |x| if (x == fp) return false;
        sd.rw.overflow.append(std.heap.page_allocator, fp) catch @panic("out of memory in Visited overflow");
        _ = sd.rw.count.fetchAdd(1, .monotonic);
        return true;
    }

    fn insertCompactBucketUnlocked(buckets: []CompactBucket, overflow: *std.ArrayList(u64), sh: u6, fp: u64) !void {
        const rem_bits: u6 = @intCast(56 - @as(u7, sh));
        const disp_bits: u6 = @intCast(@as(u7, sh) - 8);
        const max_disp: usize = (@as(usize, 1) << disp_bits) - 2;
        const rem_mask: u64 = (@as(u64, 1) << rem_bits) - 1;
        const rem: u48 = @intCast((fp >> sh) & rem_mask);
        const mask = buckets.len - 1;
        var bi: usize = @intCast(fp & mask);
        var disp: usize = 0;
        while (disp <= max_disp) : ({
            disp += 1;
            bi = (bi + 1) & mask;
        }) {
            const b = &buckets[bi];
            const n: usize = b.hdr & CompactBucket.len_mask;
            if (n < CompactBucket.cap) {
                const want: u48 = (@as(u48, @intCast(disp + 1)) << rem_bits) | rem;
                std.mem.writeInt(u48, &b.entries[n], want, .little);
                b.hdr += 1;
                return;
            }
            b.hdr |= CompactBucket.ovf_bit;
        }
        try overflow.append(std.heap.page_allocator, fp);
    }

    pub inline fn prefetchOwned(v: *const Visited, fp0: u64) void {
        const fp = normFp(fp0);
        const sd = &v.shards[shardIdx(fp)];
        if (sd.ro.bucket_len > 0) {
            const bi: usize = @intCast(fp & (sd.ro.bucket_len - 1));
            @prefetch(&sd.simdBuckets()[bi], .{ .rw = .read, .locality = 1, .cache = .data });
        } else {
            const slot: usize = @intCast(fp & (sd.ro.slots.len - 1));
            @prefetch(&sd.ro.slots[slot], .{ .rw = .read, .locality = 1, .cache = .data });
        }
    }

    /// Single-writer non-atomic insert on a shard exclusively owned by the caller.
    /// Locally grows the owned shard when full — zero atomic CAS, zero global resize pauses.
    pub inline fn insertOwned(v: *Visited, fp0: u64) !bool {
        const fp = normFp(fp0);
        const si = shardIdx(fp);
        const sd = &v.shards[si];
        if (sd.rw.count.raw + 1 >= sd.ro.limit) {
            @branchHint(.cold);
            try v.growShard(si);
        }
        return insertOwnedFast(sd, fp);
    }

    /// insertOwned in a table that keeps parents: `parent` is normalised, or 0.
    pub fn insertOwnedFrom(v: *Visited, fp0: u64, parent: u64) !bool {
        const fp = normFp(fp0);
        const si = shardIdx(fp);
        const sd = &v.shards[si];
        if (sd.rw.count.raw + 1 >= sd.ro.limit) try v.growShard(si);
        const mask = sd.ro.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (sd.ro.slots[i] != 0) : (i = (i + 1) & mask) if (sd.ro.slots[i] == fp) return false;
        sd.ro.slots[i] = fp;
        sd.ro.parents[i] = parent;
        sd.rw.count.raw += 1;
        return true;
    }

    inline fn insertOwnedFast(sd: *Shard, fp: u64) bool {
        if (sd.ro.bucket_len > 0) return insertSimdBucket(sd, fp);
        const mask = sd.ro.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = sd.ro.slots[i];
            if (cur == fp) return false;
            if (cur == 0) {
                sd.ro.slots[i] = fp;
                sd.rw.count.raw += 1;
                return true;
            }
            i = (i + 1) & mask;
        }
    }

    inline fn eqlU40(entry: *const [5]u8, lo32: u32, hi8: u8) bool {
        return std.mem.readInt(u32, entry[0..4], .little) == lo32 and entry[4] == hi8;
    }

    inline fn writeU40(entry: *[5]u8, want: u40) void {
        std.mem.writeInt(u32, entry[0..4], @truncate(want), .little);
        entry[4] = @intCast(want >> 32);
    }

    /// Single-writer 10-way SIMD SwissTable probe + insert on a 64-byte cache-line bucket.
    /// Exact 64-bit fingerprints: 8-bit shard (implicit) + 7-bit tag (in `tags`) +
    /// (49 - sh)-bit remainder + (sh - 9)-bit displacement (in 40-bit `entries`) + sh-bit home index.
    fn insertSimdBucket(sd: *Shard, fp: u64) bool {
        const sh = sd.ro.shift;
        const rem_bits: u6 = @intCast(49 - @as(u7, sh));
        const disp_bits: u6 = @intCast(@as(u7, sh) - 9);
        const max_disp: usize = (@as(usize, 1) << disp_bits) - 1;
        const rem_mask: u64 = (@as(u64, 1) << rem_bits) - 1;
        const tag: u8 = 0x80 | @as(u8, @intCast((fp >> 49) & 0x7F));
        const rem: u40 = @intCast((fp >> sh) & rem_mask);
        const buckets = sd.simdBuckets();
        const mask = buckets.len - 1;
        const needle: @Vector(16, u8) = @splat(tag);
        var bi: usize = @intCast(fp & mask);
        var disp: usize = 0;
        while (disp <= max_disp) : ({
            disp += 1;
            bi = (bi + 1) & mask;
        }) {
            const b = &buckets[bi];
            const want: u40 = (@as(u40, @intCast(disp)) << rem_bits) | rem;
            const lo32: u32 = @truncate(want);
            const hi8: u8 = @intCast(want >> 32);
            const vec: @Vector(16, u8) = @as(*const [16]u8, @ptrCast(&b.tags)).*;
            var hits: u16 = @as(u16, @bitCast(vec == needle)) & 0x03FF;
            while (hits != 0) : (hits &= hits - 1) {
                const k: usize = @ctz(hits);
                if (eqlU40(&b.entries[k], lo32, hi8)) return false;
            }
            const n: usize = b.len;
            if (n < SimdBucket.cap) {
                b.tags[n] = tag;
                writeU40(&b.entries[n], want);
                b.len = @intCast(n + 1);
                sd.rw.count.raw += 1;
                return true;
            }
            if (b.ovf == 0) b.ovf = 1;
        }
        for (sd.rw.overflow.items) |x| if (x == fp) return false;
        sd.rw.overflow.append(std.heap.page_allocator, fp) catch @panic("out of memory in Visited overflow");
        sd.rw.count.raw += 1;
        return true;
    }

    fn insertSimdBucketUnlocked(buckets: []SimdBucket, overflow: *std.ArrayList(u64), sh: u6, fp: u64) !void {
        const rem_bits: u6 = @intCast(49 - @as(u7, sh));
        const disp_bits: u6 = @intCast(@as(u7, sh) - 9);
        const max_disp: usize = (@as(usize, 1) << disp_bits) - 1;
        const rem_mask: u64 = (@as(u64, 1) << rem_bits) - 1;
        const tag: u8 = 0x80 | @as(u8, @intCast((fp >> 49) & 0x7F));
        const rem: u40 = @intCast((fp >> sh) & rem_mask);
        const mask = buckets.len - 1;
        var bi: usize = @intCast(fp & mask);
        var disp: usize = 0;
        while (disp <= max_disp) : ({
            disp += 1;
            bi = (bi + 1) & mask;
        }) {
            const b = &buckets[bi];
            const n: usize = b.len;
            if (n < SimdBucket.cap) {
                const want: u40 = (@as(u40, @intCast(disp)) << rem_bits) | rem;
                b.tags[n] = tag;
                writeU40(&b.entries[n], want);
                b.len = @intCast(n + 1);
                return;
            }
            b.ovf = 1;
        }
        try overflow.append(std.heap.page_allocator, fp);
    }

    pub fn contains(v: *const Visited, fp0: u64) bool {
        const fp = normFp(fp0);
        const sd = &v.shards[shardIdx(fp)];
        if (sd.ro.bucket_len > 0 and v.single_writer) {
            const sh = sd.ro.shift;
            const rem_bits: u6 = @intCast(49 - @as(u7, sh));
            const disp_bits: u6 = @intCast(@as(u7, sh) - 9);
            const max_disp: usize = (@as(usize, 1) << disp_bits) - 1;
            const rem_mask: u64 = (@as(u64, 1) << rem_bits) - 1;
            const tag: u8 = 0x80 | @as(u8, @intCast((fp >> 49) & 0x7F));
            const rem: u40 = @intCast((fp >> sh) & rem_mask);
            const buckets = sd.simdBuckets();
            const mask = buckets.len - 1;
            const needle: @Vector(16, u8) = @splat(tag);
            var bi: usize = @intCast(fp & mask);
            var disp: usize = 0;
            while (disp <= max_disp) : ({
                disp += 1;
                bi = (bi + 1) & mask;
            }) {
                const b = &buckets[bi];
                const want: u40 = (@as(u40, @intCast(disp)) << rem_bits) | rem;
                const lo32: u32 = @truncate(want);
                const hi8: u8 = @intCast(want >> 32);
                const vec: @Vector(16, u8) = @as(*const [16]u8, @ptrCast(&b.tags)).*;
                var hits: u16 = @as(u16, @bitCast(vec == needle)) & 0x03FF;
                while (hits != 0) : (hits &= hits - 1) {
                    const k: usize = @ctz(hits);
                    if (eqlU40(&b.entries[k], lo32, hi8)) return true;
                }
                if (b.len < SimdBucket.cap or b.ovf == 0) return false;
            }
            for (sd.rw.overflow.items) |x| if (x == fp) return true;
            return false;
        }
        if (sd.ro.bucket_len > 0) {
            const sh = sd.ro.shift;
            const rem_bits: u6 = @intCast(56 - @as(u7, sh));
            const disp_bits: u6 = @intCast(@as(u7, sh) - 8);
            const max_disp: usize = (@as(usize, 1) << disp_bits) - 2;
            const rem_mask: u64 = (@as(u64, 1) << rem_bits) - 1;
            const rem: u48 = @intCast((fp >> sh) & rem_mask);
            const buckets = sd.compactBuckets();
            const mask = buckets.len - 1;
            var bi: usize = @intCast(fp & mask);
            var disp: usize = 0;
            while (disp <= max_disp) : ({
                disp += 1;
                bi = (bi + 1) & mask;
            }) {
                const want: u48 = (@as(u48, @intCast(disp + 1)) << rem_bits) | rem;
                const b = &buckets[bi];
                const h = b.hdr;
                const n: usize = h & CompactBucket.len_mask;
                for (0..n) |k| {
                    if (std.mem.readInt(u48, &b.entries[k], .little) == want) return true;
                }
                if (n < CompactBucket.cap or (h & CompactBucket.ovf_bit) == 0) return false;
            }
            for (sd.rw.overflow.items) |x| if (x == fp) return true;
            return false;
        }
        return slotOf(sd, fp) != null;
    }

    inline fn isFresh(sd: *const Shard, i: usize) bool {
        return @atomicLoad(u64, &sd.rw.fresh[i / 64], .acquire) & (@as(u64, 1) << @intCast(i % 64)) != 0;
    }

    /// What insertKeyed found: a state of an earlier level, or of this one
    /// with a smaller key; a new one; or one of this level that had a larger key.
    pub const Found = enum { old, new, lowered };

    /// insert for a keyed level. A state this level found already keeps the
    /// smaller key.
    pub fn insertKeyed(v: *Visited, fp0: u64, key: u64) Found {
        const fp = normFp(fp0);
        const sd = &v.shards[shardIdx(fp)];
        const mask = sd.ro.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = @atomicLoad(u64, &sd.ro.slots[i], .acquire);
            if (cur == fp) return if (lowerKey(sd, i, key)) .lowered else .old;
            if (cur == 0) {
                // Marked before the CAS: whoever fills an empty slot now, it is
                // a state of this level, and a thread that sees the fingerprint
                // (acquire) sees the mark.
                _ = @atomicRmw(u64, &sd.rw.fresh[i / 64], .Or, @as(u64, 1) << @intCast(i % 64), .release);
                if (@cmpxchgStrong(u64, &sd.ro.slots[i], 0, fp, .acq_rel, .acquire)) |actual| {
                    if (actual == fp) return if (lowerKey(sd, i, key)) .lowered else .old;
                } else {
                    // nobody lowers it before it is non-zero (lowerKey waits)
                    @atomicStore(u64, &sd.ro.parents[i], key + 1, .release);
                    _ = sd.rw.count.fetchAdd(1, .monotonic);
                    _ = v.count.fetchAdd(1, .monotonic);
                    return .new;
                }
            }
            i = (i + 1) & mask;
        }
    }

    /// The parent slot of a state this level found keeps the smallest key:
    /// TRUE if that is now `key`.
    fn lowerKey(sd: *Shard, i: usize, key: u64) bool {
        if (!isFresh(sd, i)) return false; // found in an earlier level
        const k1 = key + 1;
        // the thread that claimed the slot writes its key right after the CAS
        var q = @atomicLoad(u64, &sd.ro.parents[i], .acquire);
        while (q == 0) : (q = @atomicLoad(u64, &sd.ro.parents[i], .acquire)) std.atomic.spinLoopHint();
        while (k1 < q) q = @cmpxchgWeak(u64, &sd.ro.parents[i], q, k1, .acq_rel, .acquire) orelse return true;
        return false;
    }

    fn slotOf(sd: *const Shard, fp: u64) ?usize {
        const mask = sd.ro.slots.len - 1;
        var i: usize = @intCast(fp & mask);
        while (true) {
            const cur = sd.ro.slots[i];
            if (cur == fp) return i;
            if (cur == 0) return null;
            i = (i + 1) & mask;
        }
    }

    /// The key of a state the level being expanded found (before fixLevel);
    /// Key.none if it is not one.
    pub fn keyOf(v: *const Visited, fp0: u64) u64 {
        const fp = normFp(fp0);
        const sd = &v.shards[shardIdx(fp)];
        const i = slotOf(sd, fp) orelse return Key.none;
        if (sd.rw.fresh.len == 0 or !isFresh(sd, i)) return Key.none;
        return sd.ro.parents[i] - 1;
    }

    /// After a keyed level, every key read: the parent of each state it found
    /// is the frontier state its key names (`level_fps[index]`). Part `part`
    /// of `parts`, so that the workers share it.
    pub fn fixLevel(v: *Visited, level_fps: []const u64, part: usize, parts: usize) void {
        const from = num_shards * part / parts;
        const to = num_shards * (part + 1) / parts;
        for (v.shards[from..to]) |*sd| {
            for (sd.rw.fresh, 0..) |*word, wi| {
                var bits = word.*;
                while (bits != 0) : (bits &= bits - 1) {
                    const i = wi * 64 + @ctz(bits);
                    sd.ro.parents[i] = level_fps[Key.index(sd.ro.parents[i] - 1)];
                }
                word.* = 0;
            }
        }
    }

    /// The parent fingerprint of a stored state (0: initial), null if absent.
    pub fn parentOf(v: *const Visited, fp0: u64) ?u64 {
        if (!v.keep_parents) return null;
        const fp = normFp(fp0);
        const sd = &v.shards[shardIdx(fp)];
        if (sd.ro.parents.len == 0) return null;
        const i = slotOf(sd, fp) orelse return null;
        return sd.ro.parents[i];
    }

    /// Doubles a single shard and immediately frees its old backing memory,
    /// keeping peak resize memory overhead to 1/256th of the table.
    fn growShard(v: *Visited, si: usize) !void {
        const pa = std.heap.page_allocator;
        const sd = &v.shards[si];
        if (v.single_writer and !v.keep_parents and (sd.ro.bucket_len > 0 or sd.ro.slots.len >= 16384)) {
            const new_nbuckets: usize = if (sd.ro.bucket_len > 0) sd.ro.bucket_len * 2 else (@as(usize, 1) << compact_min_shift);
            if (v.max_mem_bytes > 0 and overMaxMem(v.max_mem_bytes, new_nbuckets * @sizeOf(SimdBucket))) return error.MaxMemExceeded;
            const new_sh: u6 = @intCast(@ctz(new_nbuckets));
            const new_bs = try pa.alloc(SimdBucket, new_nbuckets);
            errdefer pa.free(new_bs);
            @memset(new_bs, .{});
            var new_ov: std.ArrayList(u64) = .empty;
            errdefer new_ov.deinit(pa);
            if (sd.ro.bucket_len > 0) {
                const old_bs = sd.simdBuckets();
                const old_sh = sd.ro.shift;
                const old_rem_bits: u6 = @intCast(49 - @as(u7, old_sh));
                const old_rem_mask: u64 = (@as(u64, 1) << old_rem_bits) - 1;
                const old_mask = old_bs.len - 1;
                const si_hi: u64 = @as(u64, @intCast(si)) << shard_shift;
                for (old_bs, 0..) |*b, bi| {
                    const n: usize = b.len;
                    for (0..n) |k| {
                        const h2: u64 = @as(u64, b.tags[k] & 0x7F);
                        const cur: u40 = std.mem.readInt(u40, &b.entries[k], .little);
                        const disp: usize = @intCast(cur >> old_rem_bits);
                        const rem: u64 = @as(u64, cur) & old_rem_mask;
                        const home: usize = (bi -% disp) & old_mask;
                        const fp: u64 = si_hi | (h2 << 49) | (rem << old_sh) | @as(u64, @intCast(home));
                        try insertSimdBucketUnlocked(new_bs, &new_ov, new_sh, fp);
                    }
                }
                for (sd.rw.overflow.items) |fp| {
                    try insertSimdBucketUnlocked(new_bs, &new_ov, new_sh, fp);
                }
                pa.free(old_bs);
                sd.rw.overflow.deinit(pa);
            } else {
                const old = sd.ro.slots;
                for (old) |fp| if (fp != 0) {
                    try insertSimdBucketUnlocked(new_bs, &new_ov, new_sh, fp);
                };
                pa.free(old);
                sd.ro.slots = &.{};
            }
            sd.ro.bucket_ptr = @ptrCast(new_bs.ptr);
            sd.ro.bucket_len = new_nbuckets;
            sd.rw.overflow = new_ov;
            sd.ro.shift = new_sh;
            sd.ro.limit = compactLimit(new_nbuckets);
            return;
        }
        if (!v.keep_parents and (sd.ro.bucket_len > 0 or sd.ro.slots.len >= 16384)) {
            const new_nbuckets: usize = if (sd.ro.bucket_len > 0) sd.ro.bucket_len * 2 else (@as(usize, 1) << compact_min_shift);
            if (v.max_mem_bytes > 0 and overMaxMem(v.max_mem_bytes, new_nbuckets * @sizeOf(CompactBucket))) return error.MaxMemExceeded;
            const new_sh: u6 = @intCast(@ctz(new_nbuckets));
            const new_bs = try pa.alloc(CompactBucket, new_nbuckets);
            errdefer pa.free(new_bs);
            @memset(new_bs, .{});
            var new_ov: std.ArrayList(u64) = .empty;
            errdefer new_ov.deinit(pa);
            if (sd.ro.bucket_len > 0) {
                const old_bs = sd.compactBuckets();
                const old_sh = sd.ro.shift;
                const old_rem_bits: u6 = @intCast(56 - @as(u7, old_sh));
                const old_rem_mask: u64 = (@as(u64, 1) << old_rem_bits) - 1;
                const old_mask = old_bs.len - 1;
                const si_hi: u64 = @as(u64, @intCast(si)) << shard_shift;
                for (old_bs, 0..) |*b, bi| {
                    const n: usize = b.hdr & CompactBucket.len_mask;
                    for (0..n) |k| {
                        const cur = std.mem.readInt(u48, &b.entries[k], .little);
                        const disp: usize = @as(usize, @intCast(cur >> old_rem_bits)) - 1;
                        const rem: u64 = @as(u64, cur) & old_rem_mask;
                        const home: usize = (bi -% disp) & old_mask;
                        const fp: u64 = si_hi | (rem << old_sh) | @as(u64, @intCast(home));
                        try insertCompactBucketUnlocked(new_bs, &new_ov, new_sh, fp);
                    }
                }
                for (sd.rw.overflow.items) |fp| {
                    try insertCompactBucketUnlocked(new_bs, &new_ov, new_sh, fp);
                }
                pa.free(old_bs);
                sd.rw.overflow.deinit(pa);
            } else {
                const old = sd.ro.slots;
                for (old) |fp| if (fp != 0) {
                    try insertCompactBucketUnlocked(new_bs, &new_ov, new_sh, fp);
                };
                pa.free(old);
                sd.ro.slots = &.{};
            }
            sd.ro.bucket_ptr = @ptrCast(new_bs.ptr);
            sd.ro.bucket_len = new_nbuckets;
            sd.rw.overflow = new_ov;
            sd.ro.shift = new_sh;
            sd.ro.limit = compactLimit(new_nbuckets);
            return;
        }
        const old_len = sd.ro.slots.len;
        const new_len = old_len * 2;
        if (v.max_mem_bytes > 0) {
            var need: usize = new_len * @sizeOf(u64);
            if (sd.ro.parents.len > 0) need +|= new_len * @sizeOf(u64);
            if (sd.rw.fresh.len > 0) need +|= (new_len / 64) * @sizeOf(u64);
            if (overMaxMem(v.max_mem_bytes, need)) return error.MaxMemExceeded;
        }
        const new_sh: u6 = @intCast(@ctz(new_len));
        const old = sd.ro.slots;
        const old_p = sd.ro.parents;
        const old_f = sd.rw.fresh;
        const new_slots = try pa.alloc(u64, new_len);
        errdefer pa.free(new_slots);
        @memset(new_slots, 0);
        const new_parents: []u64 = if (old_p.len > 0) blk: {
            const buf = try pa.alloc(u64, new_len);
            @memset(buf, 0);
            break :blk buf;
        } else &.{};
        errdefer if (new_parents.len > 0) pa.free(new_parents);
        const new_fresh: []u64 = if (old_f.len > 0) blk: {
            const buf = try pa.alloc(u64, new_len / 64);
            @memset(buf, 0);
            break :blk buf;
        } else &.{};
        const mask = new_len - 1;
        if (old_p.len > 0) {
            for (old, old_p, 0..) |fp, par, j| if (fp != 0) {
                var i: usize = @intCast(fp & mask);
                while (new_slots[i] != 0) i = (i + 1) & mask;
                new_slots[i] = fp;
                new_parents[i] = par;
                if (old_f.len > 0 and old_f[j / 64] & (@as(u64, 1) << @intCast(j % 64)) != 0)
                    new_fresh[i / 64] |= @as(u64, 1) << @intCast(i % 64);
            };
        } else {
            for (old) |fp| if (fp != 0) {
                var i: usize = @intCast(fp & mask);
                while (new_slots[i] != 0) i = (i + 1) & mask;
                new_slots[i] = fp;
            };
        }
        sd.ro.slots = new_slots;
        sd.ro.parents = new_parents;
        sd.rw.fresh = new_fresh;
        sd.ro.shift = new_sh;
        sd.ro.limit = shardLimit(new_len);
        pa.free(old);
        if (old_p.len > 0) pa.free(old_p);
        if (old_f.len > 0) pa.free(old_f);
    }

    /// Grows only shards that reached their load limit (or are within 2% of it),
    /// freeing each old shard immediately so resize spikes stay ~1/256th of total RAM.
    pub fn growOverloaded(v: *Visited, slack: usize) !void {
        for (&v.shards, 0..) |*sd, si| {
            while (true) {
                const c = if (v.single_writer) sd.rw.count.raw else sd.rw.count.load(.monotonic);
                const near = (sd.ro.limit * 49) / 50;
                if (c + slack < near) break;
                try v.growShard(si);
            }
        }
    }

    /// Ensures each shard has room for its share of `extra` additional entries
    /// without exceeding its 80% load limit. Grows shards one at a time.
    pub fn reserve(v: *Visited, extra: usize) !void {
        const per_extra = if (extra == 0) 0 else (extra + num_shards - 1) / num_shards;
        for (&v.shards, 0..) |*sd, si| {
            while (sd.rw.count.load(.monotonic) + per_extra >= sd.ro.limit) {
                try v.growShard(si);
            }
        }
    }

    /// Fingerprints from an initial state to `fp`, oldest first.
    pub fn path(v: *const Visited, a: std.mem.Allocator, fp: u64) ![]u64 {
        var rev: std.ArrayList(u64) = .empty;
        var cur = normFp(fp);
        const max_steps = v.count.load(.monotonic) + 1;
        while (true) {
            try rev.append(a, cur);
            const par = v.parentOf(cur) orelse return error.BrokenTrace;
            if (par == 0) break;
            cur = par;
            if (rev.items.len > max_steps) return error.BrokenTrace;
        }
        std.mem.reverse(u64, rev.items);
        return rev.items;
    }
};

/// Dense atomic bitmap visited set for compact state spaces (<= 2^28 states = 32 MiB).
/// Fits in L2/L3 cache with zero hashing, zero linear probing, and zero table resizes.
pub const DenseVisited = struct {
    words: []std.atomic.Value(u64) = &.{},
    count: std.atomic.Value(usize) = .init(0),

    pub fn init(space: usize) !DenseVisited {
        const nwords = (space + 63) / 64;
        const w = try std.heap.page_allocator.alloc(std.atomic.Value(u64), nwords);
        @memset(std.mem.sliceAsBytes(w), 0);
        return .{ .words = w };
    }

    pub fn deinit(d: *DenseVisited) void {
        if (d.words.len > 0) std.heap.page_allocator.free(d.words);
        d.words = &.{};
    }

    /// Read-only fast-path check avoids cache-line RFO invalidation on duplicate probes.
    pub inline fn testAndSet(d: *DenseVisited, key: usize) bool {
        const wi = key >> 6;
        const mask: u64 = @as(u64, 1) << @intCast(key & 63);
        if ((d.words[wi].load(.monotonic) & mask) != 0) return false;
        return (d.words[wi].fetchOr(mask, .monotonic) & mask) == 0;
    }

    /// Single-worker fast path: avoids locked atomic RMW instructions completely.
    pub inline fn testAndSetSingle(d: *DenseVisited, key: usize) bool {
        const wi = key >> 6;
        const mask: u64 = @as(u64, 1) << @intCast(key & 63);
        const cur = d.words[wi].raw;
        if ((cur & mask) != 0) return false;
        d.words[wi].raw = cur | mask;
        return true;
    }
};

const fp_seed: u64 = 0x5eed_7a1a;
const var_seed: u64 = 0x7a1a_5eed;

pub fn Search(comptime S: type) type {
    const fields = @typeInfo(S.State).@"struct";
    const nvars = fields.field_names.len;
    const pa = std.heap.page_allocator;
    const has_dense = comptime @hasDecl(S, "dense_space") and S.dense_space > 0 and S.dense_space <= (1 << 28) and !S.has_view and !S.has_live and isFixedState(S.State);
    const batch_cap: usize = 32;

    return struct {
        const Self = @This();
        const BatchItem = struct { fp: u64, st: S.State, parent_fp: u64, key: u64, changed: u64 };
        const DenseItem = struct { dk: usize, st: S.State, changed: u64 };
        const PartChangedT = if (!@hasDecl(S, "invariantChanged"))
            void
        else if (nvars <= 8)
            u8
        else if (nvars <= 16)
            u16
        else if (nvars <= 32)
            u32
        else
            u64;
        const PartMsg = struct { fp: u64, st: S.State, changed: PartChangedT };
        const part_block_cap: usize = if (isFixedState(S.State))
            (if (@sizeOf(PartMsg) <= 48) 64 else if (@sizeOf(PartMsg) <= 128) 32 else 16)
        else
            1;
        const part_slab_blocks: usize = 64;
        const PartBlock = struct {
            next: ?*PartBlock = null,
            len: usize = 0,
            items: [part_block_cap]PartMsg = undefined,
        };

        inline fn changedMask(comptime same: comptime_int) u64 {
            var m: u64 = 0;
            inline for (0..fields.field_names.len) |i| {
                if (((same >> i) & 1) == 0) {
                    m |= @as(u64, 1) << @intCast(@min(i, 63));
                }
            }
            return m;
        }

        inline fn checkInv(c: *Ctx, st: *const S.State, from_next: bool, changed: u64) anyerror!?[]const u8 {
            if (comptime @hasDecl(S, "invariantChanged")) {
                if (from_next) return S.invariantChanged(c, st, changed);
            }
            return S.invariant(c, st);
        }

        const Shared = struct {
            visited: *Visited,
            dense: ?*DenseVisited = null,
            use_dense: bool = false,
            use_fixed_shards: bool = false,
            use_partitioned: bool = false,
            can_batch: bool = false,
            frontier: []const []const u8 = &.{},
            fixed_shards: [][]const S.State = &.{},
            fixed_ends: []usize = &.{},
            fixed_total: usize = 0,
            cursor: std.atomic.Value(usize) = .init(0),
            stop: std.atomic.Value(bool) = .init(false),
            result: *Result(S),
            /// the cfg has a CONSTRAINT or ACTION_CONSTRAINT
            constrained: bool = false,
            /// the [][A]_v violation with the smallest key (see Key)
            act_lock: std.atomic.Value(bool) = .init(false),
            act_viol: ?struct { from: u64, to: u64, act: u32 } = null,
            act_key: u64 = Key.none,
            opts: RunOpts,
            bound_hit: std.atomic.Value(u8) = .init(0),
            last_mem_check_ns: std.atomic.Value(i64) = .init(0),
            /// several workers expand this level in key order (see Key)
            keyed: bool = false,
            /// per frontier state (keyed): its fingerprint, and how many
            /// successors its expansion generated
            level_fps: []u64 = &.{},
            gen_at: []u32 = &.{},
            /// the smallest key of an error found so far in this level: a
            /// frontier state past its index cannot give a smaller one
            fail_key: std.atomic.Value(u64) = .init(Key.none),
            /// the workers of a keyed level finish it together (Worker.finishLevel)
            barrier: Barrier = .{},
            threads: usize = 1,
            /// keyed: the next frontier, which the workers merge from their
            /// sorted states (`lists`, by part), and how many states it has
            next: std.ArrayList([]const u8) = .empty,
            next_fps: std.ArrayList(u64) = .empty,
            /// liveness: fingerprints of all stored states in BFS discovery order (#17)
            order: std.ArrayList(u64) = .empty,
            lists: [][]const KeyedState = &.{},
            next_len: std.atomic.Value(usize) = .init(0),
            /// set while one worker grows `visited` mid-level
            growing: std.atomic.Value(bool) = .init(false),
            workers: []Worker = &.{},
            /// persistent worker pool synchronization across BFS levels
            level_barrier: Barrier = .{},
            pool_stop: std.atomic.Value(bool) = .init(false),
            /// partitioned-owner BFS: rendezvous between outbox flush and final inbox drain
            part_barrier: Barrier = .{},
            /// partitioned-owner BFS: global overflow pool for PartBlock recycling (batch transfers)
            free_lock: std.atomic.Value(bool) align(64) = .init(false),
            global_free: ?*PartBlock = null,
            global_free_count: usize = 0,

            /// An error with key `key` was found in the level.
            fn lowerFail(sh: *Shared, key: u64) void {
                var b = sh.fail_key.load(.monotonic);
                while (key < b) b = sh.fail_key.cmpxchgWeak(b, key, .monotonic, .monotonic) orelse break;
            }
        };

        /// An error found while expanding (see Key): the smallest key is reported.
        const Fail = struct {
            key: u64,
            /// a stored state's fingerprint: then the key is the key it was
            /// found with, which a keyed level may still lower
            stored: u64 = 0,
            outcome: Outcome,
            name: []const u8 = "",
            bad_fp: u64 = 0,
            bad_parent: u64 = 0,
            outside: bool = false,
            state: ?S.State = null,
            err_msg: []const u8 = "",
            err_line: u32 = 0,
            err_fp: u64 = 0,
        };

        /// VIEW or SYMMETRY in the cfg: a state's fingerprint is not that of its values.
        inline fn reduced() bool {
            return S.has_view or S.sym_orbits.len > 0 or S.sym_maps.len > 0;
        }

        /// The fingerprint under VIEW / SYMMETRY: when VIEW is set, S.view
        /// evaluates VIEW first and canonicalizes the view value under SYMMETRY.
        fn reducedFp(c: *Ctx, st: *const S.State) !u64 {
            if (S.has_view) return mix(fp_seed, try S.view(c, st, var_seed));
            var s = st.*;
            if (S.sym_orbits.len > 0 or S.sym_maps.len > 0) s = try canonical(S, c.a, s);
            var fp: u64 = fp_seed;
            inline for (fields.field_names, fields.field_types) |f, FT| fp = mix(fp, hash(FT, var_seed, @field(s, f)));
            return fp;
        }

        pub const Worker = struct {
            sh: *Shared,
            arena: std.heap.ArenaAllocator,
            inv_arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(pa),
            inv_arena_states: usize = 0,
            cur_h: [nvars]u64 = undefined,
            cur_fp: u64 = 0, // 0 while generating initial states
            from_next: bool = false,
            out: std.ArrayList(u8) = .empty,
            offsets: std.ArrayList(usize) = .empty,
            out_states: std.ArrayList(S.State) = .empty,
            batch: [batch_cap]BatchItem = undefined,
            batch_len: usize = 0,
            local_distinct: usize = 0,
            arena_states: usize = 0,
            generated: u64 = 0,
            successors: u64 = 0,
            err: ?anyerror = null,
            ctx: *Ctx = undefined,
            cur: *const S.State = undefined, // the state being expanded
            /// replay mode (non-zero): only look for the state with this
            /// fingerprint. The same Worker type serves the search and the
            /// replay, so the generated next() is instantiated once (it is
            /// large; a second instantiation doubles the build time).
            replay_target: u64 = 0,
            replay_keep: std.mem.Allocator = undefined,
            replay_found: ?S.State = null,
            replay_label: u32 = 0,
            /// 0: searching; 1: replaying; 2: enumerating fairness action
            /// `fair_k` (liveness). One flag keeps the hot path's check as it was.
            mode: u8 = 0,
            // liveness graph: the states expanded, with their edges (pruned when !S.has_graph)
            rec: if (S.has_graph) G.Records else void = if (S.has_graph) .{} else {},
            succ: std.ArrayList(u64) = .empty,
            succ_bits: std.ArrayList(u64) = .empty,
            out_bits: u64 = 0,
            masks: std.ArrayList(u64) = .empty,
            pbits: []u64 = &.{},
            fair_k: usize = 0,
            fair_enabled: u64 = 0,
            /// states of the current level expanded by this worker
            expanded: u64 = 0,
            /// index in the frontier of the state being expanded
            cur_idx: usize = 0,
            /// errors found (see Fail); the expansion's error is already among them
            fails: std.ArrayList(Fail) = .empty,
            eval_failed: bool = false,
            /// keyed: the fingerprint of each state in `out`, then the
            /// states with their keys, sorted (see finishLevel)
            out_fps: std.ArrayList(u64) = .empty,
            /// VIEW / SYMMETRY, keyed: the key each state in `out` was found
            /// with. States that differ can have one fingerprint: the one
            /// found with the smallest key is kept, as one worker does.
            out_keys: std.ArrayList(u64) = .empty,
            sorted: std.ArrayList(KeyedState) = .empty,
            /// this worker's share of the table in fixLevel (and owner ID in partitioned BFS)
            part: usize = 0,
            /// partitioned-owner BFS: per-destination outbox blocks, local batch, and recycled block pool
            outboxes: []?*PartBlock = &.{},
            part_local: [part_block_cap]PartMsg = undefined,
            part_local_len: usize = 0,
            free_blocks: ?*PartBlock = null,
            free_count: usize = 0,
            slabs: std.ArrayList([]PartBlock) = .empty,
            added_level: usize = 0,
            /// lock-free MPSC inbox of PartBlocks targeting shards owned by this worker
            inbox: std.atomic.Value(?*PartBlock) align(64) = .init(null),
            /// held while probing `visited` so a mid-level grow waits for us
            in_insert: std.atomic.Value(bool) align(64) = .init(false),

            /// The key of the successor just generated.
            inline fn emitKey(w: *const Worker) u64 {
                return Key.of(w.cur_idx, w.successors -| 1);
            }

            inline fn acquireInsert(w: *Worker) void {
                const sh = w.sh;
                while (true) {
                    w.in_insert.store(true, .seq_cst);
                    if (!sh.growing.load(.seq_cst)) return;
                    w.in_insert.store(false, .seq_cst);
                    while (sh.growing.load(.acquire)) std.atomic.spinLoopHint();
                }
            }

            /// TRUE if the state is to be kept: it is new, or (see out_keys)
            /// found with a smaller key than the one with its fingerprint.
            /// Grows `visited` safely if it is half full (including during Init).
            fn insertFp(w: *Worker, fp: u64) !bool {
                const sh = w.sh;
                const v = sh.visited;
                if (v.single_writer) {
                    if (!try v.insertOwned(fp)) return false;
                    _ = v.count.fetchAdd(1, .monotonic);
                    return true;
                }
                if (sh.threads <= 1) {
                    if (v.needsGrow(fp, 1)) try v.growOverloaded(1);
                    return v.insert(fp, w.cur_fp);
                }
                while (true) {
                    if (!sh.growing.load(.monotonic) and !v.needsGrow(fp, 1)) {
                        if (!sh.keyed) return v.insert(fp, w.cur_fp);
                        return switch (v.insertKeyed(fp, w.emitKey())) {
                            .old => false,
                            .new => true,
                            .lowered => reduced(),
                        };
                    }
                    // Yield insert guard while table grows, then re-acquire.
                    w.in_insert.store(false, .seq_cst);
                    try w.grow();
                    w.acquireInsert();
                }
            }

            fn grow(w: *Worker) !void {
                const sh = w.sh;
                if (sh.growing.cmpxchgStrong(false, true, .seq_cst, .seq_cst) != null) return;
                defer sh.growing.store(false, .seq_cst);
                for (sh.workers) |*o| while (o.in_insert.load(.seq_cst)) std.atomic.spinLoopHint();
                try sh.visited.growOverloaded(batch_cap);
            }

            /// How many states this worker stored in the level just done.
            fn nStored(w: *const Worker) usize {
                if (w.sh.use_fixed_shards) return w.out_states.items.len;
                return if (w.sh.keyed) w.sorted.items.len else w.offsets.items.len;
            }

            /// Appends a stored state to `out` (or `out_states` for zero-copy fixed shards).
            fn keep(w: *Worker, st: *const S.State, fp: u64) !void {
                if (comptime isFixedState(S.State)) {
                    if (w.sh.use_fixed_shards) {
                        try w.out_states.append(pa, st.*);
                        if (comptime S.has_graph) try w.out_fps.append(pa, normFp(fp));
                        return;
                    }
                }
                try w.offsets.append(pa, w.out.items.len);
                if (comptime isFixedState(S.State)) {
                    try w.out.appendSlice(pa, std.mem.asBytes(st));
                } else {
                    var n: usize = 0;
                    inline for (fields.field_names, fields.field_types) |f, FT| n += stateLen(FT, @field(st.*, f));
                    try w.out.ensureUnusedCapacity(pa, n);
                    inline for (fields.field_names, fields.field_types) |f, FT| writeState(FT, &w.out, @field(st.*, f));
                }
                if (w.sh.keyed or (comptime S.has_graph)) {
                    try w.out_fps.append(pa, normFp(fp));
                    if (w.sh.keyed and reduced()) try w.out_keys.append(pa, w.emitKey());
                }
            }

            inline fn flushLocalDistinct(w: *Worker) void {
                if (comptime !has_dense) return;
                if (w.local_distinct > 0) {
                    _ = w.sh.dense.?.count.fetchAdd(w.local_distinct, .monotonic);
                    w.local_distinct = 0;
                }
            }

            fn allocBlock(w: *Worker) !*PartBlock {
                if (w.free_blocks) |blk| {
                    w.free_blocks = blk.next;
                    w.free_count -= 1;
                    blk.next = null;
                    blk.len = 0;
                    return blk;
                }
                const sh = w.sh;
                if (@atomicLoad(?*PartBlock, &sh.global_free, .monotonic) != null) {
                    while (sh.free_lock.swap(true, .acquire)) std.atomic.spinLoopHint();
                    var got: ?*PartBlock = null;
                    var got_n: usize = 0;
                    while (got_n < 32) {
                        const b = sh.global_free orelse break;
                        sh.global_free = b.next;
                        sh.global_free_count -= 1;
                        b.next = got;
                        got = b;
                        got_n += 1;
                    }
                    sh.free_lock.store(false, .release);
                    if (got) |first| {
                        w.free_blocks = first.next;
                        w.free_count += got_n - 1;
                        first.next = null;
                        first.len = 0;
                        return first;
                    }
                }
                const slab = try pa.alloc(PartBlock, part_slab_blocks);
                errdefer pa.free(slab);
                try w.slabs.append(pa, slab);
                var i: usize = part_slab_blocks - 1;
                while (i >= 1) : (i -= 1) {
                    slab[i].next = w.free_blocks;
                    slab[i].len = 0;
                    w.free_blocks = &slab[i];
                }
                w.free_count += part_slab_blocks - 1;
                slab[0].next = null;
                slab[0].len = 0;
                return &slab[0];
            }

            fn recycleBlock(w: *Worker, blk: *PartBlock) void {
                blk.next = w.free_blocks;
                blk.len = 0;
                w.free_blocks = blk;
                w.free_count += 1;
                if (w.free_count >= 96) {
                    var head: ?*PartBlock = null;
                    var tail: ?*PartBlock = null;
                    var n: usize = 0;
                    while (n < 32) : (n += 1) {
                        const b = w.free_blocks orelse break;
                        w.free_blocks = b.next;
                        b.next = head;
                        if (tail == null) tail = b;
                        head = b;
                    }
                    w.free_count -= n;
                    if (head) |h| {
                        const sh = w.sh;
                        while (sh.free_lock.swap(true, .acquire)) std.atomic.spinLoopHint();
                        tail.?.next = sh.global_free;
                        sh.global_free = h;
                        sh.global_free_count += n;
                        sh.free_lock.store(false, .release);
                    }
                }
            }

            inline fn pushRemote(dst: *Worker, blk: *PartBlock) void {
                var head = dst.inbox.load(.monotonic);
                while (true) {
                    blk.next = head;
                    head = dst.inbox.cmpxchgWeak(head, blk, .release, .monotonic) orelse return;
                }
            }

            fn sendPart(w: *Worker, fp: u64, st: S.State, cmask: u64) !void {
                const nfp = normFp(fp);
                const owner = Visited.shardOwner(Visited.shardIdx(nfp), w.sh.threads);
                const msg = PartMsg{
                    .fp = nfp,
                    .st = st,
                    .changed = if (PartChangedT == void) {} else @intCast(cmask),
                };
                if (owner == w.part) {
                    w.part_local[w.part_local_len] = msg;
                    w.part_local_len += 1;
                    if (w.part_local_len == part_block_cap) {
                        w.part_local_len = 0;
                        try w.processSlice(&w.part_local);
                    }
                    return;
                }
                const blk = w.outboxes[owner] orelse blk_init: {
                    const b = try w.allocBlock();
                    w.outboxes[owner] = b;
                    break :blk_init b;
                };
                blk.items[blk.len] = msg;
                blk.len += 1;
                if (blk.len == part_block_cap) {
                    w.outboxes[owner] = null;
                    pushRemote(&w.sh.workers[owner], blk);
                }
            }

            fn processSlice(w: *Worker, items: []const PartMsg) !void {
                if (items.len == 0) return;
                const sh = w.sh;
                const v = sh.visited;
                const pf_dist: usize = 12;
                const pf_init = @min(pf_dist, items.len);
                for (items[0..pf_init]) |*item| {
                    v.prefetchOwned(item.fp);
                }
                var added: usize = 0;
                defer if (added > 0) {
                    w.added_level += added;
                    if (w.added_level >= 1024 or sh.opts.max_states != null) {
                        _ = v.count.fetchAdd(w.added_level, .monotonic);
                        w.added_level = 0;
                    }
                };
                for (items, 0..) |*item, idx| {
                    if (idx + pf_dist < items.len) {
                        v.prefetchOwned(items[idx + pf_dist].fp);
                    }
                    if (!try v.insertOwned(item.fp)) continue;
                    added += 1;
                    if (sh.stop.load(.monotonic)) return;
                    w.inv_arena_states += 1;
                    if (w.inv_arena_states >= 64) {
                        w.inv_arena_states = 0;
                        _ = w.inv_arena.reset(.retain_capacity);
                    }
                    var inv_c = Ctx{ .a = w.inv_arena.allocator() };
                    const cmask: u64 = if (PartChangedT == void) 0 else item.changed;
                    if (checkInv(&inv_c, &item.st, true, cmask) catch |e| {
                        if (e == error.EvalFailed) {
                            w.addFail(.{
                                .key = Key.of(0, 0),
                                .outcome = .eval_error,
                                .err_msg = pa.dupe(u8, inv_c.err_msg) catch "",
                                .err_line = inv_c.err_line,
                                .err_fp = 1,
                            });
                            return e;
                        }
                        return e;
                    }) |name| {
                        w.addFail(.{
                            .key = Key.of(0, 0),
                            .stored = normFp(item.fp),
                            .outcome = .invariant,
                            .name = name,
                            .bad_fp = normFp(item.fp),
                            .bad_parent = 1,
                            .outside = false,
                            .state = item.st,
                        });
                        return;
                    }
                    try w.out_states.append(pa, item.st);
                }
            }

            fn drainInbox(w: *Worker) !void {
                var list = w.inbox.swap(null, .acquire);
                var first_err: ?anyerror = null;
                while (list) |blk| {
                    const next = blk.next;
                    if (first_err == null and !w.sh.stop.load(.acquire)) {
                        w.processSlice(blk.items[0..blk.len]) catch |e| {
                            first_err = e;
                        };
                    }
                    w.recycleBlock(blk);
                    list = next;
                }
                if (first_err) |e| return e;
            }

            fn flushBatch(w: *Worker) !void {
                const n = w.batch_len;
                if (n == 0) return;
                w.batch_len = 0;
                const sh = w.sh;
                const v = sh.visited;
                if (v.single_writer) {
                    const pf_dist: usize = 12;
                    const pf_init = @min(pf_dist, n);
                    for (w.batch[0..pf_init]) |item| {
                        v.prefetchOwned(item.fp);
                    }
                    var c = Ctx{ .a = w.arena.allocator() };
                    const saved_ctx = w.ctx;
                    const saved_fp = w.cur_fp;
                    w.ctx = &c;
                    defer {
                        w.ctx = saved_ctx;
                        w.cur_fp = saved_fp;
                    }
                    var added: usize = 0;
                    defer if (added > 0) {
                        _ = v.count.fetchAdd(added, .monotonic);
                    };
                    for (w.batch[0..n], 0..) |*item, idx| {
                        if (idx + pf_dist < n) {
                            v.prefetchOwned(w.batch[idx + pf_dist].fp);
                        }
                        if (!try v.insertOwned(item.fp)) continue;
                        added += 1;
                        w.cur_fp = item.parent_fp;
                        if (try w.violatesAt(&item.st, item.fp, item.key, item.changed)) return;
                        try w.keep(&item.st, item.fp);
                    }
                    return;
                }
                if (sh.threads <= 1) {
                    for (w.batch[0..n]) |item| {
                        if (v.needsGrow(item.fp, n)) {
                            try v.growOverloaded(n);
                            break;
                        }
                    }
                } else {
                    while (true) {
                        if (!sh.growing.load(.monotonic)) {
                            var need = false;
                            for (w.batch[0..n]) |item| {
                                if (v.needsGrow(item.fp, n)) {
                                    need = true;
                                    break;
                                }
                            }
                            if (!need) break;
                        }
                        w.in_insert.store(false, .seq_cst);
                        try w.grow();
                        w.acquireInsert();
                    }
                }
                for (w.batch[0..n]) |item| {
                    const fp = normFp(item.fp);
                    const sd = &v.shards[Visited.shardIdx(fp)];
                    if (sd.ro.bucket_len > 0) {
                        const bi: usize = @intCast(fp & (sd.ro.bucket_len - 1));
                        @prefetch(&sd.compactBuckets()[bi], .{ .rw = .read, .locality = 1, .cache = .data });
                    } else {
                        const slot: usize = @intCast(fp & (sd.ro.slots.len - 1));
                        @prefetch(&sd.ro.slots[slot], .{ .rw = .read, .locality = 1, .cache = .data });
                    }
                }
                var c = Ctx{ .a = w.arena.allocator() };
                const saved_ctx = w.ctx;
                const saved_fp = w.cur_fp;
                w.ctx = &c;
                defer {
                    w.ctx = saved_ctx;
                    w.cur_fp = saved_fp;
                }
                var added: usize = 0;
                for (w.batch[0..n]) |*item| {
                    if (!v.insertNoCount(item.fp, item.parent_fp)) continue;
                    added += 1;
                    w.cur_fp = item.parent_fp;
                    if (w.violatesAt(&item.st, item.fp, item.key, item.changed) catch |e| {
                        if (added > 0) _ = v.count.fetchAdd(added, .monotonic);
                        return e;
                    }) {
                        if (added > 0) _ = v.count.fetchAdd(added, .monotonic);
                        return;
                    }
                    try w.keep(&item.st, item.fp);
                }
                if (added > 0) _ = v.count.fetchAdd(added, .monotonic);
            }

            /// The invariants on a state just stored: TRUE, with the failure
            /// recorded, if one is violated or cannot be evaluated. The failure
            /// is that state's (its key may still go down).
            fn violates(w: *Worker, st: *const S.State, fp: u64, changed: u64) !bool {
                return w.violatesAt(st, fp, w.emitKey(), changed);
            }

            fn violatesAt(w: *Worker, st: *const S.State, fp: u64, key: u64, changed: u64) !bool {
                const name = checkInv(w.ctx, st, w.from_next, changed) catch |e| {
                    if (e != error.EvalFailed) return e;
                    w.failEvalAt(key, normFp(fp));
                    if (!w.sh.keyed) return e;
                    // the error may turn out to be another state's successor:
                    // go on with this one (settle finds where one worker stops)
                    w.eval_failed = false;
                    return true;
                } orelse return false;
                w.fail(.invariant, st.*, name, fp, false, key, normFp(fp));
                return true;
            }

            /// The fingerprint of a successor (or initial state); `same` has
            /// bit i set when field i is the current state's, so its hash is reused.
            inline fn fpOf(w: *Worker, st: *const S.State, comptime same: comptime_int) !u64 {
                if (reduced()) return reducedFp(w.ctx, st);
                var fp: u64 = fp_seed;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    const h = if (((same >> i) & 1) != 0) w.cur_h[i] else hash(FT, var_seed, @field(st.*, f));
                    fp = mix(fp, h);
                }
                return fp;
            }

            /// A successor (or initial state); `same` has bit i set when
            /// field i is the current state's, so its hash is reused.
            pub fn emit(w: *Worker, st: S.State, comptime same: comptime_int, comptime label: u32) !void {
                if (w.mode != 0) return w.specialEmit(st, same, label);
                w.generated += 1;
                w.successors += 1;
                const cmask: u64 = comptime changedMask(same);
                if (comptime has_dense) if (w.sh.use_dense) {
                    const dk = S.packDense(&st) orelse return error.DenseOverflow;
                    const d = w.sh.dense.?;
                    const won = if (w.sh.threads == 1) d.testAndSetSingle(dk) else d.testAndSet(dk);
                    if (!won) return;
                    w.local_distinct += 1;
                    if (w.sh.opts.max_states != null and (w.local_distinct & 1023) == 0) {
                        w.flushLocalDistinct();
                    }
                    if (try checkInv(w.ctx, &st, w.from_next, cmask)) |name| {
                        w.flushLocalDistinct();
                        w.fail(.invariant, st, name, 0, false, Key.of(w.cur_idx, 0), 0);
                        return;
                    }
                    try w.out_states.append(pa, st);
                    return;
                };
                const fp = try w.fpOf(&st, same);
                if (comptime S.nacts > 0) if (w.cur_fp != 0) try w.checkActs(&st, fp);
                var abits: u64 = 0;
                if (comptime S.has_graph and S.natoms > 0) if (w.cur_fp != 0) {
                    abits = try S.atomBits(w.ctx, w.cur, &st);
                };
                if (w.sh.constrained and !try w.inModel(&st)) {
                    // not stored and so never expanded, nor a step of the graph;
                    // invariants are still checked on it
                    if (comptime S.has_graph and S.natoms > 0) w.out_bits |= abits;
                    if (try checkInv(w.ctx, &st, w.from_next, cmask)) |name| w.fail(.invariant, st, name, fp, true, w.emitKey(), 0);
                    return;
                }
                if (comptime isFixedState(S.State)) if (w.sh.use_partitioned) {
                    return w.sendPart(fp, st, cmask);
                };
                if (w.sh.can_batch) {
                    w.batch[w.batch_len] = .{ .fp = fp, .st = st, .parent_fp = w.cur_fp, .key = w.emitKey(), .changed = cmask };
                    w.batch_len += 1;
                    if (w.batch_len == batch_cap) try w.flushBatch();
                    return;
                }
                if (comptime S.has_graph) if (w.cur_fp != 0) {
                    try w.succ.append(pa, normFp(fp));
                    if (comptime S.natoms > 0) try w.succ_bits.append(pa, abits);
                };
                if (!try w.insertFp(fp)) return;
                if (try w.violates(&st, fp, cmask)) return;
                try w.keep(&st, fp);
            }

            /// CONSTRAINT / ACTION_CONSTRAINT: is the successor just generated in
            /// the model? Counted as generated either way, as TLC does.
            fn inModel(w: *Worker, st: *const S.State) !bool {
                if (w.cur_fp != 0 and !try S.actionOk(w.ctx, w.cur, st)) return false;
                return S.constraintOk(w.ctx, st);
            }

            /// [][A]_v properties: every step must satisfy A or leave v alone.
            fn checkActs(w: *Worker, st: *const S.State, fp: u64) !void {
                const same = eql(S.State, w.cur.*, st.*);
                for (0..S.nacts) |k| {
                    if (try S.actProp(w.ctx, w.cur, st, k, same)) continue;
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

            fn specialEmit(w: *Worker, st: S.State, comptime same: comptime_int, label: u32) !void {
                if (w.mode == 1) return w.replayEmit(st, same, label);
                if (comptime S.has_graph) return w.fairEmit(st, same);
                unreachable;
            }

            /// One successor of fairness action `fair_k` from the current state:
            /// a <<A>>_v step makes A enabled and marks its edge.
            fn fairEmit(w: *Worker, st: S.State, comptime same: comptime_int) !void {
                const fp = normFp(try w.fpOf(&st, same));
                const k = w.fair_k;
                if (S.fair_all.len > 0 and S.fair_all[k]) {
                    if (eql(S.State, w.cur.*, st)) return;
                } else if (!try S.subChanged(w.ctx, w.cur, &st, k)) return;
                const bit = @as(u64, 1) << @intCast(k);
                w.fair_enabled |= bit;
                // binary search among the sorted Next successors
                var lo: usize = 0;
                var hi: usize = w.succ.items.len;
                while (lo < hi) {
                    const mid = lo + (hi - lo) / 2;
                    const x = w.succ.items[mid];
                    if (x == fp) {
                        w.masks.items[mid] |= bit;
                        return;
                    }
                    if (x < fp) lo = mid + 1 else hi = mid;
                }
            }

            /// Liveness: for the state just expanded, its successors, the
            /// fairness actions that step along each edge or are enabled, and
            /// its predicates.
            fn record(w: *Worker, s: *const S.State, c: *Ctx) !void {
                const items = w.succ.items;
                var n: usize = 0;
                var merged_abits: []u64 = &.{};
                if (comptime S.natoms > 0) {
                    const idx = try c.a.alloc(u32, items.len);
                    for (idx, 0..) |*x, i| x.* = @intCast(i);
                    std.mem.sort(u32, idx, items, struct {
                        fn lt(fps: []const u64, a: u32, b: u32) bool {
                            return fps[a] < fps[b];
                        }
                    }.lt);
                    const sorted_fp = try c.a.alloc(u64, items.len);
                    const sorted_ab = try c.a.alloc(u64, items.len);
                    for (idx, sorted_fp, sorted_ab) |k, *xf, *xb| {
                        xf.* = items[k];
                        xb.* = w.succ_bits.items[k];
                    }
                    merged_abits = try c.a.alloc(u64, items.len);
                    for (sorted_fp, sorted_ab) |x, b| {
                        if (x == w.cur_fp) continue;
                        if (n > 0 and items[n - 1] == x) {
                            merged_abits[n - 1] |= b;
                            continue;
                        }
                        items[n] = x;
                        merged_abits[n] = b;
                        n += 1;
                    }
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
                try w.masks.resize(pa, n);
                @memset(w.masks.items, 0);
                w.fair_enabled = 0;
                w.mode = 2;
                defer w.mode = 0;
                for (0..S.nfair) |k| {
                    if (comptime S.natoms > 0) {
                        if (S.fair_fallback[k]) {
                            const bit = @as(u64, 1) << @intCast(k);
                            const abit = @as(u64, 1) << @intCast(S.nfair + S.fair_step_atom[k]);
                            var any = w.out_bits;
                            for (merged_abits[0..n]) |b| any |= b;
                            if (any & abit != 0) w.fair_enabled |= bit;
                            continue;
                        }
                    }
                    w.fair_k = k;
                    try S.fair(c, s, w, k);
                }
                if (comptime S.natoms > 0) {
                    for (w.masks.items[0..n], merged_abits[0..n]) |*m, b| {
                        m.* |= b;
                    }
                }
                if (comptime S.live_stutter) {
                    const sb: u64 = if (comptime S.natoms > 0) try S.atomBits(c, s, s) else 0;
                    try w.succ.append(pa, w.cur_fp);
                    try w.masks.append(pa, sb);
                }
                @memset(w.pbits, 0);
                try S.predBits(c, s, w.pbits);
                try w.rec.add(w.cur_fp, w.fair_enabled, w.pbits, w.succ.items, w.masks.items);
            }

            fn replayEmit(w: *Worker, st: S.State, comptime same: comptime_int, label: u32) !void {
                if (w.replay_found != null) return;
                if (normFp(try w.fpOf(&st, same)) != w.replay_target) return;
                if (comptime isFixedState(S.State)) {
                    w.replay_found = st;
                    w.replay_label = label;
                    return;
                }
                var buf: std.ArrayList(u8) = .empty;
                defer buf.deinit(pa);
                var n: usize = 0;
                inline for (fields.field_names, fields.field_types) |f, FT| n += encodedLen(FT, @field(st, f));
                try buf.ensureUnusedCapacity(pa, n);
                inline for (fields.field_names, fields.field_types) |f, FT| write(FT, &buf, @field(st, f));
                var rd = Reader{ .b = buf.items };
                w.replay_found = try rd.read(S.State, w.replay_keep);
                w.replay_label = label;
            }

            /// An error with key `key`; `stored`: the fingerprint of the stored
            /// state it is about (its key may still go down), or 0.
            fn fail(w: *Worker, what: Outcome, st: S.State, name: []const u8, fp: u64, outside: bool, key: u64, stored: u64) void {
                const copy: ?S.State = if (comptime isFixedState(S.State)) st else blk: {
                    var buf: std.ArrayList(u8) = .empty;
                    defer buf.deinit(pa);
                    var n: usize = 0;
                    inline for (fields.field_names, fields.field_types) |f, FT| n += encodedLen(FT, @field(st, f));
                    buf.ensureUnusedCapacity(pa, n) catch {};
                    if (buf.capacity >= n) inline for (fields.field_names, fields.field_types) |f, FT| write(FT, &buf, @field(st, f));
                    var rd = Reader{ .b = buf.items };
                    break :blk if (buf.items.len == n) rd.read(S.State, pa) catch null else null;
                };
                w.addFail(.{ .key = key, .stored = stored, .outcome = what, .name = name, .bad_fp = normFp(fp), .bad_parent = w.cur_fp, .outside = outside, .state = copy });
            }

            fn failEvalAt(w: *Worker, key: u64, stored: u64) void {
                w.eval_failed = true;
                w.addFail(.{
                    .key = key,
                    .stored = stored,
                    .outcome = .eval_error,
                    .err_msg = pa.dupe(u8, w.ctx.err_msg) catch "",
                    .err_line = w.ctx.err_line,
                    .err_fp = w.cur_fp,
                });
            }

            fn addFail(w: *Worker, f: Fail) void {
                const sh = w.sh;
                w.fails.append(pa, f) catch {
                    w.err = error.OutOfMemory;
                    sh.stop.store(true, .release);
                    return;
                };
                // an error of a state that may yet give way to another one with its
                // fingerprint waits for the end of the level (sortKeys)
                if (!(sh.keyed and reduced() and f.stored != 0)) sh.lowerFail(f.key);
                // one worker: the first error is the one with the smallest key
                if (!sh.keyed) sh.stop.store(true, .release);
            }

            fn expandFixed(w: *Worker, s_ptr: *const S.State) !void {
                w.successors = 0;
                w.eval_failed = false;
                w.arena_states += 1;
                if (w.arena_states >= 32) {
                    w.arena_states = 0;
                    _ = w.arena.reset(.retain_capacity);
                }
                const a = w.arena.allocator();
                w.from_next = true;
                w.cur = s_ptr;
                var c = Ctx{ .a = a };
                w.ctx = &c;
                if (comptime has_dense) if (w.sh.use_dense) {
                    S.next(&c, s_ptr, w) catch |e| {
                        if (e == error.EvalFailed and !w.eval_failed) w.failEvalAt(Key.of(w.cur_idx, w.successors), 0);
                        return e;
                    };
                    if (S.check_deadlock and w.successors == 0) w.fail(.deadlock, s_ptr.*, "", 0, false, Key.of(w.cur_idx, Key.deadlock), 0);
                    return;
                };
                var cfp: u64 = fp_seed;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    w.cur_h[i] = hash(FT, var_seed, @field(s_ptr.*, f));
                    cfp = mix(cfp, w.cur_h[i]);
                }
                if (reduced()) cfp = reducedFp(&c, s_ptr) catch |e| {
                    if (e == error.EvalFailed) w.failEvalAt(Key.of(w.cur_idx, 0), 0);
                    return e;
                };
                w.cur_fp = normFp(cfp);
                if (comptime S.has_graph) {
                    w.succ.clearRetainingCapacity();
                    if (comptime S.natoms > 0) {
                        w.succ_bits.clearRetainingCapacity();
                        w.out_bits = 0;
                    }
                }
                S.next(&c, s_ptr, w) catch |e| {
                    if (e == error.EvalFailed and !w.eval_failed) w.failEvalAt(Key.of(w.cur_idx, w.successors), 0);
                    return e;
                };
                if (S.check_deadlock and w.successors == 0) w.fail(.deadlock, s_ptr.*, "", w.cur_fp, false, Key.of(w.cur_idx, Key.deadlock), 0);
                if (comptime S.has_graph) w.record(s_ptr, &c) catch |e| {
                    if (e == error.EvalFailed) w.failEvalAt(Key.of(w.cur_idx, Key.after), 0);
                    return e;
                };
            }

            fn expand(w: *Worker, bytes: []const u8) !void {
                w.from_next = true;
                w.successors = 0;
                w.eval_failed = false;
                defer if (w.sh.keyed) {
                    w.sh.gen_at[w.cur_idx] = @intCast(@min(w.successors, std.math.maxInt(u32)));
                };
                if (w.sh.can_batch) {
                    w.arena_states += 1;
                    if (w.arena_states >= 16) {
                        try w.flushBatch();
                        w.arena_states = 0;
                        _ = w.arena.reset(.retain_capacity);
                    }
                } else {
                    _ = w.arena.reset(.retain_capacity);
                }
                const a = w.arena.allocator();
                var s: S.State = undefined;
                if (comptime isFixedState(S.State)) {
                    @memcpy(std.mem.asBytes(&s), bytes);
                } else {
                    var rd = Reader{ .b = bytes };
                    s = try rd.readState(S.State, a);
                }
                w.cur = &s;
                var c = Ctx{ .a = a };
                w.ctx = &c;
                var cfp: u64 = fp_seed;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    w.cur_h[i] = hash(FT, var_seed, @field(s, f));
                    cfp = mix(cfp, w.cur_h[i]);
                }
                if (reduced()) cfp = reducedFp(&c, &s) catch |e| {
                    if (e == error.EvalFailed) w.failEvalAt(Key.of(w.cur_idx, 0), 0);
                    return e;
                };
                w.cur_fp = normFp(cfp);
                if (w.sh.keyed) w.sh.level_fps[w.cur_idx] = w.cur_fp;
                if (comptime S.has_graph) {
                    w.succ.clearRetainingCapacity();
                    if (comptime S.natoms > 0) {
                        w.succ_bits.clearRetainingCapacity();
                        w.out_bits = 0;
                    }
                }
                S.next(&c, &s, w) catch |e| {
                    if (e == error.EvalFailed and !w.eval_failed) w.failEvalAt(Key.of(w.cur_idx, w.successors), 0);
                    return e;
                };
                if (S.check_deadlock and w.successors == 0) w.fail(.deadlock, s, "", w.cur_fp, false, Key.of(w.cur_idx, Key.deadlock), 0);
                if (comptime S.has_graph) w.record(&s, &c) catch |e| {
                    if (e == error.EvalFailed) w.failEvalAt(Key.of(w.cur_idx, Key.after), 0);
                    return e;
                };
            }

            fn run(w: *Worker) void {
                w.expandAll();
                if (w.sh.keyed) w.finishLevel();
            }

            fn poolLoop(w: *Worker) void {
                const sh = w.sh;
                while (true) {
                    sh.level_barrier.wait(sh.opts.io, sh.threads);
                    if (sh.pool_stop.load(.acquire)) return;
                    w.run();
                    sh.level_barrier.wait(sh.opts.io, sh.threads);
                }
            }

            /// Keyed: once every worker has expanded its states, the keys of the
            /// states this worker stored (and of its errors about them), sorted,
            /// then, once every key is read, the parents of its share of the
            /// table and its part of the next frontier.
            fn finishLevel(w: *Worker) void {
                const sh = w.sh;
                _ = sh.next_len.fetchAdd(w.out_fps.items.len, .monotonic);
                sh.barrier.wait(sh.opts.io, sh.threads);
                w.sortKeys() catch |e| w.failed(e);
                sh.lists[w.part] = w.sorted.items;
                if (w.part == 0) {
                    const nl = sh.next_len.load(.monotonic);
                    sh.next.resize(pa, nl) catch |e| w.failed(e);
                    if (comptime S.has_graph) sh.next_fps.resize(pa, nl) catch |e| w.failed(e);
                }
                sh.barrier.wait(sh.opts.io, sh.threads);
                sh.visited.fixLevel(sh.level_fps, w.part, sh.threads);
                // a level that ends the search is not merged
                if (sh.stop.load(.acquire) or sh.fail_key.load(.acquire) != Key.none) return;
                mergePart(sh.lists, sh.frontier.len, w.part, sh.threads, sh.next.items, if (comptime S.has_graph) sh.next_fps.items else &.{}) catch |e| w.failed(e);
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
                        if (reduced() and x.key != f.key) continue;
                        // the state it was found from is the one its final key names
                        x.bad_parent = w.sh.level_fps[Key.index(x.key)];
                        x.err_fp = x.bad_parent;
                        w.sh.lowerFail(x.key);
                    }
                    w.fails.items[kept] = x;
                    kept += 1;
                }
                w.fails.items.len = kept;
                w.sorted.clearRetainingCapacity();
                try w.sorted.ensureTotalCapacity(pa, w.out_fps.items.len);
                for (w.out_fps.items, 0..) |fp, i| {
                    const key = v.keyOf(fp);
                    if (reduced() and key != w.out_keys.items[i]) continue;
                    const end = if (i + 1 < w.offsets.items.len) w.offsets.items[i + 1] else w.out.items.len;
                    w.sorted.appendAssumeCapacity(.{ .key = key, .bytes = w.out.items[w.offsets.items[i]..end], .fp = fp });
                }
                _ = w.sh.next_len.fetchSub(w.out_fps.items.len - w.sorted.items.len, .monotonic);
                std.sort.pdq(KeyedState, w.sorted.items, {}, KeyedState.lessThan);
            }

            fn expandAll(w: *Worker) void {
                const sh = w.sh;
                const need_guard = sh.threads > 1 and !sh.use_dense and !sh.use_partitioned;
                // Hold the insert guard across chunks (releasing only on table grow or return)
                // instead of issuing two .seq_cst fences per generated successor.
                if (need_guard) w.acquireInsert();
                defer if (need_guard) w.in_insert.store(false, .release);

                if (comptime isFixedState(S.State)) if (sh.use_fixed_shards) {
                    const total = sh.fixed_total;
                    const chunk: usize = if (sh.use_dense)
                        @max(64, @min(4096, total / (sh.threads * 8) + 1))
                    else
                        @max(1, @min(256, total / (sh.threads * 8) + 1));
                    var cur_shard: usize = 0;
                    var expand_err: ?anyerror = null;
                    outer: while (!sh.stop.load(.acquire)) {
                        const start = sh.cursor.fetchAdd(chunk, .monotonic);
                        if (start >= total) break;
                        if (sh.opts.max_states != null or sh.opts.deadline_ns != null or sh.opts.max_mem_bytes != null) {
                            const cur_cnt = if (sh.use_dense) sh.dense.?.count.load(.monotonic) else sh.visited.count.load(.monotonic);
                            var b: Bound = if (sh.opts.max_states != null and cur_cnt >= sh.opts.max_states.?)
                                .maxstates
                            else if (sh.opts.deadline_ns != null and nowNs(sh.opts.io) >= sh.opts.deadline_ns.?)
                                .timeout
                            else
                                .none;
                            if (b == .none) if (sh.opts.max_mem_bytes) |mm| {
                                const now_i64: i64 = @truncate(nowNs(sh.opts.io));
                                const prev = sh.last_mem_check_ns.load(.monotonic);
                                if (now_i64 - prev >= 50_000_000 and sh.last_mem_check_ns.cmpxchgWeak(prev, now_i64, .monotonic, .monotonic) == null) {
                                    if (overMaxMem(mm, 0)) b = .maxmem;
                                }
                            };
                            if (b != .none) {
                                _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(b), .monotonic, .monotonic);
                                sh.stop.store(true, .release);
                                break;
                            }
                        }
                        const end = @min(start + chunk, total);
                        var idx = start;
                        while (idx < end) {
                            while (idx >= sh.fixed_ends[cur_shard]) cur_shard += 1;
                            const shard_base = if (cur_shard == 0) 0 else sh.fixed_ends[cur_shard - 1];
                            const shard_end = @min(end, sh.fixed_ends[cur_shard]);
                            const slice = sh.fixed_shards[cur_shard][idx - shard_base .. shard_end - shard_base];
                            for (slice, idx..) |*st_ptr, gidx| {
                                if (need_guard and sh.growing.load(.monotonic)) {
                                    w.in_insert.store(false, .seq_cst);
                                    while (sh.growing.load(.acquire)) std.atomic.spinLoopHint();
                                    w.acquireInsert();
                                }
                                w.cur_idx = gidx;
                                w.expandFixed(st_ptr) catch |e| {
                                    if (sh.can_batch and e == error.EvalFailed) w.flushBatch() catch {};
                                    expand_err = e;
                                    w.err = e;
                                    sh.stop.store(true, .release);
                                    break :outer;
                                };
                                w.expanded += 1;
                                if (sh.use_partitioned and (w.expanded & 7) == 0 and w.inbox.load(.monotonic) != null) {
                                    w.drainInbox() catch |e| {
                                        expand_err = e;
                                        w.err = e;
                                        sh.stop.store(true, .release);
                                        break :outer;
                                    };
                                }
                                if (sh.stop.load(.acquire)) break :outer;
                            }
                            if (sh.stop.load(.acquire)) break :outer;
                            idx = shard_end;
                        }
                    }
                    if (sh.use_partitioned) {
                        if (expand_err == null and !sh.stop.load(.acquire)) {
                            if (w.part_local_len > 0) {
                                const n = w.part_local_len;
                                w.part_local_len = 0;
                                w.processSlice(w.part_local[0..n]) catch |e| w.failed(e);
                            }
                            for (w.outboxes, 0..) |*slot, owner| {
                                if (slot.*) |blk| {
                                    slot.* = null;
                                    if (blk.len > 0 and !sh.stop.load(.acquire)) {
                                        pushRemote(&sh.workers[owner], blk);
                                    } else {
                                        w.recycleBlock(blk);
                                    }
                                }
                            }
                        } else {
                            w.part_local_len = 0;
                            for (w.outboxes) |*slot| {
                                if (slot.*) |blk| {
                                    slot.* = null;
                                    w.recycleBlock(blk);
                                }
                            }
                        }
                        sh.part_barrier.wait(sh.opts.io, sh.threads);
                        w.drainInbox() catch |e| w.failed(e);
                        if (w.added_level > 0) {
                            _ = sh.visited.count.fetchAdd(w.added_level, .monotonic);
                            w.added_level = 0;
                        }
                        return;
                    }
                    if (comptime has_dense) if (sh.use_dense) {
                        w.flushLocalDistinct();
                        return;
                    };
                    if (expand_err == null and !sh.stop.load(.acquire)) {
                        if (sh.can_batch) w.flushBatch() catch |e| w.failed(e);
                    }
                    return;
                };

                const chunk: usize = @max(1, @min(256, sh.frontier.len / (sh.threads * 8) + 1));
                while (!sh.stop.load(.acquire)) {
                    const start = sh.cursor.fetchAdd(chunk, .monotonic);
                    if (start >= sh.frontier.len) break;
                    // keyed: past the index of an error found, nothing smaller can come
                    if (sh.keyed and start > Key.index(sh.fail_key.load(.monotonic))) break;
                    if (sh.opts.max_states != null or sh.opts.deadline_ns != null or sh.opts.max_mem_bytes != null) {
                        var b: Bound = if (sh.opts.max_states != null and sh.visited.count.load(.monotonic) >= sh.opts.max_states.?)
                            .maxstates
                        else if (sh.opts.deadline_ns != null and nowNs(sh.opts.io) >= sh.opts.deadline_ns.?)
                            .timeout
                        else
                            .none;
                        if (b == .none) if (sh.opts.max_mem_bytes) |mm| {
                            const now_i64: i64 = @truncate(nowNs(sh.opts.io));
                            const prev = sh.last_mem_check_ns.load(.monotonic);
                            if (now_i64 - prev >= 50_000_000 and sh.last_mem_check_ns.cmpxchgWeak(prev, now_i64, .monotonic, .monotonic) == null) {
                                if (overMaxMem(mm, 0)) b = .maxmem;
                            }
                        };
                        if (b != .none) {
                            _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(b), .monotonic, .monotonic);
                            sh.stop.store(true, .release);
                            break;
                        }
                    }
                    const end = @min(start + chunk, sh.frontier.len);
                    for (sh.frontier[start..end], start..) |st, idx| {
                        if (idx + 2 < end) @prefetch(sh.frontier[idx + 2].ptr, .{ .locality = 1 });
                        if (sh.keyed and idx > Key.index(sh.fail_key.load(.monotonic))) return;
                        if (need_guard and sh.growing.load(.monotonic)) {
                            w.in_insert.store(false, .seq_cst);
                            while (sh.growing.load(.acquire)) std.atomic.spinLoopHint();
                            w.acquireInsert();
                        }
                        w.cur_idx = idx;
                        w.expand(st) catch |e| {
                            // an evaluation error is among the fails; keyed, a
                            // smaller one may still come from another state
                            if (e == error.EvalFailed and sh.keyed) continue;
                            if (sh.can_batch and e == error.EvalFailed) w.flushBatch() catch {};
                            w.err = e;
                            sh.stop.store(true, .release);
                            return;
                        };
                        w.expanded += 1;
                        if (sh.stop.load(.acquire)) break;
                    }
                }
                if (!sh.stop.load(.acquire) and sh.can_batch) {
                    w.flushBatch() catch |e| w.failed(e);
                }
            }
        };

        /// Puts the error with the smallest key in `res` and returns where
        /// the level ends (none if there was none). Clears the workers' fails.
        fn settle(workers: []Worker, res: *Result(S)) Won {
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

        /// Rebuilds the states whose (normalised) fingerprints are `fps`: fps[0]
        /// is an initial state, every next one a successor of the previous.
        /// States are allocated from `a`.
        pub fn replay(fps: []const u64, a: std.mem.Allocator) ![]S.State {
            return replayL(fps, a, null);
        }

        /// replay, also giving the action label of each step.
        pub fn replayL(fps: []const u64, a: std.mem.Allocator, labels: ?*[]u32) ![]S.State {
            return replayFrom(fps, a, labels, null, null);
        }

        /// A lasso's states (see replayL). With a VIEW, the state a step leads to can
        /// be another one than the stored state with its view, and then lack the next
        /// step: go on from the stored one, and set `jumped`.
        /// The same at the end: `loop`, the state the cycle returns to, must be the one
        /// the last step leads to, and a state that stutters forever the stored one.
        fn replayLasso(visited: *const Visited, fps: []const u64, loop: ?usize, a: std.mem.Allocator, labels: *[]u32, jumped: *bool) ![]S.State {
            if (!reduced()) return replayFrom(fps, a, labels, visited, jumped);
            const last = fps.len - 1;
            if (loop) |l| {
                const closed = try std.mem.concat(pa, u64, &.{ fps, fps[l .. l + 1] });
                defer pa.free(closed);
                const states = try replayFrom(closed, a, labels, visited, jumped);
                if (!eql(S.State, states[last + 1], states[l])) jumped.* = true;
                labels.* = labels.*[0..fps.len];
                return states[0..fps.len];
            }
            const states = try replayFrom(fps, a, labels, visited, jumped);
            const path = try visited.path(pa, fps[last]);
            defer pa.free(path);
            const kept = try replayL(path, a, null);
            if (!eql(S.State, states[last], kept[kept.len - 1])) {
                jumped.* = true;
                states[last] = kept[kept.len - 1];
            }
            return states;
        }

        fn replayFrom(fps: []const u64, a: std.mem.Allocator, labels: ?*[]u32, visited: ?*const Visited, jumped: ?*bool) anyerror![]S.State {
            const states = try a.alloc(S.State, fps.len);
            const labs = try a.alloc(u32, fps.len);
            @memset(labs, 0);
            if (labels) |l| l.* = labs;
            var arena = std.heap.ArenaAllocator.init(pa);
            defer arena.deinit();
            for (fps, 0..) |fp, k| {
                _ = arena.reset(.retain_capacity);
                var c = Ctx{ .a = arena.allocator() };
                var sink = Worker{ .sh = undefined, .arena = undefined, .replay_target = normFp(fp), .replay_keep = a, .mode = 1 };
                sink.ctx = &c;
                // an error past the state looked for is not the trace's
                if (k == 0) {
                    S.init(&c, &sink) catch |e| if (sink.replay_found == null) return e;
                } else for (0..2) |attempt| {
                    if (attempt == 1) {
                        const v = visited orelse break;
                        const path = try v.path(pa, fps[k - 1]);
                        defer pa.free(path);
                        const found = try replayL(path, a, null);
                        states[k - 1] = found[found.len - 1];
                        jumped.?.* = true;
                    }
                    const cur = &states[k - 1];
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| sink.cur_h[i] = hash(FT, var_seed, @field(cur.*, f));
                    S.next(&c, cur, &sink) catch |e| if (sink.replay_found == null) return e;
                    if (sink.replay_found != null) break;
                }
                states[k] = sink.replay_found orelse return error.BrokenTrace;
                if (k > 0) labs[k] = sink.replay_label;
            }
            return states;
        }

        fn progress(o: RunOpts, last: *f64, res: *const Result(S), queue: usize) void {
            const t = @as(f64, @floatFromInt(o.t0.durationTo(std.Io.Timestamp.now(o.io, .awake)).nanoseconds)) / 1e9;
            if (t - last.* < 1.0) return;
            last.* = t;
            var buf: [512]u8 = undefined;
            if (o.json) {
                var fw = std.Io.File.stdout().writerStreaming(o.io, &buf);
                fw.interface.print("{{\"event\":\"progress\",\"depth\":{d},\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"elapsed\":{d:.3}}}\n", .{ res.depth, res.generated, res.distinct, queue, t }) catch return;
                fw.interface.flush() catch return;
            } else std.debug.print("Progress({d}) at {d:.1} s: {d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ res.depth, t, res.generated, res.distinct, queue });
        }

        pub fn run(opts: RunOpts) !Result(S) {
            if (comptime @hasDecl(S, "has_por") and S.has_por and !S.has_live) {
                return runPor(opts);
            }
            if (comptime has_dense) {
                const can_dense =
                    S.sym_orbits.len == 0 and S.sym_maps.len == 0 and
                    S.cactive.len == 0 and S.aactive.len == 0 and
                    (opts.fast or opts.threads <= 1 or opts.max_states == null);
                if (can_dense) {
                    const r = runMode(opts, true, false) catch |e| switch (e) {
                        error.DenseOverflow => return runVisited(opts),
                        else => return e,
                    };
                    if (r.outcome == .ok or r.outcome == .bound) return r;
                    var replay_opts = opts;
                    replay_opts.progress = false;
                    return runMode(replay_opts, false, true);
                }
            }
            return runVisited(opts);
        }

        /// Compiled Partial Order Reduction BFS (Peled C0-C3 singleton Ample-Set +
        /// Godefroid Sleep-Set) for safety & deadlock checking (#54).
        fn runPor(opts: RunOpts) !Result(S) {
            const nacts = S.por_nactions;
            const all_mask: u64 = if (nacts == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(nacts)) - 1;
            const fixed = comptime isFixedState(S.State);
            const PorEntry = if (fixed)
                struct { st: S.State, sleep: u64, todo: u64 }
            else
                struct { off: usize, end: usize, sleep: u64, todo: u64 };

            var res = Result(S){};
            var visited = try Visited.initOpts(1 << 16, true);
            visited.max_mem_bytes = opts.max_mem_bytes orelse 0;
            defer if (res.outcome != .ok and res.outcome != .bound) visited.deinit();
            var sleep_map: std.AutoHashMapUnmanaged(u64, u64) = .empty;
            defer sleep_map.deinit(pa);

            var cur_q: std.ArrayList(PorEntry) = .empty;
            defer cur_q.deinit(pa);
            var next_q: std.ArrayList(PorEntry) = .empty;
            defer next_q.deinit(pa);
            var cur_buf: std.ArrayList(u8) = .empty;
            defer cur_buf.deinit(pa);
            var next_buf: std.ArrayList(u8) = .empty;
            defer next_buf.deinit(pa);

            var arena = std.heap.ArenaAllocator.init(pa);
            defer arena.deinit();
            var last_progress: f64 = 0;

            const PorWorker = struct {
                visited: *Visited,
                sleep_map: *std.AutoHashMapUnmanaged(u64, u64),
                next_q: *std.ArrayList(PorEntry),
                next_buf: *std.ArrayList(u8),
                res: *Result(S),
                ctx: *Ctx = undefined,
                cur_h: [nvars]u64 = undefined,
                cur_fp: u64 = 0,
                from_next: bool = false,
                constrained: bool = false,
                child_sleep: u64 = 0,
                probe_only: bool = false,
                generated: u64 = 0,
                action_succs: u64 = 0,
                action_fresh: u64 = 0,
                distinct_added: u64 = 0,
                stop: bool = false,

                inline fn fpOf(w: *@This(), st: *const S.State, comptime same: comptime_int) u64 {
                    var fp: u64 = fp_seed;
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                        const h = if (((same >> i) & 1) != 0) w.cur_h[i] else hash(FT, var_seed, @field(st.*, f));
                        fp = mix(fp, h);
                    }
                    return normFp(fp);
                }

                fn copyState(st: *const S.State) ?S.State {
                    if (comptime fixed) return st.*;
                    var buf: std.ArrayList(u8) = .empty;
                    defer buf.deinit(pa);
                    var n: usize = 0;
                    inline for (fields.field_names, fields.field_types) |f, FT| n += encodedLen(FT, @field(st.*, f));
                    buf.ensureUnusedCapacity(pa, n) catch return null;
                    inline for (fields.field_names, fields.field_types) |f, FT| write(FT, &buf, @field(st.*, f));
                    var rd = Reader{ .b = buf.items };
                    return rd.read(S.State, pa) catch null;
                }

                fn enqueue(w: *@This(), st: *const S.State, sleep: u64, todo: u64) !void {
                    if (comptime fixed) {
                        try w.next_q.append(pa, .{ .st = st.*, .sleep = sleep, .todo = todo });
                    } else {
                        const off = w.next_buf.items.len;
                        var n: usize = 0;
                        inline for (fields.field_names, fields.field_types) |f, FT| n += stateLen(FT, @field(st.*, f));
                        try w.next_buf.ensureUnusedCapacity(pa, n);
                        inline for (fields.field_names, fields.field_types) |f, FT| writeState(FT, w.next_buf, @field(st.*, f));
                        try w.next_q.append(pa, .{ .off = off, .end = w.next_buf.items.len, .sleep = sleep, .todo = todo });
                    }
                }

                pub fn emit(w: *@This(), st: S.State, comptime same: comptime_int, comptime _: u32) !void {
                    if (w.stop) return;
                    if (w.probe_only) {
                        if (w.constrained and !try S.constraintOk(w.ctx, &st)) return;
                        w.action_succs += 1;
                        return;
                    }
                    w.generated += 1;
                    w.action_succs += 1;
                    const cmask: u64 = comptime changedMask(same);
                    const fp = w.fpOf(&st, same);
                    if (w.constrained and !try S.constraintOk(w.ctx, &st)) {
                        if (try checkInv(w.ctx, &st, w.from_next, cmask)) |name| {
                            w.res.outcome = .invariant;
                            w.res.bad_invariant = name;
                            w.res.bad_fp = fp;
                            w.res.bad_parent = w.cur_fp;
                            w.res.bad_out = true;
                            w.res.bad_state = copyState(&st);
                            w.stop = true;
                        }
                        return;
                    }
                    if (w.visited.needsGrow(fp, 1)) try w.visited.growOverloaded(1);
                    if (w.visited.insert(fp, w.cur_fp)) {
                        w.action_fresh += 1;
                        w.distinct_added += 1;
                        if (checkInv(w.ctx, &st, w.from_next, cmask) catch |e| {
                            if (e == error.EvalFailed) {
                                w.res.outcome = .eval_error;
                                w.res.err_msg = pa.dupe(u8, w.ctx.err_msg) catch "";
                                w.res.err_line = w.ctx.err_line;
                                w.res.err_fp = w.cur_fp;
                                w.stop = true;
                                return e;
                            }
                            return e;
                        }) |name| {
                            w.res.outcome = .invariant;
                            w.res.bad_invariant = name;
                            w.res.bad_fp = fp;
                            w.res.bad_parent = w.cur_fp;
                            w.res.bad_out = false;
                            w.res.bad_state = copyState(&st);
                            w.stop = true;
                            return;
                        }
                        if (w.child_sleep != 0) try w.sleep_map.put(pa, fp, w.child_sleep);
                        try w.enqueue(&st, w.child_sleep, all_mask & ~w.child_sleep);
                    } else if (w.sleep_map.getPtr(fp)) |old_ptr| {
                        const old_s = old_ptr.*;
                        const merged = old_s & w.child_sleep;
                        if (merged != old_s) {
                            const awaken = old_s & ~merged;
                            old_ptr.* = merged;
                            try w.enqueue(&st, merged, awaken);
                        }
                    }
                }
            };

            var w = PorWorker{
                .visited = &visited,
                .sleep_map = &sleep_map,
                .next_q = &next_q,
                .next_buf = &next_buf,
                .res = &res,
                .constrained = S.cactive.len > 0,
            };

            // 1. Initial states
            {
                var c = Ctx{ .a = arena.allocator() };
                w.ctx = &c;
                S.init(&c, &w) catch |e| {
                    if (e == error.EvalFailed) {
                        if (res.outcome == .ok) {
                            res.outcome = .eval_error;
                            res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                            res.err_line = c.err_line;
                        }
                    } else return e;
                };
                res.generated += w.generated;
                res.distinct += w.distinct_added;
                w.generated = 0;
                w.distinct_added = 0;
                if (res.outcome != .ok) {
                    if (res.outcome == .invariant and res.bad_state != null) {
                        const one = try pa.alloc(S.State, 1);
                        one[0] = res.bad_state.?;
                        res.trace = one;
                    }
                    return res;
                }
            }

            // 2. Level-by-level POR BFS
            w.from_next = true;
            var arena_states: usize = 0;
            while (true) {
                std.mem.swap(std.ArrayList(PorEntry), &cur_q, &next_q);
                next_q.clearRetainingCapacity();
                if (comptime !fixed) {
                    std.mem.swap(std.ArrayList(u8), &cur_buf, &next_buf);
                    next_buf.clearRetainingCapacity();
                }

                const level_count = cur_q.items.len;
                if (level_count > 0) res.depth += 1;
                if (res.outcome != .ok or level_count == 0) {
                    res.queue_left = level_count;
                    break;
                }
                if (opts.progress) progress(opts, &last_progress, &res, level_count);
                const stop_at: Bound = if (opts.max_depth != null and res.depth >= opts.max_depth.?)
                    .maxdepth
                else if (opts.max_states != null and res.distinct >= opts.max_states.?)
                    .maxstates
                else if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?)
                    .timeout
                else if (overMaxMem(opts.max_mem_bytes, 0))
                    .maxmem
                else
                    .none;
                if (stop_at != .none) {
                    res.outcome = .bound;
                    res.bound = stop_at;
                    if (stop_at == .maxmem) {
                        res.peak_rss_bytes = currentRssBytes();
                        res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                    }
                    res.queue_left = level_count;
                    break;
                }

                for (cur_q.items, 0..) |*entry, qi| {
                    if ((qi & 255) == 0 and (opts.max_states != null or opts.deadline_ns != null or opts.max_mem_bytes != null)) {
                        const b: Bound = if (opts.max_states != null and res.distinct + w.distinct_added >= opts.max_states.?)
                            .maxstates
                        else if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?)
                            .timeout
                        else if (overMaxMem(opts.max_mem_bytes, 0))
                            .maxmem
                        else
                            .none;
                        if (b != .none) {
                            res.outcome = .bound;
                            res.bound = b;
                            if (b == .maxmem) {
                                res.peak_rss_bytes = currentRssBytes();
                                res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                            }
                            res.generated += w.generated;
                            res.distinct += w.distinct_added;
                            res.queue_left = (level_count - qi) + next_q.items.len;
                            return res;
                        }
                    }

                    arena_states += 1;
                    if (arena_states >= 32) {
                        arena_states = 0;
                        _ = arena.reset(.retain_capacity);
                    }
                    var c = Ctx{ .a = arena.allocator() };
                    w.ctx = &c;

                    var dyn_st: S.State = undefined;
                    const s_ptr: *const S.State = if (comptime fixed) &entry.st else blk: {
                        var rd = Reader{ .b = cur_buf.items[entry.off..entry.end] };
                        dyn_st = try rd.readState(S.State, c.a);
                        break :blk &dyn_st;
                    };

                    var cfp: u64 = fp_seed;
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                        w.cur_h[i] = hash(FT, var_seed, @field(s_ptr.*, f));
                        cfp = mix(cfp, w.cur_h[i]);
                    }
                    w.cur_fp = normFp(cfp);

                    const is_full = (entry.todo == (all_mask & ~entry.sleep));
                    var any_enabled = false;
                    var todo = entry.todo;
                    var ample_hit = false;

                    // Phase A: Singleton Ample-Set (Peled C0-C3)
                    if (is_full and entry.sleep == 0 and S.por_ample_ok != 0) {
                        var cand_bits = S.por_ample_ok & todo;
                        while (cand_bits != 0) : (cand_bits &= cand_bits - 1) {
                            const k: usize = @ctz(cand_bits);
                            const kbit: u64 = @as(u64, 1) << @intCast(k);
                            w.child_sleep = 0;
                            w.action_succs = 0;
                            w.action_fresh = 0;
                            w.probe_only = false;
                            S.nextAction(&c, s_ptr, &w, k) catch |e| {
                                if (e == error.MaxMemExceeded) {
                                    res.outcome = .bound;
                                    res.bound = .maxmem;
                                    res.peak_rss_bytes = currentRssBytes();
                                    res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                                    w.stop = true;
                                    break;
                                }
                                if (e == error.EvalFailed) {
                                    if (res.outcome == .ok) {
                                        res.outcome = .eval_error;
                                        res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                                        res.err_line = c.err_line;
                                        res.err_fp = w.cur_fp;
                                    }
                                    w.stop = true;
                                    break;
                                }
                                return e;
                            };
                            if (w.stop) break;
                            todo &= ~kbit;
                            if (w.action_succs > 0) {
                                any_enabled = true;
                                if (w.action_fresh > 0) {
                                    ample_hit = true;
                                    break;
                                }
                            }
                        }
                    }

                    // Phase B: Sleep-Set expansion
                    if (!w.stop and !ample_hit) {
                        var cur_sleep = entry.sleep | (entry.todo & ~todo);
                        var rem = todo;
                        while (rem != 0) : (rem &= rem - 1) {
                            const k: usize = @ctz(rem);
                            const kbit: u64 = @as(u64, 1) << @intCast(k);
                            w.child_sleep = if (is_full) (cur_sleep & S.por_indep[k]) else 0;
                            w.action_succs = 0;
                            w.action_fresh = 0;
                            w.probe_only = false;
                            S.nextAction(&c, s_ptr, &w, k) catch |e| {
                                if (e == error.MaxMemExceeded) {
                                    res.outcome = .bound;
                                    res.bound = .maxmem;
                                    res.peak_rss_bytes = currentRssBytes();
                                    res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                                    w.stop = true;
                                    break;
                                }
                                if (e == error.EvalFailed) {
                                    if (res.outcome == .ok) {
                                        res.outcome = .eval_error;
                                        res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                                        res.err_line = c.err_line;
                                        res.err_fp = w.cur_fp;
                                    }
                                    w.stop = true;
                                    break;
                                }
                                return e;
                            };
                            if (w.stop) break;
                            if (w.action_succs > 0) any_enabled = true;
                            if (is_full) cur_sleep |= kbit;
                        }
                    }

                    // Phase C: Sound deadlock verification
                    if (!w.stop and S.check_deadlock and is_full and !any_enabled) {
                        var slept_enabled = false;
                        var sm = entry.sleep;
                        while (sm != 0 and !slept_enabled) : (sm &= sm - 1) {
                            const k: usize = @ctz(sm);
                            w.action_succs = 0;
                            w.probe_only = true;
                            S.nextAction(&c, s_ptr, &w, k) catch |e| {
                                if (e == error.MaxMemExceeded) {
                                    res.outcome = .bound;
                                    res.bound = .maxmem;
                                    res.peak_rss_bytes = currentRssBytes();
                                    res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                                    w.stop = true;
                                    break;
                                }
                                if (e == error.EvalFailed) {
                                    if (res.outcome == .ok) {
                                        res.outcome = .eval_error;
                                        res.err_msg = pa.dupe(u8, c.err_msg) catch "";
                                        res.err_line = c.err_line;
                                        res.err_fp = w.cur_fp;
                                    }
                                    w.stop = true;
                                    break;
                                }
                                return e;
                            };
                            if (w.action_succs > 0) slept_enabled = true;
                        }
                        w.probe_only = false;
                        if (!w.stop and !slept_enabled) {
                            res.outcome = .deadlock;
                            res.bad_fp = w.cur_fp;
                            res.bad_parent = w.cur_fp;
                            res.bad_state = PorWorker.copyState(s_ptr);
                            w.stop = true;
                        }
                    }

                    if (w.stop) break;
                }

                res.generated += w.generated;
                res.distinct += w.distinct_added;
                w.generated = 0;
                w.distinct_added = 0;
                if (w.stop) break;
            }

            // 3. Rebuild counterexample trace
            if (res.bad_out and res.outcome == .invariant) {
                if (res.bad_parent == 0) {
                    if (pa.alloc(S.State, 1)) |one| {
                        one[0] = res.bad_state.?;
                        res.trace = one;
                    } else |_| {}
                } else if (visited.path(pa, res.bad_parent)) |fps| {
                    const all = try pa.alloc(u64, fps.len + 1);
                    @memcpy(all[0..fps.len], fps);
                    all[fps.len] = normFp(res.bad_fp);
                    var labs: []u32 = &.{};
                    res.trace = replayL(all, pa, &labs) catch null;
                    if (res.trace != null) res.trace_labels = labs;
                } else |_| {}
            } else if (res.outcome == .invariant or res.outcome == .deadlock) {
                if (visited.path(pa, res.bad_fp)) |fps| {
                    var labs: []u32 = &.{};
                    res.trace = replayL(fps, pa, &labs) catch null;
                    if (res.trace != null) res.trace_labels = labs;
                } else |_| {}
            } else if (res.outcome == .eval_error and res.err_fp != 0) {
                if (visited.path(pa, res.err_fp)) |fps| {
                    var labs: []u32 = &.{};
                    res.trace = replayL(fps, pa, &labs) catch null;
                    if (res.trace != null) res.trace_labels = labs;
                } else |_| {}
            }
            return res;
        }

        fn runVisited(opts: RunOpts) !Result(S) {
            const will_keyed = opts.threads > 1 and !opts.fast;
            if ((comptime !S.has_live) and !will_keyed) {
                const r = try runMode(opts, false, false);
                if (r.outcome == .ok or r.outcome == .bound or r.trace != null or (r.outcome == .eval_error and r.err_fp == 0))
                    return r;
                var replay_opts = opts;
                replay_opts.progress = false;
                return runMode(replay_opts, false, true);
            }
            return runMode(opts, false, true);
        }

        fn runMode(opts: RunOpts, comptime use_dense: bool, keep_parents: bool) !Result(S) {
            const threads = opts.threads;
            var res = Result(S){};
            const will_partitioned = (comptime isFixedState(S.State)) and !use_dense and !keep_parents and opts.fast and !S.has_graph and S.nacts == 0 and threads > 1 and threads <= Visited.num_shards;
            const single_writer = !use_dense and !keep_parents and (threads == 1 or will_partitioned);
            var visited: Visited = if (use_dense) .{} else try Visited.initMode(1 << 19, keep_parents, single_writer);
            visited.max_mem_bytes = opts.max_mem_bytes orelse 0;
            defer if (!use_dense and !keep_parents and res.outcome != .ok and res.outcome != .bound) visited.deinit();
            if (use_dense and overMaxMem(opts.max_mem_bytes, ((S.dense_space + 63) / 64) * @sizeOf(u64))) {
                res.outcome = .bound;
                res.bound = .maxmem;
                res.peak_rss_bytes = currentRssBytes();
                res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                return res;
            }
            var dense: DenseVisited = if (use_dense) try DenseVisited.init(S.dense_space) else .{};
            defer if (use_dense) dense.deinit();
            const constrained = S.cactive.len > 0 or S.aactive.len > 0;
            const will_keyed = !use_dense and threads > 1 and !opts.fast;
            const use_fixed_shards = use_dense or ((comptime isFixedState(S.State)) and !will_keyed);
            var last_progress: f64 = 0;
            var sh = Shared{
                .visited = &visited,
                .dense = if (use_dense) &dense else null,
                .use_dense = use_dense,
                .use_fixed_shards = use_fixed_shards,
                .use_partitioned = false, // enabled after Init so Init runs single-threaded
                .can_batch = false, // enabled after Init so Init error ordering stays exact
                .result = &res,
                .constrained = constrained,
                .opts = opts,
            };
            const workers = try pa.alloc(Worker, threads);
            defer pa.free(workers);
            sh.workers = workers;
            const npw: usize = if (S.has_live) (S.npreds + 63) / 64 else 0;
            for (workers) |*w| {
                const ob: []?*PartBlock = if (will_partitioned) blk: {
                    const arr = try pa.alloc(?*PartBlock, threads);
                    @memset(arr, null);
                    break :blk arr;
                } else &.{};
                w.* = .{ .sh = &sh, .arena = .init(pa), .pbits = try pa.alloc(u64, npw), .outboxes = ob };
            }
            defer for (workers) |*w| {
                w.arena.deinit();
                w.inv_arena.deinit();
                w.out.deinit(pa);
                w.offsets.deinit(pa);
                w.out_states.deinit(pa);
                w.fails.deinit(pa);
                w.out_fps.deinit(pa);
                w.out_keys.deinit(pa);
                w.sorted.deinit(pa);
                if (w.outboxes.len > 0) pa.free(w.outboxes);
                for (w.slabs.items) |sl| pa.free(sl);
                w.slabs.deinit(pa);
                if (w.pbits.len > 0) pa.free(w.pbits);
            };

            {
                const w = &workers[0];
                var c = Ctx{ .a = w.arena.allocator() };
                w.ctx = &c;
                S.init(&c, w) catch |e| {
                    if (e != error.EvalFailed) return e;
                    if (use_dense) w.flushLocalDistinct();
                    // an invariant of an initial state could not be evaluated: among the fails
                    if (settle(workers, &res).key != Key.none) {
                        if (res.outcome == .invariant) {
                            // an earlier initial state broke an invariant
                            const one = try pa.alloc(S.State, 1);
                            one[0] = res.bad_state.?;
                            res.trace = one;
                            res.generated = w.generated;
                        }
                        return res;
                    }
                    res.outcome = .eval_error;
                    res.err_msg = try pa.dupe(u8, c.err_msg);
                    res.err_line = c.err_line;
                    return res;
                };
                if (use_dense) w.flushLocalDistinct();
                _ = settle(workers, &res);
                res.generated += w.generated;
                w.generated = 0;
                if (comptime S.has_graph) if (res.outcome == .ok) {
                    try sh.order.appendSlice(pa, w.out_fps.items);
                };
            }
            if (!use_dense and will_keyed) try visited.keyed();
            sh.use_partitioned = will_partitioned;
            sh.can_batch = !use_dense and !will_partitioned and opts.fast and !S.has_graph and S.nacts == 0;

            var frontier: std.ArrayList([]const u8) = .empty;
            defer frontier.deinit(pa);
            var prev: std.ArrayList(std.ArrayList(u8)) = .empty;
            defer {
                for (prev.items) |*b| b.deinit(pa);
                prev.deinit(pa);
            }
            var prev_states: []std.ArrayList(S.State) = if (use_fixed_shards) try pa.alloc(std.ArrayList(S.State), threads) else &.{};
            if (use_fixed_shards) for (prev_states) |*ps| {
                ps.* = .empty;
            };
            defer if (use_fixed_shards) {
                for (prev_states) |*ps| ps.deinit(pa);
                pa.free(prev_states);
            };
            sh.fixed_shards = if (use_fixed_shards) try pa.alloc([]const S.State, threads) else &.{};
            defer if (use_fixed_shards) pa.free(sh.fixed_shards);
            sh.fixed_ends = if (use_fixed_shards) try pa.alloc(usize, threads) else &.{};
            defer if (use_fixed_shards) pa.free(sh.fixed_ends);

            sh.lists = try pa.alloc([]const KeyedState, threads);
            defer pa.free(sh.lists);
            defer sh.next.deinit(pa);
            defer sh.next_fps.deinit(pa);
            defer sh.order.deinit(pa);
            for (workers, 0..) |*w, i| w.part = i;
            sh.threads = threads;
            const pool: []std.Thread = if (threads > 1) try pa.alloc(std.Thread, threads - 1) else &.{};
            defer if (threads > 1) pa.free(pool);
            for (pool, workers[1..]) |*t, *w| t.* = try std.Thread.spawn(.{}, Worker.poolLoop, .{w});
            defer if (pool.len > 0) {
                sh.pool_stop.store(true, .release);
                sh.level_barrier.wait(opts.io, threads);
                for (pool) |t| t.join();
            };
            // Early liveness: when the stored states have doubled since the last
            // time, look for a violation among the states expanded so far.
            var next_live_check: usize = 20000;
            while (true) {
                var level_count: usize = 0;
                if (use_fixed_shards) {
                    var total_n: usize = 0;
                    const max_retain_bytes: usize = (64 << 20) / @max(threads, 1);
                    const elem_sz: usize = @max(@sizeOf(S.State), 1);
                    for (workers, 0..) |*w, i| {
                        std.mem.swap(std.ArrayList(S.State), &prev_states[i], &w.out_states);
                        if (w.out_states.capacity * elem_sz > max_retain_bytes) {
                            w.out_states.deinit(pa);
                            w.out_states = .empty;
                        } else {
                            w.out_states.clearRetainingCapacity();
                        }
                        w.out_fps.clearRetainingCapacity();
                        sh.fixed_shards[i] = prev_states[i].items;
                        total_n += prev_states[i].items.len;
                        sh.fixed_ends[i] = total_n;
                    }
                    sh.fixed_total = total_n;
                    level_count = total_n;
                } else {
                    for (prev.items) |*b| b.deinit(pa);
                    prev.clearRetainingCapacity();
                    if (sh.keyed) {
                        // a keyed level: the workers merged its states in the
                        // order one worker finds them
                        std.mem.swap(std.ArrayList([]const u8), &frontier, &sh.next);
                        frontier.shrinkRetainingCapacity(sh.next_len.load(.monotonic));
                    } else {
                        frontier.clearRetainingCapacity();
                        var total_n: usize = 0;
                        for (workers) |*w| total_n += w.offsets.items.len;
                        try frontier.ensureTotalCapacity(pa, total_n);
                        for (workers) |*w| {
                            for (w.offsets.items, 0..) |off, i| {
                                const end = if (i + 1 < w.offsets.items.len) w.offsets.items[i + 1] else w.out.items.len;
                                frontier.appendAssumeCapacity(w.out.items[off..end]);
                            }
                        }
                    }
                    for (workers) |*w| {
                        try prev.append(pa, w.out);
                        w.out = .empty;
                        w.offsets.clearRetainingCapacity();
                        w.out_fps.clearRetainingCapacity();
                        w.out_keys.clearRetainingCapacity();
                        w.sorted.clearRetainingCapacity();
                    }
                    level_count = frontier.items.len;
                }
                res.distinct += level_count;
                if (level_count > 0) res.depth += 1;
                if (res.outcome != .ok or level_count == 0) {
                    res.queue_left = level_count;
                    break;
                }
                if (opts.progress) progress(opts, &last_progress, &res, level_count);
                const stop_at: Bound = if (opts.max_depth != null and res.depth >= opts.max_depth.?)
                    .maxdepth
                else if (opts.max_states != null and res.distinct >= opts.max_states.?)
                    .maxstates
                else if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?)
                    .timeout
                else if (overMaxMem(opts.max_mem_bytes, 0))
                    .maxmem
                else
                    .none;
                if (stop_at != .none) {
                    res.outcome = .bound;
                    res.bound = stop_at;
                    if (stop_at == .maxmem) {
                        res.peak_rss_bytes = currentRssBytes();
                        res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                    }
                    res.queue_left = level_count;
                    break;
                }
                if (!use_dense and !visited.single_writer) {
                    visited.growOverloaded(batch_cap) catch |e| switch (e) {
                        error.MaxMemExceeded => {
                            res.outcome = .bound;
                            res.bound = .maxmem;
                            res.peak_rss_bytes = currentRssBytes();
                            res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                            res.queue_left = level_count;
                            break;
                        },
                        else => return e,
                    };
                }
                sh.frontier = frontier.items;
                sh.cursor.store(0, .monotonic);
                sh.fail_key.store(Key.none, .monotonic);
                sh.next_len.store(0, .monotonic);
                sh.keyed = will_keyed;
                if (sh.keyed) {
                    pa.free(sh.level_fps);
                    pa.free(sh.gen_at);
                    sh.level_fps = try pa.alloc(u64, level_count);
                    sh.gen_at = try pa.alloc(u32, level_count);
                    @memset(sh.level_fps, 0);
                    @memset(sh.gen_at, 0);
                }
                for (workers) |*w| {
                    w.expanded = 0;
                    w.arena_states = 0;
                }
                if (threads == 1 or (use_dense and level_count < 4096)) {
                    workers[0].run();
                } else {
                    sh.level_barrier.wait(opts.io, threads);
                    workers[0].run();
                    sh.level_barrier.wait(opts.io, threads);
                }
                const won = settle(workers, &res);
                var hit_maxmem = false;
                for (workers) |*w| if (w.err) |e| {
                    if (e == error.DenseOverflow) return error.DenseOverflow;
                    if (e == error.MaxMemExceeded) {
                        hit_maxmem = true;
                        continue;
                    }
                    if (res.outcome == .ok) return e;
                };
                if (hit_maxmem and res.outcome == .ok) {
                    _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(Bound.maxmem), .monotonic, .monotonic);
                }
                if (sh.keyed and won.key != Key.none) {
                    // what one worker would have done up to the error: the
                    // states before it, and the one it is in up to `cut`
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
                if (res.outcome == .ok and sh.bound_hit.load(.monotonic) != 0) {
                    res.outcome = .bound;
                    res.bound = @fromBackingInt(@intCast(sh.bound_hit.load(.monotonic)));
                    if (res.bound == .maxmem) {
                        res.peak_rss_bytes = currentRssBytes();
                        res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                    }
                    var done: u64 = 0;
                    for (workers) |*w| done += w.expanded;
                    res.queue_left = level_count - done;
                    for (workers) |*w| {
                        res.distinct += w.nStored();
                        res.queue_left += w.nStored();
                    }
                    break;
                }
                if (res.outcome != .ok) {
                    for (workers) |*w| res.distinct += w.nStored();
                    break;
                }
                if (comptime S.has_graph) {
                    if (sh.keyed) {
                        try sh.order.appendSlice(pa, sh.next_fps.items[0..sh.next_len.load(.monotonic)]);
                    } else {
                        for (workers) |*w| try sh.order.appendSlice(pa, w.out_fps.items);
                    }
                }
                if (comptime S.has_live) {
                    const stored = visited.count.load(.monotonic);
                    // a [][A]_v violation seen while expanding is a real one: stop now
                    if (sh.act_viol != null or (S.has_graph and stored >= next_live_check)) {
                        next_live_check = stored * 2;
                        const hit = liveCheck(&visited, &sh, workers, npw, &res, true) catch |e| switch (e) {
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
            if (use_dense) return res;
            if (!keep_parents) {
                if (res.bad_out and res.outcome == .invariant and res.bad_parent == 0) {
                    if (pa.alloc(S.State, 1)) |one| {
                        one[0] = res.bad_state.?;
                        res.trace = one;
                    } else |_| {}
                }
                return res;
            }
            if (res.bad_out and res.outcome == .invariant) {
                // outside the model: not stored; the trace is the parent's, then this state
                if (res.bad_parent == 0) {
                    if (pa.alloc(S.State, 1)) |one| {
                        one[0] = res.bad_state.?;
                        res.trace = one;
                    } else |_| {}
                } else if (visited.path(pa, res.bad_parent)) |fps| {
                    const all = try pa.alloc(u64, fps.len + 1);
                    @memcpy(all[0..fps.len], fps);
                    all[fps.len] = normFp(res.bad_fp);
                    var labs: []u32 = &.{};
                    res.trace = replayL(all, pa, &labs) catch null;
                    if (res.trace != null) res.trace_labels = labs;
                } else |_| {}
            } else if (res.outcome == .invariant or res.outcome == .deadlock) {
                // Rebuild the counterexample: parent fingerprints back to an
                // initial state, then replay forwards.
                if (visited.path(pa, res.bad_fp)) |fps| {
                    var labs: []u32 = &.{};
                    res.trace = replayL(fps, pa, &labs) catch null;
                    if (res.trace != null) res.trace_labels = labs;
                } else |_| {}
            } else if (res.outcome == .eval_error and res.err_fp != 0) {
                // the path to the state whose expansion failed
                if (visited.path(pa, res.err_fp)) |fps| {
                    var labs: []u32 = &.{};
                    res.trace = replayL(fps, pa, &labs) catch null;
                    if (res.trace != null) res.trace_labels = labs;
                } else |_| {}
            }
            if (comptime S.has_live) if (res.outcome == .ok) {
                // Free peak BFS frontier & worker scratch buffers before building the liveness graph.
                for (prev.items) |*b| b.deinit(pa);
                prev.deinit(pa);
                prev = .empty;
                if (use_fixed_shards) {
                    for (prev_states) |*ps| {
                        ps.deinit(pa);
                        ps.* = .empty;
                    }
                }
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
                    w.out_states.deinit(pa);
                    w.out_states = .empty;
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
                    w.succ_bits.deinit(pa);
                    w.succ_bits = .empty;
                    w.masks.deinit(pa);
                    w.masks = .empty;
                }
                _ = liveCheck(&visited, &sh, workers, npw, &res, false) catch |e| switch (e) {
                    error.OutOfMemory => return e,
                    else => {
                        res.outcome = .eval_error;
                        res.err_msg = @errorName(e);
                    },
                };
            };
            return res;
        }

        /// Builds the state graph from the workers' records and checks the
        /// properties. With `partial` (in the middle of the search), only the
        /// states expanded so far are used, nothing is kept, and TRUE means a
        /// violation was found and put in `res`.
        fn liveCheck(visited: *Visited, sh: *Shared, workers: []Worker, npw: usize, res: *Result(S), partial: bool) !bool {
            var res_labs: []u32 = &.{};
            // [][A]_v violations were seen while searching
            if (sh.act_viol) |av| {
                const fps = try visited.path(pa, av.from);
                const all = try pa.alloc(u64, fps.len + 1);
                @memcpy(all[0..fps.len], fps);
                all[fps.len] = av.to;
                res.trace = try replayL(all, pa, &res_labs);
                res.trace_labels = res_labs;
                res.outcome = .property;
                res.prop_kind = .action_box;
                res.bad_invariant = for (S.props) |pr| {
                    if (pr.kind == .action_box and pr.act == av.act) break pr.name;
                } else "";
                return true;
            }
            if (comptime !S.has_graph) return false;
            const n: usize = visited.count.load(.monotonic);
            const recs = try pa.alloc(*G.Records, workers.len);
            defer pa.free(recs);
            for (recs, workers) |*x, *w| x.* = &w.rec;
            var shard_views: [Visited.num_shards]G.ShardSlice = undefined;
            const ord: ?[]const u64 = if (sh.order.items.len == n) sh.order.items else null;
            var built = G.buildSharded(visited.shardViews(&shard_views), n, recs, npw, S.has_view, ord, !partial) catch |e| {
                if (partial and e == error.BrokenGraph) return false;
                return e;
            };
            defer if (partial) built.free();
            const g = &built.g;
            if (!partial) {
                sh.order.deinit(pa);
                sh.order = .empty;
            }
            const strong: [S.nfair]bool = S.fair_strong;
            const verdict = try G.analyzeAll(g, &strong, S.live_cond_mask, &S.props, &S.auts, if (partial) built.expanded else null);
            switch (verdict) {
                .ok => return false,
                .bad => |b| {
                    const fps = try visited.path(pa, g.fps[b.node]);
                    res.trace = try replayL(fps, pa, &res_labs);
                    res.trace_labels = res_labs;
                    res.outcome = .property;
                    res.prop_kind = S.props[b.prop].kind;
                    res.bad_invariant = S.props[b.prop].name;
                },
                .lasso => |x| {
                    const base = try visited.path(pa, g.fps[x.l.via[0]]);
                    var all: std.ArrayList(u64) = .empty;
                    try all.appendSlice(pa, base);
                    for (x.l.via[1..]) |u| try all.append(pa, g.fps[u]);
                    for (x.l.cycle[1..]) |u| try all.append(pa, g.fps[u]);
                    if (!x.l.stutter and !x.l.finite) res.back_to = base.len - 1 + x.l.via.len - 1;
                    res.trace = try replayLasso(visited, all.items, res.back_to, pa, &res_labs, &res.jumped);
                    res.trace_labels = res_labs;
                    res.outcome = .property;
                    res.prop_kind = S.props[x.prop].kind;
                    res.bad_invariant = S.props[x.prop].name;
                    res.stutter = x.l.stutter;
                },
            }
            return true;
        }
    };
}

/// Deep-copies any compiled value into allocator `a` (zero-cost no-op for fixed states).
pub fn copyVal(comptime T: type, a: std.mem.Allocator, v: T) std.mem.Allocator.Error!T {
    if (comptime isFixedState(T)) return v;
    switch (@typeInfo(T)) {
        .bool, .int, .@"enum" => return v,
        .array => |arr| {
            var res: T = undefined;
            for (&res, v) |*d, e| d.* = try copyVal(arr.child, a, e);
            return res;
        },
        .pointer => |p| {
            const out = try a.alloc(p.child, v.len);
            for (out, v) |*d, e| d.* = try copyVal(p.child, a, e);
            return out;
        },
        .@"struct" => |s| {
            var res: T = undefined;
            inline for (s.field_names, s.field_types) |f, FT| {
                @field(res, f) = try copyVal(FT, a, @field(v, f));
            }
            return res;
        },
        .@"union" => return switch (v) {
            .boolean, .int, .str => v,
            .set => |xs| .{ .set = try copyVal([]const Val, a, xs) },
            .seq => |xs| .{ .seq = try copyVal([]const Val, a, xs) },
            .func => |f| .{ .func = try copyVal(Fn(Val, Val), a, f) },
        },
        else => @compileError("cannot copy " ++ @typeName(T)),
    }
}

pub const SimOpts = struct {
    num: u64 = 1000,
    depth: u64 = 100,
    seed: u64 = 1,
    threads: usize = 1,
    io: std.Io,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    guided: bool = false,
};

pub const SimOutcome = enum { ok, invariant, deadlock, eval_error, timeout, maxmem };

pub fn SimResult(comptime S: type) type {
    return struct {
        outcome: SimOutcome = .ok,
        name: []const u8 = "",
        err_msg: []const u8 = "",
        err_line: u32 = 0,
        generated: u64 = 0,
        depth: u64 = 0,
        traces: u64 = 0,
        seed: u64 = 0,
        guided: bool = false,
        coverage_buckets: u64 = 0,
        peak_rss_bytes: u64 = 0,
        max_mem_bytes: u64 = 0,
        trace: ?[]const S.State = null,
        labels: ?[]const u32 = null,
    };
}

/// Structural state quantization for compiled coverage-guided simulation (`-guided`).
/// Captures compact qualitative features (zero/one/boundary ints, enum tags, set/seq
/// emptiness & cardinality buckets) at zero runtime reflection cost via comptime specialization.
fn quantizeVal(comptime T: type, v: T) u64 {
    if (T == bool) return if (v) 1 else 0;
    if (T == Str) return @as(u64, @backingInt(v)) +% 17;
    if (T == Val) {
        return switch (v) {
            .boolean => |b| if (b) 1 else 0,
            .int => |x| quantizeInt(x),
            .str => |id| mix(0x101, @backingInt(id)),
            .set => |xs| mix(0x303, quantizeLen(xs.len)),
            .seq => |xs| blk: {
                var h = mix(0x404, quantizeLen(xs.len));
                if (xs.len > 0) h = mix(h, quantizeVal(Val, xs[0]));
                break :blk h;
            },
            .func => |f| blk: {
                var h = mix(0x505, quantizeLen(f.keys.len));
                for (f.vals[0..@min(f.vals.len, 4)]) |fv| h = mix(h, quantizeVal(Val, fv));
                break :blk h;
            },
        };
    }
    return switch (@typeInfo(T)) {
        .int => quantizeInt(@as(i64, @intCast(v))),
        .@"enum" => @as(u64, @backingInt(v)) +% 31,
        .optional => if (v) |x| mix(0x606, quantizeVal(@typeInfo(T).optional.child, x)) else 0x600,
        .array => |arr| blk: {
            var h: u64 = 0x707;
            const lim = @min(arr.len, 8);
            for (v[0..lim]) |el| h = mix(h, quantizeVal(arr.child, el));
            break :blk h;
        },
        .pointer => |ptr| switch (ptr.size) {
            .slice => blk: {
                var h = mix(0x808, quantizeLen(v.len));
                if (v.len > 0) h = mix(h, quantizeVal(ptr.child, v[0]));
                if (v.len > 1) h = mix(h, quantizeVal(ptr.child, v[v.len - 1]));
                break :blk h;
            },
            else => 0,
        },
        .@"struct" => |st| blk: {
            if (@hasField(T, "bits") and @TypeOf(@field(v, "bits")) == u64) {
                const pc = @popCount(v.bits);
                break :blk mix(quantizeLen(pc), v.bits & 0xFF);
            }
            if (@hasField(T, "words")) {
                var pc: usize = 0;
                for (v.words) |wd| pc += @popCount(wd);
                break :blk mix(quantizeLen(pc), v.words[0] & 0xFF);
            }
            if (@hasField(T, "vals") and @hasField(T, "keys")) {
                var h = mix(0x909, quantizeLen(v.vals.len));
                for (v.vals[0..@min(v.vals.len, 6)]) |fv| h = mix(h, quantizeVal(@TypeOf(fv), fv));
                break :blk h;
            }
            if (@hasField(T, "v") and st.field_names.len == 1) {
                break :blk quantizeVal(@TypeOf(v.v), v.v);
            }
            var h: u64 = 0x517cc1b727220a95;
            inline for (st.field_names, st.field_types) |f, FT| {
                h = mix(h, quantizeVal(FT, @field(v, f)));
            }
            break :blk h;
        },
        else => 0,
    };
}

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

/// Multi-worker native compiled random simulation (`-simulate`).
pub fn Simulate(comptime S: type) type {
    return struct {
        const pa = std.heap.smp_allocator;

        const Collect = struct {
            a: std.mem.Allocator,
            states: std.ArrayList(S.State) = .empty,
            labels: std.ArrayList(u32) = .empty,

            pub fn emit(col: *Collect, st: S.State, comptime _: comptime_int, comptime label: u32) !void {
                try col.states.append(col.a, st);
                try col.labels.append(col.a, label);
            }
        };

        const cov_words = 1024; // 65536 coverage buckets (8 KiB L1-resident bitmap)
        const max_corpus = 128;

        const CorpusEntry = struct {
            trace: []S.State,
            labels: []u32,
            energy: u32,
        };

        fn covBucket(st: S.State, label: u32) u16 {
            const h = mix(quantizeVal(S.State, st), @as(u64, label) *% 0x9e37_79b9_7f4a_7c15);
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

        const SimWorker = struct {
            opts: SimOpts,
            starts: []const S.State,
            constrained: bool,
            quota: u64,
            seed: u64,
            stop: *std.atomic.Value(bool),
            cov: ?*[cov_words]std.atomic.Value(u64) = null,
            res: SimResult(S) = .{},
            arena: std.heap.ArenaAllocator = undefined,
            err: ?anyerror = null,

            fn run(w: *SimWorker) void {
                w.exec() catch |e| {
                    w.err = e;
                    w.stop.store(true, .release);
                };
            }

            fn saveTrace(w: *SimWorker, keep: std.mem.Allocator, trace: []const S.State, labels: []const u32) !void {
                const tr = try keep.alloc(S.State, trace.len);
                for (tr, trace) |*d, s| d.* = try copyVal(S.State, keep, s);
                w.res.trace = tr;
                w.res.labels = try keep.dupe(u32, labels);
                w.res.depth = @max(w.res.depth, trace.len);
            }

            fn exec(w: *SimWorker) !void {
                const keep = w.arena.allocator();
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
                var trace: std.ArrayList(S.State) = .empty;
                var labels: std.ArrayList(u32) = .empty;

                while (w.res.traces < w.quota) {
                    if (w.stop.load(.acquire)) return;
                    if (w.opts.deadline_ns) |dl| if (nowNs(w.opts.io) >= dl) {
                        w.res.outcome = .timeout;
                        w.stop.store(true, .release);
                        return;
                    };
                    if (overMaxMem(w.opts.max_mem_bytes, 0)) {
                        w.res.outcome = .maxmem;
                        w.res.peak_rss_bytes = currentRssBytes();
                        w.res.max_mem_bytes = w.opts.max_mem_bytes orelse 0;
                        w.stop.store(true, .release);
                        return;
                    }
                    _ = trace_arena.reset(.retain_capacity);
                    const ta = trace_arena.allocator();
                    trace = .empty;
                    labels = .empty;

                    // Coverage-guided mode: 70% resume from an energy-weighted interesting
                    // corpus prefix; 30% start fresh from Init.
                    if (w.opts.guided and corpus.items.len > 0 and rnd.uintLessThan(u8, 100) < 70) {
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
                        for (ce.trace) |st| try trace.append(ta, try copyVal(S.State, ta, st));
                        for (ce.labels) |lb| try labels.append(ta, lb);
                    } else {
                        const first = w.starts[rnd.uintLessThan(usize, w.starts.len)];
                        try trace.append(ta, try copyVal(S.State, ta, first));
                        try labels.append(ta, 0);
                        if (w.cov) |cb| _ = markBucket(cb, covBucket(first, 0));
                    }
                    w.res.traces += 1;

                    var d: u64 = if (trace.items.len > 0) trace.items.len - 1 else 0;
                    while (d < w.opts.depth) : (d += 1) {
                        if (d & 255 == 255) {
                            if (w.stop.load(.acquire)) {
                                w.res.depth = @max(w.res.depth, trace.items.len);
                                return;
                            }
                            if (w.opts.deadline_ns) |dl| if (nowNs(w.opts.io) >= dl) {
                                w.res.outcome = .timeout;
                                w.res.depth = @max(w.res.depth, trace.items.len);
                                w.stop.store(true, .release);
                                return;
                            };
                            if (overMaxMem(w.opts.max_mem_bytes, 0)) {
                                w.res.outcome = .maxmem;
                                w.res.peak_rss_bytes = currentRssBytes();
                                w.res.max_mem_bytes = w.opts.max_mem_bytes orelse 0;
                                w.res.depth = @max(w.res.depth, trace.items.len);
                                w.stop.store(true, .release);
                                return;
                            }
                        }
                        _ = step_arena.reset(.retain_capacity);
                        const sa = step_arena.allocator();
                        const cur = &trace.items[trace.items.len - 1];
                        var col = Collect{ .a = sa };
                        var c = Ctx{ .a = sa };
                        S.next(&c, cur, &col) catch |e| {
                            if (e != error.EvalFailed) return e;
                            w.res.outcome = .eval_error;
                            w.res.err_msg = try keep.dupe(u8, c.err_msg);
                            w.res.err_line = c.err_line;
                            try w.saveTrace(keep, trace.items, labels.items);
                            w.stop.store(true, .release);
                            return;
                        };
                        if (col.states.items.len == 0) {
                            if (S.check_deadlock) {
                                w.res.outcome = .deadlock;
                                try w.saveTrace(keep, trace.items, labels.items);
                                w.stop.store(true, .release);
                                return;
                            }
                            break;
                        }
                        var pick_idx: usize = 0;
                        if (!w.constrained) {
                            if (w.cov) |cb| {
                                var novel: std.ArrayList(usize) = .empty;
                                for (col.states.items, col.labels.items, 0..) |st, lb, k| {
                                    if (isBucketNew(cb, covBucket(st, lb))) try novel.append(sa, k);
                                }
                                if (novel.items.len > 0) {
                                    pick_idx = novel.items[rnd.uintLessThan(usize, novel.items.len)];
                                } else {
                                    pick_idx = rnd.uintLessThan(usize, col.states.items.len);
                                }
                            } else {
                                pick_idx = rnd.uintLessThan(usize, col.states.items.len);
                            }
                        } else {
                            var choices: std.ArrayList(usize) = .empty;
                            for (col.states.items, 0..) |*st, k| {
                                const inside = blk: {
                                    const aok = S.actionOk(&c, cur, st) catch |e| {
                                        if (e != error.EvalFailed) return e;
                                        w.res.outcome = .eval_error;
                                        w.res.err_msg = try keep.dupe(u8, c.err_msg);
                                        w.res.err_line = c.err_line;
                                        try w.saveTrace(keep, trace.items, labels.items);
                                        w.stop.store(true, .release);
                                        return;
                                    };
                                    if (!aok) break :blk false;
                                    break :blk S.constraintOk(&c, st) catch |e| {
                                        if (e != error.EvalFailed) return e;
                                        w.res.outcome = .eval_error;
                                        w.res.err_msg = try keep.dupe(u8, c.err_msg);
                                        w.res.err_line = c.err_line;
                                        try w.saveTrace(keep, trace.items, labels.items);
                                        w.stop.store(true, .release);
                                        return;
                                    };
                                };
                                if (inside) {
                                    try choices.append(sa, k);
                                    continue;
                                }
                                w.res.generated += 1;
                                const bad = S.invariant(&c, st) catch |e| {
                                    if (e != error.EvalFailed) return e;
                                    w.res.outcome = .eval_error;
                                    w.res.err_msg = try keep.dupe(u8, c.err_msg);
                                    w.res.err_line = c.err_line;
                                    try w.saveTrace(keep, trace.items, labels.items);
                                    w.stop.store(true, .release);
                                    return;
                                };
                                if (bad) |nm| {
                                    w.res.outcome = .invariant;
                                    w.res.name = nm;
                                    try trace.append(ta, try copyVal(S.State, ta, st.*));
                                    try labels.append(ta, col.labels.items[k]);
                                    try w.saveTrace(keep, trace.items, labels.items);
                                    w.stop.store(true, .release);
                                    return;
                                }
                            }
                            if (choices.items.len == 0) break;
                            if (w.cov) |cb| {
                                var novel: std.ArrayList(usize) = .empty;
                                for (choices.items) |k| {
                                    if (isBucketNew(cb, covBucket(col.states.items[k], col.labels.items[k]))) try novel.append(sa, k);
                                }
                                if (novel.items.len > 0) {
                                    pick_idx = novel.items[rnd.uintLessThan(usize, novel.items.len)];
                                } else {
                                    pick_idx = choices.items[rnd.uintLessThan(usize, choices.items.len)];
                                }
                            } else {
                                pick_idx = choices.items[rnd.uintLessThan(usize, choices.items.len)];
                            }
                        }
                        const st = col.states.items[pick_idx];
                        const lb = col.labels.items[pick_idx];
                        w.res.generated += 1;
                        try trace.append(ta, try copyVal(S.State, ta, st));
                        try labels.append(ta, lb);
                        w.res.depth = @max(w.res.depth, trace.items.len);
                        const bad = S.invariant(&c, &st) catch |e| {
                            if (e != error.EvalFailed) return e;
                            w.res.outcome = .eval_error;
                            w.res.err_msg = try keep.dupe(u8, c.err_msg);
                            w.res.err_line = c.err_line;
                            try w.saveTrace(keep, trace.items, labels.items);
                            w.stop.store(true, .release);
                            return;
                        };
                        if (bad) |nm| {
                            w.res.outcome = .invariant;
                            w.res.name = nm;
                            try w.saveTrace(keep, trace.items, labels.items);
                            w.stop.store(true, .release);
                            return;
                        }
                        // Record novel coverage discovery into bounded corpus queue.
                        if (w.cov) |cb| if (markBucket(cb, covBucket(st, lb)) and trace.items.len < w.opts.depth) {
                            const ctr = try ca.alloc(S.State, trace.items.len);
                            for (ctr, trace.items) |*dst, src| dst.* = try copyVal(S.State, ca, src);
                            const clb = try ca.dupe(u32, labels.items);
                            const entry = CorpusEntry{ .trace = ctr, .labels = clb, .energy = 16 };
                            if (corpus.items.len < max_corpus) {
                                try corpus.append(ca, entry);
                            } else {
                                // Evict lowest-energy corpus entry.
                                var min_i: usize = 0;
                                for (corpus.items, 0..) |ce, ci| if (ce.energy < corpus.items[min_i].energy) {
                                    min_i = ci;
                                };
                                corpus.items[min_i] = entry;
                            }
                        };
                    }
                    w.res.depth = @max(w.res.depth, trace.items.len);
                }
            }
        };

        pub fn run(opts: SimOpts, keep: std.mem.Allocator) !SimResult(S) {
            var res = SimResult(S){ .seed = opts.seed };
            var init_arena = std.heap.ArenaAllocator.init(pa);
            defer init_arena.deinit();
            const ia = init_arena.allocator();
            var inits = Collect{ .a = ia };
            {
                var c = Ctx{ .a = ia };
                S.init(&c, &inits) catch |e| {
                    if (e != error.EvalFailed) return e;
                    res.outcome = .eval_error;
                    res.err_msg = try keep.dupe(u8, c.err_msg);
                    res.err_line = c.err_line;
                    return res;
                };
            }
            res.generated = inits.states.items.len;
            if (inits.states.items.len == 0) return res;
            const constrained = S.cactive.len > 0 or S.aactive.len > 0;
            var starts: std.ArrayList(S.State) = .empty;
            for (inits.states.items) |*st| {
                var c = Ctx{ .a = ia };
                const bad = S.invariant(&c, st) catch |e| {
                    if (e != error.EvalFailed) return e;
                    res.outcome = .eval_error;
                    res.err_msg = try keep.dupe(u8, c.err_msg);
                    res.err_line = c.err_line;
                    res.depth = 1;
                    res.trace = try keep.dupe(S.State, &.{try copyVal(S.State, keep, st.*)});
                    return res;
                };
                if (bad) |nm| {
                    res.outcome = .invariant;
                    res.name = nm;
                    res.depth = 1;
                    res.trace = try keep.dupe(S.State, &.{try copyVal(S.State, keep, st.*)});
                    return res;
                }
                const inside = if (!constrained) true else S.constraintOk(&c, st) catch |e| {
                    if (e != error.EvalFailed) return e;
                    res.outcome = .eval_error;
                    res.err_msg = try keep.dupe(u8, c.err_msg);
                    res.err_line = c.err_line;
                    res.depth = 1;
                    res.trace = try keep.dupe(S.State, &.{try copyVal(S.State, keep, st.*)});
                    return res;
                };
                if (inside) try starts.append(ia, st.*);
            }
            if (starts.items.len == 0) {
                res.outcome = .eval_error;
                res.err_msg = "There is no state satisfying the initial state predicate and the state-constraint(s).";
                res.depth = 1;
                return res;
            }
            const nthreads: usize = @max(1, @min(opts.threads, @as(usize, @intCast(@min(opts.num, 64)))));
            var stop = std.atomic.Value(bool).init(false);
            var cov_bitmap: [cov_words]std.atomic.Value(u64) = undefined;
            if (opts.guided) {
                for (&cov_bitmap) |*cw| cw.* = std.atomic.Value(u64).init(0);
            }
            const ws = try pa.alloc(SimWorker, nthreads);
            defer pa.free(ws);
            for (ws, 0..) |*w, i| {
                const base = opts.num / nthreads;
                const extra: u64 = if (i < opts.num % nthreads) 1 else 0;
                w.* = .{
                    .opts = opts,
                    .starts = starts.items,
                    .constrained = constrained,
                    .quota = base + extra,
                    .seed = if (nthreads == 1) opts.seed else mix(opts.seed, @as(u64, @intCast(i + 1))),
                    .stop = &stop,
                    .cov = if (opts.guided) &cov_bitmap else null,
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
            res.guided = opts.guided;
            if (opts.guided) {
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
            var winner: ?*const SimWorker = null;
            for (ws) |*w| {
                if (w.res.outcome == .ok) continue;
                const w_bound = w.res.outcome == .timeout or w.res.outcome == .maxmem;
                const prev_bound = if (winner) |pw| (pw.res.outcome == .timeout or pw.res.outcome == .maxmem) else true;
                if (winner == null or (prev_bound and !w_bound)) winner = w;
            }
            if (winner) |w| {
                res.outcome = w.res.outcome;
                res.name = w.res.name;
                res.err_msg = if (w.res.err_msg.len > 0) try keep.dupe(u8, w.res.err_msg) else "";
                res.err_line = w.res.err_line;
                res.peak_rss_bytes = w.res.peak_rss_bytes;
                res.max_mem_bytes = w.res.max_mem_bytes;
                if (w.res.trace) |tr| {
                    const out = try keep.alloc(S.State, tr.len);
                    for (out, tr) |*d, s| d.* = try copyVal(S.State, keep, s);
                    res.trace = out;
                }
                if (w.res.labels) |ls| res.labels = try keep.dupe(u32, ls);
            }
            return res;
        }
    };
}

/// Said of a lasso with Result.jumped.
pub const jumped_note = "VIEW merges states that are not alike: a step of this trace leads to a state with the same view as the next one shown, not to that state, so the violation may not be a behavior of the spec. Check without the VIEW to be sure";

/// Writes `s` as a JSON string literal.
pub fn jsonStr(w: *std.Io.Writer, s: []const u8) !void {
    try w.writeByte('"');
    for (s) |c| switch (c) {
        '"' => try w.writeAll("\\\""),
        '\\' => try w.writeAll("\\\\"),
        '\n' => try w.writeAll("\\n"),
        '\r' => try w.writeAll("\\r"),
        '\t' => try w.writeAll("\\t"),
        0...8, 11, 12, 14...31 => try w.print("\\u{x:0>4}", .{c}),
        else => try w.writeByte(c),
    };
    try w.writeByte('"');
}

/// The JSON for a search that ended in a setup problem (stdout, one line).
pub fn jsonSetupError(io: std.Io, kind: []const u8, msg: []const u8) void {
    var buf: [1024]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    const w = &fw.interface;
    w.writeAll("{\"status\":\"setup-error\",\"kind\":") catch return;
    jsonStr(w, kind) catch return;
    w.writeAll(",\"message\":") catch return;
    jsonStr(w, msg) catch return;
    w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ version, schema }) catch return;
    w.flush() catch return;
}

/// Where a compiled spec that ends with 97 says what did not fit.
pub fn spillPath(a: std.mem.Allocator, consts: []const u8) ![]const u8 {
    return std.fmt.allocPrint(a, "{s}.spill", .{consts});
}

/// main() of a compiled spec: same output and exit codes as tlz.
pub fn main(comptime S: type, init: std.process.Init) !u8 {
    return mainInner(S, init) catch |e| {
        const args = init.minimal.args.toSlice(init.arena.allocator()) catch return e;
        if (e == error.BitSetOverflow) {
            // tlz compiles the spec again without what did not hold (see spillPath)
            for (args, 0..) |x, i| if (std.mem.eql(u8, x, "-consts") and i + 1 < args.len) {
                var nb: [16]u8 = undefined;
                const code = spilled.load(.monotonic);
                if (code == 0) break;
                const path = spillPath(init.arena.allocator(), args[i + 1]) catch break;
                std.Io.Dir.cwd().writeFile(init.io, .{ .sub_path = path, .data = std.fmt.bufPrint(&nb, "{d}", .{code - 1}) catch break }) catch {};
            };
            return 97;
        }
        // with -json, even an internal error ends in one JSON object
        const json = for (args) |x| {
            if (std.mem.eql(u8, x, "-json") or std.mem.eql(u8, x, "--json") or std.mem.eql(u8, x, "-json=stream") or std.mem.eql(u8, x, "--json=stream")) break true;
        } else false;
        if (!json) return e;
        var buf: [512]u8 = undefined;
        var fw = std.Io.File.stdout().writerStreaming(init.io, &buf);
        fw.interface.print("\n{{\"status\":\"error\",\"message\":\"internal error in the compiled checker: {s}\",\"hint\":\"OutOfMemory: add a CONSTRAINT or use -maxstates; otherwise a bug in tlz (rerun with -interp)\",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0,\"path\":\"compiled\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ @errorName(e), version, schema }) catch return e;
        fw.interface.flush() catch return e;
        return 255;
    };
}

fn mainInner(comptime S: type, init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    var threads: usize = std.Thread.getCpuCount() catch 1;
    var consts_path: []const u8 = "consts.bin";
    var json = false;
    var no_deadlock = false;
    var sim_mode = false;
    var sim_guided = false;
    var mutant_sweep = false;
    var trace_diff = false;
    var inductive_mode = false;
    var sim_num: u64 = 1000;
    var sim_depth: u64 = 100;
    var sim_seed: u64 = 1;
    var ro = RunOpts{ .threads = 1, .io = io };
    // -file, once per file: the spec, then the modules it extends (their
    // lines are numbered from k * line_stride)
    var spec_files: [64][]const u8 = undefined;
    var nfiles: usize = 0;
    var i: usize = 1;
    while (i < args.len) : (i += 1) {
        const x = args[i];
        if (std.mem.eql(u8, x, "-workers") or std.mem.eql(u8, x, "--workers")) {
            i += 1;
            if (i < args.len and !std.mem.eql(u8, args[i], "auto")) threads = try std.fmt.parseInt(usize, args[i], 10);
        } else if (std.mem.eql(u8, x, "-consts") or std.mem.eql(u8, x, "--consts")) {
            i += 1;
            if (i < args.len) consts_path = args[i];
        } else if (std.mem.eql(u8, x, "-config") or std.mem.eql(u8, x, "--config")) {
            i += 1; // the cfg is already in consts.bin
        } else if (std.mem.eql(u8, x, "-json") or std.mem.eql(u8, x, "--json")) {
            json = true;
        } else if (std.mem.eql(u8, x, "-deadlock") or std.mem.eql(u8, x, "--deadlock")) {
            no_deadlock = true;
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-file")) {
            i += 1;
            if (nfiles < spec_files.len) {
                spec_files[nfiles] = args[i];
                nfiles += 1;
            }
        } else if (std.mem.eql(u8, x, "-progress")) {
            ro.progress = true;
        } else if (std.mem.eql(u8, x, "-fast") or std.mem.eql(u8, x, "--fast")) {
            ro.fast = true;
        } else if (std.mem.eql(u8, x, "-deterministic") or std.mem.eql(u8, x, "--deterministic")) {
            ro.fast = false;
        } else if (std.mem.eql(u8, x, "-trace-diff") or std.mem.eql(u8, x, "--trace-diff")) {
            trace_diff = true;
        } else if (std.mem.eql(u8, x, "-mutant-sweep") or std.mem.eql(u8, x, "--mutant-sweep")) {
            mutant_sweep = true;
        } else if (std.mem.eql(u8, x, "-inductive") or std.mem.eql(u8, x, "--inductive")) {
            inductive_mode = true;
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-simulate")) {
            i += 1;
            sim_mode = true;
            sim_num = try std.fmt.parseInt(u64, args[i], 10);
        } else if (std.mem.eql(u8, x, "-guided") or std.mem.eql(u8, x, "--guided")) {
            sim_guided = true;
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-depth")) {
            i += 1;
            sim_depth = try std.fmt.parseInt(u64, args[i], 10);
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-seed")) {
            i += 1;
            sim_seed = try std.fmt.parseInt(u64, args[i], 10);
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-maxstates")) {
            i += 1;
            ro.max_states = try std.fmt.parseInt(u64, args[i], 10);
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-maxdepth")) {
            i += 1;
            ro.max_depth = try std.fmt.parseInt(u64, args[i], 10);
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-timeout")) {
            i += 1;
            const t = try std.fmt.parseFloat(f64, args[i]);
            if (std.math.isFinite(t) and t >= 0 and t < 1e9)
                ro.deadline_ns = nowNs(io) + @as(i96, @intFromFloat(t * 1e9));
        } else if (i + 1 < args.len and std.mem.eql(u8, x, "-maxmem")) {
            i += 1;
            ro.max_mem_bytes = parseMemLimit(io, args[i]) catch null;
        }
    }
    const t0 = std.Io.Timestamp.now(io, .awake);
    ro.threads = threads;
    ro.json = json;
    ro.t0 = t0;
    // the cfg: names, then constants
    const blob = std.Io.Dir.cwd().readFileAlloc(io, consts_path, a, .limited(1 << 26)) catch {
        if (json) {
            jsonSetupError(io, "config", "cannot read the constants file");
        } else std.debug.print("Error: cannot read {s}\n", .{consts_path});
        return 151;
    };
    var rd = Reader{ .b = blob };
    const names = try a.alloc([]const u8, rd.getVar());
    for (names) |*nm| {
        const n = rd.getVar();
        nm.* = blob[rd.i..][0..n];
        rd.i += n;
    }
    S.names = names;
    try S.loadConsts(&rd, a);
    S.check_deadlock = rd.b[rd.i] != 0 and !no_deadlock;
    rd.i += 1;
    const act = try a.alloc(u32, rd.getVar());
    for (act) |*x| x.* = @intCast(rd.getVar());
    S.active = act;
    const cons = try a.alloc(u32, rd.getVar());
    for (cons) |*x| x.* = @intCast(rd.getVar());
    S.cactive = cons;
    const acons = try a.alloc(u32, rd.getVar());
    for (acons) |*x| x.* = @intCast(rd.getVar());
    S.aactive = acons;
    const orbits = try a.alloc([]const u32, rd.getVar());
    for (orbits) |*orb| {
        const t = try a.alloc(u32, rd.getVar());
        for (t) |*x| x.* = @intCast(rd.getVar());
        orb.* = t;
    }
    S.sym_orbits = orbits;
    const maps = try a.alloc([]const u32, rd.getVar());
    for (maps) |*m| {
        const t = try a.alloc(u32, rd.getVar());
        for (t) |*x| x.* = @intCast(rd.getVar());
        m.* = t;
    }
    S.sym_maps = maps;
    const fields = @typeInfo(S.State).@"struct";
    var obuf: [4096]u8 = undefined;
    var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
    const w = &ofw.interface;
    {
        var c = Ctx{ .a = a };
        S.setup(&c) catch |e| {
            if (e != error.EvalFailed) return e;
            if (json) {
                try w.print("{{\"status\":\"error\",\"message\":", .{});
                try jsonStr(w, c.err_msg);
                if (c.err_line > 0) try w.print(",\"line\":{d}", .{c.err_line % line_stride});
                try w.print(",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0,\"path\":\"compiled\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ version, schema });
                try w.flush();
            } else std.debug.print("Error: line {d}: {s}\n", .{ c.err_line % line_stride, c.err_msg });
            return 255;
        };
    }
    if (mutant_sweep) {
        if (comptime @hasDecl(S, "num_mutants") and S.num_mutants > 0) {
            for (1..S.num_mutants + 1) |mid| {
                S.active_mutant = @intCast(mid);
                var mro = ro;
                mro.progress = false;
                mro.fast = true;
                const mres = Search(S).run(mro) catch |e| {
                    try w.print("{{\"mutant\":{d},\"outcome\":\"eval-error\",\"message\":", .{mid});
                    try jsonStr(w, @errorName(e));
                    try w.writeAll(",\"distinct\":0}\n");
                    continue;
                };
                const bucket: []const u8 = switch (mres.outcome) {
                    .invariant, .property, .deadlock => "killed",
                    .ok => "survived",
                    .eval_error => "eval-error",
                    .bound => "bound-hit",
                };
                try w.print("{{\"mutant\":{d},\"outcome\":\"{s}\"", .{ mid, bucket });
                if (mres.outcome == .invariant or mres.outcome == .property) {
                    try w.writeAll(",\"law\":");
                    try jsonStr(w, mres.bad_invariant);
                } else if (mres.outcome == .deadlock) {
                    try w.writeAll(",\"law\":\"<deadlock>\"");
                } else if (mres.outcome == .eval_error) {
                    try w.writeAll(",\"message\":");
                    try jsonStr(w, mres.err_msg);
                }
                try w.print(",\"distinct\":{d}}}\n", .{mres.distinct});
            }
            try w.flush();
            return 0;
        }
    }
    if (sim_mode) {
        const sres = try Simulate(S).run(.{
            .num = sim_num,
            .depth = sim_depth,
            .seed = sim_seed,
            .threads = threads,
            .io = io,
            .deadline_ns = ro.deadline_ns,
            .max_mem_bytes = ro.max_mem_bytes,
            .guided = sim_guided,
        }, a);
        const secs = @as(f64, @floatFromInt(t0.durationTo(std.Io.Timestamp.now(io, .awake)).nanoseconds)) / 1e9;
        const scode: u8 = switch (sres.outcome) {
            .ok => 0,
            .invariant => 12,
            .deadlock => 11,
            .eval_error => 255,
            .timeout, .maxmem => 98,
        };
        if (json) {
            const sim_is_cti = inductive_mode and sres.outcome == .invariant and sres.trace != null and sres.trace.?.len >= 2;
            try w.writeAll("{\"status\":");
            try w.writeAll(switch (sres.outcome) {
                .ok => "\"ok\"",
                .invariant => if (sim_is_cti) "\"cti\"" else if (sres.trace != null and sres.trace.?.len == 1) "\"invariant-init\"" else "\"invariant\"",
                .deadlock => "\"deadlock\"",
                .eval_error => "\"error\"",
                .timeout => "\"incomplete\",\"reason\":\"timeout\"",
                .maxmem => "\"incomplete\",\"reason\":\"maxmem\"",
            });
            if (sres.outcome == .maxmem) {
                try w.print(",\"peakRssBytes\":{d},\"maxMemBytes\":{d}", .{ sres.peak_rss_bytes, sres.max_mem_bytes });
            }
            if (sres.outcome == .invariant) {
                try w.writeAll(",\"name\":");
                try jsonStr(w, sres.name);
            }
            if (sres.outcome == .eval_error) {
                try w.writeAll(",\"message\":");
                try jsonStr(w, sres.err_msg);
                const k = sres.err_line / line_stride;
                if (k < nfiles) {
                    try w.writeAll(",\"file\":");
                    try jsonStr(w, spec_files[k]);
                }
                if (sres.err_line > 0) try w.print(",\"line\":{d}", .{sres.err_line % line_stride});
            }
            try w.print(",\"mode\":\"simulate\",\"generated\":{d},\"distinct\":-1,\"queue\":-1,\"depth\":{d},\"traces\":{d},\"seed\":{d}", .{ sres.generated, sres.depth, sres.traces, sres.seed });
            if (sres.guided) try w.print(",\"guided\":true,\"coverageBuckets\":{d}", .{sres.coverage_buckets});
            if (sres.outcome == .maxmem) {
                var mbuf: [32]u8 = undefined;
                try w.print(",\"hint\":\"Memory limit ({s}) reached. Try -reduce, narrower constants/bounds, or -maxstates.\"", .{formatMemBytes(&mbuf, sres.max_mem_bytes)});
            } else if (sres.outcome == .ok or sres.outcome == .timeout)
                try w.writeAll(",\"hint\":\"simulation samples random behaviours: no error in them is not a proof that the spec is correct. Run without -simulate (with -maxstates or -timeout if the state space is large) for a full check\"");
            if (comptime S.has_live) if (S.props.len > 0) {
                try w.writeAll(",\"propertiesNotChecked\":[");
                for (S.props, 0..) |pr, k| {
                    if (k > 0) try w.writeByte(',');
                    try jsonStr(w, pr.name);
                }
                try w.writeByte(']');
            };
            if (sres.trace) |trace| {
                try w.writeAll(",\"trace\":[");
                for (trace, 0..) |st, k| {
                    if (k > 0) try w.writeByte(',');
                    if (k == 0) try w.writeAll("{\"action\":null") else {
                        try w.writeAll("{\"action\":");
                        try jsonStr(w, S.stepName(if (sres.labels) |ls| ls[k] else 0));
                        try w.writeAll(",\"changed\":[");
                        var n: usize = 0;
                        inline for (fields.field_names, fields.field_types) |f, FT| {
                            if (!eql(FT, @field(st, f), @field(trace[k - 1], f))) {
                                if (n > 0) try w.writeByte(',');
                                try jsonStr(w, f);
                                n += 1;
                            }
                        }
                        try w.writeByte(']');
                    }
                    try w.writeAll(",\"state\":{");
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                        if (fi > 0) try w.writeByte(',');
                        try jsonStr(w, f);
                        try w.writeByte(':');
                        if (comptime @hasDecl(S, "table_vars") and fi < S.table_vars.len and S.table_vars[fi]) {
                            try printTableJson(FT, @field(st, f), S.names, w);
                        } else {
                            try printJson(FT, @field(st, f), S.names, w);
                        }
                    }
                    try w.writeAll("},\"stateText\":{");
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                        if (fi > 0) try w.writeByte(',');
                        try jsonStr(w, f);
                        try w.writeByte(':');
                        var vb: std.Io.Writer.Allocating = .init(a);
                        defer vb.deinit();
                        try printS(FT, S.var_shapes[fi], @field(st, f), S.names, &vb.writer);
                        try jsonStr(w, vb.written());
                    }
                    try w.writeAll("}}");
                }
                try w.writeByte(']');
            }
            if (inductive_mode) try w.writeAll(",\"inductive\":true");
            try w.print(",\"path\":\"compiled\",\"elapsed\":{d:.3},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ secs, version, schema });
            try w.flush();
            return scode;
        }
        if (sres.guided) {
            try w.print("Running compiled coverage-guided simulation with seed {d}: up to {d} behaviors of up to {d} steps ({d} coverage bucket(s)).\n", .{ sres.seed, sim_num, sim_depth, sres.coverage_buckets });
        } else {
            try w.print("Running compiled random simulation with seed {d}: up to {d} behaviors of up to {d} steps.\n", .{ sres.seed, sim_num, sim_depth });
        }
        switch (sres.outcome) {
            .ok => try w.print("No error was found in {d} behaviors (this samples the state space; it is not a proof).\n", .{sres.traces}),
            .timeout => try w.print("Stopped at -timeout after {d} behaviors: no error was found (not a proof).\n", .{sres.traces}),
            .maxmem => {
                var mbuf: [32]u8 = undefined;
                try w.print("Stopped at -maxmem ({s}) after {d} behaviors: no error was found (not a proof).\n", .{ formatMemBytes(&mbuf, sres.max_mem_bytes), sres.traces });
            },
            .invariant => if (inductive_mode)
                try w.print("Error: Inductive invariant {s} is violated (CTI).\nError: The counterexample to induction is:\n", .{sres.name})
            else
                try w.print("Error: Invariant {s} is violated.\nError: The behavior up to this point is:\n", .{sres.name}),
            .deadlock => try w.print("Error: Deadlock reached.\nError: The behavior up to this point is:\n", .{}),
            .eval_error => try w.print("Error: line {d}: {s}\n", .{ sres.err_line % line_stride, sres.err_msg }),
        }
        if (sres.trace) |trace| {
            for (trace, 0..) |st, k| {
                if (k == 0) try w.writeAll("State 1: <Initial predicate>\n") else try w.print("State {d}: <{s}>\n", .{ k + 1, S.stepName(if (sres.labels) |ls| ls[k] else 0) });
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                    if (trace_diff and k > 0) {
                        if (!eql(FT, @field(st, f), @field(trace[k - 1], f))) {
                            try w.print("/\\ {s} = ", .{f});
                            try printS(FT, S.var_shapes[fi], @field(trace[k - 1], f), S.names, w);
                            try w.writeAll(" -> ");
                            try printS(FT, S.var_shapes[fi], @field(st, f), S.names, w);
                            try w.writeByte('\n');
                        }
                    } else {
                        try w.print("/\\ {s} = ", .{f});
                        try printS(FT, S.var_shapes[fi], @field(st, f), S.names, w);
                        try w.writeByte('\n');
                    }
                }
                try w.writeByte('\n');
            }
        }
        try w.print("The number of states generated: {d}\nSimulation using seed {d}\nFinished in {d:.2} s.\n", .{ sres.generated, sres.seed, secs });
        try w.flush();
        return scode;
    }
    const res = try Search(S).run(ro);
    const secs = @as(f64, @floatFromInt(t0.durationTo(std.Io.Timestamp.now(io, .awake)).nanoseconds)) / 1e9;

    const ind_ok = inductive_mode and res.outcome == .bound and res.bound == .maxdepth;
    const is_cti = inductive_mode and res.outcome == .invariant and res.trace != null and res.trace.?.len >= 2;
    var code: u8 = if (ind_ok) 0 else switch (res.outcome) {
        .ok => 0,
        .invariant => 12,
        .deadlock => 11,
        .eval_error => 255,
        .property => 13,
        .bound => 98,
    };
    if (json) {
        try w.writeAll("{\"status\":");
        if (ind_ok) {
            try w.writeAll("\"ok\"");
        } else switch (res.outcome) {
            .ok => try w.writeAll("\"ok\""),
            .invariant => try w.writeAll(if (is_cti) "\"cti\"" else if (res.trace != null and res.trace.?.len == 1) "\"invariant-init\"" else "\"invariant\""),
            .deadlock => try w.writeAll("\"deadlock\""),
            .eval_error => try w.writeAll("\"error\""),
            .property => try w.writeAll(if (res.prop_kind == .action_box) "\"action-property\"" else "\"liveness\""),
            .bound => try w.writeAll("\"incomplete\""),
        }
        if (res.outcome == .invariant or res.outcome == .property) {
            try w.writeAll(",\"name\":");
            try jsonStr(w, res.bad_invariant);
        }
        if (res.outcome == .eval_error) {
            try w.writeAll(",\"message\":");
            try jsonStr(w, res.err_msg);
            const k = res.err_line / line_stride;
            if (k < nfiles) {
                try w.writeAll(",\"file\":");
                try jsonStr(w, spec_files[k]);
            }
            if (res.err_line > 0) try w.print(",\"line\":{d}", .{res.err_line % line_stride});
            if (res.trace != null) try w.writeAll(",\"hint\":\"the error happened while expanding the last state of the trace (computing its successors or checking them)\"");
        }
        if (res.outcome == .bound and !ind_ok) {
            try w.print(",\"reason\":\"{s}\"", .{@tagName(res.bound)});
            if (res.bound == .maxmem) {
                var mbuf: [32]u8 = undefined;
                try w.print(",\"peakRssBytes\":{d},\"maxMemBytes\":{d},\"hint\":\"Memory limit ({s}) reached. Try -reduce, narrower constants/bounds, or -maxstates.\"", .{ res.peak_rss_bytes, res.max_mem_bytes, formatMemBytes(&mbuf, res.max_mem_bytes) });
            } else {
                try w.writeAll(",\"hint\":\"the search stopped before exploring every state; no error was found in the states explored so far. Raise the bound or add a CONSTRAINT to make the state space finite\"");
            }
        }
        const at_init = res.outcome == .invariant and res.trace != null and res.trace.?.len == 1;
        try w.print(",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d}", .{ res.generated, if (at_init) 1 else res.distinct, if (at_init) 1 else res.queue_left, if (at_init) 1 else if (res.outcome == .invariant and res.trace != null) res.trace.?.len else res.depth });
        if (res.outcome == .property) {
            if (res.back_to) |k| try w.print(",\"loopTo\":{d}", .{k}) else try w.writeAll(",\"loopTo\":-1");
            if (res.jumped) try w.print(",\"hint\":\"{s}\"", .{jumped_note});
        }
        const one: ?[]const S.State = if (res.trace) |t| t else if (res.bad_state) |*b| @as([*]const S.State, @ptrCast(b))[0..1] else null;
        if (one) |trace| {
            try w.writeAll(",\"trace\":[");
            for (trace, 0..) |st, k| {
                if (k > 0) try w.writeByte(',');
                if (k == 0) try w.writeAll("{\"action\":null") else {
                    try w.writeAll("{\"action\":");
                    try jsonStr(w, S.stepName(if (res.trace_labels) |ls| ls[k] else 0));
                    try w.writeAll(",\"changed\":[");
                    var n: usize = 0;
                    inline for (fields.field_names, fields.field_types) |f, FT| {
                        if (!eql(FT, @field(st, f), @field(trace[k - 1], f))) {
                            if (n > 0) try w.writeByte(',');
                            try jsonStr(w, f);
                            n += 1;
                        }
                    }
                    try w.writeByte(']');
                }
                try w.writeAll(",\"state\":{");
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                    if (fi > 0) try w.writeByte(',');
                    try jsonStr(w, f);
                    try w.writeByte(':');
                    if (comptime @hasDecl(S, "table_vars") and fi < S.table_vars.len and S.table_vars[fi]) {
                        try printTableJson(FT, @field(st, f), S.names, w);
                    } else {
                        try printJson(FT, @field(st, f), S.names, w);
                    }
                }
                try w.writeAll("},\"stateText\":{");
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                    if (fi > 0) try w.writeByte(',');
                    try jsonStr(w, f);
                    try w.writeByte(':');
                    var vb: std.Io.Writer.Allocating = .init(a);
                    try printVar(S, fi, FT, @field(st, f), &vb.writer);
                    try jsonStr(w, vb.written());
                    vb.deinit();
                }
                try w.writeAll("}}");
            }
            try w.writeByte(']');
        }
        if (inductive_mode) try w.writeAll(",\"inductive\":true");
        try w.print(",\"path\":\"compiled\",\"elapsed\":{d:.3},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ secs, version, schema });
        try w.flush();
        return code;
    }
    if (ind_ok) {
        try w.print("Inductive check completed. All 1-step transitions preserve the invariant.\n", .{});
    } else switch (res.outcome) {
        .ok => try w.print("Model checking completed. No error has been found.\n", .{}),
        .invariant, .deadlock => {
            if (res.outcome == .invariant) {
                if (is_cti) {
                    try w.print("Error: Inductive invariant {s} is violated (CTI).\n", .{res.bad_invariant});
                } else {
                    try w.print("Error: Invariant {s} is violated.\n", .{res.bad_invariant});
                }
            } else {
                try w.print("Error: Deadlock reached.\n", .{});
            }
            if (res.trace) |trace| {
                try w.print("Error: The behavior up to this point is:\n", .{});
                for (trace, 0..) |st, k| {
                    if (k == 0) try w.print("State 1: <Initial predicate>\n", .{}) else try w.print("State {d}: <{s}>\n", .{ k + 1, if (res.trace_labels) |ls| S.labelName(ls[k]) else "Next" });
                    var any_changed = false;
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                        if (trace_diff and k > 0) {
                            if (!eql(FT, @field(st, f), @field(trace[k - 1], f))) {
                                any_changed = true;
                                try w.print("/\\ {s} = ", .{f});
                                try printVar(S, fi, FT, @field(trace[k - 1], f), w);
                                try w.writeAll(" -> ");
                                try printVar(S, fi, FT, @field(st, f), w);
                                try w.print("\n", .{});
                            }
                        } else {
                            try w.print("/\\ {s} = ", .{f});
                            try printVar(S, fi, FT, @field(st, f), w);
                            try w.print("\n", .{});
                        }
                    }
                    if (trace_diff and k > 0 and !any_changed) try w.writeAll("  (no variables changed)\n");
                    try w.print("\n", .{});
                }
            } else {
                try w.print("The violating state (depth {d}):\n", .{res.depth + 1});
                if (res.bad_state) |st| {
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                        try w.print("/\\ {s} = ", .{f});
                        try printVar(S, fi, FT, @field(st, f), w);
                        try w.print("\n", .{});
                    }
                }
            }
        },
        .property => {
            switch (res.prop_kind) {
                .action_box => try w.print("Error: Action property {s} is violated.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .init_pred => try w.print("Error: Property {s} is violated by the initial state.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .recoverable => try w.print("Error: Recoverability property {s} is violated (unrecoverable state reached).\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .within_leadsto, .within_eventually => try w.print("Error: Step-bounded deadline property {s} is violated.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                else => try w.print("Error: Temporal properties were violated.\nProperty {s} is violated.\n\nError: The following behavior constitutes a counter-example:\n\n", .{res.bad_invariant}),
            }
            for (res.trace.?, 0..) |st, k| {
                try w.print("State {d}: {s}\n", .{ k + 1, if (k == 0) "<Initial predicate>" else "<Next>" });
                var any_changed = false;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                    if (trace_diff and k > 0) {
                        if (!eql(FT, @field(st, f), @field(res.trace.?[k - 1], f))) {
                            any_changed = true;
                            try w.print("/\\ {s} = ", .{f});
                            try printVar(S, fi, FT, @field(res.trace.?[k - 1], f), w);
                            try w.writeAll(" -> ");
                            try printVar(S, fi, FT, @field(st, f), w);
                            try w.print("\n", .{});
                        }
                    } else {
                        try w.print("/\\ {s} = ", .{f});
                        try printVar(S, fi, FT, @field(st, f), w);
                        try w.print("\n", .{});
                    }
                }
                if (trace_diff and k > 0 and !any_changed) try w.writeAll("  (no variables changed)\n");
                try w.print("\n", .{});
            }
            if (res.back_to) |k| try w.print("Back to state {d}: <Next>\n\n", .{k + 1});
            if (res.stutter) try w.print("Stuttering\n\n", .{});
            if (res.jumped) try w.print("Note: {s}.\n\n", .{jumped_note});
        },
        .eval_error => {
            try w.print("Error: line {d}: {s}\n", .{ res.err_line % line_stride, res.err_msg });
            if (res.trace) |trace| {
                try w.print("Error: The error happened while expanding the last state of this behavior:\n", .{});
                for (trace, 0..) |st, k| {
                    if (k == 0) try w.print("State 1: <Initial predicate>\n", .{}) else try w.print("State {d}: <{s}>\n", .{ k + 1, if (res.trace_labels) |ls| S.labelName(ls[k]) else "Next" });
                    var any_changed = false;
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                        if (trace_diff and k > 0) {
                            if (!eql(FT, @field(st, f), @field(trace[k - 1], f))) {
                                any_changed = true;
                                try w.print("/\\ {s} = ", .{f});
                                try printVar(S, fi, FT, @field(trace[k - 1], f), w);
                                try w.writeAll(" -> ");
                                try printVar(S, fi, FT, @field(st, f), w);
                                try w.print("\n", .{});
                            }
                        } else {
                            try w.print("/\\ {s} = ", .{f});
                            try printVar(S, fi, FT, @field(st, f), w);
                            try w.print("\n", .{});
                        }
                    }
                    if (trace_diff and k > 0 and !any_changed) try w.writeAll("  (no variables changed)\n");
                    try w.print("\n", .{});
                }
            }
            code = 255;
        },
        .bound => if (res.bound == .maxmem) {
            var pbuf: [32]u8 = undefined;
            var mbuf: [32]u8 = undefined;
            try w.print("Search stopped early (-maxmem {s} reached, RSS {s}): no error was found in the states explored so far, but not every state was explored.\n", .{ formatMemBytes(&mbuf, res.max_mem_bytes), formatMemBytes(&pbuf, res.peak_rss_bytes) });
        } else try w.print("Search stopped early (-{s} reached): no error was found in the states explored so far, but not every state was explored.\n", .{@tagName(res.bound)}),
    }
    try w.print("{d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ res.generated, res.distinct, res.queue_left });
    try w.print("The depth of the complete state graph search is {d}.\n", .{res.depth});
    const rate: f64 = if (secs > 0) @as(f64, @floatFromInt(res.generated)) / secs / 1e6 else 0;
    try w.print("Finished in {d:.2} s ({d:.1} M states/s).\n", .{ secs, rate });
    try w.flush();
    return code;
}

test "Visited sharded growth preserves entries, parents, and keyed fixLevel" {
    // 1. Without parents (safety BFS default): grow several shards past 2048 -> 4096 -> 8192
    {
        var v = try Visited.initOpts(1 << 18, false);
        defer v.deinit();
        const n: u64 = 12000;
        // Concentrate entries into shard 0 (top 8 bits = 0) and shard 42 to force multi-doubling
        var i: u64 = 1;
        while (i <= n) : (i += 1) {
            const shard: u64 = if (i & 1 == 0) 0 else 42;
            const fp = (shard << 56) | (mix(0x12345678, i) & 0x00ff_ffff_ffff_ffff);
            if (v.needsGrow(fp, 1)) try v.growOverloaded(1);
            try std.testing.expect(v.insert(fp, 0));
        }
        try std.testing.expectEqual(@as(usize, n), v.count.load(.monotonic));
        try std.testing.expect(v.shards[0].capacity() >= 8192);
        try std.testing.expect(v.shards[42].capacity() >= 8192);
        // Untouched shards must NOT have grown!
        try std.testing.expectEqual(@as(usize, 1024), v.shards[1].capacity());
        // Duplicate check after multiple shard resizes
        i = 1;
        while (i <= n) : (i += 1) {
            const shard: u64 = if (i & 1 == 0) 0 else 42;
            const fp = (shard << 56) | (mix(0x12345678, i) & 0x00ff_ffff_ffff_ffff);
            try std.testing.expect(!v.insert(fp, 0));
            try std.testing.expect(v.contains(fp));
        }
    }
    // 1b. Compact 64-byte cache-line bucket quotienting: probe wraps, overflow list, 1-bit discrimination across resizes
    {
        var v = try Visited.initOpts(1 << 18, false);
        defer v.deinit();
        // Grow shard 5 until it upgrades to CompactBucket (4096 buckets = 40,960 slots)
        while (v.shards[5].ro.bucket_len == 0) try v.growShard(5);
        try std.testing.expectEqual(@as(usize, 4096), v.shards[5].ro.bucket_len);
        // Force 160 keys onto home bucket = 4094 in shard 5 so probes wrap 4095->0 AND spill past 15 buckets (150 slots) into overflow
        var wrapped: [160]u64 = undefined;
        for (&wrapped, 0..) |*slot, k| {
            const fp = (@as(u64, 5) << 56) | (@as(u64, k + 1) << 12) | 4094;
            slot.* = fp;
            try std.testing.expect(v.insert(fp, 0));
        }
        try std.testing.expect(v.shards[5].rw.overflow.items.len == 10);
        // Re-inserting must return false, and 1-bit flipped keys must NOT match
        for (wrapped) |fp| {
            try std.testing.expect(!v.insert(fp, 0));
            try std.testing.expect(!v.contains(fp ^ (@as(u64, 1) << 0)));
            try std.testing.expect(!v.contains(fp ^ (@as(u64, 1) << 24)));
            try std.testing.expect(!v.contains(fp ^ (@as(u64, 1) << 55)));
            try std.testing.expect(!v.contains(fp ^ (@as(u64, 1) << 56)));
        }
        // Grow shard 5 twice (4096 -> 8192 -> 16384 buckets) and verify exact round-trip + overflow drain
        try v.growShard(5);
        try v.growShard(5);
        try std.testing.expectEqual(@as(usize, 16384), v.shards[5].ro.bucket_len);
        try std.testing.expectEqual(@as(usize, 0), v.shards[5].rw.overflow.items.len);
        for (wrapped) |fp| {
            try std.testing.expect(v.contains(fp));
            try std.testing.expect(!v.insert(fp, 0));
            try std.testing.expect(!v.contains(fp ^ (@as(u64, 1) << 55)));
        }
    }
    // 2. With parents + keyed + fixLevel across shard growth
    {
        var v = try Visited.initOpts(1 << 18, true);
        defer v.deinit();
        try v.keyed();
        const root_fp = mix(99, 1);
        try std.testing.expect(v.insert(root_fp, 0));
        const level_fps = [_]u64{normFp(root_fp)};
        var fps: [3000]u64 = undefined;
        for (&fps, 0..) |*slot, k| {
            // All in shard 7 to force shard growth while `fresh` bits are live
            const fp = (@as(u64, 7) << 56) | (mix(777, @intCast(k + 1)) & 0x00ff_ffff_ffff_ffff);
            slot.* = fp;
            if (v.needsGrow(fp, 1)) try v.growOverloaded(1);
            try std.testing.expectEqual(Visited.Found.new, v.insertKeyed(fp, Key.of(0, @intCast(k))));
        }
        v.fixLevel(&level_fps, 0, 2);
        v.fixLevel(&level_fps, 1, 2);
        for (fps) |fp| {
            try std.testing.expectEqual(@as(?u64, normFp(root_fp)), v.parentOf(fp));
        }
    }
}

test "DomFn SIMD allCmp and anyCmp" {
    const dom_arr = [_]i64{ 1, 2, 3, 4 };
    const dom_sl: []const i64 = &dom_arr;
    const FInt = DomFn(i64, &dom_sl, 4, i64);
    const f: FInt = .{ .vals = .{ 2, 2, 2, 2 } };
    try std.testing.expect(f.allCmp(.eq, 2));
    try std.testing.expect(!f.anyCmp(.neq, 2));
    try std.testing.expect(f.allCmp(.ge, 2));
    try std.testing.expect(!f.anyCmp(.gt, 2));
    const g = f.setAt(2, 5);
    try std.testing.expect(!g.allCmp(.eq, 2));
    try std.testing.expect(g.anyCmp(.gt, 4));
    try std.testing.expect(g.allCmp(.ge, 2));
    const FBool = DomFn(i64, &dom_sl, 4, bool);
    const fb: FBool = .{ .vals = .{ true, true, true, true } };
    try std.testing.expect(fb.allCmp(.eq, true));
    try std.testing.expect(!fb.anyCmp(.eq, false));
    const FStr = DomFn(i64, &dom_sl, 4, Str);
    const s1: Str = @fromBackingInt(@intCast(1));
    const s2: Str = @fromBackingInt(@intCast(2));
    const fs: FStr = .{ .vals = .{ s1, s1, s1, s1 } };
    try std.testing.expect(fs.allCmp(.eq, s1));
    try std.testing.expect(fs.allCmp(.neq, s2));
    try std.testing.expect(!fs.anyCmp(.eq, s2));
    const fs2 = fs.setAt(3, s2);
    try std.testing.expect(!fs2.allCmp(.eq, s1));
    try std.testing.expect(fs2.anyCmp(.eq, s2));
}

test "compact BitSet widths, EnumStr, and packVal/unpackVal" {
    const d4_arr = [_]i64{ 1, 2, 3, 4 };
    const d4: []const i64 = &d4_arr;
    const BS4 = BitSet(i64, &d4, 4);
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(BS4));
    try std.testing.expectEqual(u8, BS4.Bits);
    const BS14 = BitSet(i64, &d4, 14);
    try std.testing.expectEqual(@as(usize, 2), @sizeOf(BS14));
    try std.testing.expectEqual(u16, BS14.Bits);
    const BS20 = BitSet(i64, &d4, 20);
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(BS20));
    try std.testing.expectEqual(u32, BS20.Bits);
    const BS40 = BitSet(i64, &d4, 40);
    try std.testing.expectEqual(@as(usize, 8), @sizeOf(BS40));
    try std.testing.expectEqual(u64, BS40.Bits);

    var bs = BS4.empty();
    bs = try bs.addChecked(2);
    bs = try bs.addChecked(4);
    try std.testing.expectEqual(@as(i64, 2), bs.card());
    try std.testing.expect(bs.has(2) and bs.has(4) and !bs.has(1));
    try std.testing.expectError(error.BitSetOverflow, bs.addChecked(99));

    // EnumStr 1-byte packing + overflow check + round-trip encoding
    const sdom_arr = [_]Str{ @fromBackingInt(@intCast(10)), @fromBackingInt(@intCast(20)), @fromBackingInt(@intCast(30)) };
    const sdom: []const Str = &sdom_arr;
    const ES = EnumStr(&sdom, false);
    try std.testing.expectEqual(@as(usize, 1), @sizeOf(ES));
    const e1 = try packVal(ES, @as(Str, @fromBackingInt(@intCast(20))));
    try std.testing.expectEqual(@as(Str, @fromBackingInt(@intCast(20))), unpackVal(Str, e1));
    try std.testing.expectError(error.BitSetOverflow, packVal(ES, @as(Str, @fromBackingInt(@intCast(99)))));

    // Narrow int packVal/unpackVal + overflow check + varint encode/decode
    try std.testing.expectEqual(@as(u8, 200), try packVal(u8, @as(i64, 200)));
    try std.testing.expectError(error.BitSetOverflow, packVal(u8, @as(i64, 256)));
    try std.testing.expectError(error.BitSetOverflow, packVal(u8, @as(i64, -1)));
    try std.testing.expectEqual(@as(i8, -5), try packVal(i8, @as(i64, -5)));
    try std.testing.expectError(error.BitSetOverflow, packVal(i8, @as(i64, 128)));

    // Fixed-mask variant record pack/unpack
    const WideV = struct { @"$has": u8, a: i64, b: Str, c: i64 };
    const PackV = struct {
        a: i8,
        b: ES,
        pub const fixed_has_mask: u64 = 0b011;
    };
    try std.testing.expectEqual(@as(usize, 2), @sizeOf(PackV));
    const wv = WideV{ .@"$has" = 0b011, .a = -7, .b = @fromBackingInt(@intCast(30)), .c = 0 };
    const pv = try packVal(PackV, wv);
    const uv = unpackVal(WideV, pv);
    try std.testing.expect(eql(WideV, wv, uv));
    try std.testing.expectError(error.BitSetOverflow, packVal(PackV, WideV{ .@"$has" = 0b111, .a = 0, .b = @fromBackingInt(@intCast(10)), .c = 1 }));

    // Compact state encode/decode round-trip with narrow int, BitSet, EnumStr
    const S = struct { x: i8, y: u16, s: BS4, e: ES };
    const orig = S{ .x = -42, .y = 500, .s = bs, .e = e1 };
    var buf: std.ArrayList(u8) = .empty;
    defer buf.deinit(std.testing.allocator);
    try buf.ensureTotalCapacity(std.testing.allocator, stateLen(S, orig));
    writeState(S, &buf, orig);
    var rd = Reader{ .b = buf.items };
    const dec = try rd.readState(S, std.testing.allocator);
    try std.testing.expect(eql(S, orig, dec));
}

test "Visited SimdBucket single-writer promotion, lossless rehash, and shardOwner" {
    // Verify contiguous shard partitioning across various worker counts
    for ([_]usize{ 2, 3, 4, 7, 8, 16, 64, 256 }) |threads| {
        var counts: [256]usize = @splat(0);
        var prev_owner: usize = 0;
        for (0..Visited.num_shards) |si| {
            const owner = Visited.shardOwner(si, threads);
            try std.testing.expect(owner < threads);
            try std.testing.expect(owner >= prev_owner);
            prev_owner = owner;
            counts[owner] += 1;
        }
        for (0..threads) |t| try std.testing.expect(counts[t] > 0);
    }

    // Concentrate 45,000 fingerprints into shard 42 to force:
    // slots (256 -> ... -> 16384) -> SimdBucket (4096 buckets, sh=12) -> SimdBucket (8192 buckets, sh=13).
    var v = try Visited.initMode(256, false, true);
    defer v.deinit();
    const N: usize = 45_000;
    const fps = try std.testing.allocator.alloc(u64, N);
    defer std.testing.allocator.free(fps);
    for (fps, 0..) |*slot, k| {
        const fp = (@as(u64, 42) << 56) | (mix(0x1234_5678, @intCast(k + 1)) & 0x00ff_ffff_ffff_ffff);
        slot.* = fp;
        try std.testing.expect(try v.insertOwned(fp));
        // Duplicate insert must immediately return false
        try std.testing.expect(!try v.insertOwned(fp));
    }
    const sd = &v.shards[42];
    try std.testing.expectEqual(N, sd.rw.count.raw);
    try std.testing.expect(sd.ro.bucket_len >= 8192);
    try std.testing.expectEqual(@as(usize, 0), sd.ro.slots.len);
    // Every single fingerprint must survive both promotions losslessly
    for (fps) |fp| {
        try std.testing.expect(v.contains(fp));
        try std.testing.expect(!try v.insertOwned(fp));
    }
    // Unseen fingerprints in the same shard must report absent
    for (0..1000) |k| {
        const absent = (@as(u64, 42) << 56) | (mix(0x9999_aaaa, @intCast(k + 1)) & 0x00ff_ffff_ffff_ffff);
        try std.testing.expect(!v.contains(absent));
    }
}

test "a percentage memory limit leaves other processes their memory" {
    const g: u64 = 1 << 30;
    try std.testing.expectEqual(21 * g, cappedByAvailable(21 * g, null));
    try std.testing.expectEqual(21 * g, cappedByAvailable(21 * g, 30 * g));
    try std.testing.expectEqual(10 * g / 10 * 9, cappedByAvailable(21 * g, 10 * g));
    try std.testing.expectEqual(@as(u64, 256 << 20), cappedByAvailable(21 * g, 1 << 20));
    try std.testing.expectEqual(@as(u64, 1 << 20), cappedByAvailable(1 << 20, 1 << 20));
}

test "parseMemLimit and formatMemBytes" {
    const io = std.testing.io;
    try std.testing.expectEqual(@as(u64, 1024), try parseMemLimit(io, "1K"));
    try std.testing.expectEqual(@as(u64, 1024), try parseMemLimit(io, "1kib"));
    try std.testing.expectEqual(@as(u64, 512 * 1024 * 1024), try parseMemLimit(io, "512M"));
    try std.testing.expectEqual(@as(u64, 4 * 1024 * 1024 * 1024), try parseMemLimit(io, "4G"));
    try std.testing.expectEqual(@as(u64, 1536 * 1024 * 1024), try parseMemLimit(io, "1.5GiB"));
    try std.testing.expectEqual(@as(u64, 4096), try parseMemLimit(io, "4096"));
    try std.testing.expectError(error.InvalidMemLimit, parseMemLimit(io, "0"));
    try std.testing.expectError(error.InvalidMemLimit, parseMemLimit(io, "-5M"));
    try std.testing.expectError(error.InvalidMemLimit, parseMemLimit(io, "150%"));
    try std.testing.expectError(error.InvalidMemLimit, parseMemLimit(io, "12Z"));
    if (builtin.os.tag == .linux) {
        const pct = try parseMemLimit(io, "50%");
        try std.testing.expect(pct > 0);
        try std.testing.expect(currentRssBytes() > 0);
    }
    var buf: [32]u8 = undefined;
    try std.testing.expectEqualStrings("4.0 GiB", formatMemBytes(&buf, 4 * 1024 * 1024 * 1024));
    try std.testing.expectEqualStrings("512.0 MiB", formatMemBytes(&buf, 512 * 1024 * 1024));
}
