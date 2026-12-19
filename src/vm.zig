//! Full packed-state register bytecode VM (zero external compiler dependency).
//!
//! Shares `compile.inferLayout` with `-compiled` so states are stored as flat,
//! fixed-width, canonical byte slices with zero heap pointers and zero
//! `value.Value` allocations in the BFS hot loop. Runs directly over
//! `rt.Visited` (`SimdBucket` single-writer partitioned-owner mode for fast
//! safety runs, automatic `keep_parents = true` replay on invariant/deadlock).
//!
//! Any unsupported AST construct or runtime overflow (narrow-int bounds,
//! bounded-seq capacity, out-of-domain bitset/dom_fn index) returns `null` /
//! `error.VmBailout` so callers fall back transparently to the AST interpreter.

const std = @import("std");
const ast = @import("ast.zig");
const Node = ast.Node;
const V = @import("value.zig");
const Value = V.Value;
const E = @import("eval.zig");
const C = @import("compile.zig");
const rt = @import("rt.zig");
const check = @import("check.zig");

pub const Error = error{
    VmBailout,
    OutOfMemory,
};

const max_vars = 64;
const max_regs = 128;
const max_state_bytes = 4096;
const max_scratch_bytes = 8192;
const max_seq_inline = 64;
const max_dom_wide = 512;
const max_expr_ops = 16384;
const max_act_nodes = 4096;
const max_inline_depth = 16;

// ============================================================ Packed Types

pub const IntKind = enum(u8) {
    i8,
    u8,
    i16,
    u16,
    i32,
    i64,

    pub inline fn byteSize(k: IntKind) u32 {
        return switch (k) {
            .i8, .u8 => 1,
            .i16, .u16 => 2,
            .i32 => 4,
            .i64 => 8,
        };
    }

    pub inline fn minVal(k: IntKind) i64 {
        return switch (k) {
            .i8 => std.math.minInt(i8),
            .u8 => 0,
            .i16 => std.math.minInt(i16),
            .u16 => 0,
            .i32 => std.math.minInt(i32),
            .i64 => std.math.minInt(i64),
        };
    }

    pub inline fn maxVal(k: IntKind) i64 {
        return switch (k) {
            .i8 => std.math.maxInt(i8),
            .u8 => std.math.maxInt(u8),
            .i16 => std.math.maxInt(i16),
            .u16 => std.math.maxInt(u16),
            .i32 => std.math.maxInt(i32),
            .i64 => std.math.maxInt(i64),
        };
    }

    pub inline fn fits(k: IntKind, v: i64) bool {
        return v >= k.minVal() and v <= k.maxVal();
    }

    pub inline fn read(k: IntKind, ptr: [*]const u8) i64 {
        return switch (k) {
            .i8 => @as(i8, @bitCast(ptr[0])),
            .u8 => ptr[0],
            .i16 => std.mem.readInt(i16, ptr[0..2], .little),
            .u16 => std.mem.readInt(u16, ptr[0..2], .little),
            .i32 => std.mem.readInt(i32, ptr[0..4], .little),
            .i64 => std.mem.readInt(i64, ptr[0..8], .little),
        };
    }

    pub inline fn write(k: IntKind, ptr: [*]u8, v: i64) bool {
        if (!k.fits(v)) return false;
        switch (k) {
            .i8 => ptr[0] = @bitCast(@as(i8, @intCast(v))),
            .u8 => ptr[0] = @intCast(v),
            .i16 => std.mem.writeInt(i16, ptr[0..2], @intCast(v), .little),
            .u16 => std.mem.writeInt(u16, ptr[0..2], @intCast(v), .little),
            .i32 => std.mem.writeInt(i32, ptr[0..4], @intCast(v), .little),
            .i64 => std.mem.writeInt(i64, ptr[0..8], v, .little),
        }
        return true;
    }
};

pub const RecFieldDesc = struct {
    id: u32,
    offset: u32,
    td: *const TypeDesc,
    bit: u64, // non-zero only for variant records
};

pub const TypeDesc = struct {
    tag: Tag,
    size: u32,

    pub const Tag = union(enum) {
        boolean,
        int: IntKind,
        /// `is_model`: true for model values, false for interned strings.
        str_atom: bool,
        /// 1-byte index into `doms[dom_idx]`.
        enum_str: u32,
        /// 1/2/4/8-byte bitmask into `doms[dom_idx]` (<= 64 elements).
        bitset: struct { dom: u32, width: u8 },
        /// `[words]u64` bitmask into `doms[dom_idx]` (<= 512 elements).
        wide_bitset: struct { dom: u32, words: u8 },
        /// Inline fixed-length array of `dom_len` elements.
        dom_fn: struct { dom: u32, dom_len: u32, elem: *const TypeDesc },
        tuple: struct { elems: []const *const TypeDesc, offsets: []const u32 },
        rec: struct { fields: []const RecFieldDesc, is_variant: bool },
        /// Inline bounded sequence: `len_bytes` (1 or 2) followed by `max_len * elem.size`.
        bounded_seq: struct { elem: *const TypeDesc, max_len: u32, len_bytes: u8 },
    };

    pub inline fn isScalar(td: *const TypeDesc) bool {
        return switch (td.tag) {
            .boolean, .int, .str_atom, .enum_str, .bitset => true,
            else => false,
        };
    }

    pub inline fn isWide(td: *const TypeDesc) bool {
        return !td.isScalar();
    }

    pub inline fn readScalar(td: *const TypeDesc, ptr: [*]const u8) u64 {
        return switch (td.tag) {
            .boolean => ptr[0],
            .int => |k| @bitCast(k.read(ptr)),
            .str_atom => std.mem.readInt(u32, ptr[0..4], .little),
            .enum_str => ptr[0],
            .bitset => |b| switch (b.width) {
                1 => ptr[0],
                2 => std.mem.readInt(u16, ptr[0..2], .little),
                4 => std.mem.readInt(u32, ptr[0..4], .little),
                8 => std.mem.readInt(u64, ptr[0..8], .little),
                else => unreachable,
            },
            else => unreachable,
        };
    }

    pub inline fn writeScalar(td: *const TypeDesc, ptr: [*]u8, raw: u64) bool {
        switch (td.tag) {
            .boolean => {
                ptr[0] = @intCast(raw & 1);
                return true;
            },
            .int => |k| return k.write(ptr, @bitCast(raw)),
            .str_atom => {
                std.mem.writeInt(u32, ptr[0..4], @truncate(raw), .little);
                return true;
            },
            .enum_str => {
                if (raw > 255) return false;
                ptr[0] = @intCast(raw);
                return true;
            },
            .bitset => |b| {
                switch (b.width) {
                    1 => ptr[0] = @truncate(raw),
                    2 => std.mem.writeInt(u16, ptr[0..2], @truncate(raw), .little),
                    4 => std.mem.writeInt(u32, ptr[0..4], @truncate(raw), .little),
                    8 => std.mem.writeInt(u64, ptr[0..8], raw, .little),
                    else => unreachable,
                }
                return true;
            },
            else => unreachable,
        }
    }

    pub fn eql(a: *const TypeDesc, b: *const TypeDesc) bool {
        if (a == b) return true;
        if (a.size != b.size) return false;
        if (std.meta.activeTag(a.tag) != std.meta.activeTag(b.tag)) return false;
        return switch (a.tag) {
            .boolean => true,
            .int => |k| k == b.tag.int,
            .str_atom => |m| m == b.tag.str_atom,
            .enum_str => |d| d == b.tag.enum_str,
            .bitset => |x| x.dom == b.tag.bitset.dom and x.width == b.tag.bitset.width,
            .wide_bitset => |x| x.dom == b.tag.wide_bitset.dom and x.words == b.tag.wide_bitset.words,
            .dom_fn => |x| x.dom == b.tag.dom_fn.dom and x.elem.eql(b.tag.dom_fn.elem),
            .tuple => |x| blk: {
                const y = b.tag.tuple;
                if (x.elems.len != y.elems.len) break :blk false;
                for (x.elems, y.elems) |ea, eb| if (!ea.eql(eb)) break :blk false;
                break :blk true;
            },
            .rec => |x| blk: {
                const y = b.tag.rec;
                if (x.is_variant != y.is_variant or x.fields.len != y.fields.len) break :blk false;
                for (x.fields, y.fields) |fa, fb| {
                    if (fa.id != fb.id or fa.offset != fb.offset or fa.bit != fb.bit or !fa.td.eql(fb.td)) break :blk false;
                }
                break :blk true;
            },
            .bounded_seq => |x| x.max_len == b.tag.bounded_seq.max_len and x.elem.eql(b.tag.bounded_seq.elem),
        };
    }

    pub fn fieldById(td: *const TypeDesc, id: u32) ?RecFieldDesc {
        if (td.tag != .rec) return null;
        for (td.tag.rec.fields) |f| {
            if (f.id == id) return f;
        }
        return null;
    }

    pub fn maskBits(dom_len: usize) u64 {
        if (dom_len >= 64) return ~@as(u64, 0);
        return (@as(u64, 1) << @intCast(dom_len)) - 1;
    }

    pub inline fn readSeqLen(td: *const TypeDesc, ptr: [*]const u8) u32 {
        const bs = td.tag.bounded_seq;
        return if (bs.len_bytes == 1) ptr[0] else std.mem.readInt(u16, ptr[0..2], .little);
    }

    pub inline fn writeSeqLen(td: *const TypeDesc, ptr: [*]u8, len: u32) void {
        const bs = td.tag.bounded_seq;
        if (bs.len_bytes == 1) ptr[0] = @intCast(len) else std.mem.writeInt(u16, ptr[0..2], @intCast(len), .little);
    }
};

pub const DomTable = struct {
    vals: []const Value,
    elem_td: ?*const TypeDesc = null,
    wide: bool = false,
    /// Non-null when all elements are contiguous integers `lo..hi`.
    int_lo: i64 = 0,
    int_hi: i64 = 0,
    is_contig_int: bool = false,
    /// Non-null when all elements are strs or all are models.
    atom_kind: enum { none, str, model } = .none,
    /// O(1) direct LUT for atom ids in `[atom_lut_base, atom_lut_base + atom_lut.len)`.
    atom_lut_base: u32 = 0,
    atom_lut: []const u8 = &.{},
    atom_ids: []const u32 = &.{},
    atom_map: std.AutoHashMapUnmanaged(u32, u16) = .empty,
    /// Pre-encoded canonical bytes for each element (for complex domains like TwoPhase Message).
    encoded: []const u8 = &.{},
    elem_size: u32 = 0,
    /// Open-addressed hash table for O(1) `indexOfBytes` (slot = idx + 1, 0 = empty).
    bytes_lut_hashes: []const u64 = &.{},
    bytes_lut_slots: []const u16 = &.{},
    bytes_map: std.StringHashMapUnmanaged(u16) = .empty,

    inline fn bytesHash(bytes: []const u8) u64 {
        var h: u64 = 0x9e3779b97f4a7c15;
        var i: usize = 0;
        while (i + 8 <= bytes.len) : (i += 8) {
            h = (h ^ std.mem.readInt(u64, bytes[i..][0..8], .little)) *% 0xbf58476d1ce4e5b9;
            h ^= h >> 30;
        }
        if (i < bytes.len) {
            var tail: u64 = 0;
            var sh: u6 = 0;
            while (i < bytes.len) : (i += 1) {
                tail |= @as(u64, bytes[i]) << sh;
                sh +%= 8;
            }
            h = (h ^ tail) *% 0xbf58476d1ce4e5b9;
            h ^= h >> 30;
        }
        return h;
    }

    pub inline fn indexOfScalar(d: *const DomTable, raw: u64) ?u32 {
        @setRuntimeSafety(false);
        if (d.is_contig_int) {
            const x: i64 = @bitCast(raw);
            if (x < d.int_lo or x > d.int_hi) return null;
            return @intCast(x - d.int_lo);
        }
        if (d.atom_kind != .none) {
            const id: u32 = @truncate(raw);
            if (d.atom_lut.len > 0) {
                const delta = id -% d.atom_lut_base;
                if (delta < d.atom_lut.len) {
                    const idx = d.atom_lut[delta];
                    if (idx != 255) return idx;
                }
                return null;
            }
            if (d.atom_ids.len > 0) {
                for (d.atom_ids, 0..) |aid, i| {
                    if (aid == id) return @intCast(i);
                }
                return null;
            }
            return if (d.atom_map.get(id)) |i| @as(u32, i) else null;
        }
        if (d.elem_td) |etd| {
            switch (etd.tag) {
                .enum_str => {
                    if (raw >= d.vals.len) return null;
                    return @intCast(raw);
                },
                .boolean => {
                    const b = (raw & 1) != 0;
                    for (d.vals, 0..) |v, i| if (v == .boolean and v.boolean == b) return @intCast(i);
                    return null;
                },
                .int => {
                    const x: i64 = @bitCast(raw);
                    for (d.vals, 0..) |v, i| if (v == .int and v.int == x) return @intCast(i);
                    return null;
                },
                else => {
                    var buf: [8]u8 = undefined;
                    if (!etd.writeScalar(&buf, raw)) return null;
                    return d.indexOfBytes(buf[0..etd.size]);
                },
            }
        }
        return null;
    }

    pub inline fn indexOfBytes(d: *const DomTable, bytes: []const u8) ?u32 {
        @setRuntimeSafety(false);
        if (d.elem_size == 0 or bytes.len != d.elem_size) return null;
        if (d.bytes_lut_slots.len > 0) {
            const h = bytesHash(bytes);
            const mask = d.bytes_lut_slots.len - 1;
            var pos: usize = @intCast(h & mask);
            while (true) : (pos = (pos + 1) & mask) {
                const s = d.bytes_lut_slots[pos];
                if (s == 0) return null;
                if (d.bytes_lut_hashes[pos] == h) {
                    const idx: usize = s - 1;
                    const slice = d.encoded[idx * d.elem_size ..][0..d.elem_size];
                    if (std.mem.eql(u8, slice, bytes)) return @intCast(idx);
                }
            }
        }
        var i: usize = 0;
        while (i < d.vals.len) : (i += 1) {
            const slice = d.encoded[i * d.elem_size ..][0..d.elem_size];
            if (std.mem.eql(u8, slice, bytes)) return @intCast(i);
        }
        return null;
    }

    pub fn scalarAt(d: *const DomTable, idx: usize) u64 {
        if (d.is_contig_int) return @bitCast(d.int_lo + @as(i64, @intCast(idx)));
        const v = d.vals[idx];
        return switch (v) {
            .boolean => |b| @intFromBool(b),
            .int => |x| @bitCast(x),
            .str => |s| s,
            .model => |m| m,
            else => idx,
        };
    }

    pub fn bytesAt(d: *const DomTable, idx: usize) []const u8 {
        return d.encoded[idx * d.elem_size ..][0..d.elem_size];
    }

    pub fn scalarAtFor(d: *const DomTable, idx: usize, etd: *const TypeDesc) u64 {
        return switch (etd.tag) {
            .enum_str => idx,
            .boolean => @intFromBool(d.vals[idx].boolean),
            .int => @bitCast(d.vals[idx].int),
            .str_atom => switch (d.vals[idx]) {
                .str => |s| s,
                .model => |m| m,
                else => 0,
            },
            else => d.scalarAt(idx),
        };
    }
};

pub const VarInfo = struct {
    offset: u32,
    size: u32,
    td: *const TypeDesc,
};

pub const Layout = struct {
    vars: []const VarInfo,
    doms: []const DomTable,
    state_bytes: u32,
    all_vars_mask: u64,
};

// ============================================================ Value <-> Bytes

pub fn encodeValue(td: *const TypeDesc, doms: []const DomTable, v: Value, dst: []u8) bool {
    if (dst.len != td.size) return false;
    switch (td.tag) {
        .boolean => {
            if (v != .boolean) return false;
            dst[0] = @intFromBool(v.boolean);
            return true;
        },
        .int => |k| {
            if (v != .int) return false;
            return k.write(dst.ptr, v.int);
        },
        .str_atom => |is_model| {
            const id: u32 = if (is_model) (if (v == .model) v.model else return false) else (if (v == .str) v.str else return false);
            std.mem.writeInt(u32, dst[0..4], id, .little);
            return true;
        },
        .enum_str => |di| {
            const d = &doms[di];
            for (d.vals, 0..) |dv, i| {
                if (V.eql(dv, v)) {
                    if (i > 255) return false;
                    dst[0] = @intCast(i);
                    return true;
                }
            }
            return false;
        },
        .bitset => |b| {
            if (v != .set) return false;
            const d = &doms[b.dom];
            var bits: u64 = 0;
            for (v.set) |elem| {
                const idx = findValIndex(d.vals, elem) orelse return false;
                bits |= @as(u64, 1) << @intCast(idx);
            }
            return td.writeScalar(dst.ptr, bits);
        },
        .wide_bitset => |wb| {
            if (v != .set) return false;
            const d = &doms[wb.dom];
            @memset(dst, 0);
            for (v.set) |elem| {
                const idx = findValIndex(d.vals, elem) orelse return false;
                const wi = idx / 64;
                const bi: u6 = @intCast(idx % 64);
                var w = std.mem.readInt(u64, dst[wi * 8 ..][0..8], .little);
                w |= @as(u64, 1) << bi;
                std.mem.writeInt(u64, dst[wi * 8 ..][0..8], w, .little);
            }
            return true;
        },
        .dom_fn => |df| {
            const d = &doms[df.dom];
            if (v == .seq and d.is_contig_int and d.int_lo == 1 and v.seq.len == d.vals.len) {
                for (v.seq, 0..) |ev, i| {
                    const off = i * df.elem.size;
                    if (!encodeValue(df.elem, doms, ev, dst[off..][0..df.elem.size])) return false;
                }
                return true;
            }
            if (v != .func) return false;
            const f = v.func;
            if (f.keys.len != d.vals.len) return false;
            for (d.vals, 0..) |dv, i| {
                const fi = findValIndex(f.keys, dv) orelse return false;
                const off = i * df.elem.size;
                if (!encodeValue(df.elem, doms, f.vals[fi], dst[off..][0..df.elem.size])) return false;
            }
            return true;
        },
        .tuple => |tp| {
            if (v != .seq or v.seq.len != tp.elems.len) return false;
            for (tp.elems, tp.offsets, v.seq) |etd, off, ev| {
                if (!encodeValue(etd, doms, ev, dst[off..][0..etd.size])) return false;
            }
            return true;
        },
        .rec => |rc| {
            if (v != .func) return false;
            const f = v.func;
            @memset(dst, 0);
            var has_mask: u64 = 0;
            for (f.keys, f.vals) |k, fv| {
                if (k != .str) return false;
                const fd = td.fieldById(k.str) orelse return false;
                if (rc.is_variant) has_mask |= fd.bit;
                if (!encodeValue(fd.td, doms, fv, dst[fd.offset..][0..fd.td.size])) return false;
            }
            if (rc.is_variant) {
                std.mem.writeInt(u64, dst[0..8], has_mask, .little);
            } else {
                if (f.keys.len != rc.fields.len) return false;
            }
            return true;
        },
        .bounded_seq => |bs| {
            if (v != .seq or v.seq.len > bs.max_len) return false;
            @memset(dst, 0);
            td.writeSeqLen(dst.ptr, @intCast(v.seq.len));
            for (v.seq, 0..) |ev, i| {
                const off = @as(usize, bs.len_bytes) + i * bs.elem.size;
                if (!encodeValue(bs.elem, doms, ev, dst[off..][0..bs.elem.size])) return false;
            }
            return true;
        },
    }
}

fn findValIndex(vals: []const Value, target: Value) ?usize {
    for (vals, 0..) |v, i| if (V.eql(v, target)) return i;
    return null;
}

pub fn unpackValue(a: std.mem.Allocator, td: *const TypeDesc, doms: []const DomTable, src: []const u8) std.mem.Allocator.Error!Value {
    return switch (td.tag) {
        .boolean => .{ .boolean = src[0] != 0 },
        .int => |k| .{ .int = k.read(src.ptr) },
        .str_atom => |is_model| blk: {
            const id = std.mem.readInt(u32, src[0..4], .little);
            break :blk if (is_model) .{ .model = id } else .{ .str = id };
        },
        .enum_str => |di| try V.copyTo(a, doms[di].vals[src[0]]),
        .bitset => |b| blk: {
            const d = &doms[b.dom];
            const bits = td.readScalar(src.ptr);
            const cnt = @popCount(bits);
            const xs = try a.alloc(Value, cnt);
            var rem = bits;
            var out: usize = 0;
            while (rem != 0) : (rem &= rem - 1) {
                const bi: usize = @ctz(rem);
                xs[out] = try V.copyTo(a, d.vals[bi]);
                out += 1;
            }
            break :blk .{ .set = V.normalize(xs) };
        },
        .wide_bitset => |wb| blk: {
            const d = &doms[wb.dom];
            var cnt: usize = 0;
            for (0..wb.words) |wi| {
                cnt += @popCount(std.mem.readInt(u64, src[wi * 8 ..][0..8], .little));
            }
            const xs = try a.alloc(Value, cnt);
            var out: usize = 0;
            for (0..wb.words) |wi| {
                var rem = std.mem.readInt(u64, src[wi * 8 ..][0..8], .little);
                while (rem != 0) : (rem &= rem - 1) {
                    const bi: usize = wi * 64 + @ctz(rem);
                    if (bi < d.vals.len) {
                        xs[out] = try V.copyTo(a, d.vals[bi]);
                        out += 1;
                    }
                }
            }
            break :blk .{ .set = V.normalize(xs[0..out]) };
        },
        .dom_fn => |df| blk: {
            const d = &doms[df.dom];
            const pairs = try a.alloc(struct { k: Value, v: Value }, d.vals.len);
            for (d.vals, 0..) |dv, i| {
                const off = i * df.elem.size;
                pairs[i] = .{
                    .k = try V.copyTo(a, dv),
                    .v = try unpackValue(a, df.elem, doms, src[off..][0..df.elem.size]),
                };
            }
            std.mem.sort(@TypeOf(pairs[0]), pairs, {}, struct {
                fn lt(_: void, x: @TypeOf(pairs[0]), y: @TypeOf(pairs[0])) bool {
                    return V.cmp(x.k, y.k) == .lt;
                }
            }.lt);
            const keys = try a.alloc(Value, d.vals.len);
            const vals = try a.alloc(Value, d.vals.len);
            for (pairs, keys, vals) |pr, *k, *vl| {
                k.* = pr.k;
                vl.* = pr.v;
            }
            const fn_obj = try a.create(V.Func);
            fn_obj.* = .{ .keys = keys, .vals = vals, .shape = V.shapes.intern(keys) };
            break :blk .{ .func = fn_obj };
        },
        .tuple => |tp| blk: {
            const xs = try a.alloc(Value, tp.elems.len);
            for (tp.elems, tp.offsets, xs) |etd, off, *x| {
                x.* = try unpackValue(a, etd, doms, src[off..][0..etd.size]);
            }
            break :blk .{ .seq = xs };
        },
        .rec => |rc| blk: {
            const has_mask: u64 = if (rc.is_variant) std.mem.readInt(u64, src[0..8], .little) else ~@as(u64, 0);
            var cnt: usize = 0;
            for (rc.fields) |fd| if (!rc.is_variant or (has_mask & fd.bit) != 0) {
                cnt += 1;
            };
            const pairs = try a.alloc(struct { k: Value, v: Value }, cnt);
            var out: usize = 0;
            for (rc.fields) |fd| {
                if (rc.is_variant and (has_mask & fd.bit) == 0) continue;
                pairs[out] = .{
                    .k = .{ .str = fd.id },
                    .v = try unpackValue(a, fd.td, doms, src[fd.offset..][0..fd.td.size]),
                };
                out += 1;
            }
            std.mem.sort(@TypeOf(pairs[0]), pairs, {}, struct {
                fn lt(_: void, x: @TypeOf(pairs[0]), y: @TypeOf(pairs[0])) bool {
                    return V.cmp(x.k, y.k) == .lt;
                }
            }.lt);
            const keys = try a.alloc(Value, cnt);
            const vals = try a.alloc(Value, cnt);
            for (pairs, keys, vals) |pr, *k, *vl| {
                k.* = pr.k;
                vl.* = pr.v;
            }
            const fn_obj = try a.create(V.Func);
            fn_obj.* = .{ .keys = keys, .vals = vals, .shape = V.shapes.intern(keys) };
            break :blk .{ .func = fn_obj };
        },
        .bounded_seq => |bs| blk: {
            const len = td.readSeqLen(src.ptr);
            const xs = try a.alloc(Value, len);
            for (0..len) |i| {
                const off = @as(usize, bs.len_bytes) + i * bs.elem.size;
                xs[i] = try unpackValue(a, bs.elem, doms, src[off..][0..bs.elem.size]);
            }
            break :blk .{ .seq = xs };
        },
    };
}

pub fn unpackState(a: std.mem.Allocator, layout: *const Layout, bytes: []const u8) std.mem.Allocator.Error![]Value {
    const out = try a.alloc(Value, layout.vars.len);
    for (layout.vars, out) |vi, *v| {
        v.* = try unpackValue(a, vi.td, layout.doms, bytes[vi.offset..][0..vi.size]);
    }
    return out;
}

pub inline fn hashState(bytes: []const u8) u64 {
    @setRuntimeSafety(false);
    var h: u64 = 0x9e3779b97f4a7c15;
    var i: usize = 0;
    while (i + 8 <= bytes.len) : (i += 8) {
        const k = std.mem.readInt(u64, bytes[i..][0..8], .little);
        h = (h ^ k) *% 0x9e3779b97f4a7c15;
        h = (h ^ (h >> 27)) *% 0x94d049bb133111eb;
    }
    if (i < bytes.len) {
        var tail: u64 = 0;
        var sh: u6 = 0;
        while (i < bytes.len) : (i += 1) {
            tail |= @as(u64, bytes[i]) << sh;
            sh +%= 8;
        }
        h = (h ^ tail) *% 0xbf58476d1ce4e5b9;
    }
    h ^= h >> 30;
    h *%= 0xbf58476d1ce4e5b9;
    h ^= h >> 27;
    h *%= 0x94d049bb133111eb;
    h ^= h >> 31;
    return h;
}

// ============================================================ Bytecode IR

pub const ConstSet = struct {
    elem_td: *const TypeDesc,
    count: u32,
    offset: u32, // offset in const_pool for non-range sets
    elem_stride: u32,
    is_range: bool = false,
    is_scalar: bool = true,
    lo: i64 = 0,
    hi: i64 = 0,
};

pub const ExprOp = union(enum) {
    // Loads & moves
    load_imm: struct { dst: u8, val: u64 },
    load_const_ptr: struct { dst: u8, offset: u32 },
    load_var_scalar: struct { dst: u8, offset: u32, td: *const TypeDesc, primed: bool },
    load_var_ptr: struct { dst: u8, offset: u32, primed: bool },
    move: struct { dst: u8, src: u8 },

    // Checked i64 arithmetic
    i_add: struct { dst: u8, a: u8, b: u8 },
    i_sub: struct { dst: u8, a: u8, b: u8 },
    i_mul: struct { dst: u8, a: u8, b: u8 },
    i_div: struct { dst: u8, a: u8, b: u8 },
    i_mod: struct { dst: u8, a: u8, b: u8 },
    i_pow: struct { dst: u8, a: u8, b: u8 },
    i_neg: struct { dst: u8, a: u8 },

    // Scalar comparisons
    i_eq: struct { dst: u8, a: u8, b: u8 },
    i_neq: struct { dst: u8, a: u8, b: u8 },
    i_lt: struct { dst: u8, a: u8, b: u8 },
    i_le: struct { dst: u8, a: u8, b: u8 },
    i_gt: struct { dst: u8, a: u8, b: u8 },
    i_ge: struct { dst: u8, a: u8, b: u8 },
    i_in_range: struct { dst: u8, x: u8, lo: u8, hi: u8 },
    i_ge_zero: struct { dst: u8, x: u8 }, // Nat check
    b_not: struct { dst: u8, a: u8 },
    b_eq: struct { dst: u8, a: u8, b: u8 },
    b_neq: struct { dst: u8, a: u8, b: u8 },

    // Control flow
    jmp: u32,
    jmp_if_false: struct { cond: u8, target: u32 },
    jmp_if_true: struct { cond: u8, target: u32 },
    ret: u8,
    bail,

    // Raw memory compare (records, tuples, dom_fns, wide_bitsets, bounded_seqs)
    mem_eq: struct { dst: u8, a: u8, b: u8, len: u32 },
    mem_neq: struct { dst: u8, a: u8, b: u8, len: u32 },

    // Enum/atom conversion & comparison
    enum_to_dom_idx: struct { dst: u8, src: u8, src_dom: u32, dst_dom: u32 },
    scalar_to_dom_idx: struct { dst: u8, src: u8, dom: u32 },
    bytes_to_dom_idx: struct { dst: u8, src: u8, dom: u32 },
    dom_idx_to_scalar: struct { dst: u8, src: u8, dom: u32, etd: *const TypeDesc },
    dom_idx_to_ptr: struct { dst: u8, src: u8, dom: u32 },

    // BitSet (<= 64 elements, value in register)
    bs_in_scalar: struct { dst: u8, elem: u8, set: u8, dom: u32 },
    bs_in_bytes: struct { dst: u8, elem: u8, set: u8, dom: u32 },
    bs_card: struct { dst: u8, set: u8 },
    bs_cup: struct { dst: u8, a: u8, b: u8 },
    bs_cap: struct { dst: u8, a: u8, b: u8 },
    bs_setminus: struct { dst: u8, a: u8, b: u8 },
    bs_subseteq: struct { dst: u8, a: u8, b: u8 },
    bs_set_bit_scalar: struct { dst: u8, set: u8, elem: u8, dom: u32 },
    bs_set_bit_bytes: struct { dst: u8, set: u8, elem: u8, dom: u32 },
    bs_clear_bit_scalar: struct { dst: u8, set: u8, elem: u8, dom: u32 },

    // WideBitSet (<= 512 elements, ptr to `[words]u64`)
    wbs_in_scalar: struct { dst: u8, elem: u8, set: u8, dom: u32 },
    wbs_in_bytes: struct { dst: u8, elem: u8, set: u8, dom: u32 },
    wbs_card: struct { dst: u8, set: u8, words: u8 },
    wbs_cup: struct { dst: u8, a: u8, b: u8, words: u8 },
    wbs_cap: struct { dst: u8, a: u8, b: u8, words: u8 },
    wbs_setminus: struct { dst: u8, a: u8, b: u8, words: u8 },
    wbs_subseteq: struct { dst: u8, a: u8, b: u8, words: u8 },
    wbs_set_bit_scalar: struct { dst: u8, set: u8, elem: u8, dom: u32, words: u8 },
    wbs_set_bit_bytes: struct { dst: u8, set: u8, elem: u8, dom: u32, words: u8 },
    wbs_clear_bit_bytes: struct { dst: u8, set: u8, elem: u8, dom: u32, words: u8 },
    wbs_alloc_zero: struct { dst: u8, words: u8 },

    // DomFn
    df_get_scalar: struct { dst: u8, df: u8, key: u8, dom: u32, etd: *const TypeDesc, key_is_enum: bool },
    df_get_ptr: struct { dst: u8, df: u8, key: u8, dom: u32, elem_size: u32, key_is_enum: bool },
    df_get_scalar_bytes: struct { dst: u8, df: u8, key: u8, dom: u32, etd: *const TypeDesc },
    df_get_ptr_bytes: struct { dst: u8, df: u8, key: u8, dom: u32, elem_size: u32 },
    df_alloc_copy: struct { dst: u8, src: u8, size: u32 },
    df_alloc_zero: struct { dst: u8, size: u32 },
    df_set_scalar: struct { df: u8, key: u8, val: u8, dom: u32, etd: *const TypeDesc, key_is_enum: bool },
    df_set_bytes: struct { df: u8, key: u8, val: u8, dom: u32, elem_size: u32, key_is_enum: bool },
    df_set_scalar_idx: struct { df: u8, idx: u8, val: u8, dom_len: u32, etd: *const TypeDesc },
    df_set_bytes_idx: struct { df: u8, idx: u8, val: u8, dom_len: u32, elem_size: u32 },
    /// Native fast loop for `FoldFunctionOnSet(+, 0, f, DOMAIN f)` on integer `dom_fn`.
    df_sum_all: struct { dst: u8, df: u8, dom_len: u32, etd: *const TypeDesc },
    /// Native fast loop for `FoldFunctionOnSet(+, 0, f, Rng(lo, hi))` on contiguous-int `dom_fn`.
    df_sum_range: struct { dst: u8, df: u8, lo: u8, hi: u8, dom: u32, etd: *const TypeDesc },

    // BoundedSeq
    seq_len: struct { dst: u8, seq: u8, len_bytes: u8 },
    seq_is_empty: struct { dst: u8, seq: u8, len_bytes: u8 },
    seq_head_scalar: struct { dst: u8, seq: u8, td: *const TypeDesc },
    seq_head_ptr: struct { dst: u8, seq: u8, td: *const TypeDesc },
    seq_idx_scalar: struct { dst: u8, seq: u8, idx: u8, td: *const TypeDesc },
    seq_idx_ptr: struct { dst: u8, seq: u8, idx: u8, td: *const TypeDesc },
    seq_tail: struct { dst: u8, seq: u8, td: *const TypeDesc },
    seq_append_scalar: struct { dst: u8, seq: u8, val: u8, td: *const TypeDesc },
    seq_append_bytes: struct { dst: u8, seq: u8, val: u8, td: *const TypeDesc },
    seq_alloc_empty: struct { dst: u8, td: *const TypeDesc },
    seq_set_scalar: struct { seq: u8, idx: u8, val: u8, td: *const TypeDesc },
    seq_set_bytes: struct { seq: u8, idx: u8, val: u8, td: *const TypeDesc },
    seq_subseq: struct { dst: u8, seq: u8, from: u8, to: u8, td: *const TypeDesc },
    seq_concat: struct { dst: u8, a: u8, b: u8, td: *const TypeDesc },

    // Record & Tuple
    rec_get_scalar: struct { dst: u8, rec: u8, offset: u32, td: *const TypeDesc, bit: u64 },
    rec_get_ptr: struct { dst: u8, rec: u8, offset: u32, bit: u64 },
    rec_alloc: struct { dst: u8, size: u32, has_mask: u64, is_variant: bool },
    rec_copy: struct { dst: u8, src: u8, size: u32 },
    rec_set_scalar: struct { rec: u8, offset: u32, val: u8, td: *const TypeDesc },
    rec_set_bytes: struct { rec: u8, offset: u32, val: u8, size: u32 },

    // Constant-set membership check
    in_const_set_scalar: struct { dst: u8, elem: u8, set_id: u32 },
    in_const_set_bytes: struct { dst: u8, elem: u8, set_id: u32 },

    // Bounded loops (for \A, \E, CHOOSE, Sum, Fold, etc.)
    // `iter_reg` holds current index; `limit_reg` holds limit or remaining bits.
    loop_init_range: struct { iter: u8, limit: u8, lo: u8, hi: u8, end_ip: u32 },
    loop_step_range: struct { iter: u8, limit: u8, body_ip: u32 },
    loop_init_bs: struct { dst: u8, bits: u8, set: u8, dom: u32, etd: *const TypeDesc, end_ip: u32 },
    loop_step_bs: struct { dst: u8, bits: u8, dom: u32, etd: *const TypeDesc, body_ip: u32 },
    loop_init_wbs: struct { dst: u8, idx: u8, set: u8, dom: u32, words: u8, is_scalar: bool, etd: ?*const TypeDesc, end_ip: u32 },
    loop_step_wbs: struct { dst: u8, idx: u8, set: u8, dom: u32, words: u8, is_scalar: bool, etd: ?*const TypeDesc, body_ip: u32 },
    loop_init_cset: struct { dst: u8, idx: u8, set_id: u32, end_ip: u32 },
    loop_step_cset: struct { dst: u8, idx: u8, set_id: u32, body_ip: u32 },
};

pub const OpCode = enum(u8) {
    load_imm_u32,
    load_imm_s32,
    load_imm64,
    load_const_ptr,
    ld_cur_u8,
    ld_cur_i8,
    ld_cur_u16,
    ld_cur_i16,
    ld_cur_u32,
    ld_cur_i32,
    ld_cur_u64,
    ld_next_u8,
    ld_next_i8,
    ld_next_u16,
    ld_next_i16,
    ld_next_u32,
    ld_next_i32,
    ld_next_u64,
    ld_cur_ptr,
    ld_next_ptr,
    move,
    i_add,
    i_sub,
    i_mul,
    i_div,
    i_mod,
    i_pow,
    i_neg,
    i_eq,
    i_neq,
    i_lt,
    i_le,
    i_gt,
    i_ge,
    i_in_range,
    i_ge_zero,
    b_not,
    b_eq,
    b_neq,
    jmp,
    jmp_if_false,
    jmp_if_true,
    ret,
    bail,
    mem_eq,
    mem_neq,
    enum_to_dom_idx,
    scalar_to_dom_idx,
    bytes_to_dom_idx,
    dom_idx_to_scalar,
    dom_idx_to_ptr,
    bs_in_scalar,
    bs_in_bytes,
    bs_card,
    bs_cup,
    bs_cap,
    bs_setminus,
    bs_subseteq,
    bs_set_bit_scalar,
    bs_set_bit_bytes,
    bs_clear_bit_scalar,
    wbs_in_scalar,
    wbs_in_bytes,
    wbs_card,
    wbs_cup,
    wbs_cap,
    wbs_setminus,
    wbs_subseteq,
    wbs_set_bit_scalar,
    wbs_set_bit_bytes,
    wbs_clear_bit_bytes,
    wbs_alloc_zero,
    df_get_u8_enum,
    df_get_i8_enum,
    df_get_u8_sc,
    df_get_i8_sc,
    df_get_ptr_enum,
    df_get_ptr_bytes,
    df_get_scalar,
    df_get_ptr,
    df_get_scalar_bytes,
    df_alloc_copy,
    df_alloc_zero,
    df_set_scalar,
    df_set_bytes,
    df_set_scalar_idx,
    df_set_bytes_idx,
    df_sum_all_i8,
    df_sum_all_u8,
    df_sum_all,
    df_sum_range,
    seq_len,
    seq_is_empty,
    seq_head_scalar,
    seq_head_ptr,
    seq_idx_scalar,
    seq_idx_ptr,
    seq_tail,
    seq_append_scalar,
    seq_append_bytes,
    seq_alloc_empty,
    seq_set_scalar,
    seq_set_bytes,
    seq_subseq,
    seq_concat,
    rec_get_u8,
    rec_get_i8,
    rec_get_u16,
    rec_get_i16,
    rec_get_u32,
    rec_get_i32,
    rec_get_u64,
    rec_get_ptr_fixed,
    rec_get_scalar,
    rec_get_ptr,
    rec_alloc,
    rec_copy,
    rec_set_scalar,
    rec_set_bytes,
    in_const_set_scalar,
    in_const_set_bytes,
    loop_init_range,
    loop_step_range,
    loop_init_bs,
    loop_step_bs,
    loop_init_wbs,
    loop_step_wbs,
    loop_init_cset,
    loop_step_cset,
};

pub const Inst = extern struct {
    op: OpCode,
    dst: u8 = 0,
    a: u8 = 0,
    b: u8 = 0,
    imm: u32 = 0,

    comptime {
        if (@sizeOf(Inst) != 8) @compileError("Inst must be 8 bytes");
    }
};

pub const OpAux = union(enum) {
    dom_td: struct { dom: u32, td: *const TypeDesc, flag: bool = false },
    dom_sz: struct { dom: u32, size: u32, flag: bool = false },
    df_set_sc: struct { dom_or_len: u32, td: *const TypeDesc, key_is_enum: bool },
    df_set_b: struct { dom_or_len: u32, size: u32, key_is_enum: bool },
    df_sum: struct { dom_or_len: u32, td: *const TypeDesc, hi_reg: u8 },
    rec_sc: struct { offset: u32, td: *const TypeDesc, bit: u64 },
    rec_ptr: struct { offset: u32, bit: u64 },
    rec_alloc: struct { size: u32, has_mask: u64, is_variant: bool },
    seq_td: *const TypeDesc,
    loop_range: struct { ip: u32, r0: u8, r1: u8 },
    loop_bs: struct { ip: u32, dom: u32, etd: *const TypeDesc },
    loop_wbs: struct { ip: u32, dom: u32, words: u8, is_scalar: bool, etd: ?*const TypeDesc },
    loop_cset: struct { ip: u32, set_id: u32 },
};

pub const ExprCode = struct {
    insts: []const Inst,
    ret_td: *const TypeDesc,
};

pub const IterKind = enum(u8) {
    bitset,
    wide_bitset,
    const_set,
    range, // lo..hi dynamic
    dom_all, // all elements of doms[dom]
    seq_elems, // elements of a bounded_seq
    setminus_one, // const_set \ {excl_expr}
};

pub const IterDesc = struct {
    kind: IterKind,
    expr: u32, // ExprCode index for set (or `lo` for dynamic range, or `excl` for setminus_one)
    expr2: u32 = 0, // `hi` for dynamic range
    dom: u32 = 0,
    set_id: u32 = 0,
    elem_td: *const TypeDesc,
    words: u8 = 0,
    len_bytes: u8 = 0,
};

pub const CmpOp = enum(u8) { eq, neq, lt, le, gt, ge };

pub const ActNode = union(enum) {
    emit,
    seq: struct { start: u32, len: u32 },
    branch: struct { start: u32, len: u32 },
    guard: u32, // ExprCode id
    unchanged: u64, // bitmask of variable indices
    /// Pre-coalesced contiguous `UNCHANGED` byte span (1 memcpy, 0 loop).
    unchanged_span: struct { mask: u64, offset: u16, len: u16 },
    assign_var: struct { vi: u8, expr: u32 },
    /// Fused superinstructions (zero `execExpr` dispatch in `Next` hot loop!)
    guard_var_cmp_imm: struct { offset: u16, kind: u8, cmp: CmpOp, imm: i64 },
    guard_df_u8_eq_imm: struct { df_off: u16, key_reg: u8, dom: u16, eq: bool, imm: u8 },
    guard_df_u8_gt_zero: struct { df_off: u16, key_reg: u8, dom: u16, is_signed: bool },
    guard_bs_has_reg: struct { bs_off: u16, width: u8, key_reg: u8, dom: u16, negate: bool },
    assign_var_imm: struct { vi: u8, offset: u16, width: u8, imm: u64 },
    assign_var_add_imm: struct { vi: u8, offset: u16, kind: IntKind, delta: i64 },
    assign_df_u8_except: struct { vi: u8, df_off: u16, df_sz: u16, key_reg: u8, dom: u16, val: u8 },
    assign_df_int_add: struct { vi: u8, df_off: u16, df_sz: u16, key_reg: u8, dom: u16, kind: IntKind, delta: i64 },
    assign_bs_toggle_reg: struct { vi: u8, bs_off: u16, width: u8, key_reg: u8, dom: u16, add: bool },
    choose_var: struct { vi: u8, iter: IterDesc },
    exists: struct { reg: u8, iter: IterDesc, body: u32 },
    if_else: struct { cond: u32, then_n: u32, else_n: u32 },
    let_bind: struct { reg: u8, expr: u32, body: u32 },
    label: struct { cov_id: u32, body: u32 },
    noop,
};

pub const FastConstraint = union(enum) {
    var_cmp: struct { offset: u16, kind: IntKind, cmp: CmpOp, imm: i64 },
    df_all_cmp: struct { df_off: u16, dom_len: u16, kind: IntKind, cmp: CmpOp, imm: i64 },
};

// ============================================================ Compiled Program

pub const CompiledProgram = struct {
    arena: std.heap.ArenaAllocator,
    p: *const E.Program,
    layout: Layout,
    const_pool: []const u8,
    const_sets: []const ConstSet,
    op_aux: []const OpAux = &.{},
    imm64_pool: []const u64 = &.{},
    exprs: []const ExprCode,
    act_nodes: []const ActNode,
    act_children: []const u32,
    init_root: u32,
    next_root: u32,
    constraints: []const u32,
    fast_constraints: []const FastConstraint = &.{},
    action_constraints: []const u32,
    invariants: []const u32,
    invariant_names: []const []const u8,
    cov_root: ?*ast.Def,

    pub fn deinit(self: *CompiledProgram) void {
        const pa = self.arena.child_allocator;
        self.arena.deinit();
        pa.destroy(self);
    }

    pub fn run(self: *const CompiledProgram, opts: check.Options) Error!check.Result {
        return runProgram(self, opts);
    }
};

// ============================================================ Compiler Helpers

fn floorDiv(a: i64, b: i64) ?i64 {
    if (b == 0) return null;
    if (a == std.math.minInt(i64) and b == -1) return null;
    return @divFloor(a, b);
}

fn floorMod(a: i64, b: i64) ?i64 {
    if (b <= 0) return null;
    return @mod(a, b);
}

fn checkedPow(a: i64, b: i64) ?i64 {
    if (b < 0) return null;
    var res: i64 = 1;
    var base: i64 = a;
    var exp: u64 = @intCast(b);
    while (exp > 0) {
        if ((exp & 1) != 0) {
            const ov = @mulWithOverflow(res, base);
            if (ov[1] != 0) return null;
            res = ov[0];
        }
        exp >>= 1;
        if (exp > 0) {
            const ov = @mulWithOverflow(base, base);
            if (ov[1] != 0) return null;
            base = ov[0];
        }
    }
    return res;
}

fn narrowKind(b: C.IntBounds, exact: bool) IntKind {
    if (!b.has or b.hi < b.lo) return .i64;
    if (exact) {
        if (b.lo >= 0 and b.hi <= 255) return .u8;
        if (b.lo >= -128 and b.hi <= 127) return .i8;
        if (b.lo >= 0 and b.hi <= 65535) return .u16;
        if (b.lo >= -32768 and b.hi <= 32767) return .i16;
        if (b.lo >= -2147483648 and b.hi <= 2147483647) return .i32;
        return .i64;
    }
    // Without an exact TypeOK range hint, always prefer signed narrow ints
    // (same 1B/2B width, avoids spurious VmBailout on decrements below 0!).
    if (b.lo >= -100 and b.hi <= 100) return .i8;
    if (b.lo >= -30000 and b.hi <= 30000) return .i16;
    if (b.lo >= -2000000000 and b.hi <= 2000000000) return .i32;
    return .i64;
}

fn nodeIsConst(n: *const Node, depth: u32) bool {
    if (depth > 24) return false;
    if (n.kval != null) return true;
    return switch (n.data) {
        .num, .str, .boolean, .boolean_set => true,
        .at, .prime, .action_sq, .action_angle, .fairness => false,
        .ident => |id| switch (id.ref) {
            .constant, .builtin => true,
            .op => |d| d.params.len == 0 and d.fn_binds == null and (d.constant_level or nodeIsConst(d.body, depth + 1)),
            else => false,
        },
        .app => |ap| blk: {
            for (ap.args) |arg| if (!nodeIsConst(arg, depth + 1)) break :blk false;
            break :blk switch (ap.ref) {
                .builtin => |b| b != .tlc_get and b != .tlc_set and b != .random_element,
                .op => |d| nodeIsConst(d.body, depth + 1),
                else => false,
            };
        },
        .unop => |u| u.op != .unchanged and u.op != .enabled and u.op != .box and u.op != .diamond and nodeIsConst(u.e, depth + 1),
        .binop => |b| b.op != .leadsto and nodeIsConst(b.l, depth + 1) and nodeIsConst(b.r, depth + 1),
        .conj, .disj, .set_enum, .product, .tuple => |xs| blk: {
            for (xs) |x| if (!nodeIsConst(x, depth + 1)) break :blk false;
            break :blk true;
        },
        .record, .record_set => |fs| blk: {
            for (fs) |f| if (!nodeIsConst(f.e, depth + 1)) break :blk false;
            break :blk true;
        },
        .func_set => |fs| nodeIsConst(fs.dom, depth + 1) and nodeIsConst(fs.rng, depth + 1),
        .if_ => |x| nodeIsConst(x.c, depth + 1) and nodeIsConst(x.t, depth + 1) and nodeIsConst(x.e, depth + 1),
        else => false,
    };
}

fn evalConstExpr(a: std.mem.Allocator, p: *const E.Program, n: *Node) ?Value {
    if (n.kval) |kp| return @as(*const Value, @ptrCast(@alignCast(kp))).*;
    if (!nodeIsConst(n, 0)) return null;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var c = E.Ctx{ .p = p, .a = arena.allocator(), .next = &.{} };
    const v = c.eval(n, null) catch return null;
    return V.copyTo(a, v) catch null;
}

fn unwrapOp(n: *Node, depth: u32) *Node {
    if (depth > 8) return n;
    if (n.data == .ident and n.data.ident.ref == .op and n.data.ident.ref.op.params.len == 0 and n.data.ident.ref.op.fn_binds == null) {
        return unwrapOp(n.data.ident.ref.op.body, depth + 1);
    }
    return n;
}

fn buildIntBoundsFromHint(a: std.mem.Allocator, p: *const E.Program, hint_n: ?*Node) ?C.IntBounds {
    const hn = unwrapOp(hint_n orelse return null, 0);
    const v = evalConstExpr(a, p, hn) orelse return null;
    if (v != .set or v.set.len == 0) return null;
    var b = C.IntBounds{};
    for (v.set) |e| {
        if (e != .int) return null;
        if (!b.has) {
            b.has = true;
            b.lo = e.int;
            b.hi = e.int;
        } else {
            b.lo = @min(b.lo, e.int);
            b.hi = @max(b.hi, e.int);
        }
    }
    return b;
}

const LocalBind = struct {
    reg: u8,
    td: *const TypeDesc,
    /// Optional constant set/dom info when known
    dom_idx: ?u32 = null,
    /// For `LET` zero-arg ops or `inlined` expr bindings
    op_def: ?*ast.Def = null,
    op_env_len: usize = 0,
    /// For zero-arg `LET` value bindings: cached in `reg` when unprimed,
    /// re-evaluated from `let_def.body` when read under prime (`s'` / `UNCHANGED s`).
    let_def: ?*ast.Def = null,
    let_env_len: usize = 0,
    is_expr_alias: bool = false,
};

const CompilerState = struct {
    a: std.mem.Allocator,
    p: *const E.Program,
    plan: C.LayoutPlan,
    doms: std.ArrayList(DomTable) = .empty,
    /// Extra enum domains created beyond plan.doms
    vars: []VarInfo = &.{},
    state_bytes: u32 = 0,
    const_pool: std.ArrayList(u8) = .empty,
    const_sets: std.ArrayList(ConstSet) = .empty,
    op_aux: std.ArrayList(OpAux) = .empty,
    imm64_pool: std.ArrayList(u64) = .empty,
    exprs: std.ArrayList(ExprCode) = .empty,
    act_nodes: std.ArrayList(ActNode) = .empty,
    act_children: std.ArrayList(u32) = .empty,

    // Cached common TypeDescs
    td_bool: *const TypeDesc,
    td_i64: *const TypeDesc,
    td_str: *const TypeDesc,
    td_model: *const TypeDesc,

    fn mkTd(cs: *CompilerState, tag: TypeDesc.Tag, size: u32) Error!*const TypeDesc {
        const td = try cs.a.create(TypeDesc);
        td.* = .{ .tag = tag, .size = size };
        return td;
    }

    fn allocConstBytes(cs: *CompilerState, bytes: []const u8) Error!u32 {
        const off: u32 = @intCast(cs.const_pool.items.len);
        try cs.const_pool.appendSlice(cs.a, bytes);
        return off;
    }

    fn addEnumDom(cs: *CompilerState, vals: []const Value) Error!?u32 {
        if (vals.len == 0 or vals.len > 255) return null;
        // Reuse existing identical enum domain if present.
        for (cs.doms.items, 0..) |*d, i| {
            if (d.vals.len == vals.len) {
                const same = for (d.vals, vals) |dv, vv| {
                    if (!V.eql(dv, vv)) break false;
                } else true;
                if (same) return @intCast(i);
            }
        }
        var dt = DomTable{ .vals = vals };
        try finalizeDomSimple(cs.a, &dt);
        const idx: u32 = @intCast(cs.doms.items.len);
        try cs.doms.append(cs.a, dt);
        return idx;
    }

    fn findDomForValues(cs: *CompilerState, vals: []const Value) ?u32 {
        for (cs.doms.items, 0..) |*d, i| {
            if (d.vals.len == vals.len) {
                const same = for (d.vals, vals) |dv, vv| {
                    if (!V.eql(dv, vv)) break false;
                } else true;
                if (same) return @intCast(i);
            }
        }
        return null;
    }

    fn inferEnumHint(cs: *CompilerState, hint_n: ?*Node) Error!?u32 {
        const hn = unwrapOp(hint_n orelse return null, 0);
        const v = evalConstExpr(cs.a, cs.p, hn) orelse return null;
        if (v != .set or v.set.len == 0 or v.set.len > 255) return null;
        const first = v.set[0];
        if (first != .str and first != .model) return null;
        const kind = std.meta.activeTag(first);
        for (v.set) |e| if (std.meta.activeTag(e) != kind) return null;
        return try cs.addEnumDom(v.set);
    }

    fn buildTypeDesc(
        cs: *CompilerState,
        ty: *const C.Ty,
        hint_n: ?*Node,
        ib: C.IntBounds,
        vi: usize,
        fn_depth: u32,
        in_seq_max: ?u32,
    ) Error!?*const TypeDesc {
        const hn: ?*Node = if (hint_n) |h| unwrapOp(h, 0) else null;
        switch (ty.*) {
            .unknown, .any, .set, .func => return null,
            .boolean => return cs.td_bool,
            .int => {
                var eff_b = ib;
                var exact = false;
                if (hn) |h| {
                    if (buildIntBoundsFromHint(cs.a, cs.p, h)) |hb| {
                        eff_b = hb;
                        exact = true;
                    }
                }
                if (!eff_b.has) {
                    if (fn_depth == 0 and cs.plan.var_b[vi].has) eff_b = cs.plan.var_b[vi] else if (fn_depth == 1 and cs.plan.fn_b[vi].has) eff_b = cs.plan.fn_b[vi] else if (fn_depth == 2 and cs.plan.fn2_b[vi].has) eff_b = cs.plan.fn2_b[vi];
                }
                const kind = narrowKind(eff_b, exact);
                return try cs.mkTd(.{ .int = kind }, kind.byteSize());
            },
            .str, .model => {
                if (try cs.inferEnumHint(hn)) |di| {
                    return try cs.mkTd(.{ .enum_str = di }, 1);
                }
                return if (ty.* == .model) cs.td_model else cs.td_str;
            },
            .bitset => |di| {
                const d = cs.plan.doms[di];
                if (d.vals.len == 0 or d.vals.len > max_dom_wide) return null;
                if (d.vals.len <= 64 and !d.wide) {
                    const width: u8 = if (d.vals.len <= 8) 1 else if (d.vals.len <= 16) 2 else if (d.vals.len <= 32) 4 else 8;
                    return try cs.mkTd(.{ .bitset = .{ .dom = di, .width = width } }, width);
                }
                const words: u8 = @intCast((d.vals.len + 63) / 64);
                return try cs.mkTd(.{ .wide_bitset = .{ .dom = di, .words = words } }, @as(u32, words) * 8);
            },
            .dom_fn => |df| {
                const d = cs.plan.doms[df.dom];
                if (d.vals.len == 0 or d.vals.len > 64) return null;
                const rng_hint: ?*Node = if (hn) |h| (if (h.data == .func_set) h.data.func_set.rng else null) else null;
                const sub_ib: C.IntBounds = if (fn_depth == 0) cs.plan.fn_b[vi] else if (fn_depth == 1) cs.plan.fn2_b[vi] else .{};
                const elem_td = (try cs.buildTypeDesc(df.v, rng_hint, sub_ib, vi, fn_depth + 1, in_seq_max)) orelse return null;
                const total: u64 = @as(u64, d.vals.len) * @as(u64, elem_td.size);
                if (total > max_state_bytes) return null;
                return try cs.mkTd(.{ .dom_fn = .{ .dom = df.dom, .dom_len = @intCast(d.vals.len), .elem = elem_td } }, @intCast(total));
            },
            .tuple => |xs| {
                const elems = try cs.a.alloc(*const TypeDesc, xs.len);
                const offsets = try cs.a.alloc(u32, xs.len);
                var off: u32 = 0;
                for (xs, 0..) |xt, i| {
                    const elem_hint: ?*Node = if (hn) |h| (if (h.data == .product and i < h.data.product.len) h.data.product[i] else null) else null;
                    const etd = (try cs.buildTypeDesc(xt, elem_hint, .{}, vi, fn_depth, null)) orelse return null;
                    elems[i] = etd;
                    offsets[i] = off;
                    off += etd.size;
                }
                return try cs.mkTd(.{ .tuple = .{ .elems = elems, .offsets = offsets } }, off);
            },
            .rec => |fs| {
                if (fs.len > 64) return null;
                const is_variant = fs.len > 0 and fs[0].opt;
                // When the hint is a constant record set (e.g. LamportMutex's `Message`),
                // collect exact enum domains and int bounds across ALL union members.
                const rec_const_set: ?Value = if (hn) |h| blk: {
                    const kv = evalConstExpr(cs.a, cs.p, h) orelse break :blk null;
                    if (kv != .set or kv.set.len == 0 or kv.set.len > max_dom_wide) break :blk null;
                    break :blk kv;
                } else null;
                const fields = try cs.a.alloc(RecFieldDesc, fs.len);
                var off: u32 = if (is_variant) 8 else 0;
                for (fs, 0..) |rf, i| {
                    var fib: C.IntBounds = cs.plan.field_b.get((@as(u64, vi) << 32) | rf.id) orelse .{};
                    var ftd_opt: ?*const TypeDesc = null;
                    if (rec_const_set) |rcs| {
                        if (rf.ty.* == .str or rf.ty.* == .model) {
                            var vals: std.ArrayList(Value) = .empty;
                            var ok = true;
                            for (rcs.set) |dv| {
                                if (dv != .func) {
                                    ok = false;
                                    break;
                                }
                                for (dv.func.keys, dv.func.vals) |k, fv| {
                                    if (k == .str and k.str == rf.id) {
                                        if (fv != .str and fv != .model) {
                                            ok = false;
                                            break;
                                        }
                                        var dup = false;
                                        for (vals.items) |ev| if (V.eql(ev, fv)) {
                                            dup = true;
                                            break;
                                        };
                                        if (!dup) try vals.append(cs.a, fv);
                                        break;
                                    }
                                }
                                if (!ok) break;
                            }
                            if (ok and vals.items.len > 0 and vals.items.len <= 255) {
                                const k0 = std.meta.activeTag(vals.items[0]);
                                var same_k = true;
                                for (vals.items) |ev| if (std.meta.activeTag(ev) != k0) {
                                    same_k = false;
                                    break;
                                };
                                if (same_k) {
                                    std.mem.sort(Value, vals.items, {}, struct {
                                        fn lt(_: void, a: Value, b: Value) bool {
                                            return V.cmp(a, b) == .lt;
                                        }
                                    }.lt);
                                    if (try cs.addEnumDom(vals.items)) |di| {
                                        ftd_opt = try cs.mkTd(.{ .enum_str = di }, 1);
                                    }
                                }
                            }
                        } else if (rf.ty.* == .int) {
                            var cb = C.IntBounds{};
                            var ok = true;
                            for (rcs.set) |dv| {
                                if (dv != .func) {
                                    ok = false;
                                    break;
                                }
                                for (dv.func.keys, dv.func.vals) |k, fv| {
                                    if (k == .str and k.str == rf.id) {
                                        if (fv != .int) {
                                            ok = false;
                                            break;
                                        }
                                        if (!cb.has) {
                                            cb = .{ .has = true, .lo = fv.int, .hi = fv.int };
                                        } else {
                                            cb.lo = @min(cb.lo, fv.int);
                                            cb.hi = @max(cb.hi, fv.int);
                                        }
                                        break;
                                    }
                                }
                                if (!ok) break;
                            }
                            if (ok and cb.has) {
                                fib = cb;
                                const kind = narrowKind(cb, true);
                                ftd_opt = try cs.mkTd(.{ .int = kind }, kind.byteSize());
                            }
                        }
                    }
                    const fhint: ?*Node = if (ftd_opt == null and hn != null) findRecSetFieldHint(hn.?, rf.id) else null;
                    const ftd = ftd_opt orelse ((try cs.buildTypeDesc(rf.ty, fhint, fib, vi, fn_depth, null)) orelse return null);
                    fields[i] = .{
                        .id = rf.id,
                        .offset = off,
                        .td = ftd,
                        .bit = if (is_variant) @as(u64, 1) << @intCast(i) else 0,
                    };
                    off += ftd.size;
                }
                return try cs.mkTd(.{ .rec = .{ .fields = fields, .is_variant = is_variant } }, off);
            },
            .seq => |et| {
                const cap = in_seq_max orelse return null;
                if (cap > max_seq_inline) return null;
                const elem_hint: ?*Node = if (hn) |h| (if (h.data == .app and h.data.app.ref == .builtin and h.data.app.ref.builtin == .seq_set and h.data.app.args.len == 1) h.data.app.args[0] else null) else null;
                const etd = (try cs.buildTypeDesc(et, elem_hint, .{}, vi, fn_depth, null)) orelse return null;
                const len_bytes: u8 = if (cap <= 255) 1 else 2;
                const total: u64 = @as(u64, len_bytes) + @as(u64, cap) * @as(u64, etd.size);
                if (total > max_state_bytes) return null;
                return try cs.mkTd(.{ .bounded_seq = .{ .elem = etd, .max_len = cap, .len_bytes = len_bytes } }, @intCast(total));
            },
        }
    }

    fn inferDomElemTd(cs: *CompilerState, pd: C.DomInfo) Error!?*const TypeDesc {
        const dt = &cs.doms.items[0];
        _ = dt;
        // Prefer exact Value.str / Value.model tags from actual domain values!
        if (pd.vals.len > 0) {
            if (pd.vals[0] == .model) {
                var all_m = true;
                for (pd.vals) |v| if (v != .model) {
                    all_m = false;
                    break;
                };
                if (all_m) return cs.td_model;
            }
            if (pd.vals[0] == .str) {
                var all_s = true;
                for (pd.vals) |v| if (v != .str) {
                    all_s = false;
                    break;
                };
                if (all_s) return cs.td_str;
            }
            // Variant or fixed records: infer exact field types (distinguishing str vs model) from domain values.
            if (pd.vals[0] == .func and pd.elem.* == .rec) {
                const rec = pd.elem.rec;
                const is_variant = rec.len > 0 and rec[0].opt;
                const fields = try cs.a.alloc(RecFieldDesc, rec.len);
                var off: u32 = if (is_variant) 8 else 0;
                for (rec, 0..) |rf, i| {
                    var ftd = (try cs.buildTypeDescSimple(rf.ty)) orelse return null;
                    // Check actual values for this field across pd.vals
                    for (pd.vals) |dv| {
                        if (dv != .func) continue;
                        for (dv.func.keys, dv.func.vals) |k, fv| {
                            if (k == .str and k.str == rf.id) {
                                if (fv == .model) ftd = cs.td_model else if (fv == .str) ftd = cs.td_str;
                                break;
                            }
                        }
                    }
                    fields[i] = .{
                        .id = rf.id,
                        .offset = off,
                        .td = ftd,
                        .bit = if (is_variant) @as(u64, 1) << @intCast(i) else 0,
                    };
                    off += ftd.size;
                }
                return try cs.mkTd(.{ .rec = .{ .fields = fields, .is_variant = is_variant } }, off);
            }
        }
        return cs.buildTypeDescSimple(pd.elem);
    }

    fn buildTypeDescSimple(cs: *CompilerState, ty: *const C.Ty) Error!?*const TypeDesc {
        return cs.buildTypeDesc(ty, null, .{}, 0, 99, null);
    }

    fn buildTypeDescForValue(cs: *CompilerState, v: Value) Error!?*const TypeDesc {
        return switch (v) {
            .boolean => cs.td_bool,
            .int => cs.td_i64,
            .str => cs.td_str,
            .model => cs.td_model,
            .func => |f| blk: {
                if (f.keys.len == 0) break :blk null;
                // Record if all keys are strings
                var all_str = true;
                for (f.keys) |k| if (k != .str) {
                    all_str = false;
                    break;
                };
                if (all_str) {
                    const fields = try cs.a.alloc(RecFieldDesc, f.keys.len);
                    var off: u32 = 0;
                    for (f.keys, f.vals, 0..) |k, fv, i| {
                        const ftd = (try cs.buildTypeDescForValue(fv)) orelse return null;
                        fields[i] = .{ .id = k.str, .offset = off, .td = ftd, .bit = 0 };
                        off += ftd.size;
                    }
                    break :blk try cs.mkTd(.{ .rec = .{ .fields = fields, .is_variant = false } }, off);
                }
                if (cs.findDomForValues(f.keys)) |di| {
                    const etd = (try cs.buildTypeDescForValue(f.vals[0])) orelse return null;
                    break :blk try cs.mkTd(.{ .dom_fn = .{ .dom = di, .dom_len = @intCast(f.keys.len), .elem = etd } }, @intCast(f.keys.len * etd.size));
                }
                break :blk null;
            },
            .seq => |xs| blk: {
                if (xs.len == 0) break :blk null;
                const elems = try cs.a.alloc(*const TypeDesc, xs.len);
                const offsets = try cs.a.alloc(u32, xs.len);
                var off: u32 = 0;
                for (xs, 0..) |x, i| {
                    const etd = (try cs.buildTypeDescForValue(x)) orelse return null;
                    elems[i] = etd;
                    offsets[i] = off;
                    off += etd.size;
                }
                break :blk try cs.mkTd(.{ .tuple = .{ .elems = elems, .offsets = offsets } }, off);
            },
            .set => null,
        };
    }

    fn buildConstSet(cs: *CompilerState, vals: []const Value, elem_td_hint: ?*const TypeDesc) Error!?u32 {
        if (vals.len == 0) {
            const id: u32 = @intCast(cs.const_sets.items.len);
            try cs.const_sets.append(cs.a, .{
                .elem_td = elem_td_hint orelse cs.td_i64,
                .count = 0,
                .offset = 0,
                .elem_stride = 0,
                .is_scalar = true,
            });
            return id;
        }
        // Check contiguous integer range first
        if (vals[0] == .int) {
            var ok = true;
            const lo = vals[0].int;
            for (vals, 0..) |v, i| {
                if (v != .int or v.int != lo + @as(i64, @intCast(i))) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                const id: u32 = @intCast(cs.const_sets.items.len);
                try cs.const_sets.append(cs.a, .{
                    .elem_td = cs.td_i64,
                    .count = @intCast(vals.len),
                    .offset = 0,
                    .elem_stride = 8,
                    .is_range = true,
                    .is_scalar = true,
                    .lo = lo,
                    .hi = lo + @as(i64, @intCast(vals.len)) - 1,
                });
                return id;
            }
        }
        const etd = elem_td_hint orelse (try cs.buildTypeDescForValue(vals[0])) orelse return null;
        const off: u32 = @intCast(cs.const_pool.items.len);
        const stride = etd.size;
        for (vals) |v| {
            const buf = try cs.a.alloc(u8, stride);
            if (!encodeValue(etd, cs.doms.items, v, buf)) return null;
            try cs.const_pool.appendSlice(cs.a, buf);
        }
        const id: u32 = @intCast(cs.const_sets.items.len);
        try cs.const_sets.append(cs.a, .{
            .elem_td = etd,
            .count = @intCast(vals.len),
            .offset = off,
            .elem_stride = stride,
            .is_scalar = etd.isScalar(),
        });
        return id;
    }

    fn ensureDomEncoded(cs: *CompilerState, di: u32) Error!bool {
        const d = &cs.doms.items[di];
        if (d.elem_size > 0) return true;
        if (d.vals.len == 0) return true;
        const etd = d.elem_td orelse return false;
        const esz = etd.size;
        if (esz == 0) return false;
        const buf = try cs.a.alloc(u8, d.vals.len * esz);
        for (d.vals, 0..) |v, i| {
            if (!encodeValue(etd, cs.doms.items, v, buf[i * esz ..][0..esz])) return false;
        }
        d.encoded = buf;
        d.elem_size = esz;
        if (d.vals.len > 0 and d.vals.len <= 1024) {
            var cap: usize = 8;
            while (cap < d.vals.len * 4) cap *= 2;
            const hashes = try cs.a.alloc(u64, cap);
            const slots = try cs.a.alloc(u16, cap);
            @memset(hashes, 0);
            @memset(slots, 0);
            const mask = cap - 1;
            for (0..d.vals.len) |i| {
                const slice = buf[i * esz ..][0..esz];
                const h = DomTable.bytesHash(slice);
                var pos: usize = @intCast(h & mask);
                while (slots[pos] != 0) pos = (pos + 1) & mask;
                hashes[pos] = h;
                slots[pos] = @intCast(i + 1);
            }
            d.bytes_lut_hashes = hashes;
            d.bytes_lut_slots = slots;
        }
        return true;
    }

    fn findDomContainingAll(cs: *CompilerState, vals: []const Value, preferred_dom: ?u32) ?struct { dom: u32, bits: u64, is_wide: bool, wwords: []const u64 } {
        _ = cs;
        _ = vals;
        _ = preferred_dom;
        return null;
    }
};

fn findRecSetFieldHint(n: *Node, fid: u32) ?*Node {
    const u = unwrapOp(n, 0);
    switch (u.data) {
        .record_set => |fs| {
            for (fs) |f| if (f.id == fid) return f.e;
            return null;
        },
        .binop => |b| if (b.op == .cup) {
            if (findRecSetFieldHint(b.l, fid)) |x| return x;
            return findRecSetFieldHint(b.r, fid);
        } else return null,
        else => return null,
    }
}

fn finalizeDomSimple(a: std.mem.Allocator, d: *DomTable) Error!void {
    if (d.vals.len == 0) return;
    // Check contiguous ints
    if (d.vals[0] == .int) {
        var ok = true;
        const lo = d.vals[0].int;
        for (d.vals, 0..) |v, i| {
            if (v != .int or v.int != lo + @as(i64, @intCast(i))) {
                ok = false;
                break;
            }
        }
        if (ok) {
            d.is_contig_int = true;
            d.int_lo = lo;
            d.int_hi = lo + @as(i64, @intCast(d.vals.len)) - 1;
            return;
        }
    }
    // Check all strs or all models
    if (d.vals[0] == .str or d.vals[0] == .model) {
        const is_model = d.vals[0] == .model;
        var ok = true;
        for (d.vals) |v| {
            if ((v == .model) != is_model or (v != .str and v != .model)) {
                ok = false;
                break;
            }
        }
        if (ok) {
            d.atom_kind = if (is_model) .model else .str;
            var min_id: u32 = std.math.maxInt(u32);
            var max_id: u32 = 0;
            for (d.vals) |v| {
                const id = if (is_model) v.model else v.str;
                min_id = @min(min_id, id);
                max_id = @max(max_id, id);
            }
            if (d.vals.len <= 255 and (max_id - min_id) < 256) {
                const lut = try a.alloc(u8, (max_id - min_id) + 1);
                @memset(lut, 255);
                for (d.vals, 0..) |v, i| {
                    const id = if (is_model) v.model else v.str;
                    lut[id - min_id] = @intCast(i);
                }
                d.atom_lut_base = min_id;
                d.atom_lut = lut;
            } else if (d.vals.len <= 16) {
                const ids = try a.alloc(u32, d.vals.len);
                for (d.vals, ids) |v, *dst| dst.* = if (is_model) v.model else v.str;
                d.atom_ids = ids;
            } else {
                for (d.vals, 0..) |v, i| {
                    const id = if (is_model) v.model else v.str;
                    try d.atom_map.put(a, id, @intCast(i));
                }
            }
        }
    }
}

// ============================================================ Expression Compiler

const ExprVal = struct {
    reg: u8,
    td: *const TypeDesc,
    /// When the expression evaluates to a constant integer range (for `x \in lo..hi` / `\A x \in lo..hi`)
    const_val: ?Value = null,
};

const ExprCompiler = struct {
    cs: *CompilerState,
    ops: std.ArrayList(ExprOp) = .empty,
    next_reg: u8 = 0,
    locals: []const LocalBind,
    primed: bool = false,
    init_mode: bool = false,
    /// True only while compiling the `Init` action body (where assigned vars live in `f.next`, not `f.cur`).
    state_in_next: bool = false,
    assigned_mask: u64 = ~@as(u64, 0),
    at_reg: ?u8 = null,
    at_td: ?*const TypeDesc = null,
    inline_depth: u8 = 0,

    fn allocReg(ec: *ExprCompiler) Error!u8 {
        if (ec.next_reg >= max_regs) return error.VmBailout;
        const r = ec.next_reg;
        ec.next_reg += 1;
        return r;
    }

    fn emit(ec: *ExprCompiler, op: ExprOp) Error!u32 {
        if (ec.ops.items.len >= max_expr_ops) return error.VmBailout;
        const idx: u32 = @intCast(ec.ops.items.len);
        try ec.ops.append(ec.cs.a, op);
        return idx;
    }

    fn pushLocal(ec: *ExprCompiler, lb: LocalBind) Error![]const LocalBind {
        const nl = try ec.cs.a.alloc(LocalBind, ec.locals.len + 1);
        @memcpy(nl[0..ec.locals.len], ec.locals);
        nl[ec.locals.len] = lb;
        return nl;
    }

    fn compileWith(ec: *ExprCompiler, n: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        const v = try ec.compileExpr(n, expected);
        return try ec.coerce(v, expected);
    }

    fn coerce(ec: *ExprCompiler, v: ExprVal, expected: ?*const TypeDesc) Error!ExprVal {
        const exp = expected orelse return v;
        if (v.td.eql(exp)) return v;
        // enum_str -> str_atom
        if (v.td.tag == .enum_str and exp.tag == .str_atom) {
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .dom_idx_to_scalar = .{ .dst = dst, .src = v.reg, .dom = v.td.tag.enum_str, .etd = exp } });
            return .{ .reg = dst, .td = exp };
        }
        // str_atom -> enum_str
        if (v.td.tag == .str_atom and exp.tag == .enum_str) {
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .scalar_to_dom_idx = .{ .dst = dst, .src = v.reg, .dom = exp.tag.enum_str } });
            return .{ .reg = dst, .td = exp };
        }
        // enum_str(d1) -> enum_str(d2)
        if (v.td.tag == .enum_str and exp.tag == .enum_str) {
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .enum_to_dom_idx = .{ .dst = dst, .src = v.reg, .src_dom = v.td.tag.enum_str, .dst_dom = exp.tag.enum_str } });
            return .{ .reg = dst, .td = exp };
        }
        // int(k1) -> int(k2): registers hold full i64, range check happens on write!
        if (v.td.tag == .int and exp.tag == .int) {
            return .{ .reg = v.reg, .td = exp, .const_val = v.const_val };
        }
        // bitset(d) <-> bitset(d) (same dom, diff width)
        if (v.td.tag == .bitset and exp.tag == .bitset and v.td.tag.bitset.dom == exp.tag.bitset.dom) {
            return .{ .reg = v.reg, .td = exp };
        }
        // Constant value re-encoding into expected type (e.g., empty set `{}`, variant record, enum str, narrow int)
        if (v.const_val) |cv| {
            return try ec.emitConst(cv, exp);
        }
        // record -> record with same/subset fields (handles int width narrowing and enum/str coercion)
        if (v.td.tag == .rec and exp.tag == .rec and (exp.tag.rec.is_variant or (!v.td.tag.rec.is_variant and v.td.tag.rec.fields.len == exp.tag.rec.fields.len))) {
            const src_rc = v.td.tag.rec;
            const dst_rc = exp.tag.rec;
            var has_mask: u64 = 0;
            for (src_rc.fields) |sf| {
                const df = exp.fieldById(sf.id) orelse return error.VmBailout;
                if (!sf.td.eql(df.td) and !(sf.td.tag == .int and df.td.tag == .int) and !(sf.td.tag == .enum_str and df.td.tag == .str_atom) and !(sf.td.tag == .str_atom and df.td.tag == .enum_str)) return error.VmBailout;
                has_mask |= df.bit;
            }
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .rec_alloc = .{ .dst = dst, .size = exp.size, .has_mask = has_mask, .is_variant = dst_rc.is_variant } });
            for (src_rc.fields) |sf| {
                const df = exp.fieldById(sf.id).?;
                const tmp = try ec.allocReg();
                if (sf.td.isScalar()) {
                    _ = try ec.emit(.{ .rec_get_scalar = .{ .dst = tmp, .rec = v.reg, .offset = sf.offset, .td = sf.td, .bit = 0 } });
                    const cv = try ec.coerce(.{ .reg = tmp, .td = sf.td }, df.td);
                    _ = try ec.emit(.{ .rec_set_scalar = .{ .rec = dst, .offset = df.offset, .val = cv.reg, .td = df.td } });
                } else {
                    _ = try ec.emit(.{ .rec_get_ptr = .{ .dst = tmp, .rec = v.reg, .offset = sf.offset, .bit = 0 } });
                    _ = try ec.emit(.{ .rec_set_bytes = .{ .rec = dst, .offset = df.offset, .val = tmp, .size = df.td.size } });
                }
            }
            return .{ .reg = dst, .td = exp };
        }
        return error.VmBailout;
    }

    fn emitConst(ec: *ExprCompiler, v: Value, expected: ?*const TypeDesc) Error!ExprVal {
        if (expected) |exp| {
            switch (exp.tag) {
                .boolean => {
                    if (v != .boolean) return error.VmBailout;
                    const r = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = @intFromBool(v.boolean) } });
                    return .{ .reg = r, .td = exp, .const_val = v };
                },
                .int => {
                    if (v != .int) return error.VmBailout;
                    const r = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = @bitCast(v.int) } });
                    return .{ .reg = r, .td = exp, .const_val = v };
                },
                .str_atom => {
                    const id: u32 = switch (v) {
                        .str => |s| s,
                        .model => |m| m,
                        else => return error.VmBailout,
                    };
                    const r = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = id } });
                    return .{ .reg = r, .td = exp, .const_val = v };
                },
                .enum_str => |di| {
                    const d = &ec.cs.doms.items[di];
                    const idx = findValIndex(d.vals, v) orelse return error.VmBailout;
                    const r = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = idx } });
                    return .{ .reg = r, .td = exp, .const_val = v };
                },
                .bitset => |b| {
                    if (v != .set) return error.VmBailout;
                    const d = &ec.cs.doms.items[b.dom];
                    var bits: u64 = 0;
                    for (v.set) |elem| {
                        const idx = findValIndex(d.vals, elem) orelse return error.VmBailout;
                        bits |= @as(u64, 1) << @intCast(idx);
                    }
                    const r = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = bits } });
                    return .{ .reg = r, .td = exp, .const_val = v };
                },
                .wide_bitset, .dom_fn, .tuple, .rec, .bounded_seq => {
                    const buf = try ec.cs.a.alloc(u8, exp.size);
                    if (!encodeValue(exp, ec.cs.doms.items, v, buf)) return error.VmBailout;
                    const off = try ec.cs.allocConstBytes(buf);
                    const r = try ec.allocReg();
                    _ = try ec.emit(.{ .load_const_ptr = .{ .dst = r, .offset = off } });
                    return .{ .reg = r, .td = exp, .const_val = v };
                },
            }
        }
        // No expected type
        return switch (v) {
            .boolean => |b| blk: {
                const r = try ec.allocReg();
                _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = @intFromBool(b) } });
                break :blk .{ .reg = r, .td = ec.cs.td_bool, .const_val = v };
            },
            .int => |x| blk: {
                const r = try ec.allocReg();
                _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = @bitCast(x) } });
                break :blk .{ .reg = r, .td = ec.cs.td_i64, .const_val = v };
            },
            .str => |s| blk: {
                const r = try ec.allocReg();
                _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = s } });
                break :blk .{ .reg = r, .td = ec.cs.td_str, .const_val = v };
            },
            .model => |m| blk: {
                const r = try ec.allocReg();
                _ = try ec.emit(.{ .load_imm = .{ .dst = r, .val = m } });
                break :blk .{ .reg = r, .td = ec.cs.td_model, .const_val = v };
            },
            .func, .seq => blk: {
                const td = (try ec.cs.buildTypeDescForValue(v)) orelse return error.VmBailout;
                const buf = try ec.cs.a.alloc(u8, td.size);
                if (!encodeValue(td, ec.cs.doms.items, v, buf)) return error.VmBailout;
                const off = try ec.cs.allocConstBytes(buf);
                const r = try ec.allocReg();
                _ = try ec.emit(.{ .load_const_ptr = .{ .dst = r, .offset = off } });
                break :blk .{ .reg = r, .td = td, .const_val = v };
            },
            .set => error.VmBailout,
        };
    }

    fn compileExpr(ec: *ExprCompiler, n: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        // Fast constant fold for pre-evaluated `kval`
        if (n.kval) |kp| {
            const v = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            if (v != .set) return ec.emitConst(v, expected);
        }
        switch (n.data) {
            .boolean => |b| return ec.emitConst(.{ .boolean = b }, expected),
            .num => |x| return ec.emitConst(.{ .int = x }, expected),
            .str => |s| return ec.emitConst(.{ .str = s.id }, expected),
            .at => {
                const r = ec.at_reg orelse return error.VmBailout;
                const td = ec.at_td orelse return error.VmBailout;
                return .{ .reg = r, .td = td };
            },
            .ident => |id| switch (id.ref) {
                .variable => |vi| {
                    const use_next = ec.primed or ec.state_in_next;
                    if (use_next and (ec.assigned_mask & (@as(u64, 1) << @intCast(vi))) == 0) {
                        return error.VmBailout;
                    }
                    const vinfo = ec.cs.vars[vi];
                    const r = try ec.allocReg();
                    if (vinfo.td.isScalar()) {
                        _ = try ec.emit(.{ .load_var_scalar = .{ .dst = r, .offset = vinfo.offset, .td = vinfo.td, .primed = use_next } });
                    } else {
                        _ = try ec.emit(.{ .load_var_ptr = .{ .dst = r, .offset = vinfo.offset, .primed = use_next } });
                    }
                    return .{ .reg = r, .td = vinfo.td };
                },
                .constant => |ci| {
                    if (ci >= ec.cs.p.consts.len) return error.VmBailout;
                    return ec.emitConst(ec.cs.p.consts[ci], expected);
                },
                .local => |db| {
                    if (db >= ec.locals.len) return error.VmBailout;
                    const lb = ec.locals[ec.locals.len - 1 - db];
                    if (lb.op_def) |def| {
                        return ec.inlineDef(def, &.{}, expected, lb.op_env_len);
                    }
                    if (lb.is_expr_alias) return error.VmBailout; // recursive self-ref in LET value
                    if (ec.primed and lb.let_def != null) {
                        return ec.inlineDef(lb.let_def.?, &.{}, expected, lb.let_env_len);
                    }
                    // Zero-copy local read: return live register directly (safe because
                    // locals are never mutated after binding; saves a `move` per read!).
                    return .{ .reg = lb.reg, .td = lb.td };
                },
                .op => |def| {
                    if (def.params.len != 0 or def.fn_binds != null) return error.VmBailout;
                    if (def.constant_level) {
                        if (evalConstExpr(ec.cs.a, ec.cs.p, n)) |cv| {
                            if (cv != .set) return ec.emitConst(cv, expected);
                        }
                    }
                    return ec.inlineDef(def, &.{}, expected, ec.locals.len);
                },
                else => return error.VmBailout,
            },
            .prime => |e| {
                if (ec.init_mode) return error.VmBailout;
                const saved = ec.primed;
                ec.primed = true;
                defer ec.primed = saved;
                return ec.compileWith(e, expected);
            },
            .unop => |u| return ec.compileUnop(u.op, u.e, expected),
            .binop => |b| return ec.compileBinop(n, b.op, b.l, b.r, expected),
            .conj => |xs| return ec.compileBoolChain(xs, true),
            .disj => |xs| return ec.compileBoolChain(xs, false),
            .if_ => |x| return ec.compileIf(x.c, x.t, x.e, expected),
            .case_ => |x| return ec.compileCase(x.arms, x.other, expected),
            .let => |l| return ec.compileLet(l.defs, l.body, expected),
            .forall => |q| return ec.compileQuant(q, true),
            .exists => |q| return ec.compileQuant(q, false),
            .record => |fs| return ec.compileRecord(fs, expected),
            .tuple => |xs| return ec.compileTuple(xs, expected),
            .dot => |d| return ec.compileDot(d.e, d.id, expected),
            .apply => |ap| return ec.compileApply(ap.f, ap.args, expected),
            .except => |ex| return ec.compileExcept(ex.f, ex.updates, expected),
            .set_enum => |xs| return ec.compileSetEnum(xs, expected),
            .func => |fn_n| return ec.compileFuncMk(fn_n.binds, fn_n.body, expected),
            .app => |ap| return ec.compileApp(ap, expected),
            else => return error.VmBailout,
        }
    }

    fn compileBoolChain(ec: *ExprCompiler, xs: []*Node, is_conj: bool) Error!ExprVal {
        if (xs.len == 0) return ec.emitConst(.{ .boolean = is_conj }, ec.cs.td_bool);
        const dst = try ec.allocReg();
        var jumps: std.ArrayList(u32) = .empty;
        for (xs, 0..) |x, i| {
            const v = try ec.compileWith(x, ec.cs.td_bool);
            if (v.td.tag != .boolean) return error.VmBailout;
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = v.reg } });
            if (i + 1 < xs.len) {
                const j = try ec.emit(if (is_conj) .{ .jmp_if_false = .{ .cond = dst, .target = 0 } } else .{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
                try jumps.append(ec.cs.a, j);
            }
        }
        const end_ip: u32 = @intCast(ec.ops.items.len);
        for (jumps.items) |j| {
            if (is_conj) ec.ops.items[j].jmp_if_false.target = end_ip else ec.ops.items[j].jmp_if_true.target = end_ip;
        }
        return .{ .reg = dst, .td = ec.cs.td_bool };
    }

    fn compileIf(ec: *ExprCompiler, c_n: *Node, t_n: *Node, e_n: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        const cv = try ec.compileWith(c_n, ec.cs.td_bool);
        if (cv.td.tag != .boolean) return error.VmBailout;
        const dst = try ec.allocReg();
        const j_else = try ec.emit(.{ .jmp_if_false = .{ .cond = cv.reg, .target = 0 } });
        const tv = try ec.compileWith(t_n, expected);
        _ = try ec.emit(.{ .move = .{ .dst = dst, .src = tv.reg } });
        const j_end = try ec.emit(.{ .jmp = 0 });
        ec.ops.items[j_else].jmp_if_false.target = @intCast(ec.ops.items.len);
        const ev = try ec.compileWith(e_n, if (expected != null) expected else tv.td);
        if (!tv.td.eql(ev.td)) return error.VmBailout;
        _ = try ec.emit(.{ .move = .{ .dst = dst, .src = ev.reg } });
        ec.ops.items[j_end].jmp = @intCast(ec.ops.items.len);
        return .{ .reg = dst, .td = tv.td };
    }

    fn compileCase(ec: *ExprCompiler, arms: []const ast.Arm, other: ?*Node, expected: ?*const TypeDesc) Error!ExprVal {
        if (arms.len == 0) {
            const o = other orelse return error.VmBailout;
            return ec.compileWith(o, expected);
        }
        const dst = try ec.allocReg();
        var end_jumps: std.ArrayList(u32) = .empty;
        var res_td: ?*const TypeDesc = expected;
        for (arms) |arm| {
            const cv = try ec.compileWith(arm.cond, ec.cs.td_bool);
            if (cv.td.tag != .boolean) return error.VmBailout;
            const j_next = try ec.emit(.{ .jmp_if_false = .{ .cond = cv.reg, .target = 0 } });
            const vv = try ec.compileWith(arm.val, res_td);
            res_td = vv.td;
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = vv.reg } });
            try end_jumps.append(ec.cs.a, try ec.emit(.{ .jmp = 0 }));
            ec.ops.items[j_next].jmp_if_false.target = @intCast(ec.ops.items.len);
        }
        if (other) |o| {
            const ov = try ec.compileWith(o, res_td);
            res_td = ov.td;
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = ov.reg } });
        } else {
            _ = try ec.emit(.bail);
        }
        const end_ip: u32 = @intCast(ec.ops.items.len);
        for (end_jumps.items) |j| ec.ops.items[j].jmp = end_ip;
        return .{ .reg = dst, .td = res_td orelse return error.VmBailout };
    }

    fn compileLet(ec: *ExprCompiler, defs: []*ast.Def, body: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        const saved_locals = ec.locals;
        defer ec.locals = saved_locals;
        for (defs) |d| {
            if (d.params.len > 0 or d.fn_binds != null) {
                ec.locals = try ec.pushLocal(.{
                    .reg = 0,
                    .td = ec.cs.td_bool,
                    .op_def = d,
                    .op_env_len = ec.locals.len + 1,
                });
            } else {
                const env_len_for_self = ec.locals.len;
                const nl = try ec.cs.a.alloc(LocalBind, ec.locals.len + 1);
                @memcpy(nl[0..ec.locals.len], ec.locals);
                nl[ec.locals.len] = .{ .reg = 0, .td = ec.cs.td_bool, .is_expr_alias = true };
                ec.locals = nl;
                const vv = try ec.compileExpr(d.body, null);
                nl[env_len_for_self] = .{
                    .reg = vv.reg,
                    .td = vv.td,
                    .let_def = if (!d.constant_level) d else null,
                    .let_env_len = env_len_for_self + 1,
                };
            }
        }
        return ec.compileWith(body, expected);
    }

    fn inlineDef(ec: *ExprCompiler, def: *ast.Def, args: []*Node, expected: ?*const TypeDesc, env_len: usize) Error!ExprVal {
        if (ec.inline_depth >= max_inline_depth) return error.VmBailout;
        if (def.fn_binds != null or def.higherOrder() or args.len != def.params.len) return error.VmBailout;
        const saved_depth = ec.inline_depth;
        const saved_locals = ec.locals;
        ec.inline_depth += 1;
        defer {
            ec.inline_depth = saved_depth;
            ec.locals = saved_locals;
        }
        // Evaluate args in caller environment BEFORE truncating locals to def's closure env.
        var arg_vals = try ec.cs.a.alloc(ExprVal, args.len);
        for (args, 0..) |an, i| {
            arg_vals[i] = try ec.compileExpr(an, null);
        }
        ec.locals = saved_locals[0..env_len];
        for (arg_vals) |av| {
            ec.locals = try ec.pushLocal(.{ .reg = av.reg, .td = av.td });
        }
        return ec.compileWith(def.body, expected);
    }

    fn compileUnop(ec: *ExprCompiler, op: ast.Unop, e: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        switch (op) {
            .lnot => {
                const v = try ec.compileWith(e, ec.cs.td_bool);
                if (v.td.tag != .boolean) return error.VmBailout;
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .b_not = .{ .dst = dst, .a = v.reg } });
                return .{ .reg = dst, .td = ec.cs.td_bool };
            },
            .neg => {
                const v = try ec.compileExpr(e, null);
                if (v.td.tag != .int) return error.VmBailout;
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .i_neg = .{ .dst = dst, .a = v.reg } });
                return .{ .reg = dst, .td = ec.cs.td_i64 };
            },
            .unchanged => {
                if (ec.init_mode) return error.VmBailout;
                if (e.data == .tuple) {
                    const dst = try ec.allocReg();
                    var jumps: std.ArrayList(u32) = .empty;
                    for (e.data.tuple, 0..) |item, i| {
                        const eq = try ec.compileUnchangedItem(item);
                        _ = try ec.emit(.{ .move = .{ .dst = dst, .src = eq } });
                        if (i + 1 < e.data.tuple.len) {
                            try jumps.append(ec.cs.a, try ec.emit(.{ .jmp_if_false = .{ .cond = dst, .target = 0 } }));
                        }
                    }
                    const end_ip: u32 = @intCast(ec.ops.items.len);
                    for (jumps.items) |j| ec.ops.items[j].jmp_if_false.target = end_ip;
                    return .{ .reg = dst, .td = ec.cs.td_bool };
                }
                const eq = try ec.compileUnchangedItem(e);
                return .{ .reg = eq, .td = ec.cs.td_bool };
            },
            .domain => {
                _ = expected;
                return error.VmBailout;
            },
            else => return error.VmBailout,
        }
    }

    fn compileUnchangedItem(ec: *ExprCompiler, item: *Node) Error!u8 {
        const saved = ec.primed;
        ec.primed = false;
        const cur_v = try ec.compileExpr(item, null);
        ec.primed = true;
        const nxt_v = try ec.compileExpr(item, cur_v.td);
        ec.primed = saved;
        return ec.emitEq(cur_v, nxt_v, false);
    }

    fn emitEq(ec: *ExprCompiler, a: ExprVal, b_in: ExprVal, negate: bool) Error!u8 {
        const b = if (!a.td.eql(b_in.td)) try ec.coerce(b_in, a.td) else b_in;
        const dst = try ec.allocReg();
        switch (a.td.tag) {
            .boolean => {
                if (negate) _ = try ec.emit(.{ .b_neq = .{ .dst = dst, .a = a.reg, .b = b.reg } }) else _ = try ec.emit(.{ .b_eq = .{ .dst = dst, .a = a.reg, .b = b.reg } });
            },
            .int, .str_atom, .enum_str, .bitset => {
                if (negate) _ = try ec.emit(.{ .i_neq = .{ .dst = dst, .a = a.reg, .b = b.reg } }) else _ = try ec.emit(.{ .i_eq = .{ .dst = dst, .a = a.reg, .b = b.reg } });
            },
            .wide_bitset, .dom_fn, .tuple, .rec, .bounded_seq => {
                if (negate) _ = try ec.emit(.{ .mem_neq = .{ .dst = dst, .a = a.reg, .b = b.reg, .len = a.td.size } }) else _ = try ec.emit(.{ .mem_eq = .{ .dst = dst, .a = a.reg, .b = b.reg, .len = a.td.size } });
            },
        }
        return dst;
    }

    fn compileBinop(ec: *ExprCompiler, whole: *Node, op: ast.Binop, l: *Node, r: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        _ = whole;
        switch (op) {
            .implies => {
                const lv = try ec.compileWith(l, ec.cs.td_bool);
                if (lv.td.tag != .boolean) return error.VmBailout;
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
                const j_end = try ec.emit(.{ .jmp_if_false = .{ .cond = lv.reg, .target = 0 } });
                const rv = try ec.compileWith(r, ec.cs.td_bool);
                if (rv.td.tag != .boolean) return error.VmBailout;
                _ = try ec.emit(.{ .move = .{ .dst = dst, .src = rv.reg } });
                ec.ops.items[j_end].jmp_if_false.target = @intCast(ec.ops.items.len);
                return .{ .reg = dst, .td = ec.cs.td_bool };
            },
            .equiv => {
                const lv = try ec.compileWith(l, ec.cs.td_bool);
                const rv = try ec.compileWith(r, ec.cs.td_bool);
                const dst = try ec.emitEq(lv, rv, false);
                return .{ .reg = dst, .td = ec.cs.td_bool };
            },
            .eq, .neq => {
                const neg = (op == .neq);
                // Special case: `s = <<>>` / `s # <<>>` on bounded_seq
                if (l.data == .tuple and l.data.tuple.len == 0) {
                    if (ec.compileExpr(r, null)) |rv| {
                        if (rv.td.tag == .bounded_seq) {
                            const dst = try ec.allocReg();
                            _ = try ec.emit(.{ .seq_is_empty = .{ .dst = dst, .seq = rv.reg, .len_bytes = rv.td.tag.bounded_seq.len_bytes } });
                            if (neg) _ = try ec.emit(.{ .b_not = .{ .dst = dst, .a = dst } });
                            return .{ .reg = dst, .td = ec.cs.td_bool };
                        }
                    } else |_| {}
                }
                if (r.data == .tuple and r.data.tuple.len == 0) {
                    if (ec.compileExpr(l, null)) |lv| {
                        if (lv.td.tag == .bounded_seq) {
                            const dst = try ec.allocReg();
                            _ = try ec.emit(.{ .seq_is_empty = .{ .dst = dst, .seq = lv.reg, .len_bytes = lv.td.tag.bounded_seq.len_bytes } });
                            if (neg) _ = try ec.emit(.{ .b_not = .{ .dst = dst, .a = dst } });
                            return .{ .reg = dst, .td = ec.cs.td_bool };
                        }
                    } else |_| {}
                }
                // Try compiling left first, else right first (so enum/bitset/empty-set literals infer type!).
                const lv_opt: ?ExprVal = ec.compileExpr(l, null) catch null;
                if (lv_opt) |lv| {
                    const rv = ec.compileWith(r, lv.td) catch blk: {
                        if (lv.td.tag == .bitset or lv.td.tag == .wide_bitset) {
                            if (evalConstExpr(ec.cs.a, ec.cs.p, r)) |cv| break :blk try ec.emitConst(cv, lv.td);
                        }
                        return error.VmBailout;
                    };
                    const dst = try ec.emitEq(lv, rv, neg);
                    return .{ .reg = dst, .td = ec.cs.td_bool };
                } else {
                    const rv = try ec.compileExpr(r, null);
                    const lv = ec.compileWith(l, rv.td) catch blk: {
                        if (rv.td.tag == .bitset or rv.td.tag == .wide_bitset) {
                            if (evalConstExpr(ec.cs.a, ec.cs.p, l)) |cv| break :blk try ec.emitConst(cv, rv.td);
                        }
                        return error.VmBailout;
                    };
                    const dst = try ec.emitEq(lv, rv, neg);
                    return .{ .reg = dst, .td = ec.cs.td_bool };
                }
            },
            .lt, .le, .gt, .ge => {
                const lv = try ec.compileExpr(l, null);
                const rv = try ec.compileExpr(r, null);
                if (lv.td.tag != .int or rv.td.tag != .int) return error.VmBailout;
                const dst = try ec.allocReg();
                _ = try ec.emit(switch (op) {
                    .lt => .{ .i_lt = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .le => .{ .i_le = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .gt => .{ .i_gt = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .ge => .{ .i_ge = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    else => unreachable,
                });
                return .{ .reg = dst, .td = ec.cs.td_bool };
            },
            .plus, .minus, .times, .div, .mod, .pow => {
                const lv = try ec.compileExpr(l, null);
                const rv = try ec.compileExpr(r, null);
                if (lv.td.tag != .int or rv.td.tag != .int) return error.VmBailout;
                const dst = try ec.allocReg();
                _ = try ec.emit(switch (op) {
                    .plus => .{ .i_add = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .minus => .{ .i_sub = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .times => .{ .i_mul = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .div => .{ .i_div = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .mod => .{ .i_mod = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .pow => .{ .i_pow = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    else => unreachable,
                });
                return .{ .reg = dst, .td = ec.cs.td_i64 };
            },
            .in, .notin => {
                const res = try ec.compileMembership(l, r);
                if (op == .notin) {
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .b_not = .{ .dst = dst, .a = res } });
                    return .{ .reg = dst, .td = ec.cs.td_bool };
                }
                return .{ .reg = res, .td = ec.cs.td_bool };
            },
            .cup, .cap, .setminus => return ec.compileSetBinop(op, l, r, expected),
            .subseteq => {
                const lv = try ec.compileExpr(l, expected);
                if (l.data == .ident and l.data.ident.ref == .variable) {
                    const d_opt: ?u32 = switch (lv.td.tag) {
                        .bitset => |b| b.dom,
                        .wide_bitset => |wb| wb.dom,
                        else => null,
                    };
                    if (d_opt) |di| {
                        if (evalConstExpr(ec.cs.a, ec.cs.p, r)) |cv| {
                            const d = &ec.cs.doms.items[di];
                            if (cv == .set and cv.set.len == d.vals.len) {
                                var all_eq = true;
                                for (cv.set, d.vals) |x, y| if (!V.eql(x, y)) {
                                    all_eq = false;
                                    break;
                                };
                                if (all_eq) {
                                    const dst = try ec.allocReg();
                                    _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
                                    return .{ .reg = dst, .td = ec.cs.td_bool };
                                }
                            }
                        }
                    }
                }
                switch (lv.td.tag) {
                    .bitset => |b| {
                        if (ec.compileWith(r, lv.td)) |rv| {
                            const dst = try ec.allocReg();
                            _ = try ec.emit(.{ .bs_subseteq = .{ .dst = dst, .a = lv.reg, .b = rv.reg } });
                            return .{ .reg = dst, .td = ec.cs.td_bool };
                        } else |_| {}
                        if (evalConstExpr(ec.cs.a, ec.cs.p, r)) |cv| {
                            const rv = try ec.emitConst(cv, lv.td);
                            const dst = try ec.allocReg();
                            _ = try ec.emit(.{ .bs_subseteq = .{ .dst = dst, .a = lv.reg, .b = rv.reg } });
                            return .{ .reg = dst, .td = ec.cs.td_bool };
                        }
                        _ = b;
                        return error.VmBailout;
                    },
                    .wide_bitset => |wb| {
                        if (ec.compileWith(r, lv.td)) |rv| {
                            const dst = try ec.allocReg();
                            _ = try ec.emit(.{ .wbs_subseteq = .{ .dst = dst, .a = lv.reg, .b = rv.reg, .words = wb.words } });
                            return .{ .reg = dst, .td = ec.cs.td_bool };
                        } else |_| {}
                        if (evalConstExpr(ec.cs.a, ec.cs.p, r)) |cv| {
                            const rv = try ec.emitConst(cv, lv.td);
                            const dst = try ec.allocReg();
                            _ = try ec.emit(.{ .wbs_subseteq = .{ .dst = dst, .a = lv.reg, .b = rv.reg, .words = wb.words } });
                            return .{ .reg = dst, .td = ec.cs.td_bool };
                        }
                        return error.VmBailout;
                    },
                    else => return error.VmBailout,
                }
            },
            else => return error.VmBailout,
        }
    }

    fn compileSetBinop(ec: *ExprCompiler, op: ast.Binop, l: *Node, r: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        // Compile whichever side has a known bitset/wide_bitset type first.
        const lv_opt: ?ExprVal = ec.compileWith(l, expected) catch null;
        const rv_opt: ?ExprVal = if (lv_opt) |lv| (ec.compileWith(r, lv.td) catch null) else (ec.compileWith(r, expected) catch null);
        if (lv_opt) |lv| if (rv_opt) |rv| {
            if (lv.td.tag == .bitset and rv.td.tag == .bitset and lv.td.tag.bitset.dom == rv.td.tag.bitset.dom) {
                const dst = try ec.allocReg();
                _ = try ec.emit(switch (op) {
                    .cup => .{ .bs_cup = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .cap => .{ .bs_cap = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    .setminus => .{ .bs_setminus = .{ .dst = dst, .a = lv.reg, .b = rv.reg } },
                    else => unreachable,
                });
                return .{ .reg = dst, .td = lv.td };
            }
            if (lv.td.tag == .wide_bitset and rv.td.tag == .wide_bitset and lv.td.tag.wide_bitset.dom == rv.td.tag.wide_bitset.dom) {
                const dst = try ec.allocReg();
                const words = lv.td.tag.wide_bitset.words;
                _ = try ec.emit(switch (op) {
                    .cup => .{ .wbs_cup = .{ .dst = dst, .a = lv.reg, .b = rv.reg, .words = words } },
                    .cap => .{ .wbs_cap = .{ .dst = dst, .a = lv.reg, .b = rv.reg, .words = words } },
                    .setminus => .{ .wbs_setminus = .{ .dst = dst, .a = lv.reg, .b = rv.reg, .words = words } },
                    else => unreachable,
                });
                return .{ .reg = dst, .td = lv.td };
            }
        };
        // Fast path: `set \cup {elem}` or `set \ {elem}` for bitset & wide_bitset!
        if (op == .cup and r.data == .set_enum and r.data.set_enum.len == 1) {
            if (lv_opt) |lv| {
                return try ec.emitSetToggle(lv, r.data.set_enum[0], true);
            }
        }
        if (op == .cup and l.data == .set_enum and l.data.set_enum.len == 1) {
            if (rv_opt) |rv| {
                return try ec.emitSetToggle(rv, l.data.set_enum[0], true);
            }
        }
        if (op == .setminus and r.data == .set_enum and r.data.set_enum.len == 1) {
            if (lv_opt) |lv| {
                return try ec.emitSetToggle(lv, r.data.set_enum[0], false);
            }
        }
        return error.VmBailout;
    }

    fn emitSetToggle(ec: *ExprCompiler, set_v: ExprVal, elem_n: *Node, add: bool) Error!ExprVal {
        switch (set_v.td.tag) {
            .bitset => |b| {
                const ev = try ec.compileExpr(elem_n, ec.cs.doms.items[b.dom].elem_td);
                const dst = try ec.allocReg();
                if (ev.td.isScalar()) {
                    if (add) {
                        _ = try ec.emit(.{ .bs_set_bit_scalar = .{ .dst = dst, .set = set_v.reg, .elem = ev.reg, .dom = b.dom } });
                    } else {
                        _ = try ec.emit(.{ .bs_clear_bit_scalar = .{ .dst = dst, .set = set_v.reg, .elem = ev.reg, .dom = b.dom } });
                    }
                } else {
                    if (!add) return error.VmBailout;
                    if (!try ec.cs.ensureDomEncoded(b.dom)) return error.VmBailout;
                    _ = try ec.emit(.{ .bs_set_bit_bytes = .{ .dst = dst, .set = set_v.reg, .elem = ev.reg, .dom = b.dom } });
                }
                return .{ .reg = dst, .td = set_v.td };
            },
            .wide_bitset => |wb| {
                const dom_ok = try ec.cs.ensureDomEncoded(wb.dom);
                if (!dom_ok) return error.VmBailout;
                const etd = ec.cs.doms.items[wb.dom].elem_td orelse return error.VmBailout;
                const ev = try ec.compileWith(elem_n, etd);
                const dst = try ec.allocReg();
                if (add) {
                    if (ev.td.isScalar()) {
                        _ = try ec.emit(.{ .wbs_set_bit_scalar = .{ .dst = dst, .set = set_v.reg, .elem = ev.reg, .dom = wb.dom, .words = wb.words } });
                    } else {
                        _ = try ec.emit(.{ .wbs_set_bit_bytes = .{ .dst = dst, .set = set_v.reg, .elem = ev.reg, .dom = wb.dom, .words = wb.words } });
                    }
                } else {
                    if (ev.td.isScalar()) return error.VmBailout;
                    _ = try ec.emit(.{ .wbs_clear_bit_bytes = .{ .dst = dst, .set = set_v.reg, .elem = ev.reg, .dom = wb.dom, .words = wb.words } });
                }
                return .{ .reg = dst, .td = set_v.td };
            },
            else => return error.VmBailout,
        }
    }

    fn compileSetEnum(ec: *ExprCompiler, xs: []*Node, expected: ?*const TypeDesc) Error!ExprVal {
        const exp = expected orelse return error.VmBailout;
        switch (exp.tag) {
            .bitset => |b| {
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 0 } });
                const etd = ec.cs.doms.items[b.dom].elem_td;
                for (xs) |xn| {
                    const ev = try ec.compileExpr(xn, etd);
                    if (ev.td.isScalar()) {
                        _ = try ec.emit(.{ .bs_set_bit_scalar = .{ .dst = dst, .set = dst, .elem = ev.reg, .dom = b.dom } });
                    } else {
                        if (!try ec.cs.ensureDomEncoded(b.dom)) return error.VmBailout;
                        _ = try ec.emit(.{ .bs_set_bit_bytes = .{ .dst = dst, .set = dst, .elem = ev.reg, .dom = b.dom } });
                    }
                }
                return .{ .reg = dst, .td = exp };
            },
            .wide_bitset => |wb| {
                if (xs.len == 0) {
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .wbs_alloc_zero = .{ .dst = dst, .words = wb.words } });
                    return .{ .reg = dst, .td = exp };
                }
                if (!try ec.cs.ensureDomEncoded(wb.dom)) return error.VmBailout;
                const etd = ec.cs.doms.items[wb.dom].elem_td orelse return error.VmBailout;
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .wbs_alloc_zero = .{ .dst = dst, .words = wb.words } });
                for (xs) |xn| {
                    const ev = try ec.compileWith(xn, etd);
                    if (ev.td.isScalar()) {
                        _ = try ec.emit(.{ .wbs_set_bit_scalar = .{ .dst = dst, .set = dst, .elem = ev.reg, .dom = wb.dom, .words = wb.words } });
                    } else {
                        _ = try ec.emit(.{ .wbs_set_bit_bytes = .{ .dst = dst, .set = dst, .elem = ev.reg, .dom = wb.dom, .words = wb.words } });
                    }
                }
                return .{ .reg = dst, .td = exp };
            },
            else => return error.VmBailout,
        }
    }

    fn isStaticallyInSet(ec: *ExprCompiler, elem_n: *Node, set_n0: *Node) bool {
        if (elem_n.data != .ident or elem_n.data.ident.ref != .variable) return false;
        const vi = elem_n.data.ident.ref.variable;
        return ec.tdStaticallyInSet(ec.cs.vars[vi].td, set_n0);
    }

    fn tdStaticallyInSet(ec: *ExprCompiler, td: *const TypeDesc, set_n0: *Node) bool {
        const set_n = unwrapOp(set_n0, 0);
        switch (td.tag) {
            .boolean => return set_n.data == .boolean_set,
            .enum_str => |di| {
                const sv = evalConstExpr(ec.cs.a, ec.cs.p, set_n) orelse return false;
                if (sv != .set) return false;
                const d = &ec.cs.doms.items[di];
                if (sv.set.len != d.vals.len) return false;
                for (sv.set, d.vals) |x, y| if (!V.eql(x, y)) return false;
                return true;
            },
            .int => |k| {
                if (set_n.data == .ident and set_n.data.ident.ref == .builtin) {
                    return switch (set_n.data.ident.ref.builtin) {
                        .int => true,
                        .nat => k == .u8 or k == .u16,
                        else => false,
                    };
                }
                if (set_n.data == .binop and set_n.data.binop.op == .dotdot) {
                    const lv = evalConstExpr(ec.cs.a, ec.cs.p, set_n.data.binop.l) orelse return false;
                    const hv = evalConstExpr(ec.cs.a, ec.cs.p, set_n.data.binop.r) orelse return false;
                    if (lv != .int or hv != .int) return false;
                    return k.minVal() >= lv.int and k.maxVal() <= hv.int;
                }
                return false;
            },
            .bitset => |b| {
                if (set_n.data == .unop and set_n.data.unop.op == .subset) {
                    const sv = evalConstExpr(ec.cs.a, ec.cs.p, set_n.data.unop.e) orelse return false;
                    if (sv != .set) return false;
                    const d = &ec.cs.doms.items[b.dom];
                    if (sv.set.len != d.vals.len) return false;
                    for (sv.set, d.vals) |x, y| if (!V.eql(x, y)) return false;
                    return true;
                }
                return false;
            },
            .wide_bitset => |wb| {
                if (set_n.data == .unop and set_n.data.unop.op == .subset) {
                    const sv = evalConstExpr(ec.cs.a, ec.cs.p, set_n.data.unop.e) orelse return false;
                    if (sv != .set) return false;
                    const d = &ec.cs.doms.items[wb.dom];
                    if (sv.set.len != d.vals.len) return false;
                    for (sv.set, d.vals) |x, y| if (!V.eql(x, y)) return false;
                    return true;
                }
                return false;
            },
            .dom_fn => |df| {
                if (set_n.data != .func_set) return false;
                const dv = evalConstExpr(ec.cs.a, ec.cs.p, set_n.data.func_set.dom) orelse return false;
                if (dv != .set) return false;
                const d = &ec.cs.doms.items[df.dom];
                if (dv.set.len != d.vals.len) return false;
                for (dv.set, d.vals) |x, y| if (!V.eql(x, y)) return false;
                return ec.tdStaticallyInSet(df.elem, set_n.data.func_set.rng);
            },
            .rec => |rc| {
                if (rc.is_variant) return false;
                if (set_n.data != .record_set) return false;
                const fs = set_n.data.record_set;
                if (fs.len != rc.fields.len) return false;
                for (fs) |f| {
                    const fd = td.fieldById(f.id) orelse return false;
                    if (!ec.tdStaticallyInSet(fd.td, f.e)) return false;
                }
                return true;
            },
            else => return false,
        }
    }

    fn compileMembership(ec: *ExprCompiler, elem_n: *Node, set_n0: *Node) Error!u8 {
        const set_n = unwrapOp(set_n0, 0);
        // Sound static elision: if `elem_n` is a variable whose packed `TypeDesc`
        // strictly enforces membership in `set_n`, this predicate is ALWAYS true.
        if (ec.isStaticallyInSet(elem_n, set_n)) {
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
            return dst;
        }
        // `Nat \ {0}` (e.g. LamportMutex Clock == Nat \ {0})
        if (set_n.data == .binop and set_n.data.binop.op == .setminus) {
            const bl = unwrapOp(set_n.data.binop.l, 0);
            const br = unwrapOp(set_n.data.binop.r, 0);
            if (bl.data == .ident and bl.data.ident.ref == .builtin and bl.data.ident.ref.builtin == .nat and br.data == .set_enum and br.data.set_enum.len == 1) {
                if (evalConstExpr(ec.cs.a, ec.cs.p, br.data.set_enum[0])) |zv| {
                    if (zv == .int and zv.int == 0) {
                        const ev = try ec.compileExpr(elem_n, null);
                        if (ev.td.tag != .int) return error.VmBailout;
                        const one_r = try ec.allocReg();
                        _ = try ec.emit(.{ .load_imm = .{ .dst = one_r, .val = 1 } });
                        const dst = try ec.allocReg();
                        _ = try ec.emit(.{ .i_ge = .{ .dst = dst, .a = ev.reg, .b = one_r } });
                        return dst;
                    }
                }
            }
        }
        // Builtin sets: BOOLEAN, Nat, Int
        if (set_n.data == .boolean_set) {
            const ev = try ec.compileExpr(elem_n, ec.cs.td_bool);
            if (ev.td.tag != .boolean) return error.VmBailout;
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
            return dst;
        }
        if (set_n.data == .app and set_n.data.app.ref == .builtin and set_n.data.app.ref.builtin == .seq_set and set_n.data.app.args.len == 1) {
            // `s \in Seq(S)` for bounded_seq: check every element of `s` is in `S`!
            const sv = try ec.compileExpr(elem_n, null);
            if (sv.td.tag != .bounded_seq) return error.VmBailout;
            return try ec.compileSeqMem(sv, set_n.data.app.args[0]);
        }
        if (set_n.data == .ident and set_n.data.ident.ref == .builtin) {
            switch (set_n.data.ident.ref.builtin) {
                .nat => {
                    const ev = try ec.compileExpr(elem_n, null);
                    if (ev.td.tag != .int) return error.VmBailout;
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .i_ge_zero = .{ .dst = dst, .x = ev.reg } });
                    return dst;
                },
                .int => {
                    const ev = try ec.compileExpr(elem_n, null);
                    if (ev.td.tag != .int) return error.VmBailout;
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
                    return dst;
                },
                .string_set => {
                    const ev = try ec.compileExpr(elem_n, null);
                    if (ev.td.tag != .str_atom and ev.td.tag != .enum_str) return error.VmBailout;
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
                    return dst;
                },
                else => {},
            }
        }
        // Range `lo..hi`
        if (set_n.data == .binop and set_n.data.binop.op == .dotdot) {
            const ev = try ec.compileExpr(elem_n, null);
            if (ev.td.tag != .int) return error.VmBailout;
            const lo_v = try ec.compileExpr(set_n.data.binop.l, null);
            const hi_v = try ec.compileExpr(set_n.data.binop.r, null);
            if (lo_v.td.tag != .int or hi_v.td.tag != .int) return error.VmBailout;
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .i_in_range = .{ .dst = dst, .x = ev.reg, .lo = lo_v.reg, .hi = hi_v.reg } });
            return dst;
        }
        // `SUBSET S`
        if (set_n.data == .unop and set_n.data.unop.op == .subset) {
            const ev = try ec.compileExpr(elem_n, null);
            if (ev.td.tag == .bitset) {
                const sv = try ec.compileWith(set_n.data.unop.e, ev.td);
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .bs_subseteq = .{ .dst = dst, .a = ev.reg, .b = sv.reg } });
                return dst;
            }
            if (ev.td.tag == .wide_bitset) {
                const sv = try ec.compileWith(set_n.data.unop.e, ev.td);
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .wbs_subseteq = .{ .dst = dst, .a = ev.reg, .b = sv.reg, .words = ev.td.tag.wide_bitset.words } });
                return dst;
            }
            // If S is a constant set matching the bitset domain, trivially true!
            if (ev.td.tag == .bitset or ev.td.tag == .wide_bitset) {
                if (evalConstExpr(ec.cs.a, ec.cs.p, set_n.data.unop.e)) |sv| {
                    const di = if (ev.td.tag == .bitset) ev.td.tag.bitset.dom else ev.td.tag.wide_bitset.dom;
                    const d = &ec.cs.doms.items[di];
                    if (sv == .set and sv.set.len == d.vals.len) {
                        const dst = try ec.allocReg();
                        _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
                        return dst;
                    }
                }
            }
            return error.VmBailout;
        }
        // Function set `[D -> R]` for `dom_fn`
        if (set_n.data == .func_set) {
            const ev = try ec.compileExpr(elem_n, null);
            if (ev.td.tag != .dom_fn) return error.VmBailout;
            return try ec.compileDomFnMem(ev, set_n.data.func_set.dom, set_n.data.func_set.rng);
        }
        // Record set `[f1: S1, ...]`
        if (set_n.data == .record_set) {
            const ev = try ec.compileExpr(elem_n, null);
            if (ev.td.tag != .rec) return error.VmBailout;
            return try ec.compileRecSetMem(ev, set_n.data.record_set);
        }
        // Union of record sets in `TypeOK` (e.g., `Message == [type: {"Prepared"}, rm: RM] \cup ...`)
        if (set_n.data == .binop and set_n.data.binop.op == .cup) {
            const dst = try ec.allocReg();
            const l_ok = try ec.compileMembership(elem_n, set_n.data.binop.l);
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = l_ok } });
            const j_end = try ec.emit(.{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
            const r_ok = try ec.compileMembership(elem_n, set_n.data.binop.r);
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = r_ok } });
            ec.ops.items[j_end].jmp_if_true.target = @intCast(ec.ops.items.len);
            return dst;
        }
        // Try dynamic bitset / wide_bitset
        if (ec.compileExpr(set_n, null)) |sv| {
            if (sv.td.tag == .bitset) {
                const b = sv.td.tag.bitset;
                const d = &ec.cs.doms.items[b.dom];
                const ev = try ec.compileExpr(elem_n, d.elem_td);
                const dst = try ec.allocReg();
                if (ev.td.isScalar()) {
                    _ = try ec.emit(.{ .bs_in_scalar = .{ .dst = dst, .elem = ev.reg, .set = sv.reg, .dom = b.dom } });
                } else {
                    if (!try ec.cs.ensureDomEncoded(b.dom)) return error.VmBailout;
                    _ = try ec.emit(.{ .bs_in_bytes = .{ .dst = dst, .elem = ev.reg, .set = sv.reg, .dom = b.dom } });
                }
                return dst;
            }
            if (sv.td.tag == .wide_bitset) {
                const wb = sv.td.tag.wide_bitset;
                const d = &ec.cs.doms.items[wb.dom];
                const ev = try ec.compileExpr(elem_n, d.elem_td);
                const dst = try ec.allocReg();
                if (ev.td.isScalar()) {
                    _ = try ec.emit(.{ .wbs_in_scalar = .{ .dst = dst, .elem = ev.reg, .set = sv.reg, .dom = wb.dom } });
                } else {
                    if (!try ec.cs.ensureDomEncoded(wb.dom)) return error.VmBailout;
                    _ = try ec.emit(.{ .wbs_in_bytes = .{ .dst = dst, .elem = ev.reg, .set = sv.reg, .dom = wb.dom } });
                }
                return dst;
            }
        } else |_| {}
        // Small set_enum `{a, b, c}` checked directly as equality chain
        if (set_n.data == .set_enum) {
            const xs = set_n.data.set_enum;
            const dst = try ec.allocReg();
            if (xs.len == 0) {
                _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 0 } });
                return dst;
            }
            const ev = try ec.compileExpr(elem_n, null);
            var true_jumps: std.ArrayList(u32) = .empty;
            for (xs, 0..) |xn, i| {
                const xv = try ec.compileWith(xn, ev.td);
                const eq = try ec.emitEq(ev, xv, false);
                _ = try ec.emit(.{ .move = .{ .dst = dst, .src = eq } });
                if (i + 1 < xs.len) {
                    try true_jumps.append(ec.cs.a, try ec.emit(.{ .jmp_if_true = .{ .cond = dst, .target = 0 } }));
                }
            }
            const end_ip: u32 = @intCast(ec.ops.items.len);
            for (true_jumps.items) |j| ec.ops.items[j].jmp_if_true.target = end_ip;
            return dst;
        }
        // Fallback: constant finite set
        if (evalConstExpr(ec.cs.a, ec.cs.p, set_n)) |csv| {
            if (csv == .set) {
                const ev = try ec.compileExpr(elem_n, null);
                const hint_td: ?*const TypeDesc = if (ev.td.isScalar() and ev.td.tag != .enum_str) ev.td else if (ev.td.tag == .rec or ev.td.tag == .tuple) ev.td else null;
                const set_id = (try ec.cs.buildConstSet(csv.set, hint_td)) orelse return error.VmBailout;
                const dst = try ec.allocReg();
                if (ev.td.tag == .enum_str) {
                    const str_r = try ec.allocReg();
                    _ = try ec.emit(.{ .dom_idx_to_scalar = .{ .dst = str_r, .src = ev.reg, .dom = ev.td.tag.enum_str, .etd = ec.cs.td_str } });
                    _ = try ec.emit(.{ .in_const_set_scalar = .{ .dst = dst, .elem = str_r, .set_id = set_id } });
                } else if (ev.td.isScalar()) {
                    _ = try ec.emit(.{ .in_const_set_scalar = .{ .dst = dst, .elem = ev.reg, .set_id = set_id } });
                } else {
                    _ = try ec.emit(.{ .in_const_set_bytes = .{ .dst = dst, .elem = ev.reg, .set_id = set_id } });
                }
                return dst;
            }
        }
        return error.VmBailout;
    }

    fn compileDomFnMem(ec: *ExprCompiler, df_v: ExprVal, dom_n: *Node, rng_n: *Node) Error!u8 {
        const df = df_v.td.tag.dom_fn;
        // Verify domain matches `doms[df.dom]`
        if (evalConstExpr(ec.cs.a, ec.cs.p, dom_n)) |dv| {
            if (dv != .set or dv.set.len != df.dom_len) return error.VmBailout;
            const d = &ec.cs.doms.items[df.dom];
            for (dv.set, d.vals) |a, b| if (!V.eql(a, b)) return error.VmBailout;
        } else return error.VmBailout;
        // Fast check: loop i = 0..dom_len-1 checking elem \in rng_n
        const dst = try ec.allocReg();
        _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
        const idx_r = try ec.allocReg();
        const lim_r = try ec.allocReg();
        const zero_r = try ec.allocReg();
        const hi_r = try ec.allocReg();
        _ = try ec.emit(.{ .load_imm = .{ .dst = zero_r, .val = 0 } });
        _ = try ec.emit(.{ .load_imm = .{ .dst = hi_r, .val = df.dom_len - 1 } });
        const j_init = try ec.emit(.{ .loop_init_range = .{ .iter = idx_r, .limit = lim_r, .lo = zero_r, .hi = hi_r, .end_ip = 0 } });
        const body_ip: u32 = @intCast(ec.ops.items.len);
        const elem_r = try ec.allocReg();
        if (df.elem.isScalar()) {
            _ = try ec.emit(.{ .df_get_scalar = .{ .dst = elem_r, .df = df_v.reg, .key = idx_r, .dom = df.dom, .etd = df.elem, .key_is_enum = true } });
        } else {
            _ = try ec.emit(.{ .df_get_ptr = .{ .dst = elem_r, .df = df_v.reg, .key = idx_r, .dom = df.dom, .elem_size = df.elem.size, .key_is_enum = true } });
        }
        // Check `elem_r \in rng_n` by temporarily binding a synthetic local? Simpler: check recursively via helper!
        const ok_r = try ec.compileValInSet(.{ .reg = elem_r, .td = df.elem }, rng_n);
        _ = try ec.emit(.{ .move = .{ .dst = dst, .src = ok_r } });
        const j_fail = try ec.emit(.{ .jmp_if_false = .{ .cond = dst, .target = 0 } });
        _ = try ec.emit(.{ .loop_step_range = .{ .iter = idx_r, .limit = lim_r, .body_ip = body_ip } });
        const end_ip: u32 = @intCast(ec.ops.items.len);
        ec.ops.items[j_init].loop_init_range.end_ip = end_ip;
        ec.ops.items[j_fail].jmp_if_false.target = end_ip;
        return dst;
    }

    fn compileSeqMem(ec: *ExprCompiler, seq_v: ExprVal, elem_set_n: *Node) Error!u8 {
        const bs = seq_v.td.tag.bounded_seq;
        const dst = try ec.allocReg();
        _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
        const len_r = try ec.allocReg();
        _ = try ec.emit(.{ .seq_len = .{ .dst = len_r, .seq = seq_v.reg, .len_bytes = bs.len_bytes } });
        const one_r = try ec.allocReg();
        _ = try ec.emit(.{ .load_imm = .{ .dst = one_r, .val = 1 } });
        const idx_r = try ec.allocReg();
        const lim_r = try ec.allocReg();
        const j_init = try ec.emit(.{ .loop_init_range = .{ .iter = idx_r, .limit = lim_r, .lo = one_r, .hi = len_r, .end_ip = 0 } });
        const body_ip: u32 = @intCast(ec.ops.items.len);
        const elem_r = try ec.allocReg();
        if (bs.elem.isScalar()) {
            _ = try ec.emit(.{ .seq_idx_scalar = .{ .dst = elem_r, .seq = seq_v.reg, .idx = idx_r, .td = seq_v.td } });
        } else {
            _ = try ec.emit(.{ .seq_idx_ptr = .{ .dst = elem_r, .seq = seq_v.reg, .idx = idx_r, .td = seq_v.td } });
        }
        const ok_r = try ec.compileValInSet(.{ .reg = elem_r, .td = bs.elem }, elem_set_n);
        _ = try ec.emit(.{ .move = .{ .dst = dst, .src = ok_r } });
        const j_fail = try ec.emit(.{ .jmp_if_false = .{ .cond = dst, .target = 0 } });
        _ = try ec.emit(.{ .loop_step_range = .{ .iter = idx_r, .limit = lim_r, .body_ip = body_ip } });
        const end_ip: u32 = @intCast(ec.ops.items.len);
        ec.ops.items[j_init].loop_init_range.end_ip = end_ip;
        ec.ops.items[j_fail].jmp_if_false.target = end_ip;
        return dst;
    }

    fn compileRecSetMem(ec: *ExprCompiler, rec_v: ExprVal, fs: []const ast.Field) Error!u8 {
        const rc = rec_v.td.tag.rec;
        const dst = try ec.allocReg();
        if (rc.is_variant) {
            var want_mask: u64 = 0;
            for (fs) |f| {
                const fd = rec_v.td.fieldById(f.id) orelse {
                    _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 0 } });
                    return dst;
                };
                want_mask |= fd.bit;
            }
            const mask_r = try ec.allocReg();
            const want_r = try ec.allocReg();
            _ = try ec.emit(.{ .rec_get_scalar = .{ .dst = mask_r, .rec = rec_v.reg, .offset = 0, .td = ec.cs.td_i64, .bit = 0 } });
            _ = try ec.emit(.{ .load_imm = .{ .dst = want_r, .val = want_mask } });
            _ = try ec.emit(.{ .i_eq = .{ .dst = dst, .a = mask_r, .b = want_r } });
        } else {
            if (fs.len != rc.fields.len) {
                _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 0 } });
                return dst;
            }
            _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
        }
        var fail_jumps: std.ArrayList(u32) = .empty;
        if (rc.is_variant) {
            try fail_jumps.append(ec.cs.a, try ec.emit(.{ .jmp_if_false = .{ .cond = dst, .target = 0 } }));
        }
        for (fs) |f| {
            const fd = rec_v.td.fieldById(f.id) orelse return error.VmBailout;
            const fr = try ec.allocReg();
            if (fd.td.isScalar()) {
                _ = try ec.emit(.{ .rec_get_scalar = .{ .dst = fr, .rec = rec_v.reg, .offset = fd.offset, .td = fd.td, .bit = 0 } });
            } else {
                _ = try ec.emit(.{ .rec_get_ptr = .{ .dst = fr, .rec = rec_v.reg, .offset = fd.offset, .bit = 0 } });
            }
            const ok_r = try ec.compileValInSet(.{ .reg = fr, .td = fd.td }, f.e);
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = ok_r } });
            try fail_jumps.append(ec.cs.a, try ec.emit(.{ .jmp_if_false = .{ .cond = dst, .target = 0 } }));
        }
        const end_ip: u32 = @intCast(ec.ops.items.len);
        for (fail_jumps.items) |j| ec.ops.items[j].jmp_if_false.target = end_ip;
        return dst;
    }

    fn compileValInSet(ec: *ExprCompiler, ev: ExprVal, set_n0: *Node) Error!u8 {
        const set_n = unwrapOp(set_n0, 0);
        // Fast path: if `set_n0` or `set_n` is a precomputed constant finite set (e.g. LamportMutex `Message`)
        if (set_n0.kval orelse set_n.kval) |kp| {
            const csv = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            if (csv == .set and (ev.td.tag == .rec or ev.td.tag == .tuple)) {
                if (try ec.cs.buildConstSet(csv.set, ev.td)) |set_id| {
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .in_const_set_bytes = .{ .dst = dst, .elem = ev.reg, .set_id = set_id } });
                    return dst;
                }
            }
        }
        // Check `def.cached` for constant-level operator definitions (e.g. `Message == ... \cup {Req(c) : c \in Clock}`)
        if (set_n0.data == .ident and set_n0.data.ident.ref == .op and set_n0.data.ident.ref.op.params.len == 0) {
            if (set_n0.data.ident.ref.op.cached) |cp| {
                const csv = @as(*const Value, @ptrCast(@alignCast(cp))).*;
                if (csv == .set and (ev.td.tag == .rec or ev.td.tag == .tuple)) {
                    if (try ec.cs.buildConstSet(csv.set, ev.td)) |set_id| {
                        const dst = try ec.allocReg();
                        _ = try ec.emit(.{ .in_const_set_bytes = .{ .dst = dst, .elem = ev.reg, .set_id = set_id } });
                        return dst;
                    }
                }
            }
        }
        // `Nat \ {0}` (e.g. LamportMutex Clock)
        if (set_n.data == .binop and set_n.data.binop.op == .setminus and ev.td.tag == .int) {
            const bl = unwrapOp(set_n.data.binop.l, 0);
            const br = unwrapOp(set_n.data.binop.r, 0);
            if (bl.data == .ident and bl.data.ident.ref == .builtin and bl.data.ident.ref.builtin == .nat and br.data == .set_enum and br.data.set_enum.len == 1) {
                if (evalConstExpr(ec.cs.a, ec.cs.p, br.data.set_enum[0])) |zv| {
                    if (zv == .int and zv.int == 0) {
                        const one_r = try ec.allocReg();
                        _ = try ec.emit(.{ .load_imm = .{ .dst = one_r, .val = 1 } });
                        const dst = try ec.allocReg();
                        _ = try ec.emit(.{ .i_ge = .{ .dst = dst, .a = ev.reg, .b = one_r } });
                        return dst;
                    }
                }
            }
        }
        if (set_n.data == .boolean_set and ev.td.tag == .boolean) {
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
            return dst;
        }
        if (set_n.data == .ident and set_n.data.ident.ref == .builtin and set_n.data.ident.ref.builtin == .nat and ev.td.tag == .int) {
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .i_ge_zero = .{ .dst = dst, .x = ev.reg } });
            return dst;
        }
        if (set_n.data == .ident and set_n.data.ident.ref == .builtin and set_n.data.ident.ref.builtin == .int and ev.td.tag == .int) {
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
            return dst;
        }
        if (set_n.data == .binop and set_n.data.binop.op == .dotdot and ev.td.tag == .int) {
            const lo_v = try ec.compileExpr(set_n.data.binop.l, null);
            const hi_v = try ec.compileExpr(set_n.data.binop.r, null);
            const dst = try ec.allocReg();
            _ = try ec.emit(.{ .i_in_range = .{ .dst = dst, .x = ev.reg, .lo = lo_v.reg, .hi = hi_v.reg } });
            return dst;
        }
        if (set_n.data == .func_set and ev.td.tag == .dom_fn) {
            return ec.compileDomFnMem(ev, set_n.data.func_set.dom, set_n.data.func_set.rng);
        }
        if (set_n.data == .record_set and ev.td.tag == .rec) {
            return ec.compileRecSetMem(ev, set_n.data.record_set);
        }
        if (set_n.data == .binop and set_n.data.binop.op == .cup) {
            const dst = try ec.allocReg();
            const l_ok = try ec.compileValInSet(ev, set_n.data.binop.l);
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = l_ok } });
            const j_end = try ec.emit(.{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
            const r_ok = try ec.compileValInSet(ev, set_n.data.binop.r);
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = r_ok } });
            ec.ops.items[j_end].jmp_if_true.target = @intCast(ec.ops.items.len);
            return dst;
        }
        if (set_n.data == .unop and set_n.data.unop.op == .subset and (ev.td.tag == .bitset or ev.td.tag == .wide_bitset)) {
            if (evalConstExpr(ec.cs.a, ec.cs.p, set_n.data.unop.e)) |sv| {
                const di = if (ev.td.tag == .bitset) ev.td.tag.bitset.dom else ev.td.tag.wide_bitset.dom;
                if (sv == .set and sv.set.len == ec.cs.doms.items[di].vals.len) {
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 1 } });
                    return dst;
                }
            }
        }
        if (set_n.data == .app and set_n.data.app.ref == .builtin and set_n.data.app.ref.builtin == .seq_set and set_n.data.app.args.len == 1 and ev.td.tag == .bounded_seq) {
            return ec.compileSeqMem(ev, set_n.data.app.args[0]);
        }
        if (set_n.data == .set_enum) {
            const dst = try ec.allocReg();
            if (set_n.data.set_enum.len == 0) {
                _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = 0 } });
                return dst;
            }
            var true_jumps: std.ArrayList(u32) = .empty;
            for (set_n.data.set_enum, 0..) |xn, i| {
                const xv = try ec.compileWith(xn, ev.td);
                const eq = try ec.emitEq(ev, xv, false);
                _ = try ec.emit(.{ .move = .{ .dst = dst, .src = eq } });
                if (i + 1 < set_n.data.set_enum.len) {
                    try true_jumps.append(ec.cs.a, try ec.emit(.{ .jmp_if_true = .{ .cond = dst, .target = 0 } }));
                }
            }
            const end_ip: u32 = @intCast(ec.ops.items.len);
            for (true_jumps.items) |j| ec.ops.items[j].jmp_if_true.target = end_ip;
            return dst;
        }
        if (evalConstExpr(ec.cs.a, ec.cs.p, set_n)) |csv| {
            if (csv == .set) {
                const hint_td: ?*const TypeDesc = if (ev.td.isScalar() and ev.td.tag != .enum_str) ev.td else if (ev.td.tag == .rec or ev.td.tag == .tuple) ev.td else null;
                const set_id = (try ec.cs.buildConstSet(csv.set, hint_td)) orelse return error.VmBailout;
                const dst = try ec.allocReg();
                if (ev.td.tag == .enum_str) {
                    const str_r = try ec.allocReg();
                    _ = try ec.emit(.{ .dom_idx_to_scalar = .{ .dst = str_r, .src = ev.reg, .dom = ev.td.tag.enum_str, .etd = ec.cs.td_str } });
                    _ = try ec.emit(.{ .in_const_set_scalar = .{ .dst = dst, .elem = str_r, .set_id = set_id } });
                } else if (ev.td.isScalar()) {
                    _ = try ec.emit(.{ .in_const_set_scalar = .{ .dst = dst, .elem = ev.reg, .set_id = set_id } });
                } else {
                    _ = try ec.emit(.{ .in_const_set_bytes = .{ .dst = dst, .elem = ev.reg, .set_id = set_id } });
                }
                return dst;
            }
        }
        return error.VmBailout;
    }

    fn expandBinds(a: std.mem.Allocator, binds: []const ast.Bind) Error![]ast.Bind {
        var total: usize = 0;
        for (binds) |b| {
            if (b.pattern != null) return error.VmBailout;
            total += b.names.len;
        }
        if (total == binds.len) return @constCast(binds);
        const out = try a.alloc(ast.Bind, total);
        var k: usize = 0;
        for (binds) |b| {
            for (b.names) |nm| {
                const one = try a.alloc([]const u8, 1);
                one[0] = nm;
                out[k] = .{ .names = one, .set = b.set };
                k += 1;
            }
        }
        return out;
    }

    fn compileQuant(ec: *ExprCompiler, q: ast.Quant, is_forall: bool) Error!ExprVal {
        const dst = try ec.allocReg();
        _ = try ec.emit(.{ .load_imm = .{ .dst = dst, .val = @intFromBool(is_forall) } });
        const saved_locals = ec.locals;
        defer ec.locals = saved_locals;
        const flat = try expandBinds(ec.cs.a, q.binds);
        try ec.compileQuantLevel(flat, 0, q.body, is_forall, dst);
        return .{ .reg = dst, .td = ec.cs.td_bool };
    }

    /// Recognizes `Rng(a, b) == {i \in D : a <= i /\ i <= b}` or `a..b` on contiguous int domains.
    fn matchRangeBounds(ec: *ExprCompiler, set_n0: *Node) ?struct { lo: *Node, hi: *Node, dom_lo: ?i64, dom_hi: ?i64 } {
        const set_n = unwrapOp(set_n0, 0);
        if (set_n.data == .binop and set_n.data.binop.op == .dotdot) {
            return .{ .lo = set_n.data.binop.l, .hi = set_n.data.binop.r, .dom_lo = null, .dom_hi = null };
        }
        // Unwrap zero-arg or parameterized `Rng(a, b)` style `set_filter`
        if (set_n.data == .set_filter) {
            const sf = set_n.data.set_filter;
            if (sf.pred.data == .conj and sf.pred.data.conj.len == 2) {
                const c0 = sf.pred.data.conj[0];
                const c1 = sf.pred.data.conj[1];
                if (c0.data == .binop and c1.data == .binop and c0.data.binop.op == .le and c1.data.binop.op == .le) {
                    if (c0.data.binop.r.data == .ident and c0.data.binop.r.data.ident.ref == .local and c0.data.binop.r.data.ident.ref.local == 0 and
                        c1.data.binop.l.data == .ident and c1.data.binop.l.data.ident.ref == .local and c1.data.binop.l.data.ident.ref.local == 0)
                    {
                        var dom_lo: ?i64 = null;
                        var dom_hi: ?i64 = null;
                        if (evalConstExpr(ec.cs.a, ec.cs.p, sf.set)) |dv| {
                            if (dv == .set and dv.set.len > 0 and dv.set[0] == .int) {
                                dom_lo = dv.set[0].int;
                                dom_hi = dv.set[dv.set.len - 1].int;
                            }
                        }
                        return .{ .lo = c0.data.binop.l, .hi = c1.data.binop.r, .dom_lo = dom_lo, .dom_hi = dom_hi };
                    }
                }
            }
        }
        return null;
    }

    /// Compiles `S \ {excl}` in `\A` / `\E` quantifiers.
    fn compileQuantLevelSetMinusOne(ec: *ExprCompiler, base_n: *Node, excl_n: *Node, binds: []const ast.Bind, bi: usize, body: *Node, is_forall: bool, dst: u8) Error!?void {
        const csv = evalConstExpr(ec.cs.a, ec.cs.p, base_n) orelse return null;
        if (csv != .set) return null;
        const set_id = (try ec.cs.buildConstSet(csv.set, null)) orelse return null;
        const cs_info = ec.cs.const_sets.items[set_id];
        if (!cs_info.is_scalar) return null;
        const excl_v = try ec.compileExpr(excl_n, cs_info.elem_td);
        const elem_r = try ec.allocReg();
        const idx_r = try ec.allocReg();
        const eq_r = try ec.allocReg();
        const j_init = try ec.emit(.{ .loop_init_cset = .{ .dst = elem_r, .idx = idx_r, .set_id = set_id, .end_ip = 0 } });
        const body_ip: u32 = @intCast(ec.ops.items.len);
        _ = try ec.emit(.{ .i_eq = .{ .dst = eq_r, .a = elem_r, .b = excl_v.reg } });
        const j_skip = try ec.emit(.{ .jmp_if_true = .{ .cond = eq_r, .target = 0 } });
        const saved = ec.locals;
        ec.locals = try ec.pushLocal(.{ .reg = elem_r, .td = cs_info.elem_td });
        try ec.compileQuantLevel(binds, bi + 1, body, is_forall, dst);
        ec.locals = saved;
        const j_short = try ec.emit(if (is_forall) .{ .jmp_if_false = .{ .cond = dst, .target = 0 } } else .{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
        ec.ops.items[j_skip].jmp_if_true.target = @intCast(ec.ops.items.len);
        _ = try ec.emit(.{ .loop_step_cset = .{ .dst = elem_r, .idx = idx_r, .set_id = set_id, .body_ip = body_ip } });
        const end_ip: u32 = @intCast(ec.ops.items.len);
        ec.ops.items[j_init].loop_init_cset.end_ip = end_ip;
        if (is_forall) ec.ops.items[j_short].jmp_if_false.target = end_ip else ec.ops.items[j_short].jmp_if_true.target = end_ip;
        return;
    }

    fn compileQuantLevel(ec: *ExprCompiler, binds: []const ast.Bind, bi: usize, body: *Node, is_forall: bool, dst: u8) Error!void {
        if (bi >= binds.len) {
            const bv = try ec.compileWith(body, ec.cs.td_bool);
            if (bv.td.tag != .boolean) return error.VmBailout;
            _ = try ec.emit(.{ .move = .{ .dst = dst, .src = bv.reg } });
            return;
        }
        const bind = binds[bi];
        if (bind.pattern != null or bind.names.len != 1) return error.VmBailout;
        const set_n = unwrapOp(bind.set, 0);

        // 0. `S \ {x}` (e.g. LamportMutex `\A q \in Proc \ {p} : beats(p, q)`)
        if (set_n.data == .binop and set_n.data.binop.op == .setminus and set_n.data.binop.r.data == .set_enum and set_n.data.binop.r.data.set_enum.len == 1) {
            if (try ec.compileQuantLevelSetMinusOne(set_n.data.binop.l, set_n.data.binop.r.data.set_enum[0], binds, bi, body, is_forall, dst)) |_| return;
        }
        // 0b. `Rng(a, b)` parameterized app (inline body to expose `set_filter`)
        if (set_n.data == .app and set_n.data.app.ref == .op and !set_n.data.app.ref.op.higherOrder() and set_n.data.app.ref.op.params.len == set_n.data.app.args.len) {
            const def = set_n.data.app.ref.op;
            if (def.body.data == .set_filter and def.body.data.set_filter.pred.data == .conj and def.body.data.set_filter.pred.data.conj.len == 2 and def.params.len == 2) {
                const sf = def.body.data.set_filter;
                const c0 = sf.pred.data.conj[0];
                const c1 = sf.pred.data.conj[1];
                if (c0.data == .binop and c1.data == .binop and c0.data.binop.op == .le and c1.data.binop.op == .le and
                    c0.data.binop.l.data == .ident and c0.data.binop.l.data.ident.ref == .local and
                    c1.data.binop.r.data == .ident and c1.data.binop.r.data.ident.ref == .local)
                {
                    const lo_v = try ec.compileExpr(set_n.data.app.args[0], null);
                    const hi_v = try ec.compileExpr(set_n.data.app.args[1], null);
                    if (lo_v.td.tag == .int and hi_v.td.tag == .int) {
                        const iter_r = try ec.allocReg();
                        const lim_r = try ec.allocReg();
                        const j_init = try ec.emit(.{ .loop_init_range = .{ .iter = iter_r, .limit = lim_r, .lo = lo_v.reg, .hi = hi_v.reg, .end_ip = 0 } });
                        const body_ip: u32 = @intCast(ec.ops.items.len);
                        const saved = ec.locals;
                        ec.locals = try ec.pushLocal(.{ .reg = iter_r, .td = ec.cs.td_i64 });
                        try ec.compileQuantLevel(binds, bi + 1, body, is_forall, dst);
                        ec.locals = saved;
                        const j_short = try ec.emit(if (is_forall) .{ .jmp_if_false = .{ .cond = dst, .target = 0 } } else .{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
                        _ = try ec.emit(.{ .loop_step_range = .{ .iter = iter_r, .limit = lim_r, .body_ip = body_ip } });
                        const end_ip: u32 = @intCast(ec.ops.items.len);
                        ec.ops.items[j_init].loop_init_range.end_ip = end_ip;
                        if (is_forall) ec.ops.items[j_short].jmp_if_false.target = end_ip else ec.ops.items[j_short].jmp_if_true.target = end_ip;
                        return;
                    }
                }
            }
        }
        // 1. Dynamic range `lo..hi` or `set_filter` range
        if (ec.matchRangeBounds(set_n)) |rb| {
            const lo_v = try ec.compileExpr(rb.lo, null);
            const hi_v = try ec.compileExpr(rb.hi, null);
            if (lo_v.td.tag != .int or hi_v.td.tag != .int) return error.VmBailout;
            const iter_r = try ec.allocReg();
            const lim_r = try ec.allocReg();
            const j_init = try ec.emit(.{ .loop_init_range = .{ .iter = iter_r, .limit = lim_r, .lo = lo_v.reg, .hi = hi_v.reg, .end_ip = 0 } });
            const body_ip: u32 = @intCast(ec.ops.items.len);
            const saved = ec.locals;
            ec.locals = try ec.pushLocal(.{ .reg = iter_r, .td = ec.cs.td_i64 });
            try ec.compileQuantLevel(binds, bi + 1, body, is_forall, dst);
            ec.locals = saved;
            const j_short = try ec.emit(if (is_forall) .{ .jmp_if_false = .{ .cond = dst, .target = 0 } } else .{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
            _ = try ec.emit(.{ .loop_step_range = .{ .iter = iter_r, .limit = lim_r, .body_ip = body_ip } });
            const end_ip: u32 = @intCast(ec.ops.items.len);
            ec.ops.items[j_init].loop_init_range.end_ip = end_ip;
            if (is_forall) ec.ops.items[j_short].jmp_if_false.target = end_ip else ec.ops.items[j_short].jmp_if_true.target = end_ip;
            return;
        }
        // 2. Dynamic bitset / wide_bitset
        if (ec.compileExpr(set_n, null)) |sv| {
            if (sv.td.tag == .bitset) {
                const b = sv.td.tag.bitset;
                const d = &ec.cs.doms.items[b.dom];
                const etd = d.elem_td orelse return error.VmBailout;
                const elem_r = try ec.allocReg();
                const bits_r = try ec.allocReg();
                const j_init = try ec.emit(.{ .loop_init_bs = .{ .dst = elem_r, .bits = bits_r, .set = sv.reg, .dom = b.dom, .etd = etd, .end_ip = 0 } });
                const body_ip: u32 = @intCast(ec.ops.items.len);
                const saved = ec.locals;
                ec.locals = try ec.pushLocal(.{ .reg = elem_r, .td = etd, .dom_idx = b.dom });
                try ec.compileQuantLevel(binds, bi + 1, body, is_forall, dst);
                ec.locals = saved;
                const j_short = try ec.emit(if (is_forall) .{ .jmp_if_false = .{ .cond = dst, .target = 0 } } else .{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
                _ = try ec.emit(.{ .loop_step_bs = .{ .dst = elem_r, .bits = bits_r, .dom = b.dom, .etd = etd, .body_ip = body_ip } });
                const end_ip: u32 = @intCast(ec.ops.items.len);
                ec.ops.items[j_init].loop_init_bs.end_ip = end_ip;
                if (is_forall) ec.ops.items[j_short].jmp_if_false.target = end_ip else ec.ops.items[j_short].jmp_if_true.target = end_ip;
                return;
            }
            if (sv.td.tag == .wide_bitset) {
                const wb = sv.td.tag.wide_bitset;
                const d = &ec.cs.doms.items[wb.dom];
                const etd = d.elem_td orelse return error.VmBailout;
                if (!etd.isScalar() and !try ec.cs.ensureDomEncoded(wb.dom)) return error.VmBailout;
                const elem_r = try ec.allocReg();
                const idx_r = try ec.allocReg();
                const j_init = try ec.emit(.{ .loop_init_wbs = .{ .dst = elem_r, .idx = idx_r, .set = sv.reg, .dom = wb.dom, .words = wb.words, .is_scalar = etd.isScalar(), .etd = etd, .end_ip = 0 } });
                const body_ip: u32 = @intCast(ec.ops.items.len);
                const saved = ec.locals;
                ec.locals = try ec.pushLocal(.{ .reg = elem_r, .td = etd, .dom_idx = wb.dom });
                try ec.compileQuantLevel(binds, bi + 1, body, is_forall, dst);
                ec.locals = saved;
                const j_short = try ec.emit(if (is_forall) .{ .jmp_if_false = .{ .cond = dst, .target = 0 } } else .{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
                _ = try ec.emit(.{ .loop_step_wbs = .{ .dst = elem_r, .idx = idx_r, .set = sv.reg, .dom = wb.dom, .words = wb.words, .is_scalar = etd.isScalar(), .etd = etd, .body_ip = body_ip } });
                const end_ip: u32 = @intCast(ec.ops.items.len);
                ec.ops.items[j_init].loop_init_wbs.end_ip = end_ip;
                if (is_forall) ec.ops.items[j_short].jmp_if_false.target = end_ip else ec.ops.items[j_short].jmp_if_true.target = end_ip;
                return;
            }
        } else |_| {}
        // 3. Constant finite set
        if (evalConstExpr(ec.cs.a, ec.cs.p, set_n)) |csv| {
            if (csv == .set) {
                const set_id = (try ec.cs.buildConstSet(csv.set, null)) orelse return error.VmBailout;
                const cs_info = ec.cs.const_sets.items[set_id];
                const elem_r = try ec.allocReg();
                const idx_r = try ec.allocReg();
                const j_init = try ec.emit(.{ .loop_init_cset = .{ .dst = elem_r, .idx = idx_r, .set_id = set_id, .end_ip = 0 } });
                const body_ip: u32 = @intCast(ec.ops.items.len);
                const saved = ec.locals;
                ec.locals = try ec.pushLocal(.{ .reg = elem_r, .td = cs_info.elem_td });
                try ec.compileQuantLevel(binds, bi + 1, body, is_forall, dst);
                ec.locals = saved;
                const j_short = try ec.emit(if (is_forall) .{ .jmp_if_false = .{ .cond = dst, .target = 0 } } else .{ .jmp_if_true = .{ .cond = dst, .target = 0 } });
                _ = try ec.emit(.{ .loop_step_cset = .{ .dst = elem_r, .idx = idx_r, .set_id = set_id, .body_ip = body_ip } });
                const end_ip: u32 = @intCast(ec.ops.items.len);
                ec.ops.items[j_init].loop_init_cset.end_ip = end_ip;
                if (is_forall) ec.ops.items[j_short].jmp_if_false.target = end_ip else ec.ops.items[j_short].jmp_if_true.target = end_ip;
                return;
            }
        }
        return error.VmBailout;
    }

    fn compileRecord(ec: *ExprCompiler, fs: []const ast.Field, expected: ?*const TypeDesc) Error!ExprVal {
        if (expected) |exp| {
            if (exp.tag == .rec) {
                const rc = exp.tag.rec;
                var has_mask: u64 = 0;
                for (fs) |f| {
                    const fd = exp.fieldById(f.id) orelse return error.VmBailout;
                    has_mask |= fd.bit;
                }
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .rec_alloc = .{ .dst = dst, .size = exp.size, .has_mask = has_mask, .is_variant = rc.is_variant } });
                for (fs) |f| {
                    const fd = exp.fieldById(f.id).?;
                    const fv = try ec.compileWith(f.e, fd.td);
                    if (fd.td.isScalar()) {
                        _ = try ec.emit(.{ .rec_set_scalar = .{ .rec = dst, .offset = fd.offset, .val = fv.reg, .td = fd.td } });
                    } else {
                        _ = try ec.emit(.{ .rec_set_bytes = .{ .rec = dst, .offset = fd.offset, .val = fv.reg, .size = fd.td.size } });
                    }
                }
                return .{ .reg = dst, .td = exp };
            }
        }
        // Infer record TypeDesc from field expressions
        const fds = try ec.cs.a.alloc(RecFieldDesc, fs.len);
        const fvals = try ec.cs.a.alloc(ExprVal, fs.len);
        var off: u32 = 0;
        for (fs, 0..) |f, i| {
            const fv = try ec.compileExpr(f.e, null);
            fvals[i] = fv;
            fds[i] = .{ .id = f.id, .offset = off, .td = fv.td, .bit = 0 };
            off += fv.td.size;
        }
        const td = try ec.cs.mkTd(.{ .rec = .{ .fields = fds, .is_variant = false } }, off);
        const dst = try ec.allocReg();
        _ = try ec.emit(.{ .rec_alloc = .{ .dst = dst, .size = off, .has_mask = 0, .is_variant = false } });
        for (fds, fvals) |fd, fv| {
            if (fd.td.isScalar()) {
                _ = try ec.emit(.{ .rec_set_scalar = .{ .rec = dst, .offset = fd.offset, .val = fv.reg, .td = fd.td } });
            } else {
                _ = try ec.emit(.{ .rec_set_bytes = .{ .rec = dst, .offset = fd.offset, .val = fv.reg, .size = fd.td.size } });
            }
        }
        return .{ .reg = dst, .td = td };
    }

    fn compileTuple(ec: *ExprCompiler, xs: []*Node, expected: ?*const TypeDesc) Error!ExprVal {
        if (xs.len == 0) {
            if (expected) |exp| if (exp.tag == .bounded_seq) {
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .seq_alloc_empty = .{ .dst = dst, .td = exp } });
                return .{ .reg = dst, .td = exp };
            };
            return error.VmBailout;
        }
        if (expected) |exp| {
            if (exp.tag == .bounded_seq and xs.len <= exp.tag.bounded_seq.max_len) {
                const bs = exp.tag.bounded_seq;
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .seq_alloc_empty = .{ .dst = dst, .td = exp } });
                for (xs) |xn| {
                    const ev = try ec.compileWith(xn, bs.elem);
                    if (bs.elem.isScalar()) {
                        _ = try ec.emit(.{ .seq_append_scalar = .{ .dst = dst, .seq = dst, .val = ev.reg, .td = exp } });
                    } else {
                        _ = try ec.emit(.{ .seq_append_bytes = .{ .dst = dst, .seq = dst, .val = ev.reg, .td = exp } });
                    }
                }
                return .{ .reg = dst, .td = exp };
            }
            if (exp.tag == .tuple and xs.len == exp.tag.tuple.elems.len) {
                const tp = exp.tag.tuple;
                const dst = try ec.allocReg();
                _ = try ec.emit(.{ .rec_alloc = .{ .dst = dst, .size = exp.size, .has_mask = 0, .is_variant = false } });
                for (xs, tp.elems, tp.offsets) |xn, etd, off| {
                    const ev = try ec.compileWith(xn, etd);
                    if (etd.isScalar()) {
                        _ = try ec.emit(.{ .rec_set_scalar = .{ .rec = dst, .offset = off, .val = ev.reg, .td = etd } });
                    } else {
                        _ = try ec.emit(.{ .rec_set_bytes = .{ .rec = dst, .offset = off, .val = ev.reg, .size = etd.size } });
                    }
                }
                return .{ .reg = dst, .td = exp };
            }
        }
        const elems = try ec.cs.a.alloc(*const TypeDesc, xs.len);
        const offsets = try ec.cs.a.alloc(u32, xs.len);
        const vals = try ec.cs.a.alloc(ExprVal, xs.len);
        var off: u32 = 0;
        for (xs, 0..) |xn, i| {
            const ev = try ec.compileExpr(xn, null);
            vals[i] = ev;
            elems[i] = ev.td;
            offsets[i] = off;
            off += ev.td.size;
        }
        const td = try ec.cs.mkTd(.{ .tuple = .{ .elems = elems, .offsets = offsets } }, off);
        const dst = try ec.allocReg();
        _ = try ec.emit(.{ .rec_alloc = .{ .dst = dst, .size = off, .has_mask = 0, .is_variant = false } });
        for (vals, offsets) |ev, o| {
            if (ev.td.isScalar()) {
                _ = try ec.emit(.{ .rec_set_scalar = .{ .rec = dst, .offset = o, .val = ev.reg, .td = ev.td } });
            } else {
                _ = try ec.emit(.{ .rec_set_bytes = .{ .rec = dst, .offset = o, .val = ev.reg, .size = ev.td.size } });
            }
        }
        return .{ .reg = dst, .td = td };
    }

    fn compileDot(ec: *ExprCompiler, e: *Node, field_id: u32, expected: ?*const TypeDesc) Error!ExprVal {
        _ = expected;
        const rv = try ec.compileExpr(e, null);
        if (rv.td.tag != .rec) return error.VmBailout;
        const fd = rv.td.fieldById(field_id) orelse return error.VmBailout;
        const dst = try ec.allocReg();
        if (fd.td.isScalar()) {
            _ = try ec.emit(.{ .rec_get_scalar = .{ .dst = dst, .rec = rv.reg, .offset = fd.offset, .td = fd.td, .bit = fd.bit } });
        } else {
            _ = try ec.emit(.{ .rec_get_ptr = .{ .dst = dst, .rec = rv.reg, .offset = fd.offset, .bit = fd.bit } });
        }
        return .{ .reg = dst, .td = fd.td };
    }

    fn compileApply(ec: *ExprCompiler, f_n: *Node, args: []*Node, expected: ?*const TypeDesc) Error!ExprVal {
        _ = expected;
        if (args.len != 1) return error.VmBailout;
        const fv = try ec.compileExpr(f_n, null);
        switch (fv.td.tag) {
            .dom_fn => |df| {
                const kv = try ec.compileExpr(args[0], null);
                const dst = try ec.allocReg();
                if (kv.td.isScalar()) {
                    const key_is_enum = (kv.td.tag == .enum_str and kv.td.tag.enum_str == df.dom);
                    if (df.elem.isScalar()) {
                        _ = try ec.emit(.{ .df_get_scalar = .{ .dst = dst, .df = fv.reg, .key = kv.reg, .dom = df.dom, .etd = df.elem, .key_is_enum = key_is_enum } });
                    } else {
                        _ = try ec.emit(.{ .df_get_ptr = .{ .dst = dst, .df = fv.reg, .key = kv.reg, .dom = df.dom, .elem_size = df.elem.size, .key_is_enum = key_is_enum } });
                    }
                } else {
                    if (!try ec.cs.ensureDomEncoded(df.dom)) return error.VmBailout;
                    if (df.elem.isScalar()) {
                        _ = try ec.emit(.{ .df_get_scalar_bytes = .{ .dst = dst, .df = fv.reg, .key = kv.reg, .dom = df.dom, .etd = df.elem } });
                    } else {
                        _ = try ec.emit(.{ .df_get_ptr_bytes = .{ .dst = dst, .df = fv.reg, .key = kv.reg, .dom = df.dom, .elem_size = df.elem.size } });
                    }
                }
                return .{ .reg = dst, .td = df.elem };
            },
            .bounded_seq => |bs| {
                const iv = try ec.compileExpr(args[0], null);
                if (iv.td.tag != .int) return error.VmBailout;
                const dst = try ec.allocReg();
                if (bs.elem.isScalar()) {
                    _ = try ec.emit(.{ .seq_idx_scalar = .{ .dst = dst, .seq = fv.reg, .idx = iv.reg, .td = fv.td } });
                } else {
                    _ = try ec.emit(.{ .seq_idx_ptr = .{ .dst = dst, .seq = fv.reg, .idx = iv.reg, .td = fv.td } });
                }
                return .{ .reg = dst, .td = bs.elem };
            },
            .tuple => |tp| {
                const iv = evalConstExpr(ec.cs.a, ec.cs.p, args[0]) orelse return error.VmBailout;
                if (iv != .int or iv.int < 1 or iv.int > tp.elems.len) return error.VmBailout;
                const idx: usize = @intCast(iv.int - 1);
                const etd = tp.elems[idx];
                const dst = try ec.allocReg();
                if (etd.isScalar()) {
                    _ = try ec.emit(.{ .rec_get_scalar = .{ .dst = dst, .rec = fv.reg, .offset = tp.offsets[idx], .td = etd, .bit = 0 } });
                } else {
                    _ = try ec.emit(.{ .rec_get_ptr = .{ .dst = dst, .rec = fv.reg, .offset = tp.offsets[idx], .bit = 0 } });
                }
                return .{ .reg = dst, .td = etd };
            },
            else => return error.VmBailout,
        }
    }

    fn compileExcept(ec: *ExprCompiler, f_n: *Node, updates: []const ast.Update, expected: ?*const TypeDesc) Error!ExprVal {
        const base = try ec.compileWith(f_n, expected);
        if (base.td.isScalar()) return error.VmBailout;
        const dst = try ec.allocReg();
        _ = try ec.emit(.{ .rec_copy = .{ .dst = dst, .src = base.reg, .size = base.td.size } });
        for (updates) |upd| {
            try ec.compileExceptPath(dst, base.td, upd.path, upd.val);
        }
        return .{ .reg = dst, .td = base.td };
    }

    fn compileExceptPath(ec: *ExprCompiler, target_reg: u8, target_td: *const TypeDesc, path: []const ast.PathElem, val_n: *Node) Error!void {
        if (path.len == 0) return error.VmBailout;
        const pe = path[0];
        const rest = path[1..];
        switch (target_td.tag) {
            .dom_fn => |df| {
                if (pe != .index or pe.index.len != 1) return error.VmBailout;
                const kv = try ec.compileExpr(pe.index[0], null);
                if (!kv.td.isScalar()) return error.VmBailout;
                const key_is_enum = (kv.td.tag == .enum_str and kv.td.tag.enum_str == df.dom);
                const old_r = try ec.allocReg();
                if (df.elem.isScalar()) {
                    _ = try ec.emit(.{ .df_get_scalar = .{ .dst = old_r, .df = target_reg, .key = kv.reg, .dom = df.dom, .etd = df.elem, .key_is_enum = key_is_enum } });
                } else {
                    _ = try ec.emit(.{ .df_get_ptr = .{ .dst = old_r, .df = target_reg, .key = kv.reg, .dom = df.dom, .elem_size = df.elem.size, .key_is_enum = key_is_enum } });
                }
                if (rest.len == 0) {
                    const saved_at = ec.at_reg;
                    const saved_td = ec.at_td;
                    ec.at_reg = old_r;
                    ec.at_td = df.elem;
                    const nv = try ec.compileWith(val_n, df.elem);
                    ec.at_reg = saved_at;
                    ec.at_td = saved_td;
                    if (df.elem.isScalar()) {
                        _ = try ec.emit(.{ .df_set_scalar = .{ .df = target_reg, .key = kv.reg, .val = nv.reg, .dom = df.dom, .etd = df.elem, .key_is_enum = key_is_enum } });
                    } else {
                        _ = try ec.emit(.{ .df_set_bytes = .{ .df = target_reg, .key = kv.reg, .val = nv.reg, .dom = df.dom, .elem_size = df.elem.size, .key_is_enum = key_is_enum } });
                    }
                } else {
                    if (df.elem.isScalar()) return error.VmBailout;
                    // `old_r` points directly inside `target_reg` scratch copy!
                    try ec.compileExceptPath(old_r, df.elem, rest, val_n);
                }
            },
            .rec => |rc| {
                _ = rc;
                if (pe != .field) return error.VmBailout;
                const fd = target_td.fieldById(pe.field.id) orelse return error.VmBailout;
                const old_r = try ec.allocReg();
                if (fd.td.isScalar()) {
                    _ = try ec.emit(.{ .rec_get_scalar = .{ .dst = old_r, .rec = target_reg, .offset = fd.offset, .td = fd.td, .bit = fd.bit } });
                } else {
                    _ = try ec.emit(.{ .rec_get_ptr = .{ .dst = old_r, .rec = target_reg, .offset = fd.offset, .bit = fd.bit } });
                }
                if (rest.len == 0) {
                    const saved_at = ec.at_reg;
                    const saved_td = ec.at_td;
                    ec.at_reg = old_r;
                    ec.at_td = fd.td;
                    const nv = try ec.compileWith(val_n, fd.td);
                    ec.at_reg = saved_at;
                    ec.at_td = saved_td;
                    if (fd.td.isScalar()) {
                        _ = try ec.emit(.{ .rec_set_scalar = .{ .rec = target_reg, .offset = fd.offset, .val = nv.reg, .td = fd.td } });
                    } else {
                        _ = try ec.emit(.{ .rec_set_bytes = .{ .rec = target_reg, .offset = fd.offset, .val = nv.reg, .size = fd.td.size } });
                    }
                } else {
                    if (fd.td.isScalar()) return error.VmBailout;
                    try ec.compileExceptPath(old_r, fd.td, rest, val_n);
                }
            },
            .bounded_seq => |bs| {
                if (pe != .index or pe.index.len != 1) return error.VmBailout;
                const iv = try ec.compileExpr(pe.index[0], null);
                if (iv.td.tag != .int) return error.VmBailout;
                const old_r = try ec.allocReg();
                if (bs.elem.isScalar()) {
                    _ = try ec.emit(.{ .seq_idx_scalar = .{ .dst = old_r, .seq = target_reg, .idx = iv.reg, .td = target_td } });
                } else {
                    _ = try ec.emit(.{ .seq_idx_ptr = .{ .dst = old_r, .seq = target_reg, .idx = iv.reg, .td = target_td } });
                }
                if (rest.len == 0) {
                    const saved_at = ec.at_reg;
                    const saved_td = ec.at_td;
                    ec.at_reg = old_r;
                    ec.at_td = bs.elem;
                    const nv = try ec.compileWith(val_n, bs.elem);
                    ec.at_reg = saved_at;
                    ec.at_td = saved_td;
                    if (bs.elem.isScalar()) {
                        _ = try ec.emit(.{ .seq_set_scalar = .{ .seq = target_reg, .idx = iv.reg, .val = nv.reg, .td = target_td } });
                    } else {
                        _ = try ec.emit(.{ .seq_set_bytes = .{ .seq = target_reg, .idx = iv.reg, .val = nv.reg, .td = target_td } });
                    }
                } else {
                    if (bs.elem.isScalar()) return error.VmBailout;
                    try ec.compileExceptPath(old_r, bs.elem, rest, val_n);
                }
            },
            else => return error.VmBailout,
        }
    }

    fn compileFuncMk(ec: *ExprCompiler, binds: []const ast.Bind, body: *Node, expected: ?*const TypeDesc) Error!ExprVal {
        if (binds.len != 1 or binds[0].pattern != null or binds[0].names.len != 1) return error.VmBailout;
        const exp = expected orelse return error.VmBailout;
        if (exp.tag != .dom_fn) return error.VmBailout;
        const df = exp.tag.dom_fn;
        const dom_vals = ec.cs.doms.items[df.dom].vals;
        // Ensure bind.set evaluates to the same domain
        if (evalConstExpr(ec.cs.a, ec.cs.p, binds[0].set)) |sv| {
            if (sv != .set or sv.set.len != dom_vals.len) return error.VmBailout;
            for (sv.set, dom_vals) |a, b| if (!V.eql(a, b)) return error.VmBailout;
        } else return error.VmBailout;

        const dst = try ec.allocReg();
        _ = try ec.emit(.{ .df_alloc_zero = .{ .dst = dst, .size = exp.size } });
        const idx_r = try ec.allocReg();
        const lim_r = try ec.allocReg();
        const zero_r = try ec.allocReg();
        const hi_r = try ec.allocReg();
        _ = try ec.emit(.{ .load_imm = .{ .dst = zero_r, .val = 0 } });
        _ = try ec.emit(.{ .load_imm = .{ .dst = hi_r, .val = df.dom_len - 1 } });
        const j_init = try ec.emit(.{ .loop_init_range = .{ .iter = idx_r, .limit = lim_r, .lo = zero_r, .hi = hi_r, .end_ip = 0 } });
        const body_ip: u32 = @intCast(ec.ops.items.len);
        const elem_dom_td = ec.cs.doms.items[df.dom].elem_td orelse return error.VmBailout;
        const key_r = try ec.allocReg();
        if (elem_dom_td.isScalar()) {
            _ = try ec.emit(.{ .dom_idx_to_scalar = .{ .dst = key_r, .src = idx_r, .dom = df.dom, .etd = elem_dom_td } });
        } else {
            if (!try ec.cs.ensureDomEncoded(df.dom)) return error.VmBailout;
            _ = try ec.emit(.{ .dom_idx_to_ptr = .{ .dst = key_r, .src = idx_r, .dom = df.dom } });
        }
        const saved = ec.locals;
        ec.locals = try ec.pushLocal(.{ .reg = key_r, .td = elem_dom_td, .dom_idx = df.dom });
        const bv = try ec.compileWith(body, df.elem);
        ec.locals = saved;
        if (df.elem.isScalar()) {
            _ = try ec.emit(.{ .df_set_scalar_idx = .{ .df = dst, .idx = idx_r, .val = bv.reg, .dom_len = df.dom_len, .etd = df.elem } });
        } else {
            _ = try ec.emit(.{ .df_set_bytes_idx = .{ .df = dst, .idx = idx_r, .val = bv.reg, .dom_len = df.dom_len, .elem_size = df.elem.size } });
        }
        _ = try ec.emit(.{ .loop_step_range = .{ .iter = idx_r, .limit = lim_r, .body_ip = body_ip } });
        ec.ops.items[j_init].loop_init_range.end_ip = @intCast(ec.ops.items.len);
        return .{ .reg = dst, .td = exp };
    }

    fn tryCompileFoldSum(ec: *ExprCompiler, def: *ast.Def, args: []*Node) Error!?ExprVal {
        // Intercept `FoldFunctionOnSet(+, 0, f, S)` and `Sum(f, S)`.
        if (std.mem.eql(u8, def.name, "Sum") and args.len == 2) {
            return ec.emitDomFnSum(args[0], args[1]);
        }
        if (std.mem.eql(u8, def.name, "FoldFunctionOnSet") and args.len == 4) {
            const is_plus = (args[0].data == .ident and std.mem.eql(u8, args[0].data.ident.name, "+"));
            const is_zero = (args[1].data == .num and args[1].data.num == 0);
            if (is_plus and is_zero) return ec.emitDomFnSum(args[2], args[3]);
        }
        return null;
    }

    fn emitDomFnSum(ec: *ExprCompiler, f_n: *Node, set_n0: *Node) Error!?ExprVal {
        const fv = ec.compileExpr(f_n, null) catch return null;
        if (fv.td.tag != .dom_fn) return null;
        const df = fv.td.tag.dom_fn;
        if (df.elem.tag != .int) return null;
        const set_n = unwrapOp(set_n0, 0);
        // Full domain sum
        if (evalConstExpr(ec.cs.a, ec.cs.p, set_n)) |sv| {
            const d = &ec.cs.doms.items[df.dom];
            if (sv == .set and sv.set.len == d.vals.len) {
                var all_eq = true;
                for (sv.set, d.vals) |x, y| if (!V.eql(x, y)) {
                    all_eq = false;
                    break;
                };
                if (all_eq) {
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .df_sum_all = .{ .dst = dst, .df = fv.reg, .dom_len = df.dom_len, .etd = df.elem } });
                    return .{ .reg = dst, .td = ec.cs.td_i64 };
                }
            }
        }
        // Range sum: `Rng(a, b)` or `lo..hi`
        if (set_n.data == .app and set_n.data.app.ref == .op and set_n.data.app.args.len == 2 and set_n.data.app.ref.op.body.data == .set_filter) {
            const sf = set_n.data.app.ref.op.body.data.set_filter;
            if (sf.pred.data == .conj and sf.pred.data.conj.len == 2) {
                const lo_v = try ec.compileExpr(set_n.data.app.args[0], null);
                const hi_v = try ec.compileExpr(set_n.data.app.args[1], null);
                if (lo_v.td.tag == .int and hi_v.td.tag == .int and ec.cs.doms.items[df.dom].is_contig_int) {
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .df_sum_range = .{ .dst = dst, .df = fv.reg, .lo = lo_v.reg, .hi = hi_v.reg, .dom = df.dom, .etd = df.elem } });
                    return .{ .reg = dst, .td = ec.cs.td_i64 };
                }
            }
        }
        return null;
    }

    fn compileApp(ec: *ExprCompiler, ap: anytype, expected: ?*const TypeDesc) Error!ExprVal {
        switch (ap.ref) {
            .op => |def| {
                if (try ec.tryCompileFoldSum(def, ap.args)) |sv| return sv;
                return ec.inlineDef(def, ap.args, expected, ec.locals.len);
            },
            .local => |db| {
                if (db >= ec.locals.len) return error.VmBailout;
                const lb = ec.locals[ec.locals.len - 1 - db];
                const def = lb.op_def orelse return error.VmBailout;
                return ec.inlineDef(def, ap.args, expected, lb.op_env_len);
            },
            .builtin => |b| switch (b) {
                .cardinality => {
                    if (ap.args.len != 1) return error.VmBailout;
                    const sv = try ec.compileExpr(ap.args[0], null);
                    const dst = try ec.allocReg();
                    switch (sv.td.tag) {
                        .bitset => {
                            _ = try ec.emit(.{ .bs_card = .{ .dst = dst, .set = sv.reg } });
                            return .{ .reg = dst, .td = ec.cs.td_i64 };
                        },
                        .wide_bitset => |wb| {
                            _ = try ec.emit(.{ .wbs_card = .{ .dst = dst, .set = sv.reg, .words = wb.words } });
                            return .{ .reg = dst, .td = ec.cs.td_i64 };
                        },
                        else => return error.VmBailout,
                    }
                },
                .len => {
                    if (ap.args.len != 1) return error.VmBailout;
                    const sv = try ec.compileExpr(ap.args[0], null);
                    if (sv.td.tag != .bounded_seq) return error.VmBailout;
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .seq_len = .{ .dst = dst, .seq = sv.reg, .len_bytes = sv.td.tag.bounded_seq.len_bytes } });
                    return .{ .reg = dst, .td = ec.cs.td_i64 };
                },
                .head => {
                    if (ap.args.len != 1) return error.VmBailout;
                    const sv = try ec.compileExpr(ap.args[0], null);
                    if (sv.td.tag != .bounded_seq) return error.VmBailout;
                    const etd = sv.td.tag.bounded_seq.elem;
                    const dst = try ec.allocReg();
                    if (etd.isScalar()) {
                        _ = try ec.emit(.{ .seq_head_scalar = .{ .dst = dst, .seq = sv.reg, .td = sv.td } });
                    } else {
                        _ = try ec.emit(.{ .seq_head_ptr = .{ .dst = dst, .seq = sv.reg, .td = sv.td } });
                    }
                    return .{ .reg = dst, .td = etd };
                },
                .tail => {
                    if (ap.args.len != 1) return error.VmBailout;
                    const sv = try ec.compileExpr(ap.args[0], expected);
                    if (sv.td.tag != .bounded_seq) return error.VmBailout;
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .seq_tail = .{ .dst = dst, .seq = sv.reg, .td = sv.td } });
                    return .{ .reg = dst, .td = sv.td };
                },
                .append => {
                    if (ap.args.len != 2) return error.VmBailout;
                    const sv = try ec.compileExpr(ap.args[0], expected);
                    if (sv.td.tag != .bounded_seq) return error.VmBailout;
                    const etd = sv.td.tag.bounded_seq.elem;
                    const vv = try ec.compileWith(ap.args[1], etd);
                    const dst = try ec.allocReg();
                    if (etd.isScalar()) {
                        _ = try ec.emit(.{ .seq_append_scalar = .{ .dst = dst, .seq = sv.reg, .val = vv.reg, .td = sv.td } });
                    } else {
                        _ = try ec.emit(.{ .seq_append_bytes = .{ .dst = dst, .seq = sv.reg, .val = vv.reg, .td = sv.td } });
                    }
                    return .{ .reg = dst, .td = sv.td };
                },
                .subseq => {
                    if (ap.args.len != 3) return error.VmBailout;
                    const sv = try ec.compileExpr(ap.args[0], expected);
                    if (sv.td.tag != .bounded_seq) return error.VmBailout;
                    const fv = try ec.compileExpr(ap.args[1], null);
                    const tv = try ec.compileExpr(ap.args[2], null);
                    if (fv.td.tag != .int or tv.td.tag != .int) return error.VmBailout;
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .seq_subseq = .{ .dst = dst, .seq = sv.reg, .from = fv.reg, .to = tv.reg, .td = sv.td } });
                    return .{ .reg = dst, .td = sv.td };
                },
                .concat => {
                    if (ap.args.len != 2) return error.VmBailout;
                    const av = try ec.compileExpr(ap.args[0], expected);
                    if (av.td.tag != .bounded_seq) return error.VmBailout;
                    const bv = try ec.compileWith(ap.args[1], av.td);
                    const dst = try ec.allocReg();
                    _ = try ec.emit(.{ .seq_concat = .{ .dst = dst, .a = av.reg, .b = bv.reg, .td = av.td } });
                    return .{ .reg = dst, .td = av.td };
                },
                else => return error.VmBailout,
            },
            else => return error.VmBailout,
        }
    }
};

fn addAux(cs: *CompilerState, aux: OpAux) Error!u32 {
    const idx: u32 = @intCast(cs.op_aux.items.len);
    try cs.op_aux.append(cs.a, aux);
    return idx;
}

fn addImm64(cs: *CompilerState, val: u64) Error!u32 {
    for (cs.imm64_pool.items, 0..) |ev, i| {
        if (ev == val) return @intCast(i);
    }
    const idx: u32 = @intCast(cs.imm64_pool.items.len);
    try cs.imm64_pool.append(cs.a, val);
    return idx;
}

fn lowerExprOps(cs: *CompilerState, ops: []const ExprOp) Error![]const Inst {
    const out = try cs.a.alloc(Inst, ops.len);
    for (ops, 0..) |op, i| {
        out[i] = switch (op) {
            .load_imm => |x| blk: {
                if (x.val <= std.math.maxInt(u32)) break :blk .{ .op = .load_imm_u32, .dst = x.dst, .imm = @intCast(x.val) };
                const sv: i64 = @bitCast(x.val);
                if (sv >= std.math.minInt(i32) and sv <= std.math.maxInt(i32)) {
                    break :blk .{ .op = .load_imm_s32, .dst = x.dst, .imm = @bitCast(@as(i32, @intCast(sv))) };
                }
                break :blk .{ .op = .load_imm64, .dst = x.dst, .imm = try addImm64(cs, x.val) };
            },
            .load_const_ptr => |x| .{ .op = .load_const_ptr, .dst = x.dst, .imm = x.offset },
            .load_var_scalar => |x| blk: {
                const opc: OpCode = switch (x.td.tag) {
                    .boolean, .enum_str => if (x.primed) .ld_next_u8 else .ld_cur_u8,
                    .str_atom => if (x.primed) .ld_next_u32 else .ld_cur_u32,
                    .bitset => |bs| switch (bs.width) {
                        1 => if (x.primed) .ld_next_u8 else .ld_cur_u8,
                        2 => if (x.primed) .ld_next_u16 else .ld_cur_u16,
                        4 => if (x.primed) .ld_next_u32 else .ld_cur_u32,
                        8 => if (x.primed) .ld_next_u64 else .ld_cur_u64,
                        else => unreachable,
                    },
                    .int => |k| switch (k) {
                        .u8 => if (x.primed) .ld_next_u8 else .ld_cur_u8,
                        .i8 => if (x.primed) .ld_next_i8 else .ld_cur_i8,
                        .u16 => if (x.primed) .ld_next_u16 else .ld_cur_u16,
                        .i16 => if (x.primed) .ld_next_i16 else .ld_cur_i16,
                        .i32 => if (x.primed) .ld_next_i32 else .ld_cur_i32,
                        .i64 => if (x.primed) .ld_next_u64 else .ld_cur_u64,
                    },
                    else => unreachable,
                };
                break :blk .{ .op = opc, .dst = x.dst, .imm = x.offset };
            },
            .load_var_ptr => |x| .{ .op = if (x.primed) .ld_next_ptr else .ld_cur_ptr, .dst = x.dst, .imm = x.offset },
            .move => |x| .{ .op = .move, .dst = x.dst, .a = x.src },
            .i_add => |x| .{ .op = .i_add, .dst = x.dst, .a = x.a, .b = x.b },
            .i_sub => |x| .{ .op = .i_sub, .dst = x.dst, .a = x.a, .b = x.b },
            .i_mul => |x| .{ .op = .i_mul, .dst = x.dst, .a = x.a, .b = x.b },
            .i_div => |x| .{ .op = .i_div, .dst = x.dst, .a = x.a, .b = x.b },
            .i_mod => |x| .{ .op = .i_mod, .dst = x.dst, .a = x.a, .b = x.b },
            .i_pow => |x| .{ .op = .i_pow, .dst = x.dst, .a = x.a, .b = x.b },
            .i_neg => |x| .{ .op = .i_neg, .dst = x.dst, .a = x.a },
            .i_eq => |x| .{ .op = .i_eq, .dst = x.dst, .a = x.a, .b = x.b },
            .i_neq => |x| .{ .op = .i_neq, .dst = x.dst, .a = x.a, .b = x.b },
            .i_lt => |x| .{ .op = .i_lt, .dst = x.dst, .a = x.a, .b = x.b },
            .i_le => |x| .{ .op = .i_le, .dst = x.dst, .a = x.a, .b = x.b },
            .i_gt => |x| .{ .op = .i_gt, .dst = x.dst, .a = x.a, .b = x.b },
            .i_ge => |x| .{ .op = .i_ge, .dst = x.dst, .a = x.a, .b = x.b },
            .i_in_range => |x| .{ .op = .i_in_range, .dst = x.dst, .a = x.x, .b = x.lo, .imm = x.hi },
            .i_ge_zero => |x| .{ .op = .i_ge_zero, .dst = x.dst, .a = x.x },
            .b_not => |x| .{ .op = .b_not, .dst = x.dst, .a = x.a },
            .b_eq => |x| .{ .op = .b_eq, .dst = x.dst, .a = x.a, .b = x.b },
            .b_neq => |x| .{ .op = .b_neq, .dst = x.dst, .a = x.a, .b = x.b },
            .jmp => |t| .{ .op = .jmp, .imm = t },
            .jmp_if_false => |x| .{ .op = .jmp_if_false, .a = x.cond, .imm = x.target },
            .jmp_if_true => |x| .{ .op = .jmp_if_true, .a = x.cond, .imm = x.target },
            .ret => |r| .{ .op = .ret, .a = r },
            .bail => .{ .op = .bail },
            .mem_eq => |x| .{ .op = .mem_eq, .dst = x.dst, .a = x.a, .b = x.b, .imm = x.len },
            .mem_neq => |x| .{ .op = .mem_neq, .dst = x.dst, .a = x.a, .b = x.b, .imm = x.len },
            .enum_to_dom_idx => |x| .{ .op = .enum_to_dom_idx, .dst = x.dst, .a = x.src, .imm = (x.src_dom & 0xffff) | ((x.dst_dom & 0xffff) << 16) },
            .scalar_to_dom_idx => |x| .{ .op = .scalar_to_dom_idx, .dst = x.dst, .a = x.src, .imm = x.dom },
            .bytes_to_dom_idx => |x| .{ .op = .bytes_to_dom_idx, .dst = x.dst, .a = x.src, .imm = x.dom },
            .dom_idx_to_scalar => |x| .{ .op = .dom_idx_to_scalar, .dst = x.dst, .a = x.src, .imm = try addAux(cs, .{ .dom_td = .{ .dom = x.dom, .td = x.etd } }) },
            .dom_idx_to_ptr => |x| .{ .op = .dom_idx_to_ptr, .dst = x.dst, .a = x.src, .imm = x.dom },
            .bs_in_scalar => |x| .{ .op = .bs_in_scalar, .dst = x.dst, .a = x.elem, .b = x.set, .imm = x.dom },
            .bs_in_bytes => |x| .{ .op = .bs_in_bytes, .dst = x.dst, .a = x.elem, .b = x.set, .imm = x.dom },
            .bs_card => |x| .{ .op = .bs_card, .dst = x.dst, .a = x.set },
            .bs_cup => |x| .{ .op = .bs_cup, .dst = x.dst, .a = x.a, .b = x.b },
            .bs_cap => |x| .{ .op = .bs_cap, .dst = x.dst, .a = x.a, .b = x.b },
            .bs_setminus => |x| .{ .op = .bs_setminus, .dst = x.dst, .a = x.a, .b = x.b },
            .bs_subseteq => |x| .{ .op = .bs_subseteq, .dst = x.dst, .a = x.a, .b = x.b },
            .bs_set_bit_scalar => |x| .{ .op = .bs_set_bit_scalar, .dst = x.dst, .a = x.set, .b = x.elem, .imm = x.dom },
            .bs_set_bit_bytes => |x| .{ .op = .bs_set_bit_bytes, .dst = x.dst, .a = x.set, .b = x.elem, .imm = x.dom },
            .bs_clear_bit_scalar => |x| .{ .op = .bs_clear_bit_scalar, .dst = x.dst, .a = x.set, .b = x.elem, .imm = x.dom },
            .wbs_in_scalar => |x| .{ .op = .wbs_in_scalar, .dst = x.dst, .a = x.elem, .b = x.set, .imm = x.dom },
            .wbs_in_bytes => |x| .{ .op = .wbs_in_bytes, .dst = x.dst, .a = x.elem, .b = x.set, .imm = x.dom },
            .wbs_card => |x| .{ .op = .wbs_card, .dst = x.dst, .a = x.set, .b = x.words },
            .wbs_cup => |x| .{ .op = .wbs_cup, .dst = x.dst, .a = x.a, .b = x.b, .imm = x.words },
            .wbs_cap => |x| .{ .op = .wbs_cap, .dst = x.dst, .a = x.a, .b = x.b, .imm = x.words },
            .wbs_setminus => |x| .{ .op = .wbs_setminus, .dst = x.dst, .a = x.a, .b = x.b, .imm = x.words },
            .wbs_subseteq => |x| .{ .op = .wbs_subseteq, .dst = x.dst, .a = x.a, .b = x.b, .imm = x.words },
            .wbs_set_bit_scalar => |x| .{ .op = .wbs_set_bit_scalar, .dst = x.dst, .a = x.set, .b = x.elem, .imm = (x.dom & 0xffff) | (@as(u32, x.words) << 16) },
            .wbs_set_bit_bytes => |x| .{ .op = .wbs_set_bit_bytes, .dst = x.dst, .a = x.set, .b = x.elem, .imm = (x.dom & 0xffff) | (@as(u32, x.words) << 16) },
            .wbs_clear_bit_bytes => |x| .{ .op = .wbs_clear_bit_bytes, .dst = x.dst, .a = x.set, .b = x.elem, .imm = (x.dom & 0xffff) | (@as(u32, x.words) << 16) },
            .wbs_alloc_zero => |x| .{ .op = .wbs_alloc_zero, .dst = x.dst, .imm = x.words },
            .df_get_scalar => |x| blk: {
                const is_u8 = x.etd.tag == .boolean or x.etd.tag == .enum_str or (x.etd.tag == .int and x.etd.tag.int == .u8) or (x.etd.tag == .bitset and x.etd.tag.bitset.width == 1);
                const is_i8 = x.etd.tag == .int and x.etd.tag.int == .i8;
                if (is_u8) {
                    const dom_len: u32 = @intCast(cs.doms.items[x.dom].vals.len);
                    break :blk .{ .op = if (x.key_is_enum) .df_get_u8_enum else .df_get_u8_sc, .dst = x.dst, .a = x.df, .b = x.key, .imm = if (x.key_is_enum) dom_len else x.dom };
                }
                if (is_i8) {
                    const dom_len: u32 = @intCast(cs.doms.items[x.dom].vals.len);
                    break :blk .{ .op = if (x.key_is_enum) .df_get_i8_enum else .df_get_i8_sc, .dst = x.dst, .a = x.df, .b = x.key, .imm = if (x.key_is_enum) dom_len else x.dom };
                }
                break :blk .{ .op = .df_get_scalar, .dst = x.dst, .a = x.df, .b = x.key, .imm = try addAux(cs, .{ .dom_td = .{ .dom = x.dom, .td = x.etd, .flag = x.key_is_enum } }) };
            },
            .df_get_ptr => |x| blk: {
                if (x.key_is_enum and x.elem_size <= 0xffff) {
                    const dom_len: u32 = @intCast(cs.doms.items[x.dom].vals.len);
                    break :blk .{ .op = .df_get_ptr_enum, .dst = x.dst, .a = x.df, .b = x.key, .imm = (x.elem_size & 0xffff) | ((dom_len & 0xffff) << 16) };
                }
                break :blk .{ .op = .df_get_ptr, .dst = x.dst, .a = x.df, .b = x.key, .imm = try addAux(cs, .{ .dom_sz = .{ .dom = x.dom, .size = x.elem_size, .flag = x.key_is_enum } }) };
            },
            .df_get_scalar_bytes => |x| .{ .op = .df_get_scalar_bytes, .dst = x.dst, .a = x.df, .b = x.key, .imm = try addAux(cs, .{ .dom_td = .{ .dom = x.dom, .td = x.etd } }) },
            .df_get_ptr_bytes => |x| .{ .op = .df_get_ptr_bytes, .dst = x.dst, .a = x.df, .b = x.key, .imm = (x.dom & 0xffff) | ((x.elem_size & 0xffff) << 16) },
            .df_alloc_copy => |x| .{ .op = .df_alloc_copy, .dst = x.dst, .a = x.src, .imm = x.size },
            .df_alloc_zero => |x| .{ .op = .df_alloc_zero, .dst = x.dst, .imm = x.size },
            .df_set_scalar => |x| .{ .op = .df_set_scalar, .dst = x.val, .a = x.df, .b = x.key, .imm = try addAux(cs, .{ .df_set_sc = .{ .dom_or_len = x.dom, .td = x.etd, .key_is_enum = x.key_is_enum } }) },
            .df_set_bytes => |x| .{ .op = .df_set_bytes, .dst = x.val, .a = x.df, .b = x.key, .imm = try addAux(cs, .{ .df_set_b = .{ .dom_or_len = x.dom, .size = x.elem_size, .key_is_enum = x.key_is_enum } }) },
            .df_set_scalar_idx => |x| .{ .op = .df_set_scalar_idx, .dst = x.val, .a = x.df, .b = x.idx, .imm = try addAux(cs, .{ .df_set_sc = .{ .dom_or_len = x.dom_len, .td = x.etd, .key_is_enum = false } }) },
            .df_set_bytes_idx => |x| .{ .op = .df_set_bytes_idx, .dst = x.val, .a = x.df, .b = x.idx, .imm = try addAux(cs, .{ .df_set_b = .{ .dom_or_len = x.dom_len, .size = x.elem_size, .key_is_enum = false } }) },
            .df_sum_all => |x| blk: {
                if (x.etd.tag == .int and x.etd.tag.int == .i8) break :blk .{ .op = .df_sum_all_i8, .dst = x.dst, .a = x.df, .imm = x.dom_len };
                if (x.etd.tag == .int and x.etd.tag.int == .u8) break :blk .{ .op = .df_sum_all_u8, .dst = x.dst, .a = x.df, .imm = x.dom_len };
                break :blk .{ .op = .df_sum_all, .dst = x.dst, .a = x.df, .imm = try addAux(cs, .{ .df_sum = .{ .dom_or_len = x.dom_len, .td = x.etd, .hi_reg = 0 } }) };
            },
            .df_sum_range => |x| .{ .op = .df_sum_range, .dst = x.dst, .a = x.df, .b = x.lo, .imm = try addAux(cs, .{ .df_sum = .{ .dom_or_len = x.dom, .td = x.etd, .hi_reg = x.hi } }) },
            .seq_len => |x| .{ .op = .seq_len, .dst = x.dst, .a = x.seq, .b = x.len_bytes },
            .seq_is_empty => |x| .{ .op = .seq_is_empty, .dst = x.dst, .a = x.seq, .b = x.len_bytes },
            .seq_head_scalar => |x| .{ .op = .seq_head_scalar, .dst = x.dst, .a = x.seq, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_head_ptr => |x| .{ .op = .seq_head_ptr, .dst = x.dst, .a = x.seq, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_idx_scalar => |x| .{ .op = .seq_idx_scalar, .dst = x.dst, .a = x.seq, .b = x.idx, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_idx_ptr => |x| .{ .op = .seq_idx_ptr, .dst = x.dst, .a = x.seq, .b = x.idx, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_tail => |x| .{ .op = .seq_tail, .dst = x.dst, .a = x.seq, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_append_scalar => |x| .{ .op = .seq_append_scalar, .dst = x.dst, .a = x.seq, .b = x.val, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_append_bytes => |x| .{ .op = .seq_append_bytes, .dst = x.dst, .a = x.seq, .b = x.val, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_alloc_empty => |x| .{ .op = .seq_alloc_empty, .dst = x.dst, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_set_scalar => |x| .{ .op = .seq_set_scalar, .dst = x.seq, .a = x.idx, .b = x.val, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_set_bytes => |x| .{ .op = .seq_set_bytes, .dst = x.seq, .a = x.idx, .b = x.val, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .seq_subseq => |x| .{ .op = .seq_subseq, .dst = x.dst, .a = x.seq, .b = x.from, .imm = (try addAux(cs, .{ .seq_td = x.td })) | (@as(u32, x.to) << 24) },
            .seq_concat => |x| .{ .op = .seq_concat, .dst = x.dst, .a = x.a, .b = x.b, .imm = try addAux(cs, .{ .seq_td = x.td }) },
            .rec_get_scalar => |x| blk: {
                if (x.bit == 0) {
                    const opc: OpCode = switch (x.td.tag) {
                        .boolean, .enum_str => .rec_get_u8,
                        .str_atom => .rec_get_u32,
                        .bitset => |bs| switch (bs.width) {
                            1 => .rec_get_u8,
                            2 => .rec_get_u16,
                            4 => .rec_get_u32,
                            8 => .rec_get_u64,
                            else => unreachable,
                        },
                        .int => |k| switch (k) {
                            .u8 => .rec_get_u8,
                            .i8 => .rec_get_i8,
                            .u16 => .rec_get_u16,
                            .i16 => .rec_get_i16,
                            .i32 => .rec_get_i32,
                            .i64 => .rec_get_u64,
                        },
                        else => unreachable,
                    };
                    break :blk .{ .op = opc, .dst = x.dst, .a = x.rec, .imm = x.offset };
                }
                break :blk .{ .op = .rec_get_scalar, .dst = x.dst, .a = x.rec, .imm = try addAux(cs, .{ .rec_sc = .{ .offset = x.offset, .td = x.td, .bit = x.bit } }) };
            },
            .rec_get_ptr => |x| if (x.bit == 0)
                .{ .op = .rec_get_ptr_fixed, .dst = x.dst, .a = x.rec, .imm = x.offset }
            else
                .{ .op = .rec_get_ptr, .dst = x.dst, .a = x.rec, .imm = try addAux(cs, .{ .rec_ptr = .{ .offset = x.offset, .bit = x.bit } }) },
            .rec_alloc => |x| .{ .op = .rec_alloc, .dst = x.dst, .imm = try addAux(cs, .{ .rec_alloc = .{ .size = x.size, .has_mask = x.has_mask, .is_variant = x.is_variant } }) },
            .rec_copy => |x| .{ .op = .rec_copy, .dst = x.dst, .a = x.src, .imm = x.size },
            .rec_set_scalar => |x| .{ .op = .rec_set_scalar, .dst = x.rec, .a = x.val, .imm = try addAux(cs, .{ .rec_sc = .{ .offset = x.offset, .td = x.td, .bit = 0 } }) },
            .rec_set_bytes => |x| .{ .op = .rec_set_bytes, .dst = x.rec, .a = x.val, .imm = (x.offset & 0xffff) | ((x.size & 0xffff) << 16) },
            .in_const_set_scalar => |x| .{ .op = .in_const_set_scalar, .dst = x.dst, .a = x.elem, .imm = x.set_id },
            .in_const_set_bytes => |x| .{ .op = .in_const_set_bytes, .dst = x.dst, .a = x.elem, .imm = x.set_id },
            .loop_init_range => |x| .{ .op = .loop_init_range, .dst = x.iter, .a = x.limit, .imm = try addAux(cs, .{ .loop_range = .{ .ip = x.end_ip, .r0 = x.lo, .r1 = x.hi } }) },
            .loop_step_range => |x| .{ .op = .loop_step_range, .dst = x.iter, .a = x.limit, .imm = x.body_ip },
            .loop_init_bs => |x| .{ .op = .loop_init_bs, .dst = x.dst, .a = x.bits, .b = x.set, .imm = try addAux(cs, .{ .loop_bs = .{ .ip = x.end_ip, .dom = x.dom, .etd = x.etd } }) },
            .loop_step_bs => |x| .{ .op = .loop_step_bs, .dst = x.dst, .a = x.bits, .imm = try addAux(cs, .{ .loop_bs = .{ .ip = x.body_ip, .dom = x.dom, .etd = x.etd } }) },
            .loop_init_wbs => |x| .{ .op = .loop_init_wbs, .dst = x.dst, .a = x.idx, .b = x.set, .imm = try addAux(cs, .{ .loop_wbs = .{ .ip = x.end_ip, .dom = x.dom, .words = x.words, .is_scalar = x.is_scalar, .etd = x.etd } }) },
            .loop_step_wbs => |x| .{ .op = .loop_step_wbs, .dst = x.dst, .a = x.idx, .b = x.set, .imm = try addAux(cs, .{ .loop_wbs = .{ .ip = x.body_ip, .dom = x.dom, .words = x.words, .is_scalar = x.is_scalar, .etd = x.etd } }) },
            .loop_init_cset => |x| .{ .op = .loop_init_cset, .dst = x.dst, .a = x.idx, .imm = try addAux(cs, .{ .loop_cset = .{ .ip = x.end_ip, .set_id = x.set_id } }) },
            .loop_step_cset => |x| .{ .op = .loop_step_cset, .dst = x.dst, .a = x.idx, .imm = try addAux(cs, .{ .loop_cset = .{ .ip = x.body_ip, .set_id = x.set_id } }) },
        };
    }
    return out;
}

fn compileExprToPool(
    cs: *CompilerState,
    n: *Node,
    expected: ?*const TypeDesc,
    locals: []const LocalBind,
    primed: bool,
    init_mode: bool,
    state_in_next: bool,
    assigned_mask: u64,
    min_temp_reg: u8,
) Error!u32 {
    var start_reg: u8 = @intCast(locals.len);
    if (min_temp_reg > start_reg) start_reg = min_temp_reg;
    var ec = ExprCompiler{
        .cs = cs,
        .locals = locals,
        .primed = primed,
        .init_mode = init_mode,
        .state_in_next = state_in_next,
        .assigned_mask = assigned_mask,
        .next_reg = start_reg,
    };
    const res = try ec.compileWith(n, expected);
    _ = try ec.emit(.{ .ret = res.reg });
    const insts = try lowerExprOps(cs, ec.ops.items);
    ec.ops.deinit(cs.a);
    const id: u32 = @intCast(cs.exprs.items.len);
    try cs.exprs.append(cs.a, .{
        .insts = insts,
        .ret_td = res.td,
    });
    return id;
}

// ============================================================ Action Compiler

const ActCompiler = struct {
    cs: *CompilerState,
    init_mode: bool,
    cov_root: ?*ast.Def,
    inline_depth: u8 = 0,
    next_act_reg: u8 = 0,

    fn allocActReg(ac: *ActCompiler) Error!u8 {
        if (ac.next_act_reg >= max_regs / 2) return error.VmBailout;
        const r = ac.next_act_reg;
        ac.next_act_reg += 1;
        return r;
    }

    fn pushNode(ac: *ActCompiler, node: ActNode) Error!u32 {
        if (ac.act_nodes_len() >= max_act_nodes) return error.VmBailout;
        const id: u32 = @intCast(ac.cs.act_nodes.items.len);
        try ac.cs.act_nodes.append(ac.cs.a, node);
        return id;
    }

    fn act_nodes_len(ac: *const ActCompiler) usize {
        return ac.cs.act_nodes.items.len;
    }

    fn compileIter(ac: *ActCompiler, set_n0: *Node, locals: []const LocalBind, assigned: u64, hint_td: ?*const TypeDesc) Error!IterDesc {
        const set_n = unwrapOp(set_n0, 0);
        // 1. Dynamic integer range `lo..hi`
        if (set_n.data == .binop and set_n.data.binop.op == .dotdot) {
            const lo_e = try compileExprToPool(ac.cs, set_n.data.binop.l, null, locals, false, ac.init_mode, ac.init_mode, assigned, ac.next_act_reg);
            const hi_e = try compileExprToPool(ac.cs, set_n.data.binop.r, null, locals, false, ac.init_mode, ac.init_mode, assigned, ac.next_act_reg);
            return .{
                .kind = .range,
                .expr = lo_e,
                .expr2 = hi_e,
                .elem_td = ac.cs.td_i64,
            };
        }
        // 2. Dynamic bitset / wide_bitset / bounded_seq
        if (compileExprToPool(ac.cs, set_n, null, locals, false, ac.init_mode, ac.init_mode, assigned, ac.next_act_reg)) |eid| {
            const ret_td = ac.cs.exprs.items[eid].ret_td;
            switch (ret_td.tag) {
                .bitset => |b| {
                    const d = &ac.cs.doms.items[b.dom];
                    const etd = d.elem_td orelse return error.VmBailout;
                    return .{ .kind = .bitset, .expr = eid, .dom = b.dom, .elem_td = etd };
                },
                .wide_bitset => |wb| {
                    const d = &ac.cs.doms.items[wb.dom];
                    const etd = d.elem_td orelse return error.VmBailout;
                    if (!etd.isScalar() and !try ac.cs.ensureDomEncoded(wb.dom)) return error.VmBailout;
                    return .{ .kind = .wide_bitset, .expr = eid, .dom = wb.dom, .elem_td = etd, .words = wb.words };
                },
                .bounded_seq => |bs| {
                    return .{ .kind = .seq_elems, .expr = eid, .elem_td = bs.elem, .len_bytes = bs.len_bytes };
                },
                else => {},
            }
        } else |_| {}
        // 3. `S \ {x}` (e.g. Node \ {0}, Node \ {i}, Proc \ {p})
        if (set_n.data == .binop and set_n.data.binop.op == .setminus and set_n.data.binop.r.data == .set_enum and set_n.data.binop.r.data.set_enum.len == 1) {
            if (evalConstExpr(ac.cs.a, ac.cs.p, set_n.data.binop.l)) |csv| {
                if (csv == .set) {
                    const set_id = (try ac.cs.buildConstSet(csv.set, null)) orelse return error.VmBailout;
                    const cs_info = ac.cs.const_sets.items[set_id];
                    if (cs_info.is_scalar) {
                        const excl_e = try compileExprToPool(ac.cs, set_n.data.binop.r.data.set_enum[0], cs_info.elem_td, locals, false, ac.init_mode, ac.init_mode, assigned, ac.next_act_reg);
                        return .{ .kind = .setminus_one, .expr = excl_e, .set_id = set_id, .elem_td = cs_info.elem_td };
                    }
                }
            }
        }
        // 4. Constant finite set (including small function sets `[D -> R]` and record sets in Init)
        if (set_n.data == .func_set) {
            if (hint_td) |ht| if (ht.tag == .dom_fn) {
                if (try ac.buildFuncSetConstSet(set_n.data.func_set.dom, set_n.data.func_set.rng, ht)) |set_id| {
                    return .{ .kind = .const_set, .expr = 0, .set_id = set_id, .elem_td = ht };
                }
            };
        }
        if (set_n.data == .record_set) {
            if (hint_td) |ht| if (ht.tag == .rec) {
                if (try ac.buildRecSetConstSet(set_n.data.record_set, ht)) |set_id| {
                    return .{ .kind = .const_set, .expr = 0, .set_id = set_id, .elem_td = ht };
                }
            };
        }
        if (evalConstExpr(ac.cs.a, ac.cs.p, set_n)) |csv| {
            if (csv == .set) {
                const use_hint: ?*const TypeDesc = if (hint_td) |ht| (if (ht.tag == .int or ht.tag == .enum_str or ht.tag == .boolean or ht.tag == .str_atom) ht else null) else null;
                const set_id = (try ac.cs.buildConstSet(csv.set, use_hint)) orelse return error.VmBailout;
                const cs_info = ac.cs.const_sets.items[set_id];
                return .{ .kind = .const_set, .expr = 0, .set_id = set_id, .elem_td = cs_info.elem_td };
            }
        }
        return error.VmBailout;
    }

    fn buildFuncSetConstSet(ac: *ActCompiler, dom_n: *Node, rng_n: *Node, df_td: *const TypeDesc) Error!?u32 {
        const df = df_td.tag.dom_fn;
        const d = &ac.cs.doms.items[df.dom];
        const dv = evalConstExpr(ac.cs.a, ac.cs.p, dom_n) orelse return null;
        if (dv != .set or dv.set.len != d.vals.len) return null;
        for (dv.set, d.vals) |x, y| if (!V.eql(x, y)) return null;
        const rv = evalConstExpr(ac.cs.a, ac.cs.p, rng_n) orelse return null;
        if (rv != .set or rv.set.len == 0) return null;
        // Guard Cartesian product size.
        var total: usize = 1;
        for (0..df.dom_len) |_| {
            total = std.math.mul(usize, total, rv.set.len) catch return null;
            if (total > 4096) return null;
        }
        const rng_bytes = try ac.cs.a.alloc(u8, rv.set.len * df.elem.size);
        for (rv.set, 0..) |ev, i| {
            if (!encodeValue(df.elem, ac.cs.doms.items, ev, rng_bytes[i * df.elem.size ..][0..df.elem.size])) return null;
        }
        const off: u32 = @intCast(ac.cs.const_pool.items.len);
        const fn_buf = try ac.cs.a.alloc(u8, df_td.size);
        var idxs = try ac.cs.a.alloc(usize, df.dom_len);
        @memset(idxs, 0);
        for (0..total) |_| {
            for (0..df.dom_len) |di| {
                const src = rng_bytes[idxs[di] * df.elem.size ..][0..df.elem.size];
                @memcpy(fn_buf[di * df.elem.size ..][0..df.elem.size], src);
            }
            try ac.cs.const_pool.appendSlice(ac.cs.a, fn_buf);
            var k = df.dom_len;
            while (k > 0) {
                k -= 1;
                idxs[k] += 1;
                if (idxs[k] < rv.set.len) break;
                idxs[k] = 0;
            }
        }
        const id: u32 = @intCast(ac.cs.const_sets.items.len);
        try ac.cs.const_sets.append(ac.cs.a, .{
            .elem_td = df_td,
            .count = @intCast(total),
            .offset = off,
            .elem_stride = df_td.size,
            .is_scalar = false,
        });
        return id;
    }

    fn buildRecSetConstSet(ac: *ActCompiler, fs: []const ast.Field, rec_td: *const TypeDesc) Error!?u32 {
        const rc = rec_td.tag.rec;
        if (rc.is_variant or fs.len != rc.fields.len) return null;
        var total: usize = 1;
        const field_vals = try ac.cs.a.alloc([]const Value, fs.len);
        const field_fds = try ac.cs.a.alloc(RecFieldDesc, fs.len);
        for (fs, 0..) |f, i| {
            const fd = rec_td.fieldById(f.id) orelse return null;
            const sv = evalConstExpr(ac.cs.a, ac.cs.p, f.e) orelse return null;
            if (sv != .set or sv.set.len == 0) return null;
            total = std.math.mul(usize, total, sv.set.len) catch return null;
            if (total > 4096) return null;
            field_vals[i] = sv.set;
            field_fds[i] = fd;
        }
        const off: u32 = @intCast(ac.cs.const_pool.items.len);
        const rec_buf = try ac.cs.a.alloc(u8, rec_td.size);
        var idxs = try ac.cs.a.alloc(usize, fs.len);
        @memset(idxs, 0);
        for (0..total) |_| {
            @memset(rec_buf, 0);
            for (field_fds, field_vals, idxs) |fd, fvs, fi| {
                if (!encodeValue(fd.td, ac.cs.doms.items, fvs[fi], rec_buf[fd.offset..][0..fd.td.size])) return null;
            }
            try ac.cs.const_pool.appendSlice(ac.cs.a, rec_buf);
            var k = fs.len;
            while (k > 0) {
                k -= 1;
                idxs[k] += 1;
                if (idxs[k] < field_vals[k].len) break;
                idxs[k] = 0;
            }
        }
        const id: u32 = @intCast(ac.cs.const_sets.items.len);
        try ac.cs.const_sets.append(ac.cs.a, .{
            .elem_td = rec_td,
            .count = @intCast(total),
            .offset = off,
            .elem_stride = rec_td.size,
            .is_scalar = false,
        });
        return id;
    }

    fn makeUnchangedNode(ac: *ActCompiler, mask: u64) Error!u32 {
        if (mask != 0) {
            const first_vi: usize = @ctz(mask);
            const last_vi: usize = 63 - @clz(mask);
            const vars = ac.cs.vars;
            const off_lo = vars[first_vi].offset;
            const off_hi = vars[last_vi].offset + vars[last_vi].size;
            var total_sz: u32 = 0;
            var rem = mask;
            while (rem != 0) : (rem &= rem - 1) total_sz += vars[@ctz(rem)].size;
            if (total_sz == off_hi - off_lo and off_hi <= std.math.maxInt(u16)) {
                return ac.pushNode(.{ .unchanged_span = .{ .mask = mask, .offset = @intCast(off_lo), .len = @intCast(total_sz) } });
            }
        }
        return ac.pushNode(.{ .unchanged = mask });
    }

    fn resolveScalarLocal(ac: *const ActCompiler, n: *Node, locals: []const LocalBind) ?struct { reg: u8, td: *const TypeDesc } {
        _ = ac;
        if (n.data != .ident or n.data.ident.ref != .local) return null;
        const db = n.data.ident.ref.local;
        if (db >= locals.len) return null;
        const lb = locals[locals.len - 1 - db];
        if (lb.op_def != null or lb.is_expr_alias or !lb.td.isScalar()) return null;
        return .{ .reg = lb.reg, .td = lb.td };
    }

    fn encodeScalarImm(cs: *CompilerState, td: *const TypeDesc, n: *Node) ?u64 {
        const cv = evalConstExpr(cs.a, cs.p, n) orelse return null;
        var buf: [8]u8 = @splat(0);
        if (!encodeValue(td, cs.doms.items, cv, buf[0..td.size])) return null;
        return td.readScalar(&buf);
    }

    fn tryFuseGuard(ac: *ActCompiler, n: *Node, locals: []const LocalBind) Error!?u32 {
        if (ac.init_mode) return null;
        // `~active[i]`
        if (n.data == .unop and n.data.unop.op == .lnot and n.data.unop.e.data == .apply and n.data.unop.e.data.apply.args.len == 1) {
            const ap = n.data.unop.e.data.apply;
            if (ap.f.data == .ident and ap.f.data.ident.ref == .variable) {
                const vi = ap.f.data.ident.ref.variable;
                const vinfo = ac.cs.vars[vi];
                if (vinfo.td.tag == .dom_fn and vinfo.td.tag.dom_fn.elem.tag == .boolean) {
                    if (ac.resolveScalarLocal(ap.args[0], locals)) |kl| {
                        return try ac.pushNode(.{ .guard_df_u8_eq_imm = .{
                            .df_off = @intCast(vinfo.offset),
                            .key_reg = kl.reg,
                            .dom = @intCast(vinfo.td.tag.dom_fn.dom),
                            .eq = true,
                            .imm = 0,
                        } });
                    }
                }
            }
        }
        // `active[i]`
        if (n.data == .apply and n.data.apply.args.len == 1 and n.data.apply.f.data == .ident and n.data.apply.f.data.ident.ref == .variable) {
            const vi = n.data.apply.f.data.ident.ref.variable;
            const vinfo = ac.cs.vars[vi];
            if (vinfo.td.tag == .dom_fn and vinfo.td.tag.dom_fn.elem.tag == .boolean) {
                if (ac.resolveScalarLocal(n.data.apply.args[0], locals)) |kl| {
                    return try ac.pushNode(.{ .guard_df_u8_eq_imm = .{
                        .df_off = @intCast(vinfo.offset),
                        .key_reg = kl.reg,
                        .dom = @intCast(vinfo.td.tag.dom_fn.dom),
                        .eq = true,
                        .imm = 1,
                    } });
                }
            }
        }
        if (n.data != .binop) return null;
        const b = n.data.binop;
        // `p \in crit` / `p \notin crit`
        if ((b.op == .in or b.op == .notin) and b.r.data == .ident and b.r.data.ident.ref == .variable) {
            const vi = b.r.data.ident.ref.variable;
            const vinfo = ac.cs.vars[vi];
            if (vinfo.td.tag == .bitset) {
                if (ac.resolveScalarLocal(b.l, locals)) |kl| {
                    return try ac.pushNode(.{ .guard_bs_has_reg = .{
                        .bs_off = @intCast(vinfo.offset),
                        .width = vinfo.td.tag.bitset.width,
                        .key_reg = kl.reg,
                        .dom = @intCast(vinfo.td.tag.bitset.dom),
                        .negate = (b.op == .notin),
                    } });
                }
            }
        }
        const cmp: CmpOp = switch (b.op) {
            .eq => .eq,
            .neq => .neq,
            .lt => .lt,
            .le => .le,
            .gt => .gt,
            .ge => .ge,
            else => return null,
        };
        // `v <op> imm` (int, enum_str, bool, str_atom)
        if (b.l.data == .ident and b.l.data.ident.ref == .variable) {
            const vi = b.l.data.ident.ref.variable;
            const vinfo = ac.cs.vars[vi];
            if (vinfo.td.tag == .int) {
                if (evalConstExpr(ac.cs.a, ac.cs.p, b.r)) |cv| if (cv == .int) {
                    return try ac.pushNode(.{ .guard_var_cmp_imm = .{
                        .offset = @intCast(vinfo.offset),
                        .kind = @backingInt(vinfo.td.tag.int),
                        .cmp = cmp,
                        .imm = cv.int,
                    } });
                };
            } else if ((cmp == .eq or cmp == .neq) and (vinfo.td.tag == .enum_str or vinfo.td.tag == .boolean or vinfo.td.tag == .str_atom)) {
                if (encodeScalarImm(ac.cs, vinfo.td, b.r)) |imm| {
                    const kind: u8 = if (vinfo.td.tag == .str_atom) 10 else 11; // 10=u32, 11=u8
                    return try ac.pushNode(.{ .guard_var_cmp_imm = .{
                        .offset = @intCast(vinfo.offset),
                        .kind = kind,
                        .cmp = cmp,
                        .imm = @bitCast(imm),
                    } });
                }
            }
        }
        // `r.f <op> imm` (e.g. `token.pos = 0`, `token.color = "black"`)
        if (b.l.data == .dot and b.l.data.dot.e.data == .ident and b.l.data.dot.e.data.ident.ref == .variable) {
            const vi = b.l.data.dot.e.data.ident.ref.variable;
            const vinfo = ac.cs.vars[vi];
            if (vinfo.td.tag == .rec and !vinfo.td.tag.rec.is_variant) {
                if (vinfo.td.fieldById(b.l.data.dot.id)) |fd| {
                    if (fd.td.tag == .int) {
                        if (evalConstExpr(ac.cs.a, ac.cs.p, b.r)) |cv| if (cv == .int) {
                            return try ac.pushNode(.{ .guard_var_cmp_imm = .{
                                .offset = @intCast(vinfo.offset + fd.offset),
                                .kind = @backingInt(fd.td.tag.int),
                                .cmp = cmp,
                                .imm = cv.int,
                            } });
                        };
                    } else if ((cmp == .eq or cmp == .neq) and (fd.td.tag == .enum_str or fd.td.tag == .boolean or fd.td.tag == .str_atom)) {
                        if (encodeScalarImm(ac.cs, fd.td, b.r)) |imm| {
                            const kind: u8 = if (fd.td.tag == .str_atom) 10 else 11;
                            return try ac.pushNode(.{ .guard_var_cmp_imm = .{
                                .offset = @intCast(vinfo.offset + fd.offset),
                                .kind = kind,
                                .cmp = cmp,
                                .imm = @bitCast(imm),
                            } });
                        }
                    }
                }
            }
        }
        // `df[key] = imm` / `df[key] # imm` / `pending[i] > 0`
        if (b.l.data == .apply and b.l.data.apply.args.len == 1 and b.l.data.apply.f.data == .ident and b.l.data.apply.f.data.ident.ref == .variable) {
            const vi = b.l.data.apply.f.data.ident.ref.variable;
            const vinfo = ac.cs.vars[vi];
            if (vinfo.td.tag == .dom_fn) {
                const df = vinfo.td.tag.dom_fn;
                if (ac.resolveScalarLocal(b.l.data.apply.args[0], locals)) |kl| {
                    if (df.elem.size == 1 and (cmp == .eq or cmp == .neq) and (df.elem.tag == .enum_str or df.elem.tag == .boolean or df.elem.tag == .int)) {
                        if (encodeScalarImm(ac.cs, df.elem, b.r)) |imm| {
                            return try ac.pushNode(.{ .guard_df_u8_eq_imm = .{
                                .df_off = @intCast(vinfo.offset),
                                .key_reg = kl.reg,
                                .dom = @intCast(df.dom),
                                .eq = (cmp == .eq),
                                .imm = @truncate(imm),
                            } });
                        }
                    }
                    if (cmp == .gt and df.elem.size == 1 and df.elem.tag == .int) {
                        if (evalConstExpr(ac.cs.a, ac.cs.p, b.r)) |cv| if (cv == .int and cv.int == 0) {
                            return try ac.pushNode(.{ .guard_df_u8_gt_zero = .{
                                .df_off = @intCast(vinfo.offset),
                                .key_reg = kl.reg,
                                .dom = @intCast(df.dom),
                                .is_signed = (df.elem.tag.int == .i8),
                            } });
                        };
                    }
                }
            }
        }
        return null;
    }

    fn tryFuseAssign(ac: *ActCompiler, vi: u32, rhs: *Node, locals: []const LocalBind) Error!?u32 {
        if (ac.init_mode) return null;
        const vinfo = ac.cs.vars[vi];
        // 1. `v' = const` (scalar)
        if (vinfo.td.isScalar()) {
            if (encodeScalarImm(ac.cs, vinfo.td, rhs)) |imm| {
                return try ac.pushNode(.{ .assign_var_imm = .{
                    .vi = @intCast(vi),
                    .offset = @intCast(vinfo.offset),
                    .width = @intCast(vinfo.size),
                    .imm = imm,
                } });
            }
        }
        // 2. `v' = v + K` / `v' = v - K`
        if (vinfo.td.tag == .int and rhs.data == .binop and (rhs.data.binop.op == .plus or rhs.data.binop.op == .minus)) {
            const bl = rhs.data.binop.l;
            const br = rhs.data.binop.r;
            if (bl.data == .ident and bl.data.ident.ref == .variable and bl.data.ident.ref.variable == vi) {
                if (evalConstExpr(ac.cs.a, ac.cs.p, br)) |cv| if (cv == .int) {
                    const delta = if (rhs.data.binop.op == .plus) cv.int else -%cv.int;
                    return try ac.pushNode(.{ .assign_var_add_imm = .{
                        .vi = @intCast(vi),
                        .offset = @intCast(vinfo.offset),
                        .kind = vinfo.td.tag.int,
                        .delta = delta,
                    } });
                };
            }
        }
        // 3. `bs' = bs \cup {key}` / `bs' = bs \ {key}`
        if (vinfo.td.tag == .bitset and rhs.data == .binop and (rhs.data.binop.op == .cup or rhs.data.binop.op == .setminus)) {
            const bl = rhs.data.binop.l;
            const br = rhs.data.binop.r;
            if (bl.data == .ident and bl.data.ident.ref == .variable and bl.data.ident.ref.variable == vi and br.data == .set_enum and br.data.set_enum.len == 1) {
                if (ac.resolveScalarLocal(br.data.set_enum[0], locals)) |kl| {
                    return try ac.pushNode(.{ .assign_bs_toggle_reg = .{
                        .vi = @intCast(vi),
                        .bs_off = @intCast(vinfo.offset),
                        .width = vinfo.td.tag.bitset.width,
                        .key_reg = kl.reg,
                        .dom = @intCast(vinfo.td.tag.bitset.dom),
                        .add = (rhs.data.binop.op == .cup),
                    } });
                }
            }
        }
        // 4. `df' = [df EXCEPT ![key] = imm]` (1-byte elem) or `[df EXCEPT ![key] = @ + K]` (int elem)
        if (vinfo.td.tag == .dom_fn and rhs.data == .except and rhs.data.except.updates.len == 1) {
            const ex = rhs.data.except;
            if (ex.f.data == .ident and ex.f.data.ident.ref == .variable and ex.f.data.ident.ref.variable == vi) {
                const upd = ex.updates[0];
                if (upd.path.len == 1 and upd.path[0] == .index and upd.path[0].index.len == 1) {
                    const df = vinfo.td.tag.dom_fn;
                    if (ac.resolveScalarLocal(upd.path[0].index[0], locals)) |kl| {
                        if (df.elem.size == 1 and (df.elem.tag == .enum_str or df.elem.tag == .boolean)) {
                            if (encodeScalarImm(ac.cs, df.elem, upd.val)) |imm| {
                                return try ac.pushNode(.{ .assign_df_u8_except = .{
                                    .vi = @intCast(vi),
                                    .df_off = @intCast(vinfo.offset),
                                    .df_sz = @intCast(vinfo.size),
                                    .key_reg = kl.reg,
                                    .dom = @intCast(df.dom),
                                    .val = @truncate(imm),
                                } });
                            }
                        }
                        if (df.elem.tag == .int and upd.val.data == .binop and (upd.val.data.binop.op == .plus or upd.val.data.binop.op == .minus)) {
                            const ul = upd.val.data.binop.l;
                            const ur = upd.val.data.binop.r;
                            if (ul.data == .at) {
                                if (evalConstExpr(ac.cs.a, ac.cs.p, ur)) |cv| if (cv == .int) {
                                    const delta = if (upd.val.data.binop.op == .plus) cv.int else -%cv.int;
                                    return try ac.pushNode(.{ .assign_df_int_add = .{
                                        .vi = @intCast(vi),
                                        .df_off = @intCast(vinfo.offset),
                                        .df_sz = @intCast(vinfo.size),
                                        .key_reg = kl.reg,
                                        .dom = @intCast(df.dom),
                                        .kind = df.elem.tag.int,
                                        .delta = delta,
                                    } });
                                };
                            }
                        }
                    }
                }
            }
        }
        return null;
    }

    fn compile(ac: *ActCompiler, n: *Node, locals: []const LocalBind, assigned: *u64, track_label: bool) Error!u32 {
        switch (n.data) {
            .conj => |xs| {
                var children: std.ArrayList(u32) = .empty;
                for (xs) |x| {
                    const cid = try ac.compile(x, locals, assigned, track_label);
                    switch (ac.cs.act_nodes.items[cid]) {
                        .seq => |sq| try children.appendSlice(ac.cs.a, ac.cs.act_children.items[sq.start..][0..sq.len]),
                        .noop => {},
                        else => try children.append(ac.cs.a, cid),
                    }
                }
                if (children.items.len == 0) return ac.pushNode(.noop);
                if (children.items.len == 1) return children.items[0];
                const start: u32 = @intCast(ac.cs.act_children.items.len);
                try ac.cs.act_children.appendSlice(ac.cs.a, children.items);
                return ac.pushNode(.{ .seq = .{ .start = start, .len = @intCast(children.items.len) } });
            },
            .disj => |xs| {
                var children: std.ArrayList(u32) = .empty;
                var union_assigned = assigned.*;
                for (xs, 0..) |x, i| {
                    var br_assigned = assigned.*;
                    const cid = try ac.compile(x, locals, &br_assigned, track_label);
                    try children.append(ac.cs.a, cid);
                    if (i == 0) union_assigned = br_assigned else union_assigned &= br_assigned;
                }
                assigned.* = union_assigned;
                const start: u32 = @intCast(ac.cs.act_children.items.len);
                try ac.cs.act_children.appendSlice(ac.cs.a, children.items);
                return ac.pushNode(.{ .branch = .{ .start = start, .len = @intCast(children.items.len) } });
            },
            .exists => |q| {
                if (q.binds.len == 0) return ac.compile(q.body, locals, assigned, track_label);
                const flat = try ExprCompiler.expandBinds(ac.cs.a, q.binds);
                return ac.compileExistsBinds(flat, 0, q.body, locals, assigned, track_label);
            },
            .if_ => |x| {
                const cond = try compileExprToPool(ac.cs, x.c, ac.cs.td_bool, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                var t_as = assigned.*;
                var e_as = assigned.*;
                const then_n = try ac.compile(x.t, locals, &t_as, false);
                const else_n = try ac.compile(x.e, locals, &e_as, false);
                assigned.* = t_as & e_as;
                return ac.pushNode(.{ .if_else = .{ .cond = cond, .then_n = then_n, .else_n = else_n } });
            },
            .let => |l| {
                var cur_locals = locals;
                const cur_reg = ac.next_act_reg;
                defer ac.next_act_reg = cur_reg;
                var wrapper_defs: std.ArrayList(struct { reg: u8, expr: u32 }) = .empty;
                for (l.defs) |d| {
                    if (d.params.len > 0 or d.fn_binds != null) {
                        const nl = try ac.cs.a.alloc(LocalBind, cur_locals.len + 1);
                        @memcpy(nl[0..cur_locals.len], cur_locals);
                        nl[cur_locals.len] = .{ .reg = 0, .td = ac.cs.td_bool, .op_def = d, .op_env_len = cur_locals.len + 1 };
                        cur_locals = nl;
                    } else {
                        // eval.zig pushes `d.name` before resolving `d.body` (self slot at db=0).
                        const self_idx = cur_locals.len;
                        const nl = try ac.cs.a.alloc(LocalBind, self_idx + 1);
                        @memcpy(nl[0..self_idx], cur_locals);
                        nl[self_idx] = .{ .reg = 0, .td = ac.cs.td_bool, .is_expr_alias = true };
                        cur_locals = nl;
                        const eid = try compileExprToPool(ac.cs, d.body, null, cur_locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                        const r = try ac.allocActReg();
                        try wrapper_defs.append(ac.cs.a, .{ .reg = r, .expr = eid });
                        nl[self_idx] = .{
                            .reg = r,
                            .td = ac.cs.exprs.items[eid].ret_td,
                            .let_def = if (!d.constant_level) d else null,
                            .let_env_len = self_idx + 1,
                        };
                    }
                }
                var body = try ac.compile(l.body, cur_locals, assigned, false);
                var i = wrapper_defs.items.len;
                while (i > 0) {
                    i -= 1;
                    body = try ac.pushNode(.{ .let_bind = .{ .reg = wrapper_defs.items[i].reg, .expr = wrapper_defs.items[i].expr, .body = body } });
                }
                return body;
            },
            .ident => |id| {
                if (id.ref == .op and id.ref.op.params.len == 0 and id.ref.op.fn_binds == null) {
                    if (ac.inline_depth >= max_inline_depth) return error.VmBailout;
                    const def = id.ref.op;
                    ac.inline_depth += 1;
                    defer ac.inline_depth -= 1;
                    const body = try ac.compile(def.body, locals, assigned, def == ac.cov_root);
                    if (track_label and def.cov_id != 0 and def != ac.cov_root) {
                        return ac.pushNode(.{ .label = .{ .cov_id = def.cov_id, .body = body } });
                    }
                    return body;
                }
                const gid = try compileExprToPool(ac.cs, n, ac.cs.td_bool, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                return ac.pushNode(.{ .guard = gid });
            },
            .app => |ap| {
                if (ap.ref == .op and !ap.ref.op.higherOrder() and ap.ref.op.fn_binds == null and ap.args.len == ap.ref.op.params.len) {
                    const def = ap.ref.op;
                    if (ac.inline_depth >= max_inline_depth) return error.VmBailout;
                    // Only inline as an action if it contains assignments/disjunctions/exists; otherwise compile as fast guard expr!
                    if (nodeMayAssignOrBranch(def.body, 0)) {
                        ac.inline_depth += 1;
                        defer ac.inline_depth -= 1;
                        const saved_reg = ac.next_act_reg;
                        defer ac.next_act_reg = saved_reg;
                        var cur_locals = locals;
                        var binds: std.ArrayList(struct { reg: u8, expr: u32 }) = .empty;
                        for (ap.args) |an| {
                            const eid = try compileExprToPool(ac.cs, an, null, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                            const r = try ac.allocActReg();
                            try binds.append(ac.cs.a, .{ .reg = r, .expr = eid });
                            const nl = try ac.cs.a.alloc(LocalBind, cur_locals.len + 1);
                            @memcpy(nl[0..cur_locals.len], cur_locals);
                            nl[cur_locals.len] = .{ .reg = r, .td = ac.cs.exprs.items[eid].ret_td };
                            cur_locals = nl;
                        }
                        var body = try ac.compile(def.body, cur_locals, assigned, false);
                        var i = binds.items.len;
                        while (i > 0) {
                            i -= 1;
                            body = try ac.pushNode(.{ .let_bind = .{ .reg = binds.items[i].reg, .expr = binds.items[i].expr, .body = body } });
                        }
                        if (track_label and def.cov_id != 0 and def != ac.cov_root) {
                            return ac.pushNode(.{ .label = .{ .cov_id = def.cov_id, .body = body } });
                        }
                        return body;
                    }
                }
                const gid = try compileExprToPool(ac.cs, n, ac.cs.td_bool, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                return ac.pushNode(.{ .guard = gid });
            },
            .unop => |u| {
                if (u.op == .unchanged and !ac.init_mode) {
                    if (n.aux) |aux_ptr| {
                        const vis: *const []const u32 = @ptrCast(@alignCast(aux_ptr));
                        var mask: u64 = 0;
                        for (vis.*) |vi| {
                            if (vi >= max_vars) return error.VmBailout;
                            mask |= @as(u64, 1) << @intCast(vi);
                        }
                        assigned.* |= mask;
                        return ac.makeUnchangedNode(mask);
                    }
                    if (u.e.data == .ident and u.e.data.ident.ref == .variable) {
                        const vi = u.e.data.ident.ref.variable;
                        const mask: u64 = @as(u64, 1) << @intCast(vi);
                        assigned.* |= mask;
                        return ac.makeUnchangedNode(mask);
                    }
                    if (u.e.data == .tuple) {
                        var mask: u64 = 0;
                        for (u.e.data.tuple) |item| {
                            if (item.data == .ident and item.data.ident.ref == .variable) {
                                mask |= @as(u64, 1) << @intCast(item.data.ident.ref.variable);
                            } else return error.VmBailout;
                        }
                        assigned.* |= mask;
                        return ac.makeUnchangedNode(mask);
                    }
                    return error.VmBailout;
                }
                if (try ac.tryFuseGuard(n, locals)) |fg| return fg;
                const gid = try compileExprToPool(ac.cs, n, ac.cs.td_bool, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                return ac.pushNode(.{ .guard = gid });
            },
            .binop => |b| {
                // `x' = e` (or `x = e` in Init)
                if (b.op == .eq) {
                    if (ac.targetVar(b.l)) |vi| {
                        const bit: u64 = @as(u64, 1) << @intCast(vi);
                        if ((assigned.* & bit) == 0) {
                            if (try ac.tryFuseAssign(vi, b.r, locals)) |fa| {
                                assigned.* |= bit;
                                return fa;
                            }
                            const vinfo = ac.cs.vars[vi];
                            const eid = try compileExprToPool(ac.cs, b.r, vinfo.td, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                            assigned.* |= bit;
                            return ac.pushNode(.{ .assign_var = .{ .vi = @intCast(vi), .expr = eid } });
                        }
                        // Already assigned -> emit equality guard (or assign_var which checks eq at runtime!)
                        const vinfo = ac.cs.vars[vi];
                        const eid = try compileExprToPool(ac.cs, b.r, vinfo.td, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                        return ac.pushNode(.{ .assign_var = .{ .vi = @intCast(vi), .expr = eid } });
                    }
                }
                // `x' \in S` (or `x \in S` in Init)
                if (b.op == .in) {
                    if (ac.targetVar(b.l)) |vi| {
                        const bit: u64 = @as(u64, 1) << @intCast(vi);
                        if ((assigned.* & bit) == 0) {
                            const vinfo = ac.cs.vars[vi];
                            const iter = try ac.compileIter(b.r, locals, assigned.*, vinfo.td);
                            assigned.* |= bit;
                            return ac.pushNode(.{ .choose_var = .{ .vi = @intCast(vi), .iter = iter } });
                        }
                    }
                }
                if (try ac.tryFuseGuard(n, locals)) |fg| return fg;
                const gid = try compileExprToPool(ac.cs, n, ac.cs.td_bool, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                return ac.pushNode(.{ .guard = gid });
            },
            .apply => |ap| {
                _ = ap;
                if (try ac.tryFuseGuard(n, locals)) |fg| return fg;
                const gid = try compileExprToPool(ac.cs, n, ac.cs.td_bool, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                return ac.pushNode(.{ .guard = gid });
            },
            else => {
                const gid = try compileExprToPool(ac.cs, n, ac.cs.td_bool, locals, false, ac.init_mode, ac.init_mode, assigned.*, ac.next_act_reg);
                return ac.pushNode(.{ .guard = gid });
            },
        }
    }

    fn compileExistsBinds(ac: *ActCompiler, binds: []const ast.Bind, bi: usize, body: *Node, locals: []const LocalBind, assigned: *u64, track_label: bool) Error!u32 {
        if (bi >= binds.len) return ac.compile(body, locals, assigned, track_label);
        const bind = binds[bi];
        if (bind.pattern != null or bind.names.len != 1) return error.VmBailout;
        const saved_reg = ac.next_act_reg;
        defer ac.next_act_reg = saved_reg;
        const iter = try ac.compileIter(bind.set, locals, assigned.*, null);
        const r = try ac.allocActReg();
        const nl = try ac.cs.a.alloc(LocalBind, locals.len + 1);
        @memcpy(nl[0..locals.len], locals);
        nl[locals.len] = .{ .reg = r, .td = iter.elem_td };
        const sub = try ac.compileExistsBinds(binds, bi + 1, body, nl, assigned, track_label);
        return ac.pushNode(.{ .exists = .{ .reg = r, .iter = iter, .body = sub } });
    }

    fn targetVar(ac: *const ActCompiler, lhs: *Node) ?u32 {
        if (ac.init_mode) {
            if (lhs.data == .ident and lhs.data.ident.ref == .variable) return lhs.data.ident.ref.variable;
            return null;
        }
        if (lhs.data == .prime and lhs.data.prime.data == .ident and lhs.data.prime.data.ident.ref == .variable) {
            return lhs.data.prime.data.ident.ref.variable;
        }
        return null;
    }
};

fn nodeMayAssignOrBranch(n: *Node, depth: u32) bool {
    if (depth > 16) return true;
    return switch (n.data) {
        .prime, .disj, .exists => true,
        .unop => |u| u.op == .unchanged or nodeMayAssignOrBranch(u.e, depth + 1),
        .conj => |xs| blk: {
            for (xs) |x| if (nodeMayAssignOrBranch(x, depth + 1)) break :blk true;
            break :blk false;
        },
        .if_ => |x| nodeMayAssignOrBranch(x.c, depth + 1) or nodeMayAssignOrBranch(x.t, depth + 1) or nodeMayAssignOrBranch(x.e, depth + 1),
        .let => |l| nodeMayAssignOrBranch(l.body, depth + 1),
        .ident => |id| id.ref == .op and id.ref.op.params.len == 0 and nodeMayAssignOrBranch(id.ref.op.body, depth + 1),
        .app => |ap| ap.ref == .op and nodeMayAssignOrBranch(ap.ref.op.body, depth + 1),
        .binop => |b| nodeMayAssignOrBranch(b.l, depth + 1) or nodeMayAssignOrBranch(b.r, depth + 1),
        else => false,
    };
}

// ============================================================ Public Compile

fn compileFastConstraints(cs: *CompilerState, p: *const E.Program) Error!?[]const FastConstraint {
    if (p.constraints.len == 0) return &.{};
    var out: std.ArrayList(FastConstraint) = .empty;
    for (p.constraints) |cn| {
        if (!try collectFastConstraints(cs, cn, &out)) return null;
    }
    return try out.toOwnedSlice(cs.a);
}

fn collectFastConstraints(cs: *CompilerState, n0: *Node, out: *std.ArrayList(FastConstraint)) Error!bool {
    const n = unwrapOp(n0, 0);
    if (n.data == .conj) {
        for (n.data.conj) |x| if (!try collectFastConstraints(cs, x, out)) return false;
        return true;
    }
    if (n.data == .forall) {
        const q = n.data.forall;
        if (q.binds.len != 1 or q.binds[0].pattern != null or q.binds[0].names.len != 1) return false;
        const dv = evalConstExpr(cs.a, cs.p, q.binds[0].set) orelse return false;
        if (dv != .set or dv.set.len == 0) return false;
        return collectFastForallBody(cs, q.body, dv.set, out);
    }
    return collectFastScalar(cs, n, out);
}

fn collectFastForallBody(cs: *CompilerState, n: *Node, dom_vals: []const Value, out: *std.ArrayList(FastConstraint)) Error!bool {
    if (n.data == .conj) {
        for (n.data.conj) |x| if (!try collectFastForallBody(cs, x, dom_vals, out)) return false;
        return true;
    }
    if (n.data != .binop) return false;
    const b = n.data.binop;
    const cmp: CmpOp = switch (b.op) {
        .eq => .eq,
        .neq => .neq,
        .lt => .lt,
        .le => .le,
        .gt => .gt,
        .ge => .ge,
        else => return false,
    };
    if (b.l.data != .apply or b.l.data.apply.args.len != 1) return false;
    const ap = b.l.data.apply;
    if (ap.f.data != .ident or ap.f.data.ident.ref != .variable) return false;
    if (ap.args[0].data != .ident or ap.args[0].data.ident.ref != .local or ap.args[0].data.ident.ref.local != 0) return false;
    const vi = ap.f.data.ident.ref.variable;
    const vinfo = cs.vars[vi];
    if (vinfo.td.tag != .dom_fn) return false;
    const df = vinfo.td.tag.dom_fn;
    if (df.elem.tag != .int) return false;
    const d = &cs.doms.items[df.dom];
    if (d.vals.len != dom_vals.len) return false;
    for (d.vals, dom_vals) |x, y| if (!V.eql(x, y)) return false;
    const cv = evalConstExpr(cs.a, cs.p, b.r) orelse return false;
    if (cv != .int) return false;
    try out.append(cs.a, .{ .df_all_cmp = .{
        .df_off = @intCast(vinfo.offset),
        .dom_len = @intCast(df.dom_len),
        .kind = df.elem.tag.int,
        .cmp = cmp,
        .imm = cv.int,
    } });
    return true;
}

fn collectFastScalar(cs: *CompilerState, n: *Node, out: *std.ArrayList(FastConstraint)) Error!bool {
    if (n.data != .binop) return false;
    const b = n.data.binop;
    const cmp: CmpOp = switch (b.op) {
        .eq => .eq,
        .neq => .neq,
        .lt => .lt,
        .le => .le,
        .gt => .gt,
        .ge => .ge,
        else => return false,
    };
    const cv = evalConstExpr(cs.a, cs.p, b.r) orelse return false;
    if (cv != .int) return false;
    if (b.l.data == .ident and b.l.data.ident.ref == .variable) {
        const vinfo = cs.vars[b.l.data.ident.ref.variable];
        if (vinfo.td.tag != .int) return false;
        try out.append(cs.a, .{ .var_cmp = .{ .offset = @intCast(vinfo.offset), .kind = vinfo.td.tag.int, .cmp = cmp, .imm = cv.int } });
        return true;
    }
    if (b.l.data == .dot and b.l.data.dot.e.data == .ident and b.l.data.dot.e.data.ident.ref == .variable) {
        const vinfo = cs.vars[b.l.data.dot.e.data.ident.ref.variable];
        if (vinfo.td.tag != .rec or vinfo.td.tag.rec.is_variant) return false;
        const fd = vinfo.td.fieldById(b.l.data.dot.id) orelse return false;
        if (fd.td.tag != .int) return false;
        try out.append(cs.a, .{ .var_cmp = .{ .offset = @intCast(vinfo.offset + fd.offset), .kind = fd.td.tag.int, .cmp = cmp, .imm = cv.int } });
        return true;
    }
    return false;
}

pub fn compile(backing: std.mem.Allocator, p: *const E.Program) ?*CompiledProgram {
    const nvars = p.m.variables.len;
    if (nvars == 0 or nvars > max_vars) return null;
    if (p.view != null or !p.sym.isEmpty() or p.dead_rules.len > 0 or p.por != null) return null;

    var arena = std.heap.ArenaAllocator.init(backing);
    errdefer arena.deinit();
    const a = arena.allocator();

    // Run shared layout inference in a scratch arena so peak RAM never retains
    // temporary compiler AST/type-inference tables after `CompiledProgram` builds.
    var layout_arena = std.heap.ArenaAllocator.init(backing);
    defer layout_arena.deinit();
    const la = layout_arena.allocator();
    const plan_opt = C.inferLayout(la, @constCast(p)) catch return null;
    const plan = plan_opt orelse return null;

    var cs = CompilerState{
        .a = a,
        .p = p,
        .plan = plan,
        .td_bool = a.create(TypeDesc) catch return null,
        .td_i64 = a.create(TypeDesc) catch return null,
        .td_str = a.create(TypeDesc) catch return null,
        .td_model = a.create(TypeDesc) catch return null,
    };
    @constCast(cs.td_bool).* = .{ .tag = .boolean, .size = 1 };
    @constCast(cs.td_i64).* = .{ .tag = .{ .int = .i64 }, .size = 8 };
    @constCast(cs.td_str).* = .{ .tag = .{ .str_atom = false }, .size = 4 };
    @constCast(cs.td_model).* = .{ .tag = .{ .str_atom = true }, .size = 4 };

    // Copy domains from plan.doms (deep-copy values into `prog.arena` so `layout_arena` can be freed).
    cs.doms.ensureTotalCapacity(a, plan.doms.len) catch return null;
    for (plan.doms) |pd| {
        const vals_copy = a.alloc(Value, pd.vals.len) catch return null;
        for (pd.vals, vals_copy) |v, *dst| dst.* = V.copyTo(a, v) catch return null;
        var dt = DomTable{ .vals = vals_copy, .wide = pd.wide };
        finalizeDomSimple(a, &dt) catch return null;
        cs.doms.appendAssumeCapacity(dt);
    }
    // Populate elem_td for each plan domain
    for (plan.doms, 0..) |pd, di| {
        cs.doms.items[di].elem_td = cs.inferDomElemTd(pd) catch return null;
    }

    // Build per-variable packed layout
    const vars = a.alloc(VarInfo, nvars) catch return null;
    var off: u32 = 0;
    for (0..nvars) |vi| {
        const td = (cs.buildTypeDesc(plan.vty[vi], plan.hints[vi], plan.var_b[vi], vi, 0, plan.seq_max[vi]) catch return null) orelse return null;
        vars[vi] = .{ .offset = off, .size = td.size, .td = td };
        off += td.size;
        if (off > max_state_bytes) return null;
    }
    cs.vars = vars;
    cs.state_bytes = off;

    // Compile Init and Next actions
    const cov_root = E.coverageRoot(p);
    var init_ac = ActCompiler{ .cs = &cs, .init_mode = true, .cov_root = cov_root };
    var init_assigned: u64 = 0;
    const init_root = init_ac.compile(p.init, &.{}, &init_assigned, false) catch return null;

    var next_ac = ActCompiler{ .cs = &cs, .init_mode = false, .cov_root = cov_root };
    var next_assigned: u64 = 0;
    const next_root = next_ac.compile(p.next, &.{}, &next_assigned, true) catch return null;

    // Compile CONSTRAINT / ACTION_CONSTRAINT
    const fast_constraints: []const FastConstraint = (compileFastConstraints(&cs, p) catch null) orelse &.{};
    const constraints = if (fast_constraints.len > 0)
        (&.{})
    else blk: {
        const cs_arr = a.alloc(u32, p.constraints.len) catch return null;
        for (p.constraints, cs_arr) |cn, *dst| {
            dst.* = compileExprToPool(&cs, cn, cs.td_bool, &.{}, false, true, false, ~@as(u64, 0), 0) catch return null;
        }
        break :blk cs_arr;
    };
    const action_constraints = a.alloc(u32, p.action_constraints.len) catch return null;
    for (p.action_constraints, action_constraints) |an, *dst| {
        dst.* = compileExprToPool(&cs, an, cs.td_bool, &.{}, false, false, false, ~@as(u64, 0), 0) catch return null;
    }

    // Compile invariants
    const invariants = a.alloc(u32, p.invariants.len) catch return null;
    for (p.invariants, invariants) |inv, *dst| {
        dst.* = compileExprToPool(&cs, inv, cs.td_bool, &.{}, false, true, false, ~@as(u64, 0), 0) catch return null;
    }

    const prog = backing.create(CompiledProgram) catch return null;
    prog.* = .{
        .arena = arena,
        .p = p,
        .layout = .{
            .vars = vars,
            .doms = cs.doms.toOwnedSlice(a) catch return null,
            .state_bytes = off,
            .all_vars_mask = if (nvars == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(nvars)) - 1,
        },
        .const_pool = cs.const_pool.toOwnedSlice(a) catch return null,
        .const_sets = cs.const_sets.toOwnedSlice(a) catch return null,
        .op_aux = cs.op_aux.toOwnedSlice(a) catch return null,
        .imm64_pool = cs.imm64_pool.toOwnedSlice(a) catch return null,
        .exprs = cs.exprs.toOwnedSlice(a) catch return null,
        .act_nodes = cs.act_nodes.toOwnedSlice(a) catch return null,
        .act_children = cs.act_children.toOwnedSlice(a) catch return null,
        .init_root = init_root,
        .next_root = next_root,
        .constraints = constraints,
        .fast_constraints = fast_constraints,
        .action_constraints = action_constraints,
        .invariants = invariants,
        .invariant_names = p.invariant_names,
        .cov_root = cov_root,
    };
    return prog;
}

// ============================================================ Bytecode VM Exec

const Frame = struct {
    prog: *const CompiledProgram,
    cur: []const u8,
    next: []u8,
    init_mode: bool,
    regs: [max_regs]u64 = undefined,
    scratch: [max_scratch_bytes]u8 = undefined,
    sp: usize = 0,
    assigned: u64 = 0,
    cur_label: u32 = 0,

    inline fn allocScratch(f: *Frame, size: usize) Error![]u8 {
        if (f.sp + size > max_scratch_bytes) return error.VmBailout;
        const out = f.scratch[f.sp..][0..size];
        f.sp += size;
        return out;
    }

    inline fn ptrFromReg(r: u64) [*]const u8 {
        return @ptrFromInt(@as(usize, @intCast(r)));
    }

    inline fn mutPtrFromReg(r: u64) [*]u8 {
        return @ptrFromInt(@as(usize, @intCast(r)));
    }

    inline fn regFromPtr(p: [*]const u8) u64 {
        return @intCast(@intFromPtr(p));
    }

    noinline fn execColdOp(f: *Frame, expr_id: u32, ins: Inst, ip: *usize) Error!void {
        @setRuntimeSafety(false);
        const regs = &f.regs;
        const prog = f.prog;
        const doms = prog.layout.doms;
        const const_pool = prog.const_pool;
        const const_sets = prog.const_sets;
        const op_aux = prog.op_aux;
        const imm64_pool = prog.imm64_pool;
        _ = expr_id;
        switch (ins.op) {
            .load_imm64 => regs[ins.dst] = imm64_pool[ins.imm],
            .i_mul => {
                const ov = @mulWithOverflow(@as(i64, @bitCast(regs[ins.a])), @as(i64, @bitCast(regs[ins.b])));
                if (ov[1] != 0) return error.VmBailout;
                regs[ins.dst] = @bitCast(ov[0]);
            },
            .i_div => {
                const q = floorDiv(@bitCast(regs[ins.a]), @bitCast(regs[ins.b])) orelse return error.VmBailout;
                regs[ins.dst] = @bitCast(q);
            },
            .i_mod => {
                const m = floorMod(@bitCast(regs[ins.a]), @bitCast(regs[ins.b])) orelse return error.VmBailout;
                regs[ins.dst] = @bitCast(m);
            },
            .i_pow => {
                const pw = checkedPow(@bitCast(regs[ins.a]), @bitCast(regs[ins.b])) orelse return error.VmBailout;
                regs[ins.dst] = @bitCast(pw);
            },
            .i_neg => {
                const v: i64 = @bitCast(regs[ins.a]);
                if (v == std.math.minInt(i64)) return error.VmBailout;
                regs[ins.dst] = @bitCast(-v);
            },
            .bail => return error.VmBailout,
            .mem_eq => regs[ins.dst] = @intFromBool(std.mem.eql(u8, ptrFromReg(regs[ins.a])[0..ins.imm], ptrFromReg(regs[ins.b])[0..ins.imm])),
            .mem_neq => regs[ins.dst] = @intFromBool(!std.mem.eql(u8, ptrFromReg(regs[ins.a])[0..ins.imm], ptrFromReg(regs[ins.b])[0..ins.imm])),
            .enum_to_dom_idx => {
                const src_d = &doms[ins.imm & 0xffff];
                const dst_d = &doms[ins.imm >> 16];
                const v = src_d.vals[@intCast(regs[ins.a])];
                const idx = findValIndex(dst_d.vals, v) orelse return error.VmBailout;
                regs[ins.dst] = idx;
            },
            .scalar_to_dom_idx => {
                const idx = doms[ins.imm].indexOfScalar(regs[ins.a]) orelse return error.VmBailout;
                regs[ins.dst] = idx;
            },
            .bytes_to_dom_idx => {
                const d = &doms[ins.imm];
                const idx = d.indexOfBytes(ptrFromReg(regs[ins.a])[0..d.elem_size]) orelse return error.VmBailout;
                regs[ins.dst] = idx;
            },
            .dom_idx_to_scalar => {
                const x = op_aux[ins.imm].dom_td;
                regs[ins.dst] = doms[x.dom].scalarAtFor(@intCast(regs[ins.a]), x.td);
            },
            .dom_idx_to_ptr => regs[ins.dst] = regFromPtr(doms[ins.imm].bytesAt(@intCast(regs[ins.a])).ptr),
            .bs_in_bytes => {
                const d = &doms[ins.imm];
                const idx = d.indexOfBytes(ptrFromReg(regs[ins.a])[0..d.elem_size]);
                regs[ins.dst] = if (idx) |i| @intFromBool((regs[ins.b] & (@as(u64, 1) << @intCast(i))) != 0) else 0;
            },
            .bs_set_bit_bytes => {
                const d = &doms[ins.imm];
                const idx = d.indexOfBytes(ptrFromReg(regs[ins.b])[0..d.elem_size]) orelse return error.VmBailout;
                regs[ins.dst] = regs[ins.a] | (@as(u64, 1) << @intCast(idx));
            },
            .wbs_in_scalar => {
                const idx = doms[ins.imm].indexOfScalar(regs[ins.a]);
                if (idx) |i| {
                    const wp = ptrFromReg(regs[ins.b]) + (i / 64) * 8;
                    const w = std.mem.readInt(u64, wp[0..8], .little);
                    regs[ins.dst] = @intFromBool((w & (@as(u64, 1) << @intCast(i % 64))) != 0);
                } else regs[ins.dst] = 0;
            },
            .wbs_in_bytes => {
                const d = &doms[ins.imm];
                const idx = d.indexOfBytes(ptrFromReg(regs[ins.a])[0..d.elem_size]);
                if (idx) |i| {
                    const wp = ptrFromReg(regs[ins.b]) + (i / 64) * 8;
                    const w = std.mem.readInt(u64, wp[0..8], .little);
                    regs[ins.dst] = @intFromBool((w & (@as(u64, 1) << @intCast(i % 64))) != 0);
                } else regs[ins.dst] = 0;
            },
            .wbs_card => {
                const p = ptrFromReg(regs[ins.a]);
                var cnt: u64 = 0;
                for (0..ins.b) |wi| cnt += @popCount(std.mem.readInt(u64, (p + wi * 8)[0..8], .little));
                regs[ins.dst] = cnt;
            },
            .wbs_cup => {
                const words: usize = ins.imm;
                const buf = try f.allocScratch(words * 8);
                const pa = ptrFromReg(regs[ins.a]);
                const pb = ptrFromReg(regs[ins.b]);
                for (0..words) |wi| {
                    const w = std.mem.readInt(u64, (pa + wi * 8)[0..8], .little) | std.mem.readInt(u64, (pb + wi * 8)[0..8], .little);
                    std.mem.writeInt(u64, buf[wi * 8 ..][0..8], w, .little);
                }
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .wbs_cap => {
                const words: usize = ins.imm;
                const buf = try f.allocScratch(words * 8);
                const pa = ptrFromReg(regs[ins.a]);
                const pb = ptrFromReg(regs[ins.b]);
                for (0..words) |wi| {
                    const w = std.mem.readInt(u64, (pa + wi * 8)[0..8], .little) & std.mem.readInt(u64, (pb + wi * 8)[0..8], .little);
                    std.mem.writeInt(u64, buf[wi * 8 ..][0..8], w, .little);
                }
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .wbs_setminus => {
                const words: usize = ins.imm;
                const buf = try f.allocScratch(words * 8);
                const pa = ptrFromReg(regs[ins.a]);
                const pb = ptrFromReg(regs[ins.b]);
                for (0..words) |wi| {
                    const w = std.mem.readInt(u64, (pa + wi * 8)[0..8], .little) & ~std.mem.readInt(u64, (pb + wi * 8)[0..8], .little);
                    std.mem.writeInt(u64, buf[wi * 8 ..][0..8], w, .little);
                }
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .wbs_subseteq => {
                const words: usize = ins.imm;
                const pa = ptrFromReg(regs[ins.a]);
                const pb = ptrFromReg(regs[ins.b]);
                var ok: u64 = 1;
                for (0..words) |wi| {
                    if ((std.mem.readInt(u64, (pa + wi * 8)[0..8], .little) & ~std.mem.readInt(u64, (pb + wi * 8)[0..8], .little)) != 0) {
                        ok = 0;
                        break;
                    }
                }
                regs[ins.dst] = ok;
            },
            .wbs_set_bit_scalar => {
                const sz: usize = (ins.imm >> 16) * 8;
                const idx = doms[ins.imm & 0xffff].indexOfScalar(regs[ins.b]) orelse return error.VmBailout;
                const buf = try f.allocScratch(sz);
                @memcpy(buf, ptrFromReg(regs[ins.a])[0..sz]);
                const wi = idx / 64;
                const w = std.mem.readInt(u64, buf[wi * 8 ..][0..8], .little) | (@as(u64, 1) << @intCast(idx % 64));
                std.mem.writeInt(u64, buf[wi * 8 ..][0..8], w, .little);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .wbs_set_bit_bytes => {
                const d = &doms[ins.imm & 0xffff];
                const sz: usize = (ins.imm >> 16) * 8;
                const idx = d.indexOfBytes(ptrFromReg(regs[ins.b])[0..d.elem_size]) orelse return error.VmBailout;
                const buf = try f.allocScratch(sz);
                @memcpy(buf, ptrFromReg(regs[ins.a])[0..sz]);
                const wi = idx / 64;
                const w = std.mem.readInt(u64, buf[wi * 8 ..][0..8], .little) | (@as(u64, 1) << @intCast(idx % 64));
                std.mem.writeInt(u64, buf[wi * 8 ..][0..8], w, .little);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .wbs_clear_bit_bytes => {
                const d = &doms[ins.imm & 0xffff];
                const sz: usize = (ins.imm >> 16) * 8;
                const buf = try f.allocScratch(sz);
                @memcpy(buf, ptrFromReg(regs[ins.a])[0..sz]);
                if (d.indexOfBytes(ptrFromReg(regs[ins.b])[0..d.elem_size])) |idx| {
                    const wi = idx / 64;
                    const w = std.mem.readInt(u64, buf[wi * 8 ..][0..8], .little) & ~(@as(u64, 1) << @intCast(idx % 64));
                    std.mem.writeInt(u64, buf[wi * 8 ..][0..8], w, .little);
                }
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .wbs_alloc_zero => {
                const buf = try f.allocScratch(@as(usize, ins.imm) * 8);
                @memset(buf, 0);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .df_get_ptr_enum => {
                const idx: u32 = @intCast(regs[ins.b]);
                if (idx >= (ins.imm >> 16)) return error.VmBailout;
                regs[ins.dst] = regFromPtr(ptrFromReg(regs[ins.a]) + idx * (ins.imm & 0xffff));
            },
            .df_get_ptr_bytes => {
                const d = &doms[ins.imm & 0xffff];
                const idx = d.indexOfBytes(ptrFromReg(regs[ins.b])[0..d.elem_size]) orelse return error.VmBailout;
                regs[ins.dst] = regFromPtr(ptrFromReg(regs[ins.a]) + idx * (ins.imm >> 16));
            },
            .df_get_scalar => {
                const x = op_aux[ins.imm].dom_td;
                const idx = if (x.flag) @as(u32, @intCast(regs[ins.b])) else (doms[x.dom].indexOfScalar(regs[ins.b]) orelse return error.VmBailout);
                if (idx >= doms[x.dom].vals.len) return error.VmBailout;
                regs[ins.dst] = x.td.readScalar(ptrFromReg(regs[ins.a]) + idx * x.td.size);
            },
            .df_get_ptr => {
                const x = op_aux[ins.imm].dom_sz;
                const idx = if (x.flag) @as(u32, @intCast(regs[ins.b])) else (doms[x.dom].indexOfScalar(regs[ins.b]) orelse return error.VmBailout);
                if (idx >= doms[x.dom].vals.len) return error.VmBailout;
                regs[ins.dst] = regFromPtr(ptrFromReg(regs[ins.a]) + idx * x.size);
            },
            .df_get_scalar_bytes => {
                const x = op_aux[ins.imm].dom_td;
                const d = &doms[x.dom];
                const idx = d.indexOfBytes(ptrFromReg(regs[ins.b])[0..d.elem_size]) orelse return error.VmBailout;
                regs[ins.dst] = x.td.readScalar(ptrFromReg(regs[ins.a]) + idx * x.td.size);
            },
            .df_alloc_copy => {
                const buf = try f.allocScratch(ins.imm);
                @memcpy(buf, ptrFromReg(regs[ins.a])[0..ins.imm]);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .df_alloc_zero => {
                const buf = try f.allocScratch(ins.imm);
                @memset(buf, 0);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .df_set_scalar => {
                const x = op_aux[ins.imm].df_set_sc;
                const idx = if (x.key_is_enum) @as(u32, @intCast(regs[ins.b])) else (doms[x.dom_or_len].indexOfScalar(regs[ins.b]) orelse return error.VmBailout);
                if (idx >= doms[x.dom_or_len].vals.len) return error.VmBailout;
                if (!x.td.writeScalar(mutPtrFromReg(regs[ins.a]) + idx * x.td.size, regs[ins.dst])) return error.VmBailout;
            },
            .df_set_bytes => {
                const x = op_aux[ins.imm].df_set_b;
                const d = &doms[x.dom_or_len];
                const idx = if (x.key_is_enum) @as(u32, @intCast(regs[ins.b])) else (d.indexOfScalar(regs[ins.b]) orelse return error.VmBailout);
                if (idx >= d.vals.len) return error.VmBailout;
                @memcpy((mutPtrFromReg(regs[ins.a]) + idx * x.size)[0..x.size], ptrFromReg(regs[ins.dst])[0..x.size]);
            },
            .df_set_scalar_idx => {
                const x = op_aux[ins.imm].df_set_sc;
                const idx: u32 = @intCast(regs[ins.b]);
                if (idx >= x.dom_or_len) return error.VmBailout;
                if (!x.td.writeScalar(mutPtrFromReg(regs[ins.a]) + idx * x.td.size, regs[ins.dst])) return error.VmBailout;
            },
            .df_set_bytes_idx => {
                const x = op_aux[ins.imm].df_set_b;
                const idx: u32 = @intCast(regs[ins.b]);
                if (idx >= x.dom_or_len) return error.VmBailout;
                @memcpy((mutPtrFromReg(regs[ins.a]) + idx * x.size)[0..x.size], ptrFromReg(regs[ins.dst])[0..x.size]);
            },
            .df_sum_all => {
                const x = op_aux[ins.imm].df_sum;
                const p = ptrFromReg(regs[ins.a]);
                const esz: usize = x.td.size;
                var sum: i64 = 0;
                for (0..x.dom_or_len) |i| sum +%= @as(i64, @bitCast(x.td.readScalar(p + i * esz)));
                regs[ins.dst] = @bitCast(sum);
            },
            .df_sum_range => {
                const x = op_aux[ins.imm].df_sum;
                const d = &doms[x.dom_or_len];
                const p = ptrFromReg(regs[ins.a]);
                const esz: usize = x.td.size;
                const lo: i64 = @max(@as(i64, @bitCast(regs[ins.b])), d.int_lo);
                const hi: i64 = @min(@as(i64, @bitCast(regs[x.hi_reg])), d.int_hi);
                var sum: i64 = 0;
                var k: i64 = lo;
                while (k <= hi) : (k += 1) {
                    const idx: usize = @intCast(k - d.int_lo);
                    sum +%= @as(i64, @bitCast(x.td.readScalar(p + idx * esz)));
                }
                regs[ins.dst] = @bitCast(sum);
            },
            .seq_head_scalar => {
                const td = op_aux[ins.imm].seq_td;
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                if (td.readSeqLen(p) == 0) return error.VmBailout;
                regs[ins.dst] = bs.elem.readScalar(p + bs.len_bytes);
            },
            .seq_head_ptr => {
                const td = op_aux[ins.imm].seq_td;
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                if (td.readSeqLen(p) == 0) return error.VmBailout;
                regs[ins.dst] = regFromPtr(p + bs.len_bytes);
            },
            .seq_idx_scalar => {
                const td = op_aux[ins.imm].seq_td;
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                const idx: i64 = @bitCast(regs[ins.b]);
                if (idx < 1 or idx > td.readSeqLen(p)) return error.VmBailout;
                regs[ins.dst] = bs.elem.readScalar(p + bs.len_bytes + @as(usize, @intCast(idx - 1)) * bs.elem.size);
            },
            .seq_idx_ptr => {
                const td = op_aux[ins.imm].seq_td;
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                const idx: i64 = @bitCast(regs[ins.b]);
                if (idx < 1 or idx > td.readSeqLen(p)) return error.VmBailout;
                regs[ins.dst] = regFromPtr(p + bs.len_bytes + @as(usize, @intCast(idx - 1)) * bs.elem.size);
            },
            .seq_tail => {
                const td = op_aux[ins.imm].seq_td;
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                const len = td.readSeqLen(p);
                if (len == 0) return error.VmBailout;
                const buf = try f.allocScratch(td.size);
                @memset(buf, 0);
                td.writeSeqLen(buf.ptr, len - 1);
                if (len > 1) {
                    const copy_len = @as(usize, len - 1) * bs.elem.size;
                    @memcpy(buf[bs.len_bytes..][0..copy_len], (p + bs.len_bytes + bs.elem.size)[0..copy_len]);
                }
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .seq_append_scalar => {
                const td = op_aux[ins.imm].seq_td;
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                const len = td.readSeqLen(p);
                if (len >= bs.max_len) return error.VmBailout;
                const buf = try f.allocScratch(td.size);
                @memcpy(buf, p[0..td.size]);
                td.writeSeqLen(buf.ptr, len + 1);
                if (!bs.elem.writeScalar(buf.ptr + bs.len_bytes + @as(usize, len) * bs.elem.size, regs[ins.b])) return error.VmBailout;
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .seq_append_bytes => {
                const td = op_aux[ins.imm].seq_td;
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                const len = td.readSeqLen(p);
                if (len >= bs.max_len) return error.VmBailout;
                const buf = try f.allocScratch(td.size);
                @memcpy(buf, p[0..td.size]);
                td.writeSeqLen(buf.ptr, len + 1);
                const off = @as(usize, bs.len_bytes) + @as(usize, len) * bs.elem.size;
                @memcpy(buf[off..][0..bs.elem.size], ptrFromReg(regs[ins.b])[0..bs.elem.size]);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .seq_alloc_empty => {
                const td = op_aux[ins.imm].seq_td;
                const buf = try f.allocScratch(td.size);
                @memset(buf, 0);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .seq_set_scalar => {
                const td = op_aux[ins.imm].seq_td;
                const p = mutPtrFromReg(regs[ins.dst]);
                const bs = td.tag.bounded_seq;
                const idx: i64 = @bitCast(regs[ins.a]);
                if (idx < 1 or idx > td.readSeqLen(p)) return error.VmBailout;
                if (!bs.elem.writeScalar(p + bs.len_bytes + @as(usize, @intCast(idx - 1)) * bs.elem.size, regs[ins.b])) return error.VmBailout;
            },
            .seq_set_bytes => {
                const td = op_aux[ins.imm].seq_td;
                const p = mutPtrFromReg(regs[ins.dst]);
                const bs = td.tag.bounded_seq;
                const idx: i64 = @bitCast(regs[ins.a]);
                if (idx < 1 or idx > td.readSeqLen(p)) return error.VmBailout;
                const off = @as(usize, bs.len_bytes) + @as(usize, @intCast(idx - 1)) * bs.elem.size;
                @memcpy((p + off)[0..bs.elem.size], ptrFromReg(regs[ins.b])[0..bs.elem.size]);
            },
            .seq_subseq => {
                const td = op_aux[ins.imm & 0xffffff].seq_td;
                const to_reg: u8 = @intCast(ins.imm >> 24);
                const p = ptrFromReg(regs[ins.a]);
                const bs = td.tag.bounded_seq;
                const len: i64 = td.readSeqLen(p);
                const from: i64 = @bitCast(regs[ins.b]);
                const to: i64 = @bitCast(regs[to_reg]);
                const buf = try f.allocScratch(td.size);
                @memset(buf, 0);
                if (from <= to and from >= 1 and to <= len) {
                    const n: usize = @intCast(to - from + 1);
                    td.writeSeqLen(buf.ptr, @intCast(n));
                    const src_off = @as(usize, bs.len_bytes) + @as(usize, @intCast(from - 1)) * bs.elem.size;
                    const cpy = n * bs.elem.size;
                    @memcpy(buf[bs.len_bytes..][0..cpy], (p + src_off)[0..cpy]);
                }
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .seq_concat => {
                const td = op_aux[ins.imm].seq_td;
                const pa = ptrFromReg(regs[ins.a]);
                const pb = ptrFromReg(regs[ins.b]);
                const bs = td.tag.bounded_seq;
                const la = td.readSeqLen(pa);
                const lb = td.readSeqLen(pb);
                if (la + lb > bs.max_len) return error.VmBailout;
                const buf = try f.allocScratch(td.size);
                @memset(buf, 0);
                td.writeSeqLen(buf.ptr, la + lb);
                if (la > 0) @memcpy(buf[bs.len_bytes..][0 .. la * bs.elem.size], (pa + bs.len_bytes)[0 .. la * bs.elem.size]);
                if (lb > 0) @memcpy(buf[bs.len_bytes + la * bs.elem.size ..][0 .. lb * bs.elem.size], (pb + bs.len_bytes)[0 .. lb * bs.elem.size]);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .rec_get_scalar => {
                const x = op_aux[ins.imm].rec_sc;
                const p = ptrFromReg(regs[ins.a]);
                if (x.bit != 0 and (std.mem.readInt(u64, p[0..8], .little) & x.bit) == 0) return error.VmBailout;
                regs[ins.dst] = x.td.readScalar(p + x.offset);
            },
            .rec_get_ptr => {
                const x = op_aux[ins.imm].rec_ptr;
                const p = ptrFromReg(regs[ins.a]);
                if (x.bit != 0 and (std.mem.readInt(u64, p[0..8], .little) & x.bit) == 0) return error.VmBailout;
                regs[ins.dst] = regFromPtr(p + x.offset);
            },
            .rec_alloc => {
                const x = op_aux[ins.imm].rec_alloc;
                const buf = try f.allocScratch(x.size);
                @memset(buf, 0);
                if (x.is_variant) std.mem.writeInt(u64, buf[0..8], x.has_mask, .little);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .rec_copy => {
                const buf = try f.allocScratch(ins.imm);
                @memcpy(buf, ptrFromReg(regs[ins.a])[0..ins.imm]);
                regs[ins.dst] = regFromPtr(buf.ptr);
            },
            .rec_set_scalar => {
                const x = op_aux[ins.imm].rec_sc;
                if (!x.td.writeScalar(mutPtrFromReg(regs[ins.dst]) + x.offset, regs[ins.a])) return error.VmBailout;
            },
            .rec_set_bytes => {
                const off = ins.imm & 0xffff;
                const sz = ins.imm >> 16;
                @memcpy((mutPtrFromReg(regs[ins.dst]) + off)[0..sz], ptrFromReg(regs[ins.a])[0..sz]);
            },
            .in_const_set_bytes => {
                const cs = &const_sets[ins.imm];
                const needle = ptrFromReg(regs[ins.a])[0..cs.elem_stride];
                var found: u64 = 0;
                for (0..cs.count) |i| {
                    const off = cs.offset + @as(u32, @intCast(i)) * cs.elem_stride;
                    if (std.mem.eql(u8, const_pool[off..][0..cs.elem_stride], needle)) {
                        found = 1;
                        break;
                    }
                }
                regs[ins.dst] = found;
            },
            .loop_init_wbs => {
                const x = op_aux[ins.imm].loop_wbs;
                const p = ptrFromReg(regs[ins.b]);
                if (nextWbsBit(p, x.words, 0)) |bi| {
                    regs[ins.a] = bi + 1;
                    regs[ins.dst] = if (x.is_scalar) doms[x.dom].scalarAtFor(bi, x.etd.?) else regFromPtr(doms[x.dom].bytesAt(bi).ptr);
                } else {
                    ip.* = x.ip;
                }
            },
            .loop_step_wbs => {
                const x = op_aux[ins.imm].loop_wbs;
                const p = ptrFromReg(regs[ins.b]);
                if (nextWbsBit(p, x.words, @intCast(regs[ins.a]))) |bi| {
                    regs[ins.a] = bi + 1;
                    regs[ins.dst] = if (x.is_scalar) doms[x.dom].scalarAtFor(bi, x.etd.?) else regFromPtr(doms[x.dom].bytesAt(bi).ptr);
                    ip.* = x.ip;
                }
            },
            .loop_init_cset => {
                const x = op_aux[ins.imm].loop_cset;
                const cs = &const_sets[x.set_id];
                if (cs.count == 0) {
                    ip.* = x.ip;
                } else {
                    regs[ins.a] = 1;
                    regs[ins.dst] = if (cs.is_range) @bitCast(cs.lo) else if (cs.is_scalar) cs.elem_td.readScalar(const_pool.ptr + cs.offset) else regFromPtr(const_pool.ptr + cs.offset);
                }
            },
            .loop_step_cset => {
                const x = op_aux[ins.imm].loop_cset;
                const cs = &const_sets[x.set_id];
                const i: u32 = @intCast(regs[ins.a]);
                if (i < cs.count) {
                    regs[ins.a] = i + 1;
                    if (cs.is_range) {
                        regs[ins.dst] = @bitCast(cs.lo + @as(i64, @intCast(i)));
                    } else if (cs.is_scalar) {
                        const off = cs.offset + i * cs.elem_stride;
                        regs[ins.dst] = cs.elem_td.readScalar(const_pool.ptr + off);
                    } else {
                        const off = cs.offset + i * cs.elem_stride;
                        regs[ins.dst] = regFromPtr(const_pool.ptr + off);
                    }
                    ip.* = x.ip;
                }
            },
            else => unreachable,
        }
    }

    fn execExpr(f: *Frame, expr_id: u32) Error!u64 {
        @setRuntimeSafety(false);
        const regs = &f.regs;
        const prog = f.prog;
        const insts_ptr = prog.exprs[expr_id].insts.ptr;
        const doms = prog.layout.doms;
        const cur_ptr = f.cur.ptr;
        const next_ptr = f.next.ptr;
        var ip: usize = 1;
        var ins = insts_ptr[0];
        sw: switch (ins.op) {
            .load_imm_u32 => {
                regs[ins.dst] = ins.imm;
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .load_imm_s32 => {
                regs[ins.dst] = @bitCast(@as(i64, @as(i32, @bitCast(ins.imm))));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .load_const_ptr => {
                regs[ins.dst] = regFromPtr(prog.const_pool.ptr + ins.imm);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_u8 => {
                regs[ins.dst] = cur_ptr[ins.imm];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_i8 => {
                regs[ins.dst] = @bitCast(@as(i64, @as(i8, @bitCast(cur_ptr[ins.imm]))));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_u16 => {
                regs[ins.dst] = std.mem.readInt(u16, (cur_ptr + ins.imm)[0..2], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_i16 => {
                regs[ins.dst] = @bitCast(@as(i64, std.mem.readInt(i16, (cur_ptr + ins.imm)[0..2], .little)));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_u32 => {
                regs[ins.dst] = std.mem.readInt(u32, (cur_ptr + ins.imm)[0..4], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_i32 => {
                regs[ins.dst] = @bitCast(@as(i64, std.mem.readInt(i32, (cur_ptr + ins.imm)[0..4], .little)));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_u64 => {
                regs[ins.dst] = std.mem.readInt(u64, (cur_ptr + ins.imm)[0..8], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_u8 => {
                regs[ins.dst] = next_ptr[ins.imm];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_i8 => {
                regs[ins.dst] = @bitCast(@as(i64, @as(i8, @bitCast(next_ptr[ins.imm]))));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_u16 => {
                regs[ins.dst] = std.mem.readInt(u16, (next_ptr + ins.imm)[0..2], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_i16 => {
                regs[ins.dst] = @bitCast(@as(i64, std.mem.readInt(i16, (next_ptr + ins.imm)[0..2], .little)));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_u32 => {
                regs[ins.dst] = std.mem.readInt(u32, (next_ptr + ins.imm)[0..4], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_i32 => {
                regs[ins.dst] = @bitCast(@as(i64, std.mem.readInt(i32, (next_ptr + ins.imm)[0..4], .little)));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_u64 => {
                regs[ins.dst] = std.mem.readInt(u64, (next_ptr + ins.imm)[0..8], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_cur_ptr => {
                regs[ins.dst] = regFromPtr(cur_ptr + ins.imm);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ld_next_ptr => {
                regs[ins.dst] = regFromPtr(next_ptr + ins.imm);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .move => {
                regs[ins.dst] = regs[ins.a];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_add => {
                const ov = @addWithOverflow(@as(i64, @bitCast(regs[ins.a])), @as(i64, @bitCast(regs[ins.b])));
                if (ov[1] != 0) return error.VmBailout;
                regs[ins.dst] = @bitCast(ov[0]);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_sub => {
                const ov = @subWithOverflow(@as(i64, @bitCast(regs[ins.a])), @as(i64, @bitCast(regs[ins.b])));
                if (ov[1] != 0) return error.VmBailout;
                regs[ins.dst] = @bitCast(ov[0]);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_eq => {
                regs[ins.dst] = @intFromBool(regs[ins.a] == regs[ins.b]);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_neq => {
                regs[ins.dst] = @intFromBool(regs[ins.a] != regs[ins.b]);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_lt => {
                regs[ins.dst] = @intFromBool(@as(i64, @bitCast(regs[ins.a])) < @as(i64, @bitCast(regs[ins.b])));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_le => {
                regs[ins.dst] = @intFromBool(@as(i64, @bitCast(regs[ins.a])) <= @as(i64, @bitCast(regs[ins.b])));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_gt => {
                regs[ins.dst] = @intFromBool(@as(i64, @bitCast(regs[ins.a])) > @as(i64, @bitCast(regs[ins.b])));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_ge => {
                regs[ins.dst] = @intFromBool(@as(i64, @bitCast(regs[ins.a])) >= @as(i64, @bitCast(regs[ins.b])));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_in_range => {
                const v: i64 = @bitCast(regs[ins.a]);
                regs[ins.dst] = @intFromBool(v >= @as(i64, @bitCast(regs[ins.b])) and v <= @as(i64, @bitCast(regs[@intCast(ins.imm)])));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .i_ge_zero => {
                regs[ins.dst] = @intFromBool(@as(i64, @bitCast(regs[ins.a])) >= 0);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .b_not => {
                regs[ins.dst] = (regs[ins.a] ^ 1) & 1;
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .b_eq => {
                regs[ins.dst] = @intFromBool((regs[ins.a] & 1) == (regs[ins.b] & 1));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .b_neq => {
                regs[ins.dst] = @intFromBool((regs[ins.a] & 1) != (regs[ins.b] & 1));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .jmp => {
                ip = ins.imm;
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .jmp_if_false => {
                if ((regs[ins.a] & 1) == 0) ip = ins.imm;
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .jmp_if_true => {
                if ((regs[ins.a] & 1) != 0) ip = ins.imm;
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .ret => return regs[ins.a],
            .bs_in_scalar => {
                const idx = doms[ins.imm].indexOfScalar(regs[ins.a]);
                regs[ins.dst] = if (idx) |i| @intFromBool((regs[ins.b] & (@as(u64, 1) << @intCast(i))) != 0) else 0;
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .bs_card => {
                regs[ins.dst] = @popCount(regs[ins.a]);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .bs_cup => {
                regs[ins.dst] = regs[ins.a] | regs[ins.b];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .bs_cap => {
                regs[ins.dst] = regs[ins.a] & regs[ins.b];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .bs_setminus => {
                regs[ins.dst] = regs[ins.a] & ~regs[ins.b];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .bs_subseteq => {
                regs[ins.dst] = @intFromBool((regs[ins.a] & ~regs[ins.b]) == 0);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .bs_set_bit_scalar => {
                const idx = doms[ins.imm].indexOfScalar(regs[ins.b]) orelse return error.VmBailout;
                regs[ins.dst] = regs[ins.a] | (@as(u64, 1) << @intCast(idx));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .bs_clear_bit_scalar => {
                const idx = doms[ins.imm].indexOfScalar(regs[ins.b]);
                regs[ins.dst] = if (idx) |i| regs[ins.a] & ~(@as(u64, 1) << @intCast(i)) else regs[ins.a];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .df_get_u8_enum => {
                const idx: u32 = @intCast(regs[ins.b]);
                if (idx >= ins.imm) return error.VmBailout;
                regs[ins.dst] = ptrFromReg(regs[ins.a])[idx];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .df_get_i8_enum => {
                const idx: u32 = @intCast(regs[ins.b]);
                if (idx >= ins.imm) return error.VmBailout;
                regs[ins.dst] = @bitCast(@as(i64, @as(i8, @bitCast(ptrFromReg(regs[ins.a])[idx]))));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .df_get_u8_sc => {
                const idx = doms[ins.imm].indexOfScalar(regs[ins.b]) orelse return error.VmBailout;
                regs[ins.dst] = ptrFromReg(regs[ins.a])[idx];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .df_get_i8_sc => {
                const idx = doms[ins.imm].indexOfScalar(regs[ins.b]) orelse return error.VmBailout;
                regs[ins.dst] = @bitCast(@as(i64, @as(i8, @bitCast(ptrFromReg(regs[ins.a])[idx]))));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .df_sum_all_i8 => {
                const p = ptrFromReg(regs[ins.a]);
                var sum: i64 = 0;
                for (0..ins.imm) |i| sum +%= @as(i8, @bitCast(p[i]));
                regs[ins.dst] = @bitCast(sum);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .df_sum_all_u8 => {
                const p = ptrFromReg(regs[ins.a]);
                var sum: i64 = 0;
                for (0..ins.imm) |i| sum +%= p[i];
                regs[ins.dst] = @bitCast(sum);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .seq_len => {
                const p = ptrFromReg(regs[ins.a]);
                regs[ins.dst] = if (ins.b == 1) p[0] else std.mem.readInt(u16, p[0..2], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .seq_is_empty => {
                const p = ptrFromReg(regs[ins.a]);
                regs[ins.dst] = @intFromBool((if (ins.b == 1) p[0] else std.mem.readInt(u16, p[0..2], .little)) == 0);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_u8 => {
                regs[ins.dst] = ptrFromReg(regs[ins.a])[ins.imm];
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_i8 => {
                regs[ins.dst] = @bitCast(@as(i64, @as(i8, @bitCast(ptrFromReg(regs[ins.a])[ins.imm]))));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_u16 => {
                regs[ins.dst] = std.mem.readInt(u16, (ptrFromReg(regs[ins.a]) + ins.imm)[0..2], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_i16 => {
                regs[ins.dst] = @bitCast(@as(i64, std.mem.readInt(i16, (ptrFromReg(regs[ins.a]) + ins.imm)[0..2], .little)));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_u32 => {
                regs[ins.dst] = std.mem.readInt(u32, (ptrFromReg(regs[ins.a]) + ins.imm)[0..4], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_i32 => {
                regs[ins.dst] = @bitCast(@as(i64, std.mem.readInt(i32, (ptrFromReg(regs[ins.a]) + ins.imm)[0..4], .little)));
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_u64 => {
                regs[ins.dst] = std.mem.readInt(u64, (ptrFromReg(regs[ins.a]) + ins.imm)[0..8], .little);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .rec_get_ptr_fixed => {
                regs[ins.dst] = regFromPtr(ptrFromReg(regs[ins.a]) + ins.imm);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .in_const_set_scalar => {
                const cs = &prog.const_sets[ins.imm];
                if (cs.count == 0) {
                    regs[ins.dst] = 0;
                } else if (cs.is_range) {
                    const v: i64 = @bitCast(regs[ins.a]);
                    regs[ins.dst] = @intFromBool(v >= cs.lo and v <= cs.hi);
                } else {
                    const cp_ptr = prog.const_pool.ptr;
                    var found: u64 = 0;
                    for (0..cs.count) |i| {
                        const off = cs.offset + @as(u32, @intCast(i)) * cs.elem_stride;
                        if (cs.elem_td.readScalar(cp_ptr + off) == regs[ins.a]) {
                            found = 1;
                            break;
                        }
                    }
                    regs[ins.dst] = found;
                }
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .loop_init_range => {
                const x = prog.op_aux[ins.imm].loop_range;
                const lo: i64 = @bitCast(regs[x.r0]);
                const hi: i64 = @bitCast(regs[x.r1]);
                if (lo > hi) {
                    ip = x.ip;
                } else {
                    regs[ins.dst] = @bitCast(lo);
                    regs[ins.a] = @bitCast(hi);
                }
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .loop_step_range => {
                const cur: i64 = @bitCast(regs[ins.dst]);
                if (cur < @as(i64, @bitCast(regs[ins.a]))) {
                    regs[ins.dst] = @bitCast(cur + 1);
                    ip = ins.imm;
                }
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .loop_init_bs => {
                const x = prog.op_aux[ins.imm].loop_bs;
                const bits = regs[ins.b];
                if (bits == 0) {
                    ip = x.ip;
                } else {
                    const bi: usize = @ctz(bits);
                    regs[ins.a] = bits & (bits - 1);
                    regs[ins.dst] = doms[x.dom].scalarAtFor(bi, x.etd);
                }
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            .loop_step_bs => {
                const x = prog.op_aux[ins.imm].loop_bs;
                const bits = regs[ins.a];
                if (bits != 0) {
                    const bi: usize = @ctz(bits);
                    regs[ins.a] = bits & (bits - 1);
                    regs[ins.dst] = doms[x.dom].scalarAtFor(bi, x.etd);
                    ip = x.ip;
                }
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
            else => {
                @branchHint(.cold);
                try f.execColdOp(expr_id, ins, &ip);
                ins = insts_ptr[ip];
                ip += 1;
                continue :sw ins.op;
            },
        }
    }

    inline fn nextWbsBit(p: [*]const u8, words: u8, start_bit: usize) ?usize {
        var wi: usize = start_bit / 64;
        var shift: u6 = @intCast(start_bit % 64);
        while (wi < words) : ({
            wi += 1;
            shift = 0;
        }) {
            const w = std.mem.readInt(u64, (p + wi * 8)[0..8], .little) & (~@as(u64, 0) << shift);
            if (w != 0) return wi * 64 + @ctz(w);
        }
        return null;
    }
};

const Rest = struct {
    items: []const u32,
    prev: ?*const Rest,
};

inline fn evalCmp(cmp: CmpOp, a: i64, b: i64) bool {
    return switch (cmp) {
        .eq => a == b,
        .neq => a != b,
        .lt => a < b,
        .le => a <= b,
        .gt => a > b,
        .ge => a >= b,
    };
}

inline fn copyBytes(dst: [*]u8, src: [*]const u8, len: usize) void {
    if (len <= 16) {
        if (len >= 8) {
            @memcpy(dst[0..8], src[0..8]);
            @memcpy(dst[len - 8 ..][0..8], src[len - 8 ..][0..8]);
        } else if (len >= 4) {
            @memcpy(dst[0..4], src[0..4]);
            @memcpy(dst[len - 4 ..][0..4], src[len - 4 ..][0..4]);
        } else if (len >= 2) {
            dst[0] = src[0];
            dst[1] = src[1];
            if (len == 3) dst[2] = src[2];
        } else if (len == 1) {
            dst[0] = src[0];
        }
        return;
    }
    @memcpy(dst[0..len], src[0..len]);
}

fn execAction(
    f: *Frame,
    node_id: u32,
    rest: ?*const Rest,
    ctx: anytype,
) Error!void {
    const entry_as = f.assigned;
    defer f.assigned = entry_as;
    const nodes = f.prog.act_nodes;
    const children = f.prog.act_children;
    const doms = f.prog.layout.doms;
    var cur_id = node_id;
    var cur_rest = rest;

    while (true) {
        const node = nodes[cur_id];
        var advance = false;
        switch (node) {
            .noop => advance = true,
            .emit => {
                try ctx.emit(f);
                return;
            },
            .seq => |s| {
                const slice = children[s.start..][0..s.len];
                if (slice.len == 0) {
                    advance = true;
                } else if (slice.len == 1) {
                    cur_id = slice[0];
                    continue;
                } else {
                    const next_rest = Rest{ .items = slice[1..], .prev = cur_rest };
                    try execAction(f, slice[0], &next_rest, ctx);
                    return;
                }
            },
            .branch => |b| {
                const slice = children[b.start..][0..b.len];
                const saved_as = f.assigned;
                const saved_sp = f.sp;
                for (slice) |cid| {
                    try execAction(f, cid, cur_rest, ctx);
                    f.assigned = saved_as;
                    f.sp = saved_sp;
                    if (ctx.stopped()) return;
                }
                return;
            },
            .guard => |eid| {
                const saved_sp = f.sp;
                const ok = try f.execExpr(eid);
                f.sp = saved_sp;
                if ((ok & 1) == 0) return;
                advance = true;
            },
            .unchanged => |mask| {
                if ((f.assigned & mask) == 0 and mask != 0) {
                    const first_vi: usize = @ctz(mask);
                    const last_vi: usize = 63 - @clz(mask);
                    const vars = f.prog.layout.vars;
                    const off_lo = vars[first_vi].offset;
                    const off_hi = vars[last_vi].offset + vars[last_vi].size;
                    var total_sz: u32 = 0;
                    var rem_s = mask;
                    while (rem_s != 0) : (rem_s &= rem_s - 1) total_sz += vars[@ctz(rem_s)].size;
                    if (total_sz == off_hi - off_lo) {
                        copyBytes(f.next.ptr + off_lo, f.cur.ptr + off_lo, off_hi - off_lo);
                        f.assigned |= mask;
                        advance = true;
                    }
                }
                if (!advance) {
                    var rem = mask;
                    while (rem != 0) : (rem &= rem - 1) {
                        const vi: usize = @ctz(rem);
                        const bit = @as(u64, 1) << @intCast(vi);
                        const vinfo = f.prog.layout.vars[vi];
                        if ((f.assigned & bit) == 0) {
                            copyBytes(f.next.ptr + vinfo.offset, f.cur.ptr + vinfo.offset, vinfo.size);
                            f.assigned |= bit;
                        } else {
                            if (!std.mem.eql(u8, f.next[vinfo.offset..][0..vinfo.size], f.cur[vinfo.offset..][0..vinfo.size])) return;
                        }
                    }
                    advance = true;
                }
            },
            .unchanged_span => |us| {
                copyBytes(f.next.ptr + us.offset, f.cur.ptr + us.offset, us.len);
                f.assigned |= us.mask;
                advance = true;
            },
            .guard_var_cmp_imm => |g| {
                const ok = if (g.kind == 11) blk: {
                    const v: u64 = f.cur[g.offset];
                    break :blk if (g.cmp == .eq) v == @as(u64, @bitCast(g.imm)) else v != @as(u64, @bitCast(g.imm));
                } else if (g.kind == 10) blk: {
                    const v: u64 = std.mem.readInt(u32, f.cur[g.offset..][0..4], .little);
                    break :blk if (g.cmp == .eq) v == @as(u64, @bitCast(g.imm)) else v != @as(u64, @bitCast(g.imm));
                } else blk: {
                    const k: IntKind = @fromBackingInt(@intCast(g.kind));
                    break :blk evalCmp(g.cmp, k.read(f.cur.ptr + g.offset), g.imm);
                };
                if (!ok) return;
                advance = true;
            },
            .guard_df_u8_eq_imm => |g| {
                const idx = doms[g.dom].indexOfScalar(f.regs[g.key_reg]) orelse return error.VmBailout;
                const b = f.cur[g.df_off + idx];
                if ((b == g.imm) != g.eq) return;
                advance = true;
            },
            .guard_df_u8_gt_zero => |g| {
                const idx = doms[g.dom].indexOfScalar(f.regs[g.key_reg]) orelse return error.VmBailout;
                const raw = f.cur[g.df_off + idx];
                const ok = if (g.is_signed) @as(i8, @bitCast(raw)) > 0 else raw > 0;
                if (!ok) return;
                advance = true;
            },
            .guard_bs_has_reg => |g| {
                const idx = doms[g.dom].indexOfScalar(f.regs[g.key_reg]) orelse return error.VmBailout;
                const p = f.cur.ptr + g.bs_off;
                const bits: u64 = switch (g.width) {
                    1 => p[0],
                    2 => std.mem.readInt(u16, p[0..2], .little),
                    4 => std.mem.readInt(u32, p[0..4], .little),
                    8 => std.mem.readInt(u64, p[0..8], .little),
                    else => unreachable,
                };
                const has = (bits & (@as(u64, 1) << @intCast(idx))) != 0;
                if (has == g.negate) return;
                advance = true;
            },
            .assign_var_imm => |a| {
                const p = f.next.ptr + a.offset;
                switch (a.width) {
                    1 => p[0] = @truncate(a.imm),
                    2 => std.mem.writeInt(u16, p[0..2], @truncate(a.imm), .little),
                    4 => std.mem.writeInt(u32, p[0..4], @truncate(a.imm), .little),
                    8 => std.mem.writeInt(u64, p[0..8], a.imm, .little),
                    else => unreachable,
                }
                f.assigned |= @as(u64, 1) << @intCast(a.vi);
                advance = true;
            },
            .assign_var_add_imm => |a| {
                const ov = @addWithOverflow(a.kind.read(f.cur.ptr + a.offset), a.delta);
                if (ov[1] != 0 or !a.kind.write(f.next.ptr + a.offset, ov[0])) return error.VmBailout;
                f.assigned |= @as(u64, 1) << @intCast(a.vi);
                advance = true;
            },
            .assign_df_u8_except => |a| {
                const idx = doms[a.dom].indexOfScalar(f.regs[a.key_reg]) orelse return error.VmBailout;
                copyBytes(f.next.ptr + a.df_off, f.cur.ptr + a.df_off, a.df_sz);
                f.next[a.df_off + idx] = a.val;
                f.assigned |= @as(u64, 1) << @intCast(a.vi);
                advance = true;
            },
            .assign_df_int_add => |a| {
                const idx = doms[a.dom].indexOfScalar(f.regs[a.key_reg]) orelse return error.VmBailout;
                copyBytes(f.next.ptr + a.df_off, f.cur.ptr + a.df_off, a.df_sz);
                const elem_off = a.df_off + idx * a.kind.byteSize();
                const ov = @addWithOverflow(a.kind.read(f.cur.ptr + elem_off), a.delta);
                if (ov[1] != 0 or !a.kind.write(f.next.ptr + elem_off, ov[0])) return error.VmBailout;
                f.assigned |= @as(u64, 1) << @intCast(a.vi);
                advance = true;
            },
            .assign_bs_toggle_reg => |a| {
                const idx = doms[a.dom].indexOfScalar(f.regs[a.key_reg]) orelse return error.VmBailout;
                const src_p = f.cur.ptr + a.bs_off;
                const dst_p = f.next.ptr + a.bs_off;
                const bit = @as(u64, 1) << @intCast(idx);
                const old: u64 = switch (a.width) {
                    1 => src_p[0],
                    2 => std.mem.readInt(u16, src_p[0..2], .little),
                    4 => std.mem.readInt(u32, src_p[0..4], .little),
                    8 => std.mem.readInt(u64, src_p[0..8], .little),
                    else => unreachable,
                };
                const new_b = if (a.add) old | bit else old & ~bit;
                switch (a.width) {
                    1 => dst_p[0] = @truncate(new_b),
                    2 => std.mem.writeInt(u16, dst_p[0..2], @truncate(new_b), .little),
                    4 => std.mem.writeInt(u32, dst_p[0..4], @truncate(new_b), .little),
                    8 => std.mem.writeInt(u64, dst_p[0..8], new_b, .little),
                    else => unreachable,
                }
                f.assigned |= @as(u64, 1) << @intCast(a.vi);
                advance = true;
            },
            .assign_var => |av| {
                const saved_sp = f.sp;
                const val = try f.execExpr(av.expr);
                const vinfo = f.prog.layout.vars[av.vi];
                const bit = @as(u64, 1) << @intCast(av.vi);
                if ((f.assigned & bit) == 0) {
                    if (vinfo.td.isScalar()) {
                        if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, val)) return error.VmBailout;
                    } else {
                        copyBytes(f.next.ptr + vinfo.offset, Frame.ptrFromReg(val), vinfo.size);
                    }
                    f.assigned |= bit;
                    f.sp = saved_sp;
                    advance = true;
                } else {
                    const eq = if (vinfo.td.isScalar()) blk: {
                        var tmp: [8]u8 = undefined;
                        if (!vinfo.td.writeScalar(&tmp, val)) return error.VmBailout;
                        break :blk std.mem.eql(u8, f.next[vinfo.offset..][0..vinfo.size], tmp[0..vinfo.size]);
                    } else std.mem.eql(u8, f.next[vinfo.offset..][0..vinfo.size], Frame.ptrFromReg(val)[0..vinfo.size]);
                    f.sp = saved_sp;
                    if (!eq) return;
                    advance = true;
                }
            },

            .choose_var => |cv| {
                const saved_as = f.assigned;
                const saved_sp = f.sp;
                const vinfo = f.prog.layout.vars[cv.vi];
                const bit = @as(u64, 1) << @intCast(cv.vi);
                const iter = cv.iter;
                switch (iter.kind) {
                    .range => {
                        const lo: i64 = @bitCast(try f.execExpr(iter.expr));
                        const hi: i64 = @bitCast(try f.execExpr(iter.expr2));
                        f.sp = saved_sp;
                        var x = lo;
                        while (x <= hi) : (x += 1) {
                            if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, @bitCast(x))) return error.VmBailout;
                            f.assigned = saved_as | bit;
                            try execRest(f, cur_rest, ctx);
                            f.assigned = saved_as;
                            if (ctx.stopped()) return;
                        }
                    },
                    .const_set => {
                        const cs = &f.prog.const_sets[iter.set_id];
                        if (cs.is_range) {
                            var x = cs.lo;
                            while (x <= cs.hi) : (x += 1) {
                                if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, @bitCast(x))) return error.VmBailout;
                                f.assigned = saved_as | bit;
                                try execRest(f, cur_rest, ctx);
                                f.assigned = saved_as;
                                if (ctx.stopped()) return;
                            }
                        } else {
                            for (0..cs.count) |i| {
                                const off = cs.offset + @as(u32, @intCast(i)) * cs.elem_stride;
                                const raw = f.prog.const_pool[off..][0..cs.elem_stride];
                                if (vinfo.td.isScalar() and vinfo.td.tag == .int and cs.elem_td.tag == .int) {
                                    if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, cs.elem_td.readScalar(raw.ptr))) return error.VmBailout;
                                } else if (vinfo.size == cs.elem_stride) {
                                    @memcpy(f.next[vinfo.offset..][0..vinfo.size], raw);
                                } else return error.VmBailout;
                                f.assigned = saved_as | bit;
                                try execRest(f, cur_rest, ctx);
                                f.assigned = saved_as;
                                if (ctx.stopped()) return;
                            }
                        }
                    },
                    .bitset => {
                        const bits = try f.execExpr(iter.expr);
                        f.sp = saved_sp;
                        const d = &f.prog.layout.doms[iter.dom];
                        var rem = bits;
                        while (rem != 0) : (rem &= rem - 1) {
                            const bi: usize = @ctz(rem);
                            const val = d.scalarAtFor(bi, vinfo.td);
                            if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, val)) return error.VmBailout;
                            f.assigned = saved_as | bit;
                            try execRest(f, cur_rest, ctx);
                            f.assigned = saved_as;
                            if (ctx.stopped()) return;
                        }
                    },
                    .wide_bitset => {
                        const set_ptr = Frame.ptrFromReg(try f.execExpr(iter.expr));
                        const d = &f.prog.layout.doms[iter.dom];
                        var pos: usize = 0;
                        while (Frame.nextWbsBit(set_ptr, iter.words, pos)) |bi| {
                            pos = bi + 1;
                            if (vinfo.td.isScalar()) {
                                if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, d.scalarAtFor(bi, vinfo.td))) return error.VmBailout;
                            } else {
                                @memcpy(f.next[vinfo.offset..][0..vinfo.size], d.bytesAt(bi));
                            }
                            f.assigned = saved_as | bit;
                            try execRest(f, cur_rest, ctx);
                            f.assigned = saved_as;
                            if (ctx.stopped()) return;
                        }
                        f.sp = saved_sp;
                    },
                    .seq_elems => {
                        const seq_ptr = Frame.ptrFromReg(try f.execExpr(iter.expr));
                        const len: usize = if (iter.len_bytes == 1) seq_ptr[0] else std.mem.readInt(u16, seq_ptr[0..2], .little);
                        for (0..len) |i| {
                            const src = seq_ptr + iter.len_bytes + i * iter.elem_td.size;
                            if (vinfo.td.isScalar()) {
                                if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, iter.elem_td.readScalar(src))) return error.VmBailout;
                            } else {
                                @memcpy(f.next[vinfo.offset..][0..vinfo.size], src[0..vinfo.size]);
                            }
                            f.assigned = saved_as | bit;
                            try execRest(f, cur_rest, ctx);
                            f.assigned = saved_as;
                            if (ctx.stopped()) return;
                        }
                        f.sp = saved_sp;
                    },
                    .setminus_one => {
                        const excl_raw = try f.execExpr(iter.expr);
                        f.sp = saved_sp;
                        const cs = &f.prog.const_sets[iter.set_id];
                        if (cs.is_range) {
                            const excl: i64 = @bitCast(excl_raw);
                            var x = cs.lo;
                            while (x <= cs.hi) : (x += 1) {
                                if (x == excl) continue;
                                if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, @bitCast(x))) return error.VmBailout;
                                f.assigned = saved_as | bit;
                                try execRest(f, cur_rest, ctx);
                                f.assigned = saved_as;
                                if (ctx.stopped()) return;
                            }
                        } else {
                            for (0..cs.count) |i| {
                                const off = cs.offset + @as(u32, @intCast(i)) * cs.elem_stride;
                                const raw = cs.elem_td.readScalar(f.prog.const_pool.ptr + off);
                                if (raw == excl_raw) continue;
                                if (!vinfo.td.writeScalar(f.next.ptr + vinfo.offset, raw)) return error.VmBailout;
                                f.assigned = saved_as | bit;
                                try execRest(f, cur_rest, ctx);
                                f.assigned = saved_as;
                                if (ctx.stopped()) return;
                            }
                        }
                    },
                    .dom_all => return error.VmBailout,
                }
                return;
            },
            .exists => |ex| {
                const saved_reg = f.regs[ex.reg];
                const saved_sp = f.sp;
                defer f.regs[ex.reg] = saved_reg;
                const iter = ex.iter;
                switch (iter.kind) {
                    .range => {
                        const lo: i64 = @bitCast(try f.execExpr(iter.expr));
                        const hi: i64 = @bitCast(try f.execExpr(iter.expr2));
                        f.sp = saved_sp;
                        var x = lo;
                        while (x <= hi) : (x += 1) {
                            f.regs[ex.reg] = @bitCast(x);
                            try execAction(f, ex.body, cur_rest, ctx);
                            f.sp = saved_sp;
                            if (ctx.stopped()) return;
                        }
                    },
                    .const_set => {
                        const cs = &f.prog.const_sets[iter.set_id];
                        if (cs.is_range) {
                            var x = cs.lo;
                            while (x <= cs.hi) : (x += 1) {
                                f.regs[ex.reg] = @bitCast(x);
                                try execAction(f, ex.body, cur_rest, ctx);
                                f.sp = saved_sp;
                                if (ctx.stopped()) return;
                            }
                        } else {
                            for (0..cs.count) |i| {
                                const off = cs.offset + @as(u32, @intCast(i)) * cs.elem_stride;
                                if (cs.is_scalar) {
                                    f.regs[ex.reg] = cs.elem_td.readScalar(f.prog.const_pool.ptr + off);
                                } else {
                                    f.regs[ex.reg] = Frame.regFromPtr(f.prog.const_pool.ptr + off);
                                }
                                try execAction(f, ex.body, cur_rest, ctx);
                                f.sp = saved_sp;
                                if (ctx.stopped()) return;
                            }
                        }
                    },
                    .bitset => {
                        const bits = try f.execExpr(iter.expr);
                        f.sp = saved_sp;
                        const d = &f.prog.layout.doms[iter.dom];
                        var rem = bits;
                        while (rem != 0) : (rem &= rem - 1) {
                            const bi: usize = @ctz(rem);
                            f.regs[ex.reg] = d.scalarAtFor(bi, iter.elem_td);
                            try execAction(f, ex.body, cur_rest, ctx);
                            f.sp = saved_sp;
                            if (ctx.stopped()) return;
                        }
                    },
                    .wide_bitset => {
                        const set_ptr = Frame.ptrFromReg(try f.execExpr(iter.expr));
                        const set_sp = f.sp;
                        const d = &f.prog.layout.doms[iter.dom];
                        var pos: usize = 0;
                        while (Frame.nextWbsBit(set_ptr, iter.words, pos)) |bi| {
                            pos = bi + 1;
                            if (iter.elem_td.isScalar()) {
                                f.regs[ex.reg] = d.scalarAtFor(bi, iter.elem_td);
                            } else {
                                f.regs[ex.reg] = Frame.regFromPtr(d.bytesAt(bi).ptr);
                            }
                            try execAction(f, ex.body, cur_rest, ctx);
                            f.sp = set_sp;
                            if (ctx.stopped()) return;
                        }
                        f.sp = saved_sp;
                    },
                    .seq_elems => {
                        const seq_ptr = Frame.ptrFromReg(try f.execExpr(iter.expr));
                        const set_sp = f.sp;
                        const len: usize = if (iter.len_bytes == 1) seq_ptr[0] else std.mem.readInt(u16, seq_ptr[0..2], .little);
                        for (0..len) |i| {
                            const src = seq_ptr + iter.len_bytes + i * iter.elem_td.size;
                            if (iter.elem_td.isScalar()) {
                                f.regs[ex.reg] = iter.elem_td.readScalar(src);
                            } else {
                                f.regs[ex.reg] = Frame.regFromPtr(src);
                            }
                            try execAction(f, ex.body, cur_rest, ctx);
                            f.sp = set_sp;
                            if (ctx.stopped()) return;
                        }
                        f.sp = saved_sp;
                    },
                    .setminus_one => {
                        const excl_raw = try f.execExpr(iter.expr);
                        f.sp = saved_sp;
                        const cs = &f.prog.const_sets[iter.set_id];
                        if (cs.is_range) {
                            const excl: i64 = @bitCast(excl_raw);
                            var x = cs.lo;
                            while (x <= cs.hi) : (x += 1) {
                                if (x == excl) continue;
                                f.regs[ex.reg] = @bitCast(x);
                                try execAction(f, ex.body, cur_rest, ctx);
                                f.sp = saved_sp;
                                if (ctx.stopped()) return;
                            }
                        } else {
                            for (0..cs.count) |i| {
                                const off = cs.offset + @as(u32, @intCast(i)) * cs.elem_stride;
                                const raw = cs.elem_td.readScalar(f.prog.const_pool.ptr + off);
                                if (raw == excl_raw) continue;
                                f.regs[ex.reg] = raw;
                                try execAction(f, ex.body, cur_rest, ctx);
                                f.sp = saved_sp;
                                if (ctx.stopped()) return;
                            }
                        }
                    },
                    .dom_all => return error.VmBailout,
                }
                return;
            },
            .if_else => |ie| {
                const saved_sp = f.sp;
                const c = try f.execExpr(ie.cond);
                f.sp = saved_sp;
                if ((c & 1) != 0) try execAction(f, ie.then_n, cur_rest, ctx) else try execAction(f, ie.else_n, cur_rest, ctx);
                return;
            },
            .let_bind => |lb| {
                const saved_reg = f.regs[lb.reg];
                const saved_sp = f.sp;
                f.regs[lb.reg] = try f.execExpr(lb.expr);
                try execAction(f, lb.body, cur_rest, ctx);
                f.regs[lb.reg] = saved_reg;
                f.sp = saved_sp;
                return;
            },
            .label => |lbl| {
                const saved_lbl = f.cur_label;
                f.cur_label = lbl.cov_id;
                try execAction(f, lbl.body, cur_rest, ctx);
                f.cur_label = saved_lbl;
                return;
            },
        }
        if (advance) {
            if (cur_rest) |r| {
                cur_id = r.items[0];
                if (r.items.len == 1) {
                    cur_rest = r.prev;
                } else {
                    const nr = Rest{ .items = r.items[1..], .prev = r.prev };
                    try execAction(f, cur_id, &nr, ctx);
                    return;
                }
            } else {
                try ctx.emit(f);
                return;
            }
        }
    }
}

inline fn execRest(f: *Frame, rest: ?*const Rest, ctx: anytype) Error!void {
    if (rest) |r| {
        if (r.items.len == 1) {
            try execAction(f, r.items[0], r.prev, ctx);
        } else {
            const next_r = Rest{ .items = r.items[1..], .prev = r.prev };
            try execAction(f, r.items[0], &next_r, ctx);
        }
    } else {
        try ctx.emit(f);
    }
}

inline fn checkInvariantsF(prog: *const CompiledProgram, state_bytes: []const u8, f: *Frame) Error!?[]const u8 {
    if (prog.invariants.len == 0) return null;
    f.prog = prog;
    f.cur = state_bytes;
    f.next = &.{};
    f.init_mode = true;
    for (prog.invariants, prog.invariant_names) |eid, name| {
        f.sp = 0;
        const ok = try f.execExpr(eid);
        if ((ok & 1) == 0) return name;
    }
    return null;
}

inline fn checkConstraintsF(prog: *const CompiledProgram, cur: []const u8, next: []const u8, init_mode: bool, f: *Frame) Error!bool {
    if (prog.fast_constraints.len == 0 and prog.constraints.len == 0 and (init_mode or prog.action_constraints.len == 0)) return true;
    if (!init_mode and prog.action_constraints.len > 0) {
        f.prog = prog;
        f.cur = cur;
        f.next = @constCast(next);
        f.init_mode = false;
        f.assigned = prog.layout.all_vars_mask;
        for (prog.action_constraints) |eid| {
            f.sp = 0;
            if (((try f.execExpr(eid)) & 1) == 0) return false;
        }
    }
    if (prog.fast_constraints.len > 0) {
        @setRuntimeSafety(false);
        for (prog.fast_constraints) |fc| {
            switch (fc) {
                .var_cmp => |v| {
                    if (!evalCmp(v.cmp, v.kind.read(next.ptr + v.offset), v.imm)) return false;
                },
                .df_all_cmp => |d| {
                    const esz = d.kind.byteSize();
                    const p = next.ptr + d.df_off;
                    var i: usize = 0;
                    while (i < d.dom_len) : (i += 1) {
                        if (!evalCmp(d.cmp, d.kind.read(p + i * esz), d.imm)) return false;
                    }
                },
            }
        }
        return true;
    }
    if (prog.constraints.len > 0) {
        f.prog = prog;
        f.cur = next;
        f.next = &.{};
        f.init_mode = true;
        for (prog.constraints) |eid| {
            f.sp = 0;
            if (((try f.execExpr(eid)) & 1) == 0) return false;
        }
    }
    return true;
}

inline fn checkInvariants(prog: *const CompiledProgram, state_bytes: []const u8) Error!?[]const u8 {
    if (prog.invariants.len == 0) return null;
    var f: Frame = undefined;
    return checkInvariantsF(prog, state_bytes, &f);
}

inline fn checkConstraints(prog: *const CompiledProgram, cur: []const u8, next: []const u8, init_mode: bool) Error!bool {
    if (prog.fast_constraints.len == 0 and prog.constraints.len == 0 and (init_mode or prog.action_constraints.len == 0)) return true;
    var f: Frame = undefined;
    return checkConstraintsF(prog, cur, next, init_mode, &f);
}

// ============================================================ BFS Runner

fn nowNs(io: std.Io) i96 {
    return std.Io.Timestamp.now(io, .awake).nanoseconds;
}

fn runProgram(prog: *const CompiledProgram, opts: check.Options) Error!check.Result {
    var res = try runFast(prog, opts);
    // On invariant or deadlock violation, re-run with keep_parents = true to
    // reconstruct exact counterexample trace & action labels.
    if (res.outcome == .invariant or res.outcome == .deadlock) {
        if (runWithParents(prog, opts)) |pres| {
            res = pres;
        } else |e| switch (e) {
            error.VmBailout => return error.VmBailout,
            error.OutOfMemory => return error.OutOfMemory,
        }
    }
    // Evaluate POSTCONDITION if search succeeded cleanly.
    if (prog.p.postcondition) |pn| if (res.outcome == .ok) {
        const pa = std.heap.page_allocator;
        var pc_arena = std.heap.ArenaAllocator.init(pa);
        defer pc_arena.deinit();
        var pc = E.Ctx{ .p = prog.p, .a = pc_arena.allocator(), .next = &.{} };
        const ok = pc.evalBool(pn, null) catch |e| switch (e) {
            error.EvalFailed => {
                res.outcome = .eval_error;
                res.err_msg = pa.dupe(u8, pc.err_msg) catch "";
                res.err_line = pc.err_line;
                return res;
            },
            else => return error.VmBailout,
        };
        if (!ok) {
            res.outcome = .invariant;
            res.bad_invariant = prog.p.postcondition_name;
        }
    };
    return res;
}

fn runFast(prog: *const CompiledProgram, opts: check.Options) Error!check.Result {
    const sb = prog.layout.state_bytes;
    const pa = std.heap.page_allocator;
    const t_start = nowNs(opts.io);
    const nthreads = @max(@as(usize, 1), opts.threads);

    var visited = rt.Visited.initMode(1 << 16, false, true) catch return error.OutOfMemory;
    visited.max_mem_bytes = opts.max_mem_bytes orelse 0;
    defer visited.deinit();

    var res = check.Result{};
    const next_buf = try pa.alloc(u8, sb);
    defer pa.free(next_buf);

    // 1. Initial states (single-threaded)
    var cur_frontier: std.ArrayList(u8) = .empty;
    defer cur_frontier.deinit(pa);
    var next_frontier: std.ArrayList(u8) = .empty;
    defer next_frontier.deinit(pa);

    const InitSink = struct {
        prog: *const CompiledProgram,
        visited: *rt.Visited,
        frontier: *std.ArrayList(u8),
        res: *check.Result,
        opts: check.Options,
        generated: u64 = 0,
        distinct: u64 = 0,
        stop: bool = false,

        inline fn stopped(s: *const @This()) bool {
            return s.stop;
        }

        fn emit(s: *@This(), f: *Frame) Error!void {
            if (s.stop) return;
            if (f.assigned != s.prog.layout.all_vars_mask) return error.VmBailout;
            s.generated += 1;
            const in_model = try checkConstraints(s.prog, f.cur, f.next, true);
            if (!in_model) {
                if (try checkInvariants(s.prog, f.next)) |name| {
                    s.res.outcome = .invariant;
                    s.res.bad_invariant = name;
                    s.res.bad_out = true;
                    s.stop = true;
                }
                return;
            }
            const fp = hashState(f.next);
            const is_new = s.visited.insertOwned(fp) catch |e| switch (e) {
                error.MaxMemExceeded => {
                    s.res.outcome = .bound;
                    s.res.bound = .maxmem;
                    s.res.peak_rss_bytes = rt.currentRssBytes();
                    s.res.max_mem_bytes = s.opts.max_mem_bytes orelse 0;
                    s.stop = true;
                    return;
                },
                else => return error.OutOfMemory,
            };
            if (!is_new) return;
            if (try checkInvariants(s.prog, f.next)) |name| {
                s.res.outcome = .invariant;
                s.res.bad_invariant = name;
                s.res.bad_fp = fp;
                s.stop = true;
                return;
            }
            s.distinct += 1;
            try s.frontier.appendSlice(std.heap.page_allocator, f.next);
        }
    };

    var init_sink = InitSink{
        .prog = prog,
        .visited = &visited,
        .frontier = &cur_frontier,
        .res = &res,
        .opts = opts,
    };
    var init_frame = Frame{
        .prog = prog,
        .cur = &.{},
        .next = next_buf,
        .init_mode = true,
    };
    try execAction(&init_frame, prog.init_root, null, &init_sink);
    res.generated += init_sink.generated;
    res.distinct += init_sink.distinct;
    if (res.distinct > 0) res.depth = 1;
    if (res.outcome != .ok or cur_frontier.items.len == 0) {
        res.queue_left = cur_frontier.items.len / sb;
        return res;
    }

    // 2. Single-threaded or Multi-threaded Partitioned-Owner BFS
    if (nthreads == 1) {
        try bfsSingle(prog, opts, &visited, &cur_frontier, &next_frontier, next_buf, t_start, &res);
    } else {
        try bfsParallel(prog, opts, nthreads, &visited, &cur_frontier, &next_frontier, t_start, &res);
    }
    return res;
}

fn checkLevelBounds(opts: check.Options, t_start: i96, res: *check.Result, queue_len: usize) bool {
    if (opts.budget_s) |b| if (@as(f64, @floatFromInt(nowNs(opts.io) - t_start)) / 1e9 > b) {
        res.outcome = .budget;
        res.queue_left = queue_len;
        return true;
    };
    if (opts.progress) |pg| pg.f(pg.ctx, .{
        .depth = res.depth,
        .generated = res.generated,
        .distinct = res.distinct,
        .queue = queue_len,
    });
    const stop_at: check.Bound = if (opts.max_depth != null and res.depth >= opts.max_depth.?)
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
        res.queue_left = queue_len;
        return true;
    }
    return false;
}

fn bfsSingle(
    prog: *const CompiledProgram,
    opts: check.Options,
    visited: *rt.Visited,
    cur_frontier: *std.ArrayList(u8),
    next_frontier: *std.ArrayList(u8),
    next_buf: []u8,
    t_start: i96,
    res: *check.Result,
) Error!void {
    const pa = std.heap.page_allocator;
    const sb = prog.layout.state_bytes;

    const Sink = struct {
        prog: *const CompiledProgram,
        visited: *rt.Visited,
        next_frontier: *std.ArrayList(u8),
        res: *check.Result,
        opts: check.Options,
        aux: *Frame,
        out_ptr: [*]u8 = undefined,
        out_len: usize = 0,
        out_cap: usize = 0,
        generated: u64 = 0,
        distinct: u64 = 0,
        has_succ: bool = false,
        stop: bool = false,

        inline fn stopped(s: *const @This()) bool {
            return s.stop;
        }

        fn emit(s: *@This(), f: *Frame) Error!void {
            if (s.stop) return;
            const pr = s.prog;
            if (f.assigned != pr.layout.all_vars_mask) return error.VmBailout;
            s.generated += 1;
            s.has_succ = true;
            if (pr.fast_constraints.len > 0 or pr.constraints.len > 0 or pr.action_constraints.len > 0) {
                const in_model = try checkConstraintsF(pr, f.cur, f.next, false, s.aux);
                if (!in_model) {
                    if (try checkInvariantsF(pr, f.next, s.aux)) |name| {
                        s.res.outcome = .invariant;
                        s.res.bad_invariant = name;
                        s.res.bad_out = true;
                        s.stop = true;
                    }
                    return;
                }
            }
            const fp = hashState(f.next);
            const is_new = s.visited.insertOwned(fp) catch |e| switch (e) {
                error.MaxMemExceeded => {
                    s.res.outcome = .bound;
                    s.res.bound = .maxmem;
                    s.res.peak_rss_bytes = rt.currentRssBytes();
                    s.res.max_mem_bytes = s.opts.max_mem_bytes orelse 0;
                    s.stop = true;
                    return;
                },
                else => return error.OutOfMemory,
            };
            if (!is_new) return;
            if (pr.invariants.len > 0) {
                if (try checkInvariantsF(pr, f.next, s.aux)) |name| {
                    s.res.outcome = .invariant;
                    s.res.bad_invariant = name;
                    s.res.bad_fp = fp;
                    s.stop = true;
                    return;
                }
            }
            s.distinct += 1;
            if (s.opts.max_states != null and s.distinct >= s.opts.max_states.?) {
                s.res.outcome = .bound;
                s.res.bound = .maxstates;
                s.stop = true;
                return;
            }
            const flen = f.next.len;
            if (s.out_len + flen > s.out_cap) {
                s.next_frontier.items.len = s.out_len;
                try s.next_frontier.ensureUnusedCapacity(std.heap.page_allocator, @max(flen, 64 * 1024));
                s.out_ptr = s.next_frontier.items.ptr;
                s.out_cap = s.next_frontier.capacity;
            }
            copyBytes(s.out_ptr + s.out_len, f.next.ptr, flen);
            s.out_len += flen;
        }
    };

    var aux_frame: Frame = undefined;
    var sink = Sink{
        .prog = prog,
        .visited = visited,
        .next_frontier = next_frontier,
        .res = res,
        .opts = opts,
        .aux = &aux_frame,
    };
    sink.distinct = res.distinct;

    while (cur_frontier.items.len > 0) {
        const count = cur_frontier.items.len / sb;
        if (checkLevelBounds(opts, t_start, res, count)) return;
        next_frontier.clearRetainingCapacity();
        sink.out_ptr = next_frontier.items.ptr;
        sink.out_len = 0;
        sink.out_cap = next_frontier.capacity;

        var frame = Frame{
            .prog = prog,
            .cur = &.{},
            .next = next_buf,
            .init_mode = false,
        };
        var i: usize = 0;
        while (i < count) : (i += 1) {
            if ((i & 4095) == 0 and i > 0) {
                if (opts.deadline_ns != null and nowNs(opts.io) >= opts.deadline_ns.?) {
                    next_frontier.items.len = sink.out_len;
                    res.outcome = .bound;
                    res.bound = .timeout;
                    res.generated += sink.generated;
                    res.distinct = sink.distinct;
                    res.queue_left = (count - i) + (next_frontier.items.len / sb);
                    return;
                }
                if (rt.overMaxMem(opts.max_mem_bytes, 0)) {
                    next_frontier.items.len = sink.out_len;
                    res.outcome = .bound;
                    res.bound = .maxmem;
                    res.peak_rss_bytes = rt.currentRssBytes();
                    res.max_mem_bytes = opts.max_mem_bytes orelse 0;
                    res.generated += sink.generated;
                    res.distinct = sink.distinct;
                    res.queue_left = (count - i) + (next_frontier.items.len / sb);
                    return;
                }
            }
            frame.cur = cur_frontier.items[i * sb ..][0..sb];
            frame.assigned = 0;
            frame.sp = 0;
            sink.has_succ = false;
            execAction(&frame, prog.next_root, null, &sink) catch |e| {
                next_frontier.items.len = sink.out_len;
                return e;
            };
            if (!sink.stop and opts.check_deadlock and !sink.has_succ) {
                res.outcome = .deadlock;
                res.bad_fp = hashState(frame.cur);
                sink.stop = true;
            }
            if (sink.stop) {
                next_frontier.items.len = sink.out_len;
                res.generated += sink.generated;
                res.distinct = sink.distinct;
                res.queue_left = (count - i - 1) + (next_frontier.items.len / sb);
                return;
            }
        }
        next_frontier.items.len = sink.out_len;
        res.generated += sink.generated;
        sink.generated = 0;
        res.distinct = sink.distinct;
        std.mem.swap(std.ArrayList(u8), cur_frontier, next_frontier);
        if (cur_frontier.items.len > 0) res.depth += 1;
    }
    _ = pa;
    res.queue_left = 0;
}

const outbox_chunk_bytes: usize = 16 * 1024;

const ParShared = struct {
    prog: *const CompiledProgram,
    opts: check.Options,
    visited: *rt.Visited,
    nthreads: usize,
    workers: []PWorker = &.{},
    owner_locks: []std.atomic.Value(bool) = &.{},
    barrier: rt.Barrier = .{},
    level_barrier: rt.Barrier = .{},
    pool_stop: std.atomic.Value(bool) = .init(false),
    stop: std.atomic.Value(bool) = .init(false),
    fail_lock: std.atomic.Value(bool) = .init(false),
    outcome: check.Outcome = .ok,
    bad_inv: []const u8 = "",
    bad_fp: u64 = 0,
    bad_out: bool = false,
    bound_hit: std.atomic.Value(u8) = .init(0),

    fn recordFail(sh: *ParShared, out: check.Outcome, inv: []const u8, fp: u64, is_out: bool) void {
        while (sh.fail_lock.swap(true, .acquire)) std.atomic.spinLoopHint();
        defer sh.fail_lock.store(false, .release);
        if (sh.outcome == .ok) {
            sh.outcome = out;
            sh.bad_inv = inv;
            sh.bad_fp = fp;
            sh.bad_out = is_out;
            sh.stop.store(true, .monotonic);
        }
    }
};

const PWorker = struct {
    id: usize,
    sh: *ParShared,
    /// Owner-partitioned outboxes: `outboxes[owner]` contains `(fp: u64, state: [sb]u8)`.
    outboxes: []std.ArrayList(u8),
    /// Newly discovered states for the next frontier owned by this worker.
    next_local: std.ArrayList(u8) = .empty,
    /// Current frontier slice assigned to this worker on the next level.
    cur_local: std.ArrayList(u8) = .empty,
    next_buf: []u8,
    aux: Frame = undefined,
    generated: u64 = 0,
    distinct_added: u64 = 0,
    err: ?Error = null,
    has_succ: bool = false,
    stop_local: bool = false,

    inline fn stopped(w: *const PWorker) bool {
        return w.stop_local or w.sh.stop.load(.monotonic);
    }

    fn flushOutbox(w: *PWorker, owner: usize) void {
        const sh = w.sh;
        var ob = &w.outboxes[owner];
        if (ob.items.len == 0) return;
        const sbytes = sh.prog.layout.state_bytes;
        const esz = 8 + @as(usize, sbytes);
        var lock = &sh.owner_locks[owner];
        while (lock.swap(true, .acquire)) std.atomic.spinLoopHint();
        defer lock.store(false, .release);
        var dst_w = &sh.workers[owner];
        var added: u64 = 0;
        var off: usize = 0;
        while (off + esz <= ob.items.len) : (off += esz) {
            if (sh.stop.load(.monotonic)) break;
            const fp = std.mem.readInt(u64, ob.items[off..][0..8], .little);
            const st_bytes = ob.items[off + 8 ..][0..sbytes];
            const is_new = sh.visited.insertOwned(fp) catch |e| switch (e) {
                error.MaxMemExceeded => {
                    _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(check.Bound.maxmem), .monotonic, .monotonic);
                    sh.stop.store(true, .monotonic);
                    break;
                },
                else => {
                    w.err = error.OutOfMemory;
                    sh.stop.store(true, .monotonic);
                    break;
                },
            };
            if (!is_new) continue;
            if (checkInvariantsF(sh.prog, st_bytes, &w.aux)) |name_opt| {
                if (name_opt) |name| {
                    sh.recordFail(.invariant, name, fp, false);
                    break;
                }
            } else |e| {
                w.err = e;
                sh.stop.store(true, .monotonic);
                break;
            }
            added += 1;
            dst_w.next_local.appendSlice(std.heap.page_allocator, st_bytes) catch {
                w.err = error.OutOfMemory;
                sh.stop.store(true, .monotonic);
                break;
            };
        }
        w.distinct_added += added;
        ob.clearRetainingCapacity();
    }

    fn emit(w: *PWorker, f: *Frame) Error!void {
        if (w.stopped()) return;
        if (f.assigned != w.sh.prog.layout.all_vars_mask) return error.VmBailout;
        w.generated += 1;
        w.has_succ = true;
        const in_model = try checkConstraintsF(w.sh.prog, f.cur, f.next, false, &w.aux);
        if (!in_model) {
            if (try checkInvariantsF(w.sh.prog, f.next, &w.aux)) |name| {
                w.sh.recordFail(.invariant, name, 0, true);
                w.stop_local = true;
            }
            return;
        }
        const fp = hashState(f.next);
        const owner = rt.Visited.shardOwner(rt.Visited.shardIdx(rt.normFp(fp)), w.sh.nthreads);
        var ob = &w.outboxes[owner];
        const esz = 8 + f.next.len;
        if (ob.items.len + esz > outbox_chunk_bytes) {
            w.flushOutbox(owner);
            if (w.err) |e| return e;
            if (w.stopped()) return;
        }
        const old = ob.items.len;
        try ob.ensureUnusedCapacity(std.heap.smp_allocator, esz);
        ob.items.len = old + esz;
        const dst = ob.items[old..][0..esz];
        std.mem.writeInt(u64, dst[0..8], fp, .little);
        @memcpy(dst[8..], f.next);
    }

    fn stepExpandAndDrain(w: *PWorker) void {
        w.generated = 0;
        w.distinct_added = 0;
        w.stop_local = false;
        w.err = null;
        for (w.outboxes) |*ob| ob.clearRetainingCapacity();

        const sh = w.sh;
        const sbytes = sh.prog.layout.state_bytes;
        const slice = w.cur_local.items;
        const cnt = slice.len / sbytes;

        var frame = Frame{
            .prog = sh.prog,
            .cur = &.{},
            .next = w.next_buf,
            .init_mode = false,
        };
        var i: usize = 0;
        while (i < cnt) : (i += 1) {
            if ((i & 4095) == 0 and i > 0) {
                if (sh.opts.deadline_ns != null and nowNs(sh.opts.io) >= sh.opts.deadline_ns.?) {
                    _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(check.Bound.timeout), .monotonic, .monotonic);
                    sh.stop.store(true, .monotonic);
                    break;
                }
                if (rt.overMaxMem(sh.opts.max_mem_bytes, 0)) {
                    _ = sh.bound_hit.cmpxchgStrong(0, @backingInt(check.Bound.maxmem), .monotonic, .monotonic);
                    sh.stop.store(true, .monotonic);
                    break;
                }
            }
            if (w.stopped()) break;
            frame.cur = slice[i * sbytes ..][0..sbytes];
            frame.assigned = 0;
            frame.sp = 0;
            w.has_succ = false;
            execAction(&frame, sh.prog.next_root, null, w) catch |e| {
                w.err = e;
                sh.stop.store(true, .monotonic);
                break;
            };
            if (!w.stopped() and sh.opts.check_deadlock and !w.has_succ) {
                sh.recordFail(.deadlock, "", hashState(frame.cur), false);
                break;
            }
        }
        // Flush any remaining bounded outbox chunks immediately (own first, then peers).
        if (w.err == null and !sh.stop.load(.monotonic)) {
            w.flushOutbox(w.id);
            for (0..sh.nthreads) |owner| {
                if (owner != w.id) w.flushOutbox(owner);
            }
        }
    }

    fn poolLoop(w: *PWorker) void {
        const sh = w.sh;
        while (true) {
            sh.level_barrier.wait(sh.opts.io, sh.nthreads);
            if (sh.pool_stop.load(.acquire)) return;
            w.stepExpandAndDrain();
            sh.level_barrier.wait(sh.opts.io, sh.nthreads);
        }
    }
};

fn bfsParallel(
    prog: *const CompiledProgram,
    opts: check.Options,
    nthreads: usize,
    visited: *rt.Visited,
    cur_frontier: *std.ArrayList(u8),
    next_frontier: *std.ArrayList(u8),
    t_start: i96,
    res: *check.Result,
) Error!void {
    const pa = std.heap.page_allocator;
    const sb = prog.layout.state_bytes;
    const entry_sz = 8 + @as(usize, sb);

    _ = entry_sz;
    var sh = ParShared{
        .prog = prog,
        .opts = opts,
        .visited = visited,
        .nthreads = nthreads,
    };

    const owner_locks = try pa.alloc(std.atomic.Value(bool), nthreads);
    defer pa.free(owner_locks);
    for (owner_locks) |*lk| lk.* = .init(false);
    sh.owner_locks = owner_locks;

    const workers = try pa.alloc(PWorker, nthreads);
    defer pa.free(workers);
    sh.workers = workers;
    for (workers, 0..) |*w, i| {
        const obs = try pa.alloc(std.ArrayList(u8), nthreads);
        for (obs) |*ob| ob.* = .empty;
        w.* = .{
            .id = i,
            .sh = &sh,
            .outboxes = obs,
            .next_buf = try pa.alloc(u8, sb),
        };
    }
    defer for (workers) |*w| {
        for (w.outboxes) |*ob| ob.deinit(std.heap.smp_allocator);
        pa.free(w.outboxes);
        w.next_local.deinit(pa);
        w.cur_local.deinit(pa);
        pa.free(w.next_buf);
    };

    // Distribute initial frontier across workers evenly.
    {
        const total_init = cur_frontier.items.len / sb;
        for (0..total_init) |i| {
            const wi = i % nthreads;
            try workers[wi].cur_local.appendSlice(pa, cur_frontier.items[i * sb ..][0..sb]);
        }
        cur_frontier.clearAndFree(pa);
    }

    const pool = try pa.alloc(std.Thread, nthreads - 1);
    defer pa.free(pool);
    var pool_live = false;
    defer if (pool_live) {
        pool_live = false;
        sh.pool_stop.store(true, .release);
        sh.level_barrier.wait(opts.io, nthreads);
        for (pool) |t| t.join();
    };

    while (true) {
        var total_q: usize = 0;
        for (workers) |*w| total_q += w.cur_local.items.len / sb;
        if (total_q == 0) break;
        if (checkLevelBounds(opts, t_start, res, total_q)) return;

        // Spawn pool once frontier is wide enough.
        if (!pool_live and total_q >= 256) {
            for (pool, workers[1..]) |*t, *w| t.* = std.Thread.spawn(.{}, PWorker.poolLoop, .{w}) catch return error.OutOfMemory;
            pool_live = true;
        }
        if (!pool_live) {
            // Single-threaded fallback for tiny initial levels (also rebalance into worker 0!).
            for (workers[1..]) |*w| {
                try workers[0].cur_local.appendSlice(pa, w.cur_local.items);
                w.cur_local.clearRetainingCapacity();
            }
            var sink_err: ?Error = null;
            for (workers) |*w| w.next_local.clearRetainingCapacity();
            // Run on worker 0 using single-threaded fast path logic
            const total_cnt = workers[0].cur_local.items.len / sb;
            var frame = Frame{ .prog = prog, .cur = &.{}, .next = workers[0].next_buf, .init_mode = false };
            for (workers[0].outboxes) |*ob| ob.clearRetainingCapacity();
            const TinySink = struct {
                sh: *ParShared,
                next_out: *std.ArrayList(u8),
                gen: u64 = 0,
                dist: u64 = 0,
                has_succ: bool = false,
                stop: bool = false,
                inline fn stopped(s: *const @This()) bool {
                    return s.stop;
                }
                fn emit(s: *@This(), f: *Frame) Error!void {
                    if (s.stop) return;
                    if (f.assigned != s.sh.prog.layout.all_vars_mask) return error.VmBailout;
                    s.gen += 1;
                    s.has_succ = true;
                    const in_m = try checkConstraints(s.sh.prog, f.cur, f.next, false);
                    if (!in_m) {
                        if (try checkInvariants(s.sh.prog, f.next)) |name| {
                            s.sh.recordFail(.invariant, name, 0, true);
                            s.stop = true;
                        }
                        return;
                    }
                    const fp = hashState(f.next);
                    const is_new = s.sh.visited.insertOwned(fp) catch |e| switch (e) {
                        error.MaxMemExceeded => {
                            _ = s.sh.bound_hit.cmpxchgStrong(0, @backingInt(check.Bound.maxmem), .monotonic, .monotonic);
                            s.stop = true;
                            return;
                        },
                        else => return error.OutOfMemory,
                    };
                    if (!is_new) return;
                    if (try checkInvariants(s.sh.prog, f.next)) |name| {
                        s.sh.recordFail(.invariant, name, fp, false);
                        s.stop = true;
                        return;
                    }
                    s.dist += 1;
                    try s.next_out.appendSlice(std.heap.page_allocator, f.next);
                }
            };
            var ts = TinySink{ .sh = &sh, .next_out = &workers[0].next_local };
            var i: usize = 0;
            while (i < total_cnt) : (i += 1) {
                frame.cur = workers[0].cur_local.items[i * sb ..][0..sb];
                frame.assigned = 0;
                frame.sp = 0;
                ts.has_succ = false;
                execAction(&frame, prog.next_root, null, &ts) catch |e| {
                    sink_err = e;
                    break;
                };
                if (!ts.stop and opts.check_deadlock and !ts.has_succ) {
                    sh.recordFail(.deadlock, "", hashState(frame.cur), false);
                    ts.stop = true;
                }
                if (ts.stop) break;
            }
            if (sink_err) |e| return e;
            res.generated += ts.gen;
            res.distinct += ts.dist;
            // Re-distribute newly produced states evenly across all workers for next level.
            for (workers) |*w| w.cur_local.clearRetainingCapacity();
            const ncnt = workers[0].next_local.items.len / sb;
            for (0..ncnt) |k| {
                try workers[k % nthreads].cur_local.appendSlice(pa, workers[0].next_local.items[k * sb ..][0..sb]);
            }
        } else {
            for (workers) |*w| w.next_local.clearRetainingCapacity();
            sh.level_barrier.wait(opts.io, nthreads);
            workers[0].stepExpandAndDrain();
            sh.level_barrier.wait(opts.io, nthreads);

            for (workers) |*w| {
                if (w.err) |e| return e;
                res.generated += w.generated;
                res.distinct += w.distinct_added;
            }
            for (workers) |*w| {
                std.mem.swap(std.ArrayList(u8), &w.cur_local, &w.next_local);
            }
        }

        if (sh.outcome != .ok) {
            res.outcome = sh.outcome;
            res.bad_invariant = sh.bad_inv;
            res.bad_fp = sh.bad_fp;
            res.bad_out = sh.bad_out;
            return;
        }
        const bh = sh.bound_hit.load(.monotonic);
        if (bh != 0) {
            res.outcome = .bound;
            res.bound = @fromBackingInt(@intCast(bh));
            if (res.bound == .maxmem) {
                res.peak_rss_bytes = rt.currentRssBytes();
                res.max_mem_bytes = opts.max_mem_bytes orelse 0;
            }
            return;
        }
        var next_q: usize = 0;
        for (workers) |*w| next_q += w.cur_local.items.len / sb;
        if (next_q > 0) res.depth += 1;
    }
    _ = next_frontier;
    res.queue_left = 0;
}

// ============================================================ Parent-Tracked Replay

fn runWithParents(prog: *const CompiledProgram, opts: check.Options) Error!check.Result {
    const sb = prog.layout.state_bytes;
    const pa = std.heap.page_allocator;
    var res = check.Result{};

    var visited = rt.Visited.initOpts(1 << 16, true) catch return error.OutOfMemory;
    visited.max_mem_bytes = opts.max_mem_bytes orelse 0;
    defer visited.deinit();

    var cur_frontier: std.ArrayList(u8) = .empty;
    defer cur_frontier.deinit(pa);
    var next_frontier: std.ArrayList(u8) = .empty;
    defer next_frontier.deinit(pa);
    const next_buf = try pa.alloc(u8, sb);
    defer pa.free(next_buf);
    var bad_bytes: ?[]u8 = null;
    defer if (bad_bytes) |bb| pa.free(bb);
    var bad_parent_fp: u64 = 0;

    const Sink = struct {
        prog: *const CompiledProgram,
        visited: *rt.Visited,
        frontier: *std.ArrayList(u8),
        res: *check.Result,
        opts: check.Options,
        bad_bytes: *?[]u8,
        bad_parent_fp: *u64,
        cur_fp: u64 = 0,
        init_mode: bool = true,
        generated: u64 = 0,
        distinct: u64 = 0,
        has_succ: bool = false,
        stop: bool = false,

        inline fn stopped(s: *const @This()) bool {
            return s.stop;
        }

        fn emit(s: *@This(), f: *Frame) Error!void {
            if (s.stop) return;
            if (f.assigned != s.prog.layout.all_vars_mask) return error.VmBailout;
            s.generated += 1;
            s.has_succ = true;
            const in_model = try checkConstraints(s.prog, f.cur, f.next, s.init_mode);
            if (!in_model) {
                if (try checkInvariants(s.prog, f.next)) |name| {
                    s.res.outcome = .invariant;
                    s.res.bad_invariant = name;
                    s.res.bad_out = true;
                    s.res.bad_parent = s.cur_fp;
                    s.res.bad_fp = hashState(f.next);
                    const cp = try std.heap.page_allocator.dupe(u8, f.next);
                    s.bad_bytes.* = cp;
                    s.bad_parent_fp.* = s.cur_fp;
                    s.stop = true;
                }
                return;
            }
            const fp = hashState(f.next);
            const norm_parent = if (s.cur_fp == 0) 0 else rt.normFp(s.cur_fp);
            const is_new = s.visited.insertNoCount(fp, norm_parent);
            if (!is_new) return;
            _ = s.visited.count.fetchAdd(1, .monotonic);
            if (try checkInvariants(s.prog, f.next)) |name| {
                s.res.outcome = .invariant;
                s.res.bad_invariant = name;
                s.res.bad_fp = fp;
                s.bad_bytes.* = try std.heap.page_allocator.dupe(u8, f.next);
                s.stop = true;
                return;
            }
            s.distinct += 1;
            try s.frontier.appendSlice(std.heap.page_allocator, f.next);
        }
    };

    var sink = Sink{
        .prog = prog,
        .visited = &visited,
        .frontier = &cur_frontier,
        .res = &res,
        .opts = opts,
        .bad_bytes = &bad_bytes,
        .bad_parent_fp = &bad_parent_fp,
    };

    // Initial states
    var init_frame = Frame{ .prog = prog, .cur = &.{}, .next = next_buf, .init_mode = true };
    try execAction(&init_frame, prog.init_root, null, &sink);
    res.generated = sink.generated;
    res.distinct = sink.distinct;
    if (res.distinct > 0) res.depth = 1;

    if (res.outcome == .ok) {
        sink.init_mode = false;
        sink.frontier = &next_frontier;
        while (cur_frontier.items.len > 0) {
            visited.growOverloaded(32) catch |e| switch (e) {
                error.MaxMemExceeded => {
                    res.outcome = .bound;
                    res.bound = .maxmem;
                    return res;
                },
                else => return error.OutOfMemory,
            };
            next_frontier.clearRetainingCapacity();
            const count = cur_frontier.items.len / sb;
            var frame = Frame{ .prog = prog, .cur = &.{}, .next = next_buf, .init_mode = false };
            var i: usize = 0;
            while (i < count) : (i += 1) {
                frame.cur = cur_frontier.items[i * sb ..][0..sb];
                frame.assigned = 0;
                frame.sp = 0;
                sink.cur_fp = hashState(frame.cur);
                sink.has_succ = false;
                try execAction(&frame, prog.next_root, null, &sink);
                if (!sink.stop and opts.check_deadlock and !sink.has_succ) {
                    res.outcome = .deadlock;
                    res.bad_fp = sink.cur_fp;
                    sink.stop = true;
                }
                if (sink.stop) break;
            }
            res.generated = sink.generated;
            res.distinct = sink.distinct;
            if (sink.stop) break;
            std.mem.swap(std.ArrayList(u8), &cur_frontier, &next_frontier);
            if (cur_frontier.items.len > 0) res.depth += 1;
        }
    }

    // Reconstruct trace using VM replay + unpackState!
    if (res.outcome == .invariant or res.outcome == .deadlock) {
        if (res.bad_out) {
            const bad_vals = try unpackState(pa, &prog.layout, bad_bytes.?);
            res.bad_state = bad_vals;
            if (bad_parent_fp == 0) {
                const one = try pa.alloc([]const Value, 1);
                one[0] = bad_vals;
                res.trace = one;
            } else if (visited.path(pa, bad_parent_fp)) |fps| {
                const all = try pa.alloc(u64, fps.len + 1);
                @memcpy(all[0..fps.len], fps);
                all[fps.len] = rt.normFp(res.bad_fp);
                var labs: []u32 = &.{};
                if (replayTrace(prog, all, true, pa, &labs)) |tr| {
                    res.trace = tr;
                    res.trace_labels = labs;
                } else |_| {}
            } else |_| {}
        } else if (visited.path(pa, res.bad_fp)) |fps| {
            var labs: []u32 = &.{};
            if (replayTrace(prog, fps, false, pa, &labs)) |tr| {
                res.trace = tr;
                res.trace_labels = labs;
                if (tr.len > 0) res.bad_state = tr[tr.len - 1];
            } else |_| {}
        } else |_| {}
    }
    return res;
}

fn replayTrace(
    prog: *const CompiledProgram,
    fps: []const u64,
    allow_out: bool,
    a: std.mem.Allocator,
    labels: *[]u32,
) Error![]const []const Value {
    const sb = prog.layout.state_bytes;
    const states = try a.alloc([]const Value, fps.len);
    const labs = try a.alloc(u32, fps.len);
    const cur_buf = try a.alloc(u8, sb);
    defer a.free(cur_buf);
    const next_buf = try a.alloc(u8, sb);
    defer a.free(next_buf);
    const found_buf = try a.alloc(u8, sb);
    defer a.free(found_buf);

    const ReplaySink = struct {
        prog: *const CompiledProgram,
        target: u64,
        init_mode: bool,
        allow_out: bool,
        found_buf: []u8,
        found: bool = false,
        label: u32 = 0,

        inline fn stopped(s: *const @This()) bool {
            return s.found;
        }

        fn emit(s: *@This(), f: *Frame) Error!void {
            if (s.found) return;
            if (f.assigned != s.prog.layout.all_vars_mask) return error.VmBailout;
            if (!s.allow_out) {
                if (!try checkConstraints(s.prog, f.cur, f.next, s.init_mode)) return;
            }
            if (rt.normFp(hashState(f.next)) != s.target) return;
            @memcpy(s.found_buf, f.next);
            s.label = f.cur_label;
            s.found = true;
        }
    };

    for (fps, 0..) |target_fp, k| {
        var rs = ReplaySink{
            .prog = prog,
            .target = rt.normFp(target_fp),
            .init_mode = (k == 0),
            .allow_out = (allow_out and k + 1 == fps.len),
            .found_buf = found_buf,
        };
        var frame = Frame{
            .prog = prog,
            .cur = if (k == 0) &.{} else cur_buf,
            .next = next_buf,
            .init_mode = (k == 0),
        };
        try execAction(&frame, if (k == 0) prog.init_root else prog.next_root, null, &rs);
        if (!rs.found) return error.VmBailout;
        @memcpy(cur_buf, found_buf);
        states[k] = try unpackState(a, &prog.layout, found_buf);
        labs[k] = rs.label;
    }
    labels.* = labs;
    return states;
}

// ============================================================ Unit Tests

const testing = std.testing;
const prep = @import("prep.zig");

fn loadAndCheck(tla: []const u8, cfg_src: []const u8, opts: struct { workers: usize = 1, no_deadlock: bool = false }) !struct { vm: check.Result, ast: check.Result } {
    const a = testing.allocator;
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const aa = arena.allocator();
    var pr: prep.Prep = undefined;
    const rep = @import("format.zig").Rep{ .a = aa, .io = io, .json = false };
    const code = try prep.prepareBuffers(aa, io, .{
        .workers = opts.workers,
        .no_deadlock = opts.no_deadlock,
    }, rep, "Test.tla", "Test.cfg", tla, cfg_src, &pr);
    try testing.expectEqual(@as(u8, 0), code);

    const prog = compile(std.heap.page_allocator, &pr.p) orelse return error.VmDidNotCompile;
    defer prog.deinit();

    const vm_res = try prog.run(.{
        .threads = opts.workers,
        .check_deadlock = !opts.no_deadlock,
        .io = io,
    });
    const ast_res = try check.run(&pr.p, .{
        .threads = opts.workers,
        .check_deadlock = !opts.no_deadlock,
        .io = io,
        .no_vm = true,
    });
    return .{ .vm = vm_res, .ast = ast_res };
}

test "vm: counter spec exact parity with AST interp" {
    const tla =
        \\---- MODULE Test ----
        \\EXTENDS Integers
        \\VARIABLES x, y
        \\TypeOK == x \in 0..10 /\ y \in 0..10
        \\Init == x = 0 /\ y = 0
        \\Next ==
        \\  \/ (x < 10 /\ x' = x + 1 /\ UNCHANGED y)
        \\  \/ (y < 10 /\ y' = y + 1 /\ UNCHANGED x)
        \\Spec == Init /\ [][Next]_<<x, y>>
        \\====
    ;
    const cfg_src = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    const r = try loadAndCheck(tla, cfg_src, .{ .no_deadlock = true });
    try testing.expectEqual(r.ast.outcome, r.vm.outcome);
    try testing.expectEqual(r.ast.distinct, r.vm.distinct);
    try testing.expectEqual(r.ast.generated, r.vm.generated);
    try testing.expectEqual(@as(u64, 121), r.vm.distinct);
}

test "vm: invariant violation trace & deadlock trace match AST interp" {
    const tla_inv =
        \\---- MODULE Test ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Init == x = 0
        \\Next == x < 5 /\ x' = x + 1
        \\Inv == x < 3
        \\====
    ;
    const r1 = try loadAndCheck(tla_inv, "INIT Init\nNEXT Next\nINVARIANT Inv\n", .{ .no_deadlock = true });
    try testing.expectEqual(check.Outcome.invariant, r1.vm.outcome);
    try testing.expectEqualStrings("Inv", r1.vm.bad_invariant);
    try testing.expect(r1.vm.trace != null);
    try testing.expectEqual(@as(usize, 4), r1.vm.trace.?.len);
    try testing.expectEqual(r1.ast.trace.?.len, r1.vm.trace.?.len);

    const r2 = try loadAndCheck(tla_inv, "INIT Init\nNEXT Next\n", .{ .no_deadlock = false });
    try testing.expectEqual(check.Outcome.deadlock, r2.vm.outcome);
    try testing.expect(r2.vm.trace != null);
    try testing.expectEqual(@as(usize, 6), r2.vm.trace.?.len);
}

test "vm: bitset, enum, dom_fn, record, quantifiers, EXCEPT" {
    const tla =
        \\---- MODULE Test ----
        \\EXTENDS Integers, FiniteSets
        \\Nodes == {"a", "b", "c"}
        \\VARIABLES st, seen, tok
        \\TypeOK ==
        \\  /\ st \in [Nodes -> {"idle", "busy"}]
        \\  /\ seen \in SUBSET Nodes
        \\  /\ tok \in [pos: Nodes, q: 0..2]
        \\Init ==
        \\  /\ st = [n \in Nodes |-> "idle"]
        \\  /\ seen = {}
        \\  /\ tok = [pos |-> "a", q |-> 0]
        \\Step(n) ==
        \\  /\ st[n] = "idle"
        \\  /\ st' = [st EXCEPT ![n] = "busy"]
        \\  /\ seen' = seen \cup {n}
        \\  /\ tok' = [tok EXCEPT !.pos = n, !.q = (@ + 1) % 3]
        \\Next == \E n \in Nodes : Step(n)
        \\Inv == Cardinality(seen) <= 3 /\ \A n \in seen : st[n] = "busy"
        \\====
    ;
    const r = try loadAndCheck(tla, "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n", .{ .no_deadlock = true });
    try testing.expectEqual(r.ast.outcome, r.vm.outcome);
    try testing.expectEqual(r.ast.distinct, r.vm.distinct);
    try testing.expectEqual(r.ast.generated, r.vm.generated);
}

test "vm: bounded_seq 2D dom_fn & multi-path EXCEPT" {
    const tla =
        \\---- MODULE Test ----
        \\EXTENDS Integers, Sequences
        \\P == {"p1", "p2"}
        \\VARIABLES net
        \\TypeOK == net \in [P -> [P -> Seq(0..2)]] /\ \A p, q \in P : Len(net[p][q]) <= 2
        \\Init == net = [p \in P |-> [q \in P |-> <<>>]]
        \\Send(p, q) ==
        \\  /\ Len(net[p][q]) < 2
        \\  /\ net' = [net EXCEPT ![p][q] = Append(@, 1)]
        \\Recv(p, q) ==
        \\  /\ net[p][q] # <<>>
        \\  /\ Head(net[p][q]) = 1
        \\  /\ net' = [net EXCEPT ![p][q] = Tail(@)]
        \\Next == \E p \in P, q \in P : Send(p, q) \/ Recv(p, q)
        \\====
    ;
    const r = try loadAndCheck(tla, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n", .{ .no_deadlock = true, .workers = 2 });
    try testing.expectEqual(r.ast.outcome, r.vm.outcome);
    try testing.expectEqual(r.ast.distinct, r.vm.distinct);
    try testing.expectEqual(r.ast.generated, r.vm.generated);
}

test "vm: narrow int overflow triggers clean bailout fallback" {
    const tla =
        \\---- MODULE Test ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Init == x = 0
        \\Next == x < 300 /\ x' = x + 1
        \\====
    ;
    const a = testing.allocator;
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const aa = arena.allocator();
    var pr: prep.Prep = undefined;
    const rep = @import("format.zig").Rep{ .a = aa, .io = io, .json = false };
    const code = try prep.prepareBuffers(aa, io, .{ .no_deadlock = true }, rep, "Ov.tla", "Ov.cfg", tla, "INIT Init\nNEXT Next\n", &pr);
    try testing.expectEqual(@as(u8, 0), code);
    // check.run transparently falls back if VM bails out and returns exact count 301.
    const res = try check.run(&pr.p, .{ .threads = 1, .check_deadlock = false, .io = io });
    try testing.expectEqual(check.Outcome.ok, res.outcome);
    try testing.expectEqual(@as(u64, 301), res.distinct);
}
