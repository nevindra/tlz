//! Runtime for specs compiled to Zig by `tlz --emit-zig`: typed values,
//! one total order (the same as the interpreter's, so CHOOSE agrees), a
//! structural hash, a compact state encoding, set operations, and the
//! level-synchronous multithreaded breadth-first search.
//!
//! Values are plain Zig data: bool, i64, Str/Model (interned ids), records
//! as structs, tuples as @Tuple, sets and sequences as sorted / ordered
//! slices, functions as Fn(K, V). Slices live in a per-state arena.

const std = @import("std");
const G = @import("graph.zig");

pub const Str = enum(u32) { _ };
pub const Model = enum(u32) { _ };

pub fn Fn(comptime K: type, comptime V: type) type {
    return struct {
        keys: []const K, // sorted
        vals: []const V,
        pub const is_fn = true;
    };
}

/// is_model[id]: name id is a model value (printed bare, not quoted)
pub var is_model: []const bool = &.{};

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

pub fn cmp(comptime T: type, a: T, b: T) std.math.Order {
    switch (@typeInfo(T)) {
        .bool => return std.math.order(@intFromBool(a), @intFromBool(b)),
        .int => return std.math.order(a, b),
        .@"enum" => return std.math.order(@intFromEnum(a), @intFromEnum(b)),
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
            inline for (s.field_names, s.field_types) |f, FT| {
                const o = cmp(FT, @field(a, f), @field(b, f));
                if (o != .eq) return o;
            }
            return .eq;
        },
        else => @compileError("no order on " ++ @typeName(T)),
    }
}

pub fn eql(comptime T: type, a: T, b: T) bool {
    switch (@typeInfo(T)) {
        .bool, .int, .@"enum" => return a == b,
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
            inline for (s.field_names, s.field_types) |f, FT| {
                if (!eql(FT, @field(a, f), @field(b, f))) return false;
            }
            return true;
        },
        else => @compileError("no equality on " ++ @typeName(T)),
    }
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
    const m = @as(u128, h ^ x) *% 0x9E3779B97F4A7C15;
    return @as(u64, @truncate(m)) ^ @as(u64, @truncate(m >> 64)) ^ 0x2545F4914F6CDD1D;
}

pub fn hash(comptime T: type, h: u64, v: T) u64 {
    switch (@typeInfo(T)) {
        .bool => return mix(h, @intFromBool(v)),
        .int => return mix(h, @bitCast(@as(i64, v))),
        .@"enum" => return mix(h, @intFromEnum(v)),
        .pointer => |p| {
            var x = mix(h, v.len);
            for (v) |e| x = hash(p.child, x, e);
            return x;
        },
        .@"struct" => |s| {
            var x = h;
            inline for (s.field_names, s.field_types) |f, FT| x = hash(FT, x, @field(v, f));
            return x;
        },
        else => @compileError("no hash on " ++ @typeName(T)),
    }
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

pub fn encodedLen(comptime T: type, v: T) usize {
    switch (@typeInfo(T)) {
        .bool => return 1,
        .int => return varLen(zig(v)),
        .@"enum" => return varLen(@intFromEnum(v)),
        .pointer => |p| {
            var n = varLen(v.len);
            for (v) |e| n += encodedLen(p.child, e);
            return n;
        },
        .@"struct" => |s| {
            var n: usize = 0;
            inline for (s.field_names, s.field_types) |f, FT| n += encodedLen(FT, @field(v, f));
            return n;
        },
        else => @compileError("cannot encode " ++ @typeName(T)),
    }
}

pub fn write(comptime T: type, out: *std.ArrayList(u8), v: T) void {
    switch (@typeInfo(T)) {
        .bool => out.appendAssumeCapacity(@intFromBool(v)),
        .int => putVar(out, zig(v)),
        .@"enum" => putVar(out, @intFromEnum(v)),
        .pointer => |p| {
            putVar(out, v.len);
            for (v) |e| write(p.child, out, e);
        },
        .@"struct" => |s| {
            inline for (s.field_names, s.field_types) |f, FT| write(FT, out, @field(v, f));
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
        switch (@typeInfo(T)) {
            .bool => {
                r.i += 1;
                return r.b[r.i - 1] != 0;
            },
            .int => {
                const z = r.getVar();
                return @bitCast((z >> 1) ^ (0 -% (z & 1)));
            },
            .@"enum" => return @enumFromInt(@as(u32, @intCast(r.getVar()))),
            .pointer => |p| {
                const n = r.getVar();
                const xs = try a.alloc(p.child, n);
                for (xs) |*x| x.* = try r.read(p.child, a);
                return xs;
            },
            .@"struct" => |s| {
                var v: T = undefined;
                inline for (s.field_names, s.field_types) |f, FT| @field(v, f) = try r.read(FT, a);
                return v;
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
    var k: usize = 0;
    for (x) |v| if (!member(T, y, v)) {
        out[k] = v;
        k += 1;
    };
    return out[0..k];
}

pub fn cap(comptime T: type, a: std.mem.Allocator, x: []const T, y: []const T) ![]const T {
    const out = try a.alloc(T, @min(x.len, y.len));
    var k: usize = 0;
    for (x) |v| if (member(T, y, v)) {
        out[k] = v;
        k += 1;
    };
    return out[0..k];
}

pub fn subseteq(comptime T: type, x: []const T, y: []const T) bool {
    if (x.len > y.len) return false;
    for (x) |v| if (!member(T, y, v)) return false;
    return true;
}

pub fn range(a: std.mem.Allocator, lo: i64, hi: i64) ![]const i64 {
    if (hi < lo) return &.{};
    const xs = try a.alloc(i64, @intCast(hi - lo + 1));
    for (xs, 0..) |*x, i| x.* = lo + @as(i64, @intCast(i));
    return xs;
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

pub fn fnSet(comptime K: type, comptime V: type, a: std.mem.Allocator, f: Fn(K, V), i: usize, v: V) !Fn(K, V) {
    const vs = try a.dupe(V, f.vals);
    vs[i] = v;
    return .{ .keys = f.keys, .vals = vs };
}

pub fn append(comptime T: type, a: std.mem.Allocator, s: []const T, x: T) ![]const T {
    const out = try a.alloc(T, s.len + 1);
    @memcpy(out[0..s.len], s);
    out[s.len] = x;
    return out;
}

// ---------------------------------------------------------------- printing

pub fn print(comptime T: type, v: T, names: []const []const u8, w: *std.Io.Writer) !void {
    switch (@typeInfo(T)) {
        .bool => try w.writeAll(if (v) "TRUE" else "FALSE"),
        .int => try w.print("{d}", .{v}),
        .@"enum" => if (T == Str and !(@intFromEnum(v) < is_model.len and is_model[@intFromEnum(v)])) try w.print("\"{s}\"", .{names[@intFromEnum(v)]}) else try w.writeAll(names[@intFromEnum(v)]),
        .pointer => |p| {
            try w.writeAll("{");
            for (v, 0..) |e, i| {
                if (i > 0) try w.writeAll(", ");
                try print(p.child, e, names, w);
            }
            try w.writeAll("}");
        },
        .@"struct" => |s| {
            if (comptime isFn(T)) {
                const KT = @typeInfo(@TypeOf(v.keys)).pointer.child;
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
                inline for (s.field_names, s.field_types, 0..) |f, FT, i| {
                    if (i > 0) try w.writeAll(", ");
                    try w.print("{s} |-> ", .{f});
                    try print(FT, @field(v, f), names, w);
                }
                try w.writeAll("]");
            }
        },
        else => @compileError("cannot print " ++ @typeName(T)),
    }
}

// ------------------------------------------------------------------ search

pub const Prop = G.Prop;
pub const Kind = G.Kind;

pub const Outcome = enum { ok, invariant, deadlock, eval_error, property };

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
    };
}

fn normFp(fp: u64) u64 {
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

const fp_seed: u64 = 0x5eed_7a1a;
const var_seed: u64 = 0x7a1a_5eed;

pub fn Search(comptime S: type) type {
    const fields = @typeInfo(S.State).@"struct";
    const nvars = fields.field_names.len;
    const pa = std.heap.page_allocator;

    return struct {
        const Self = @This();

        const Shared = struct {
            visited: *Visited,
            frontier: []const []const u8 = &.{},
            cursor: std.atomic.Value(usize) = .init(0),
            stop: std.atomic.Value(bool) = .init(false),
            fail_lock: std.atomic.Value(bool) = .init(false),
            result: *Result(S),
            /// the cfg has a CONSTRAINT or ACTION_CONSTRAINT
            constrained: bool = false,
        };

        pub const Worker = struct {
            sh: *Shared,
            arena: std.heap.ArenaAllocator,
            cur_h: [nvars]u64 = undefined,
            cur_fp: u64 = 0, // 0 while generating initial states
            out: std.ArrayList(u8) = .empty,
            offsets: std.ArrayList(usize) = .empty,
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
            /// 0: searching; 1: replaying; 2: enumerating fairness action
            /// `fair_k` (liveness). One flag keeps the hot path's check as it was.
            mode: u8 = 0,
            // liveness graph: per state [fp, enabled, preds.., n, (succ fp, mask)*n]
            rec: std.ArrayList(u64) = .empty,
            succ: std.ArrayList(u64) = .empty,
            masks: std.ArrayList(u64) = .empty,
            pbits: []u64 = &.{},
            fair_k: usize = 0,
            fair_enabled: u64 = 0,

            /// A successor (or initial state); `same` has bit i set when
            /// field i is the current state's, so its hash is reused.
            pub fn emit(w: *Worker, st: S.State, comptime same: u64) !void {
                if (w.mode != 0) return w.specialEmit(st, same);
                w.generated += 1;
                w.successors += 1;
                var fp: u64 = fp_seed;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    const h = if ((same >> i) & 1 != 0) w.cur_h[i] else hash(FT, var_seed, @field(st, f));
                    fp = mix(fp, h);
                }
                if (comptime S.has_live) if (w.cur_fp != 0) try w.succ.append(pa, normFp(fp));
                if (w.sh.constrained) return w.emitConstrained(st, fp);
                if (!w.sh.visited.insert(fp, w.cur_fp)) return;
                if (try S.invariant(w.ctx, &st)) |name| {
                    w.fail(.invariant, st, name, fp, false);
                    return;
                }
                var n: usize = 0;
                inline for (fields.field_names, fields.field_types) |f, FT| n += encodedLen(FT, @field(st, f));
                try w.offsets.append(pa, w.out.items.len);
                try w.out.ensureUnusedCapacity(pa, n);
                inline for (fields.field_names, fields.field_types) |f, FT| write(FT, &w.out, @field(st, f));
            }

            /// With a CONSTRAINT / ACTION_CONSTRAINT (TLC): a successor outside the
            /// model is not stored, so never expanded, but invariants are still
            /// checked on it; it counts as generated either way.
            fn emitConstrained(w: *Worker, st: S.State, fp: u64) !void {
                var in_model = true;
                if (w.cur_fp != 0 and !try S.actionOk(w.ctx, w.cur, &st)) in_model = false;
                if (in_model and !try S.constraintOk(w.ctx, &st)) in_model = false;
                if (!in_model) {
                    if (try S.invariant(w.ctx, &st)) |name| w.fail(.invariant, st, name, fp, true);
                    return;
                }
                if (!w.sh.visited.insert(fp, w.cur_fp)) return;
                if (try S.invariant(w.ctx, &st)) |name| {
                    w.fail(.invariant, st, name, fp, false);
                    return;
                }
                var n: usize = 0;
                inline for (fields.field_names, fields.field_types) |f, FT| n += encodedLen(FT, @field(st, f));
                try w.offsets.append(pa, w.out.items.len);
                try w.out.ensureUnusedCapacity(pa, n);
                inline for (fields.field_names, fields.field_types) |f, FT| write(FT, &w.out, @field(st, f));
            }

            fn specialEmit(w: *Worker, st: S.State, comptime same: u64) !void {
                if (w.mode == 1) return w.replayEmit(st, same);
                if (comptime S.has_live) return w.fairEmit(st, same);
                unreachable;
            }

            /// One successor of fairness action `fair_k` from the current state:
            /// a <<A>>_v step makes A enabled and marks its edge.
            fn fairEmit(w: *Worker, st: S.State, comptime same: u64) !void {
                var fp: u64 = fp_seed;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    const h = if ((same >> i) & 1 != 0) w.cur_h[i] else hash(FT, var_seed, @field(st, f));
                    fp = mix(fp, h);
                }
                fp = normFp(fp);
                const k = w.fair_k;
                if (S.fair_all[k]) {
                    if (fp == w.cur_fp) return;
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
                std.mem.sort(u64, items, {}, std.sort.asc(u64));
                var n: usize = 0;
                for (items) |x| {
                    if (x == w.cur_fp) continue;
                    if (n > 0 and items[n - 1] == x) continue;
                    items[n] = x;
                    n += 1;
                }
                w.succ.items.len = n;
                try w.masks.resize(pa, n);
                @memset(w.masks.items, 0);
                w.fair_enabled = 0;
                w.mode = 2;
                defer w.mode = 0;
                for (0..S.nfair) |k| {
                    w.fair_k = k;
                    try S.fair(c, s, w, k);
                }
                @memset(w.pbits, 0);
                try S.predBits(c, s, w.pbits);
                try w.rec.append(pa, w.cur_fp);
                try w.rec.append(pa, w.fair_enabled);
                try w.rec.appendSlice(pa, w.pbits);
                try w.rec.append(pa, n);
                for (w.succ.items, w.masks.items) |sfp, m| {
                    try w.rec.append(pa, sfp);
                    try w.rec.append(pa, m);
                }
            }

            fn replayEmit(w: *Worker, st: S.State, comptime same: u64) !void {
                if (w.replay_found != null) return;
                var fp: u64 = fp_seed;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    const h = if ((same >> i) & 1 != 0) w.cur_h[i] else hash(FT, var_seed, @field(st, f));
                    fp = mix(fp, h);
                }
                if (normFp(fp) != w.replay_target) return;
                var buf: std.ArrayList(u8) = .empty;
                defer buf.deinit(pa);
                var n: usize = 0;
                inline for (fields.field_names, fields.field_types) |f, FT| n += encodedLen(FT, @field(st, f));
                try buf.ensureUnusedCapacity(pa, n);
                inline for (fields.field_names, fields.field_types) |f, FT| write(FT, &buf, @field(st, f));
                var rd = Reader{ .b = buf.items };
                w.replay_found = try rd.read(S.State, w.replay_keep);
            }

            fn fail(w: *Worker, what: Outcome, st: S.State, name: []const u8, fp: u64, outside: bool) void {
                if (w.sh.fail_lock.swap(true, .acq_rel)) return;
                const r = w.sh.result;
                r.bad_out = outside;
                r.bad_parent = w.cur_fp;
                r.outcome = what;
                r.bad_invariant = name;
                r.bad_fp = normFp(fp);
                // copy the state out of the scratch arena
                var buf: std.ArrayList(u8) = .empty;
                var n: usize = 0;
                inline for (fields.field_names, fields.field_types) |f, FT| n += encodedLen(FT, @field(st, f));
                buf.ensureUnusedCapacity(pa, n) catch return;
                inline for (fields.field_names, fields.field_types) |f, FT| write(FT, &buf, @field(st, f));
                var rd = Reader{ .b = buf.items };
                r.bad_state = rd.read(S.State, pa) catch null;
                w.sh.stop.store(true, .release);
            }

            fn failEval(w: *Worker) void {
                if (w.sh.fail_lock.swap(true, .acq_rel)) return;
                const r = w.sh.result;
                r.outcome = .eval_error;
                r.err_msg = w.ctx.err_msg;
                r.err_line = w.ctx.err_line;
                w.sh.stop.store(true, .release);
            }

            fn expand(w: *Worker, bytes: []const u8) !void {
                _ = w.arena.reset(.retain_capacity);
                const a = w.arena.allocator();
                var rd = Reader{ .b = bytes };
                const s = try rd.read(S.State, a);
                w.cur = &s;
                var cfp: u64 = fp_seed;
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| {
                    w.cur_h[i] = hash(FT, var_seed, @field(s, f));
                    cfp = mix(cfp, w.cur_h[i]);
                }
                w.cur_fp = normFp(cfp);
                var c = Ctx{ .a = a };
                w.ctx = &c;
                w.successors = 0;
                if (comptime S.has_live) w.succ.clearRetainingCapacity();
                S.next(&c, &s, w) catch |e| {
                    if (e == error.EvalFailed) w.failEval();
                    return e;
                };
                if (S.check_deadlock and w.successors == 0) w.fail(.deadlock, s, "", w.cur_fp, false);
                if (comptime S.has_live) w.record(&s, &c) catch |e| {
                    if (e == error.EvalFailed) w.failEval();
                    return e;
                };
            }

            fn run(w: *Worker) void {
                const sh = w.sh;
                const chunk = 256;
                while (!sh.stop.load(.acquire)) {
                    const start = sh.cursor.fetchAdd(chunk, .monotonic);
                    if (start >= sh.frontier.len) break;
                    const end = @min(start + chunk, sh.frontier.len);
                    for (sh.frontier[start..end]) |st| {
                        w.expand(st) catch |e| {
                            w.err = e;
                            sh.stop.store(true, .release);
                            return;
                        };
                        if (sh.stop.load(.acquire)) return;
                    }
                }
            }
        };

        /// Rebuilds the states whose (normalised) fingerprints are `fps`: fps[0]
        /// is an initial state, every next one a successor of the previous.
        /// States are allocated from `a`.
        pub fn replay(fps: []const u64, a: std.mem.Allocator) ![]S.State {
            const states = try a.alloc(S.State, fps.len);
            var arena = std.heap.ArenaAllocator.init(pa);
            defer arena.deinit();
            for (fps, 0..) |fp, k| {
                _ = arena.reset(.retain_capacity);
                var c = Ctx{ .a = arena.allocator() };
                var sink = Worker{ .sh = undefined, .arena = undefined, .replay_target = normFp(fp), .replay_keep = a, .mode = 1 };
                sink.ctx = &c;
                if (k == 0) {
                    try S.init(&c, &sink);
                } else {
                    const cur = &states[k - 1];
                    inline for (fields.field_names, fields.field_types, 0..) |f, FT, i| sink.cur_h[i] = hash(FT, var_seed, @field(cur.*, f));
                    try S.next(&c, cur, &sink);
                }
                states[k] = sink.replay_found orelse return error.BrokenTrace;
            }
            return states;
        }

        pub fn run(threads: usize) !Result(S) {
            var res = Result(S){};
            var visited = try Visited.init(1 << 20);
            var sh = Shared{ .visited = &visited, .result = &res, .constrained = S.cactive.len > 0 or S.aactive.len > 0 };
            const workers = try pa.alloc(Worker, threads);
            const npw: usize = if (S.has_live) (S.npreds + 63) / 64 else 0;
            for (workers) |*w| w.* = .{ .sh = &sh, .arena = .init(pa), .pbits = try pa.alloc(u64, npw) };

            {
                const w = &workers[0];
                var c = Ctx{ .a = w.arena.allocator() };
                w.ctx = &c;
                S.init(&c, w) catch |e| {
                    if (e != error.EvalFailed) return e;
                    res.outcome = .eval_error;
                    res.err_msg = c.err_msg;
                    res.err_line = c.err_line;
                    return res;
                };
                res.generated += w.generated;
                w.generated = 0;
            }

            var frontier: std.ArrayList([]const u8) = .empty;
            var prev: std.ArrayList(std.ArrayList(u8)) = .empty;
            // Early liveness: when the stored states have doubled since the last
            // time, look for a violation among the states expanded so far.
            var next_live_check: usize = 20000;
            while (true) {
                frontier.clearRetainingCapacity();
                for (prev.items) |*b| b.deinit(pa);
                prev.clearRetainingCapacity();
                for (workers) |*w| {
                    for (w.offsets.items, 0..) |off, i| {
                        const end = if (i + 1 < w.offsets.items.len) w.offsets.items[i + 1] else w.out.items.len;
                        try frontier.append(pa, w.out.items[off..end]);
                    }
                    try prev.append(pa, w.out);
                    w.out = .empty;
                    w.offsets.clearRetainingCapacity();
                }
                res.distinct += frontier.items.len;
                if (frontier.items.len > 0) res.depth += 1;
                if (res.outcome != .ok or frontier.items.len == 0) {
                    res.queue_left = frontier.items.len;
                    break;
                }
                try visited.reserve(frontier.items.len * 16);
                sh.frontier = frontier.items;
                sh.cursor.store(0, .monotonic);
                if (threads == 1) {
                    workers[0].run();
                } else {
                    const ts = try pa.alloc(std.Thread, threads);
                    defer pa.free(ts);
                    for (ts, workers) |*t, *w| t.* = try std.Thread.spawn(.{}, Worker.run, .{w});
                    for (ts) |t| t.join();
                }
                for (workers) |*w| {
                    res.generated += w.generated;
                    w.generated = 0;
                    if (w.err) |e| if (res.outcome == .ok) return e;
                }
                if (res.outcome != .ok) {
                    for (workers) |*w| res.distinct += w.offsets.items.len;
                    break;
                }
                if (comptime S.has_live) {
                    const stored = visited.count.load(.monotonic);
                    if (stored >= next_live_check) {
                        next_live_check = stored * 2;
                        const hit = liveCheck(&visited, workers, npw, &res, true) catch |e| switch (e) {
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
                    res.trace = replay(all, pa) catch null;
                } else |_| {}
            } else if (res.outcome == .invariant or res.outcome == .deadlock) {
                // Rebuild the counterexample: parent fingerprints back to an
                // initial state, then replay forwards.
                if (visited.path(pa, res.bad_fp)) |fps| {
                    res.trace = replay(fps, pa) catch null;
                } else |_| {}
            }
            if (comptime S.has_live) if (res.outcome == .ok) {
                _ = liveCheck(&visited, workers, npw, &res, false) catch |e| switch (e) {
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
        fn liveCheck(visited: *Visited, workers: []Worker, npw: usize, res: *Result(S), partial: bool) !bool {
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
            const strong: [S.nfair]bool = S.fair_strong;
            const verdict = try G.analyze(g, &strong, &S.props, if (partial) built.expanded else null);
            switch (verdict) {
                .ok => return false,
                .bad => |b| {
                    const fps = try visited.path(pa, g.fps[b.node]);
                    res.trace = try replay(fps, pa);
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
                    res.trace = try replay(all.items, pa);
                    res.outcome = .property;
                    res.prop_kind = S.props[x.prop].kind;
                    res.bad_invariant = S.props[x.prop].name;
                    res.stutter = x.l.stutter;
                    if (!x.l.stutter) res.back_to = base.len - 1 + x.l.via.len - 1;
                },
            }
            return true;
        }
    };
}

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
    var fw = std.Io.File.stdout().writer(io, &buf);
    const w = &fw.interface;
    w.writeAll("{\"status\":\"setup-error\",\"kind\":") catch return;
    jsonStr(w, kind) catch return;
    w.writeAll(",\"message\":") catch return;
    jsonStr(w, msg) catch return;
    w.writeAll("}\n") catch return;
    w.flush() catch return;
}

/// main() of a compiled spec: same output and exit codes as tlz.
pub fn main(comptime S: type, init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);
    var threads: usize = std.Thread.getCpuCount() catch 1;
    var consts_path: []const u8 = "consts.bin";
    var json = false;
    var no_deadlock = false;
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
        }
    }
    const t0 = std.Io.Timestamp.now(io, .awake);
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
    const flags = try a.alloc(bool, names.len);
    @memset(flags, false);
    for (0..rd.getVar()) |_| flags[rd.getVar()] = true;
    is_model = flags;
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
    const fields = @typeInfo(S.State).@"struct";
    var obuf: [4096]u8 = undefined;
    var ofw = if (json) std.Io.File.stdout().writer(io, &obuf) else std.Io.File.stderr().writer(io, &obuf);
    const w = &ofw.interface;
    {
        var c = Ctx{ .a = a };
        S.setup(&c) catch |e| {
            if (e != error.EvalFailed) return e;
            if (json) {
                try w.print("{{\"status\":\"error\",\"message\":", .{});
                try jsonStr(w, c.err_msg);
                try w.print(",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0}}\n", .{});
                try w.flush();
            } else std.debug.print("Error: line {d}: {s}\n", .{ c.err_line, c.err_msg });
            return 255;
        };
    }
    const res = try Search(S).run(threads);
    const secs = @as(f64, @floatFromInt(t0.durationTo(std.Io.Timestamp.now(io, .awake)).nanoseconds)) / 1e9;

    var code: u8 = switch (res.outcome) {
        .ok => 0,
        .invariant => 12,
        .deadlock => 11,
        .eval_error => 255,
        .property => 13,
    };
    if (json) {
        try w.writeAll("{\"status\":");
        switch (res.outcome) {
            .ok => try w.writeAll("\"ok\""),
            .invariant => try w.writeAll(if (res.trace != null and res.trace.?.len == 1) "\"invariant-init\"" else "\"invariant\""),
            .deadlock => try w.writeAll("\"deadlock\""),
            .eval_error => try w.writeAll("\"error\""),
            .property => try w.writeAll("\"liveness\""),
        }
        if (res.outcome == .invariant or res.outcome == .property) {
            try w.writeAll(",\"name\":");
            try jsonStr(w, res.bad_invariant);
        }
        if (res.outcome == .eval_error) {
            try w.writeAll(",\"message\":");
            try jsonStr(w, res.err_msg);
        }
        const at_init = res.outcome == .invariant and res.trace != null and res.trace.?.len == 1;
        try w.print(",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d}", .{ res.generated, if (at_init) 1 else res.distinct, if (at_init) 1 else res.queue_left, if (at_init) 1 else if (res.outcome == .invariant and res.trace != null) res.trace.?.len else res.depth });
        if (res.outcome == .property) {
            if (res.back_to) |k| try w.print(",\"loopTo\":{d}", .{k}) else try w.writeAll(",\"loopTo\":-1");
        }
        const one: ?[]const S.State = if (res.trace) |t| t else if (res.bad_state) |*b| @as([*]const S.State, @ptrCast(b))[0..1] else null;
        if (one) |trace| {
            try w.writeAll(",\"trace\":[");
            for (trace, 0..) |st, k| {
                if (k > 0) try w.writeByte(',');
                try w.writeAll(if (k == 0) "{\"action\":null,\"state\":{" else "{\"action\":\"Next\",\"state\":{");
                inline for (fields.field_names, fields.field_types, 0..) |f, FT, fi| {
                    if (fi > 0) try w.writeByte(',');
                    try jsonStr(w, f);
                    try w.writeByte(':');
                    var vb: std.Io.Writer.Allocating = .init(a);
                    try print(FT, @field(st, f), S.names, &vb.writer);
                    try jsonStr(w, vb.written());
                    vb.deinit();
                }
                try w.writeAll("}}");
            }
            try w.writeByte(']');
        }
        try w.writeAll("}\n");
        try w.flush();
        return code;
    }
    switch (res.outcome) {
        .ok => try w.print("Model checking completed. No error has been found.\n", .{}),
        .invariant, .deadlock => {
            if (res.outcome == .invariant) {
                try w.print("Error: Invariant {s} is violated.\n", .{res.bad_invariant});
            } else {
                try w.print("Error: Deadlock reached.\n", .{});
            }
            if (res.trace) |trace| {
                try w.print("Error: The behavior up to this point is:\n", .{});
                for (trace, 0..) |st, k| {
                    try w.print("State {d}: {s}\n", .{ k + 1, if (k == 0) "<Initial predicate>" else "<Next>" });
                    inline for (fields.field_names, fields.field_types) |f, FT| {
                        try w.print("/\\ {s} = ", .{f});
                        try print(FT, @field(st, f), S.names, w);
                        try w.print("\n", .{});
                    }
                    try w.print("\n", .{});
                }
            } else {
                try w.print("The violating state (depth {d}):\n", .{res.depth + 1});
                if (res.bad_state) |st| {
                    inline for (fields.field_names, fields.field_types) |f, FT| {
                        try w.print("/\\ {s} = ", .{f});
                        try print(FT, @field(st, f), S.names, w);
                        try w.print("\n", .{});
                    }
                }
            }
        },
        .property => {
            switch (res.prop_kind) {
                .action_box => try w.print("Error: Action property {s} is violated.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .init_pred => try w.print("Error: Property {s} is violated by the initial state.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                else => try w.print("Error: Temporal properties were violated.\nProperty {s} is violated.\n\nError: The following behavior constitutes a counter-example:\n\n", .{res.bad_invariant}),
            }
            for (res.trace.?, 0..) |st, k| {
                try w.print("State {d}: {s}\n", .{ k + 1, if (k == 0) "<Initial predicate>" else "<Next>" });
                inline for (fields.field_names, fields.field_types) |f, FT| {
                    try w.print("/\\ {s} = ", .{f});
                    try print(FT, @field(st, f), S.names, w);
                    try w.print("\n", .{});
                }
                try w.print("\n", .{});
            }
            if (res.back_to) |k| try w.print("Back to state {d}: <Next>\n\n", .{k + 1});
            if (res.stutter) try w.print("Stuttering\n\n", .{});
        },
        .eval_error => {
            try w.print("Error: line {d}: {s}\n", .{ res.err_line, res.err_msg });
            code = 255;
        },
    }
    try w.print("{d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ res.generated, res.distinct, res.queue_left });
    try w.print("The depth of the complete state graph search is {d}.\n", .{res.depth});
    try w.print("Finished in {d:.2} s ({d:.1} M states/s).\n", .{ secs, @as(f64, @floatFromInt(res.generated)) / secs / 1e6 });
    try w.flush();
    return code;
}
