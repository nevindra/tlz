//! TLA+ to Zig: `tlz --emit-zig DIR` writes DIR/spec.zig (and rt.zig), a
//! program that checks the spec with typed values and no interpreter.
//!
//! Types are inferred by running the generator in inference mode until the
//! variables' types stop changing (Init gives `net = {}`, Next gives
//! `net' = net \cup {[kind |-> ...]}`, and so on); then it runs once more
//! and writes code. Actions follow TLC's enumeration exactly as the
//! interpreter does, but the continuation of every branch is generated in
//! place, so which variables are already primed is known statically and
//! `x' = e` compiles to either a binding or a comparison. Operators are
//! expanded at each use with their arguments' types (monomorphised).

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const L = @import("liveness.zig");
const reduce = @import("reduce.zig");
const rt = @import("rt.zig");
const Node = ast.Node;
const Value = V.Value;

pub const Err = error{ CompileFailed, OutOfMemory };

// ------------------------------------------------------------------- types

pub const Ty = union(enum) {
    unknown,
    any,
    boolean,
    int,
    str,
    model,
    bitset: u32,
    set: *const Ty,
    seq: *const Ty,
    tuple: []const *const Ty,
    rec: []const RF,
    func: struct { k: *const Ty, v: *const Ty },
    dom_fn: struct { dom: u32, v: *const Ty },
};

const Dom = struct {
    elem: T,
    vals: []const Value,
    const_idx: ?u32 = null,
    wide: bool = false,

    fn words(d: Dom) usize {
        return (d.vals.len + 63) / 64;
    }
};
/// A record field. `opt`: the record is a variant (see Compiler.variants): every
/// field is optional, and the Zig struct has a mask `__has` of the present ones.
pub const RF = struct { id: u32, ty: *const Ty, opt: bool = false };

fn fieldIndex(fs: []const RF, id: u32) ?usize {
    for (fs, 0..) |f, i| if (f.id == id) return i;
    return null;
}

/// The bit of field `id` in a variant's mask.
fn fieldBit(fs: []const RF, id: u32) ?u64 {
    const i = fieldIndex(fs, id) orelse return null;
    return @as(u64, 1) << @intCast(i);
}

fn isVariant(fs: []const RF) bool {
    return fs.len > 0 and fs[0].opt;
}
const T = *const Ty;

const t_unknown: T = &Ty{ .unknown = {} };
const t_any: T = &Ty{ .any = {} };
const t_bool: T = &Ty{ .boolean = {} };
const t_int: T = &Ty{ .int = {} };
const t_str: T = &Ty{ .str = {} };
const t_model: T = &Ty{ .model = {} };

fn tyEql(a: T, b: T) bool {
    if (a == b) return true;
    if (std.meta.activeTag(a.*) != std.meta.activeTag(b.*)) return false;
    return switch (a.*) {
        .unknown, .any, .boolean, .int, .str, .model => true,
        .bitset => |d| d == b.bitset,
        .set => |x| tyEql(x, b.set),
        .seq => |x| tyEql(x, b.seq),
        .tuple => |xs| xs.len == b.tuple.len and for (xs, b.tuple) |x, y| {
            if (!tyEql(x, y)) break false;
        } else true,
        .rec => |fs| fs.len == b.rec.len and for (fs, b.rec) |x, y| {
            if (x.id != y.id or x.opt != y.opt or !tyEql(x.ty, y.ty)) break false;
        } else true,
        .func => |f| tyEql(f.k, b.func.k) and tyEql(f.v, b.func.v),
        .dom_fn => |f| f.dom == b.dom_fn.dom and tyEql(f.v, b.dom_fn.v),
    };
}

fn known(t: T) bool {
    return switch (t.*) {
        .unknown => false,
        .any, .boolean, .int, .str, .model, .bitset => true,
        .set, .seq => |x| known(x),
        .tuple => |xs| for (xs) |x| {
            if (!known(x)) break false;
        } else true,
        .rec => |fs| for (fs) |f| {
            if (!known(f.ty)) break false;
        } else true,
        .func => |f| known(f.k) and known(f.v),
        .dom_fn => |f| known(f.v),
    };
}

/// Does x refer to the definition d itself?
fn mentions(comptime X: type, x: X, d: *const ast.Def) bool {
    switch (@typeInfo(X)) {
        .pointer => |p| switch (p.size) {
            .one => if (p.child == Node) switch (x.data) {
                inline else => |payload| return mentions(@TypeOf(payload), payload, d),
            } else if (p.child == ast.Def) return x == d,
            .slice => if (p.child != u8 and p.child != []const u8) for (x) |e| {
                if (mentions(p.child, e, d)) return true;
                // a LET's definition, a LAMBDA
                if (p.child == *ast.Def and mentions(*Node, e.body, d)) return true;
            },
            else => {},
        },
        .optional => |o| if (x) |v| return mentions(o.child, v, d),
        .@"struct" => |s| inline for (s.field_names, s.field_types) |f, FT| {
            if (mentions(FT, @field(x, f), d)) return true;
        },
        .@"union" => switch (x) {
            inline else => |payload| return mentions(@TypeOf(payload), payload, d),
        },
        else => {},
    }
    return false;
}

/// Is x a value that needs conversion or recompilation to match t?
fn clash(x: T, t: T) bool {
    if (t.* == .unknown or x.* == .unknown) return false;
    if (t.* == .any) return x.* != .any;
    if (x.* == .any) return t.* != .any;
    return switch (x.*) {
        .unknown, .any, .boolean, .int, .str, .model => false,
        .bitset => |d| switch (t.*) {
            .bitset => |d2| d != d2,
            else => true,
        },
        .set => |e| switch (t.*) {
            .bitset => true,
            .set => |te| clash(e, te),
            else => false,
        },
        .seq => |e| t.* == .func or t.* == .dom_fn or (t.* == .seq and clash(e, t.seq)),
        .tuple => |xs| switch (t.*) {
            .tuple => |ts| xs.len != ts.len or for (xs, ts) |a, b| {
                if (clash(a, b)) break true;
            } else false,
            else => true,
        },
        .rec => |fs| t.* == .rec and fs.len == t.rec.len and for (fs, t.rec) |a, b| {
            if (clash(a.ty, b.ty)) break true;
        } else false,
        .func => |f| t.* == .seq or t.* == .dom_fn or (t.* == .func and (clash(f.k, t.func.k) or clash(f.v, t.func.v))),
        .dom_fn => |f| switch (t.*) {
            .dom_fn => |g| f.dom != g.dom or clash(f.v, g.v),
            else => true,
        },
    };
}

fn isScalar(t: T) bool {
    return switch (t.*) {
        .boolean, .int, .str, .model => true,
        else => false,
    };
}

const Ex = struct {
    code: []const u8,
    ty: T,
    sid: ?u32 = null, // known string id
    dom: ?u32 = null, // element statically belongs to c.doms[dom]
    dom_idx: ?[]const u8 = null, // Zig usize index expression into c.doms[dom], if known
};

const Binding = union(enum) {
    val: Ex,
    op: struct { d: *ast.Def, env: Env },
};
const Frame = struct { b: Binding, next: Env };
const Env = ?*Frame;

const Path = struct {
    nx: []?[]const u8, // code of x' when assigned on this path
    same: []bool, // x' is the current x (UNCHANGED)
    packed_nx: []bool, // nx[i] already holds compact var_pack_zt[i] storage
};

const Cont = struct {
    kind: union(enum) {
        node: struct { n: *Node, env: Env, deferred_at: usize = std.math.maxInt(usize) },
        cdot_b: struct { b: *Node, env: Env, outer_path: *const Path, outer_cur: ?[]?[]const u8, outer_rest: ?*const Cont },
        cdot_done: struct { outer_cur: ?[]?[]const u8, outer_rest: ?*const Cont },
        cdot_test: struct { b: *Node, env: Env, outer_path: *const Path, lbl: []const u8 },
    },
    next: ?*const Cont = null,
};

const Cand = struct { name: []const u8, node: *Node, in_cfg: bool, excluded: bool = false };

/// A recursive operator, compiled to a Zig function. Its types are those of all
/// its calls joined, and stay from one round of the inference to the next.
const RecOp = struct {
    d: *ast.Def,
    name: []const u8,
    params: []T,
    /// the types of the values it captures (a LET definition)
    caps: []T,
    /// the operators it captures or is given (see EnvCopy.ops)
    ops: []const usize,
    vt: T = t_unknown,
    /// the round its body was last compiled in
    round: u32 = 0,
};

/// The name of a definition made for an argument that is passed by name.
const by_name: []const u8 = "an argument";

const RecFn = struct { d: *ast.Def, kt: T, caps: []const T, ops: []const usize, vt: T, name: []const u8, failed: bool = false };

const OutOp = struct {
    name: []const u8,
    ty: T,
    sid: ?u32 = null,
};

fn astSize(n: *const Node, cap: usize) usize {
    if (cap == 0) return 0;
    var sz: usize = 1;
    switch (n.data) {
        .unop => |x| sz += astSize(x.e, cap -| sz),
        .prime => |e| sz += astSize(e, cap -| sz),
        .binop => |x| {
            sz += astSize(x.l, cap -| sz);
            if (sz < cap) sz += astSize(x.r, cap -| sz);
        },
        .app => |x| for (x.args) |e| {
            sz += astSize(e, cap -| sz);
            if (sz >= cap) break;
        },
        .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| {
            sz += astSize(e, cap -| sz);
            if (sz >= cap) break;
        },
        .if_ => |x| {
            sz += astSize(x.c, cap -| sz);
            if (sz < cap) sz += astSize(x.t, cap -| sz);
            if (sz < cap) sz += astSize(x.e, cap -| sz);
        },
        .case_ => |x| {
            for (x.arms) |arm| {
                sz += astSize(arm.cond, cap -| sz);
                if (sz < cap) sz += astSize(arm.val, cap -| sz);
                if (sz >= cap) break;
            }
            if (sz < cap) if (x.other) |o| {
                sz += astSize(o, cap -| sz);
            };
        },
        .let => |x| {
            for (x.defs) |d| {
                sz += astSize(d.body, cap -| sz);
                if (sz >= cap) break;
            }
            if (sz < cap) sz += astSize(x.body, cap -| sz);
        },
        .exists, .forall => |x| {
            for (x.binds) |b| {
                sz += astSize(b.set, cap -| sz);
                if (sz >= cap) break;
            }
            if (sz < cap) sz += astSize(x.body, cap -| sz);
        },
        .choose => |x| {
            sz += astSize(x.set, cap -| sz);
            if (sz < cap) sz += astSize(x.body, cap -| sz);
        },
        .set_filter => |x| {
            sz += astSize(x.set, cap -| sz);
            if (sz < cap) sz += astSize(x.pred, cap -| sz);
        },
        .set_map => |x| {
            for (x.binds) |b| {
                sz += astSize(b.set, cap -| sz);
                if (sz >= cap) break;
            }
            if (sz < cap) sz += astSize(x.e, cap -| sz);
        },
        .record, .record_set => |fs| for (fs) |f| {
            sz += astSize(f.e, cap -| sz);
            if (sz >= cap) break;
        },
        .func => |x| {
            for (x.binds) |b| {
                sz += astSize(b.set, cap -| sz);
                if (sz >= cap) break;
            }
            if (sz < cap) sz += astSize(x.body, cap -| sz);
        },
        .func_set => |x| {
            sz += astSize(x.dom, cap -| sz);
            if (sz < cap) sz += astSize(x.rng, cap -| sz);
        },
        .apply => |x| {
            sz += astSize(x.f, cap -| sz);
            for (x.args) |e| {
                if (sz >= cap) break;
                sz += astSize(e, cap -| sz);
            }
        },
        .dot => |x| sz += astSize(x.e, cap -| sz),
        .except => |x| {
            sz += astSize(x.f, cap -| sz);
            for (x.updates) |u| {
                if (sz >= cap) break;
                sz += astSize(u.val, cap -| sz);
            }
        },
        else => {},
    }
    return @min(sz, cap);
}

fn isEmptyPath(p: *const Path) bool {
    for (p.nx) |slot| if (slot != null) return false;
    return true;
}

// --------------------------------------------------------------- compiler

/// Compact layouts that a run showed not to hold every value the spec reaches:
/// the state variables (see inferStatePacking) and the domains of sets stored as
/// bits (see Compiler.domKey) to do without.
pub const Deny = struct {
    vars: []const u32 = &.{},
    doms: []const u64 = &.{},
    all: bool = false,
};

pub const Compiler = struct {
    a: std.mem.Allocator,
    p: *E.Program,
    vty: []T,
    final: bool = false,
    changed: bool = false,
    init_mode: bool = false,
    primed: bool = false,
    unassigned: bool = false,
    /// non-null inside the right operand of `A \cdot B`: per-variable Zig
    /// expressions of the intermediate state `t` produced by `A`
    cur_nx: ?[]?[]const u8 = null,
    at: ?Ex = null,
    uniq: u32 = 0,
    /// of the expression being compiled, for an error that has no node
    line: u32 = 0,
    depth: u32 = 0,
    recs: std.ArrayList(struct { ty: T, name: []const u8 }) = .empty,
    /// small static finite domains (1..64 scalar elements for u64 BitSet & DomFn,
    /// or 1..512 finite record/tuple/scalar elements for WideBitSet)
    doms: std.ArrayList(Dom) = .empty,
    /// per-variable wide bitset domain id (promoted from finite `v \in SUBSET S` hints)
    wide_var_dom: []?u32,
    /// per-variable compact `State` field Zig type (narrowed ints / EnumStr / packed DomFn & Rec)
    var_pack_zt: []?[]const u8,
    var_pack_shape: []?[]const u8,
    pack_recs: std.ArrayList(struct { name: []const u8, body: []const u8 }) = .empty,
    /// constant subexpressions and constant-level definitions, computed
    /// once at startup (they depend on the cfg's constants, read at run time)
    hoisted: std.AutoHashMapUnmanaged(*const anyopaque, Ex) = .empty,
    globals: std.ArrayList(u8) = .empty, // declarations
    setup: std.ArrayList(u8) = .empty, // statements, in dependency order
    no_hoist: ?*const Node = null,
    hty: std.AutoHashMapUnmanaged(*const anyopaque, T) = .empty, // hoisted types, from inference
    /// recursive function definitions f[x \in S] == ..., compiled to Zig
    /// functions taking the values they capture as parameters
    recfns: std.ArrayList(RecFn) = .empty,
    fn_decls: std.ArrayList(u8) = .empty,
    in_setup: bool = false,
    /// the operators being inlined, outermost first; one that is met again is
    /// recursive: `recursive` has those, `recops` the functions made of them
    inlining: std.ArrayList(*const ast.Def) = .empty,
    recursive: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty,
    recops: std.ArrayList(RecOp) = .empty,
    round: u32 = 0,
    /// compiling the action of an ENABLED: the block to leave at a successor
    enabled_lbl: ?[]const u8 = null,
    /// record shapes (field ids) that also meet functions on strings: their
    /// values are all typed as functions STRING -> V instead
    demoted: std.ArrayList([]const u32) = .empty,
    restart: bool = false,
    /// variant record types: records with different fields that meet (in one
    /// set, say). Each is a rec type whose fields are all optional; every
    /// record whose fields it includes gets that type.
    variants: std.ArrayList(T) = .empty,
    /// every definition that may be an invariant (a state predicate), so one
    /// binary serves every cfg of the spec; the cfg picks them at run time
    cands: std.ArrayList(Cand) = .empty,
    /// outlined non-recursive pure operators emitted in the final pass
    out_ops: std.StringHashMapUnmanaged(OutOp) = .empty,
    /// the cfg's ACTION_CONSTRAINTs, compiled as predicates over (s, t)
    acands: std.ArrayList(Cand) = .empty,
    cur_cand: ?usize = null,
    /// index of the recursive function currently being emitted (for memoized self-calls)
    cur_recfn: ?usize = null,
    /// PROPERTIES of the cfg: their state predicates, the fairness actions and
    /// the subscript checks are compiled too (see genAll)
    live: ?*const L.Live = null,
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    /// action labels of Next's successors, by the interpreter's rule (see
    /// eval.passesName): on while generating Next, the current label, whether
    /// this is a branch of a disjunction or \E, and the labels used
    /// compiling a fairness action (its successors must assign every variable)
    in_fair: u32 = 0,
    /// the second attempt (see emit): [i \in 1..n |-> e] is a sequence unless a
    /// function is expected
    seqs: bool = false,
    /// in `meet`
    meeting: bool = false,
    lab_on: bool = false,
    lab: u32 = 0,
    lab_branch: bool = false,
    lab_fixed: bool = false,
    lab_root: ?*ast.Def = null,
    labs_used: std.ArrayList(u32) = .empty,
    /// When true, fail compilation if any state variable falls back to boxed
    /// rt.Val (.any) or heap-allocated dynamic Set/Seq/Func instead of packed fixed-state types.
    strict_pack: bool = false,
    strict_pack_err: bool = false,
    /// what an earlier attempt showed not to hold every value
    deny: Deny = .{},
    /// Optional mutant Next ASTs compiled into one parameterized binary for `tlz audit --mutate`.
    mutants: []const *Node = &.{},

    fn domKey(c: *const Compiler, dom_id: u32) u64 {
        var h: u64 = 0;
        for (c.doms.items[dom_id].vals) |v| h = V.hash(h, v);
        return h;
    }

    /// Whether sets of elements of this domain may be stored as bits.
    fn asBits(c: *const Compiler, dom_id: u32) bool {
        if (c.deny.all) return false;
        if (c.deny.doms.len == 0) return true;
        return std.mem.indexOfScalar(u64, c.deny.doms, c.domKey(dom_id)) == null;
    }

    /// The next attempt after a compiled spec ended with 97, saying `spill` (see
    /// rt.noteSpill): without the compact layout that did not hold a value. Null
    /// when nothing is left to give up.
    pub fn denyMore(c: *const Compiler, spill: u32) Err!?Deny {
        var d = c.deny;
        if (d.all) return null;
        if (d.vars.len + d.doms.len >= 6) return .{ .all = true };
        if (spill % 2 == 1) {
            if (spill / 2 >= c.vty.len or std.mem.indexOfScalar(u32, d.vars, spill / 2) != null) return .{ .all = true };
            d.vars = try std.mem.concat(c.a, u32, &.{ d.vars, &.{spill / 2} });
        } else {
            if (spill / 2 >= c.doms.items.len or !c.asBits(spill / 2)) return .{ .all = true };
            d.doms = try std.mem.concat(c.a, u64, &.{ d.doms, &.{c.domKey(spill / 2)} });
        }
        return d;
    }

    /// What `spill` is about, for -v.
    pub fn spillText(c: *const Compiler, spill: u32) Err![]const u8 {
        const i = spill / 2;
        if (spill % 2 == 1) {
            if (i >= c.vty.len) return "a state variable";
            return std.fmt.allocPrint(c.a, "the compact field of variable '{s}'", .{c.p.var_names[i]});
        }
        if (i >= c.doms.items.len) return "a set's domain";
        var users: std.ArrayList(u8) = .empty;
        for (c.vty, c.p.var_names) |t, nm| if (usesDom(t, i)) {
            try users.print(c.a, "{s}'{s}'", .{ if (users.items.len > 0) ", " else " of variable ", nm });
        };
        var out: std.Io.Writer.Allocating = .init(c.a);
        const w = &out.writer;
        const vals = c.doms.items[i].vals;
        w.print("the {d}-element domain {{", .{vals.len}) catch return error.OutOfMemory;
        for (vals[0..@min(vals.len, 4)], 0..) |v, k| {
            if (k > 0) w.writeAll(", ") catch return error.OutOfMemory;
            V.format(v, c.p.intern.names.items, w) catch return error.OutOfMemory;
        }
        w.print("{s}}}{s}", .{ if (vals.len > 4) ", .." else "", users.items }) catch return error.OutOfMemory;
        return out.written();
    }

    fn usesDom(t: T, dom_id: u32) bool {
        return switch (t.*) {
            .bitset => |d| d == dom_id,
            .set, .seq => |e| usesDom(e, dom_id),
            .func => |f| usesDom(f.k, dom_id) or usesDom(f.v, dom_id),
            .dom_fn => |f| usesDom(f.v, dom_id),
            .tuple => |xs| for (xs) |x| {
                if (usesDom(x, dom_id)) break true;
            } else false,
            .rec => |fs| for (fs) |f| {
                if (usesDom(f.ty, dom_id)) break true;
            } else false,
            else => false,
        };
    }

    pub fn create(a: std.mem.Allocator, p: *E.Program) Err!Compiler {
        const vty = try a.alloc(T, p.var_names.len);
        @memset(vty, t_unknown);
        const wvd = try a.alloc(?u32, p.var_names.len);
        @memset(wvd, null);
        const vpz = try a.alloc(?[]const u8, p.var_names.len);
        @memset(vpz, null);
        const vps = try a.alloc(?[]const u8, p.var_names.len);
        @memset(vps, null);
        return .{ .a = a, .p = p, .vty = vty, .wide_var_dom = wvd, .var_pack_zt = vpz, .var_pack_shape = vps };
    }

    fn fail(c: *Compiler, line: u32, comptime fmt: []const u8, args: anytype) Err {
        c.err_msg = std.fmt.allocPrint(c.a, fmt, args) catch "out of memory";
        c.err_line = line;
        return error.CompileFailed;
    }

    fn pr(c: *Compiler, comptime fmt: []const u8, args: anytype) Err![]const u8 {
        return std.fmt.allocPrint(c.a, fmt, args);
    }

    fn fresh(c: *Compiler, prefix: []const u8) Err![]const u8 {
        c.uniq += 1;
        return c.pr("{s}_{d}", .{ prefix, c.uniq });
    }

    fn mk(c: *Compiler, t: Ty) Err!T {
        const p = try c.a.create(Ty);
        p.* = t;
        return p;
    }

    fn name(c: *Compiler, id: u32) []const u8 {
        return c.p.intern.names.items[id];
    }

    fn domEligible(c: *Compiler, v: Value) ?struct { elem: T, vals: []const Value } {
        if (v != .set) return null;
        const xs = v.set;
        if (xs.len == 0 or xs.len > 64) return null;
        const elem: T = switch (xs[0]) {
            .boolean => t_bool,
            .int => t_int,
            .str, .model => t_str,
            else => return null,
        };
        for (xs[1..]) |x| {
            const ok = switch (x) {
                .boolean => elem == t_bool,
                .int => elem == t_int,
                .str, .model => elem == t_str,
                else => false,
            };
            if (!ok) return null;
        }
        // Under SYMMETRY, only specialize domains closed under all symmetry permutations.
        if (!c.p.sym.isEmpty() and elem == t_str) {
            for (c.p.sym.orbits) |orb| {
                var hits: usize = 0;
                for (orb) |m| {
                    for (xs) |y| if (y == .model and y.model == m) {
                        hits += 1;
                        break;
                    };
                }
                if (hits != 0 and hits != orb.len) return null;
            }
            for (xs) |x| if (x == .model) {
                const m = x.model;
                for (c.p.sym.maps) |perm| {
                    const img: u32 = if (m < perm.len) perm[m] else m;
                    const found = for (xs) |y| {
                        if (y == .model and y.model == img) break true;
                    } else false;
                    if (!found) return null;
                }
            };
        }
        return .{ .elem = elem, .vals = xs };
    }

    fn registerDom(c: *Compiler, v: Value, const_idx: ?u32) Err!?u32 {
        const info = c.domEligible(v) orelse return null;
        for (c.doms.items, 0..) |*d, i| {
            if (!d.wide and d.elem == info.elem and d.vals.len == info.vals.len) {
                const same = for (d.vals, info.vals) |a, b| {
                    if (!V.eql(a, b)) break false;
                } else true;
                if (same) {
                    if (const_idx != null and d.const_idx == null and !c.final) d.const_idx = const_idx;
                    return @intCast(i);
                }
            }
        }
        const id: u32 = @intCast(c.doms.items.len);
        try c.doms.append(c.a, .{ .elem = info.elem, .vals = info.vals, .const_idx = const_idx, .wide = false });
        return id;
    }

    fn valFitsTy(c: *Compiler, v: Value, t: T) bool {
        return switch (t.*) {
            .boolean => v == .boolean,
            .int => v == .int,
            .str => v == .str or v == .model,
            .model => v == .model,
            .tuple => |ts| blk: {
                if (v != .seq or v.seq.len != ts.len) break :blk false;
                for (v.seq, ts) |x, et| if (!c.valFitsTy(x, et)) break :blk false;
                break :blk true;
            },
            .rec => |fs| blk: {
                if (v != .func) break :blk false;
                const f = v.func;
                // Every key in v must be a known string field of fs
                for (f.keys) |k| {
                    if (k != .str) break :blk false;
                    if (fieldIndex(fs, k.str) == null) break :blk false;
                }
                for (fs) |rf| {
                    if (V.apply(f, .{ .str = rf.id })) |fv| {
                        if (!c.valFitsTy(fv, rf.ty)) break :blk false;
                    } else if (!rf.opt) break :blk false;
                }
                break :blk true;
            },
            else => false,
        };
    }

    fn registerWideDom(c: *Compiler, xs: []const Value, elem: T) Err!?u32 {
        if (xs.len == 0 or xs.len > 512) return null;
        if (!c.p.sym.isEmpty()) return null;
        for (xs) |x| if (!c.valFitsTy(x, elem)) return null;
        for (c.doms.items, 0..) |d, i| {
            if (d.wide and tyEql(d.elem, elem) and d.vals.len == xs.len) {
                const same = for (d.vals, xs) |a, b| {
                    if (!V.eql(a, b)) break false;
                } else true;
                if (same) return @intCast(i);
            }
        }
        const id: u32 = @intCast(c.doms.items.len);
        try c.doms.append(c.a, .{ .elem = elem, .vals = xs, .const_idx = null, .wide = true });
        return id;
    }

    fn evalConstNode(c: *Compiler, n: *Node) ?Value {
        if (n.kval) |kp| return @as(*const Value, @ptrCast(@alignCast(kp))).*;
        if (n.data == .ident and n.data.ident.ref == .op) {
            const d = n.data.ident.ref.op;
            if (d.params.len == 0 and d.fn_binds == null) {
                if (d.cached) |ptr| return @as(*const Value, @ptrCast(@alignCast(ptr))).*;
            }
        }
        if (!E.closed(n, 0) or E.readsState(n)) return null;
        var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer scratch.deinit();
        var ec = E.Ctx{ .p = c.p, .a = scratch.allocator(), .next = &.{}, .precompute = true };
        const v = ec.eval(n, null) catch return null;
        return V.copyTo(c.a, v) catch null;
    }

    fn domMatchesNode(c: *Compiler, dom_id: u32, n: *Node) bool {
        const d = c.doms.items[dom_id];
        const v = c.evalConstNode(n) orelse return false;
        if (v != .set or v.set.len != d.vals.len) return false;
        for (v.set, d.vals) |a, b| if (!V.eql(a, b)) return false;
        return true;
    }

    fn domSlice(c: *Compiler, dom_id: u32) Err![]const u8 {
        const d = c.doms.items[dom_id];
        return if (d.const_idx) |ci| c.pr("k{d}", .{ci}) else c.pr("d{d}", .{dom_id});
    }

    fn domPtr(c: *Compiler, dom_id: u32) Err![]const u8 {
        const d = c.doms.items[dom_id];
        return if (d.const_idx) |ci| c.pr("&k{d}", .{ci}) else c.pr("&d{d}", .{dom_id});
    }

    fn allowsBitSet(expect: ?T) bool {
        const e = expect orelse return true;
        return e.* == .unknown or e.* == .bitset or (e.* == .set and e.set.* == .unknown);
    }

    fn domOfNode(c: *Compiler, n: *const Node) Err!?u32 {
        return c.domOfNodeRec(n, 0);
    }

    fn domOfNodeRec(c: *Compiler, n: *const Node, depth: u32) Err!?u32 {
        if (depth > 8) return null;
        switch (n.data) {
            .ident => |x| switch (x.ref) {
                .constant => |ci| return c.registerDom(c.p.consts[ci], ci),
                .op => |d| {
                    if (d.params.len == 0 and d.fn_binds == null) {
                        if (d.cached) |ptr| return c.registerDom(@as(*const Value, @ptrCast(@alignCast(ptr))).*, null);
                        return c.domOfNodeRec(d.body, depth + 1);
                    }
                },
                else => {},
            },
            .boolean_set => {
                const xs = &[_]Value{ .{ .boolean = false }, .{ .boolean = true } };
                return c.registerDom(.{ .set = xs }, null);
            },
            .binop => |b| if (b.op == .dotdot) {
                if (constIndex(b.l)) |lo| if (constIndex(b.r)) |hi| {
                    if (hi >= lo and hi - lo + 1 <= 64) {
                        const len: usize = @intCast(hi - lo + 1);
                        const xs = try c.a.alloc(Value, len);
                        for (xs, 0..) |*slot, i| slot.* = .{ .int = lo + @as(i64, @intCast(i)) };
                        return c.registerDom(.{ .set = xs }, null);
                    }
                };
            },
            else => {},
        }
        if (n.kval) |kp| return c.registerDom(@as(*const Value, @ptrCast(@alignCast(kp))).*, null);
        return null;
    }

    fn constValOf(c: *Compiler, n: *const Node) ?Value {
        if (n.kval) |kp| return @as(*const Value, @ptrCast(@alignCast(kp))).*;
        return switch (n.data) {
            .num => |x| .{ .int = x },
            .str => |s| .{ .str = s.id },
            .boolean => |b| .{ .boolean = b },
            .ident => |x| if (x.ref == .constant) c.p.consts[x.ref.constant] else null,
            else => null,
        };
    }

    fn domIdxOfVal(c: *Compiler, dom_id: u32, v: Value) ?usize {
        for (c.doms.items[dom_id].vals, 0..) |dv, i| if (V.eql(dv, v)) return i;
        return null;
    }

    /// Placeholder while inferring: the type is not known yet.
    fn unknownEx(c: *Compiler, n: *const Node, comptime what: []const u8) Err!Ex {
        if (c.final) return c.fail(n.line, "cannot infer the type of " ++ what, .{});
        return .{ .code = "undefined", .ty = t_unknown };
    }

    // ------------------------------------------------------------ typing

    /// The type of two values that meet (the arms of an IF, the sides of =). When
    /// one is a function on integers or a tuple and the other a sequence it is the
    /// sequence, also in the final round: the caller then compiles the other one
    /// again as a sequence (see `as`).
    fn meet(c: *Compiler, line: u32, a: T, b: T) Err!T {
        const saved = c.meeting;
        c.meeting = true;
        defer c.meeting = saved;
        return c.join(line, a, b);
    }

    fn shapeStr(c: *Compiler, t: T) Err![]const u8 {
        var sh: std.ArrayList(u8) = .empty;
        try c.shape(&sh, t);
        return sh.items;
    }

    fn boxVal(c: *Compiler, x: Ex) Err![]const u8 {
        if (!c.final or x.ty.* == .any or x.ty.* == .unknown) return x.code;
        return c.pr("(try rt.toValS({s}, \"{s}\", c.a, names, {s}))", .{ try c.zt(x.ty), try c.shapeStr(x.ty), x.code });
    }

    fn coerce(c: *Compiler, line: u32, x: Ex, target: T) Err!Ex {
        if (!c.final or target.* == .unknown or x.ty.* == .unknown or tyEql(x.ty, target)) return x;
        if (target.* == .any) return .{ .code = try c.boxVal(x), .ty = t_any };
        if (x.ty.* == .any) {
            return switch (target.*) {
                .boolean => .{ .code = try c.pr("(try rt.asBool(c, {d}, {s}))", .{ line, x.code }), .ty = target },
                .int => .{ .code = try c.pr("(try rt.asInt(c, {d}, {s}))", .{ line, x.code }), .ty = target },
                .str => .{ .code = try c.pr("(try rt.asStr(c, {d}, {s}))", .{ line, x.code }), .ty = target },
                .set => |et| if (et.* == .any) .{ .code = try c.pr("(try rt.asSet(c, {d}, {s}))", .{ line, x.code }), .ty = target } else x,
                .seq => |et| if (et.* == .any) .{ .code = try c.pr("(try rt.asSeq(c, {d}, {s}))", .{ line, x.code }), .ty = target } else x,
                else => x,
            };
        }
        if (target.* == .set and x.ty.* == .bitset) {
            const sl = Ex{ .code = try c.pr("(try {s}.toSlice(c.a))", .{x.code}), .ty = try c.mk(.{ .set = c.doms.items[x.ty.bitset].elem }) };
            return c.coerce(line, sl, target);
        }
        if (target.* == .bitset and x.ty.* == .set and !clash(x.ty.set, c.doms.items[target.bitset].elem)) {
            return .{ .code = try c.pr("(try rt.inDom({d}, {s}.fromSliceChecked({s})))", .{ target.bitset, try c.zt(target), x.code }), .ty = target };
        }
        if (target.* == .func and x.ty.* == .dom_fn) {
            const d = c.doms.items[x.ty.dom_fn.dom];
            const fn_ex = Ex{ .code = try c.pr("(try {s}.toFn(c.a))", .{x.code}), .ty = try c.mk(.{ .func = .{ .k = d.elem, .v = x.ty.dom_fn.v } }) };
            return c.coerce(line, fn_ex, target);
        }
        if (target.* == .dom_fn and x.ty.* == .dom_fn and target.dom_fn.dom == x.ty.dom_fn.dom and !tyEql(target.dom_fn.v, x.ty.dom_fn.v)) {
            const lbl = try c.fresh("b");
            const fv = try c.fresh("f");
            const ov = try c.fresh("o");
            const iv = try c.fresh("i");
            const elem_c = try c.coerce(line, .{ .code = try c.pr("{s}.vals[{s}]", .{ fv, iv }), .ty = x.ty.dom_fn.v }, target.dom_fn.v);
            return .{ .code = try c.pr("({s}: {{ const {s} = {s}; var {s}: {s} = undefined; for (0..{d}) |{s}| {s}.vals[{s}] = {s}; break :{s} {s}; }})", .{
                lbl, fv, x.code, ov, try c.zt(target), c.doms.items[target.dom_fn.dom].vals.len, iv, ov, iv, elem_c.code, lbl, ov,
            }), .ty = target };
        }
        if (target.* == .seq and x.ty.* == .dom_fn) {
            const d = c.doms.items[x.ty.dom_fn.dom];
            if (d.elem == t_int and d.vals.len > 0 and d.vals[0] == .int and d.vals[0].int == 1 and d.vals[d.vals.len - 1].int == @as(i64, @intCast(d.vals.len))) {
                const sq = Ex{ .code = try c.pr("(try c.a.dupe({s}, &({s}).vals))", .{ try c.zt(x.ty.dom_fn.v), x.code }), .ty = try c.mk(.{ .seq = x.ty.dom_fn.v }) };
                return c.coerce(line, sq, target);
            }
        }
        // an element of a set of functions, say, in a set of sequences; one on
        // another domain has no place there, and the interpreter takes over
        if (target.* == .seq and x.ty.* == .func and x.ty.func.k.* == .int) {
            const sq = Ex{ .code = try c.pr("(rt.fnSeq({s}, {s}) orelse return error.BitSetOverflow)", .{ try c.zt(x.ty.func.v), x.code }), .ty = try c.mk(.{ .seq = x.ty.func.v }) };
            return c.coerce(line, sq, target);
        }
        if (target.* == .set and x.ty.* == .set and target.set.* == .any and x.ty.set.* != .any) {
            return .{ .code = try c.pr("(try rt.boxSlice({s}, \"{s}\", false, c.a, names, {s}))", .{ try c.zt(x.ty.set), try c.shapeStr(x.ty.set), x.code }), .ty = target };
        }
        if (target.* == .seq and x.ty.* == .seq and target.seq.* == .any and x.ty.seq.* != .any) {
            return .{ .code = try c.pr("(try rt.boxSlice({s}, \"{s}\", true, c.a, names, {s}))", .{ try c.zt(x.ty.seq), try c.shapeStr(x.ty.seq), x.code }), .ty = target };
        }
        if ((target.* == .set and x.ty.* == .set) or (target.* == .seq and x.ty.* == .seq)) {
            const dst_et = if (target.* == .set) target.set else target.seq;
            const src_et = if (x.ty.* == .set) x.ty.set else x.ty.seq;
            if (!tyEql(dst_et, src_et)) {
                const lbl = try c.fresh("b");
                const sv = try c.fresh("s");
                const ov = try c.fresh("o");
                const ev = try c.fresh("e");
                const iv = try c.fresh("i");
                const elem_c = try c.coerce(line, .{ .code = ev, .ty = src_et }, dst_et);
                const dst_zt = try c.zt(dst_et);
                const finish = if (target.* == .set)
                    try c.pr("@as([]const {s}, rt.normalize({s}, {s}))", .{ dst_zt, dst_zt, ov })
                else
                    try c.pr("@as([]const {s}, {s})", .{ dst_zt, ov });
                return .{ .code = try c.pr("({s}: {{ const {s} = {s}; const {s} = try c.a.alloc({s}, {s}.len); for ({s}, 0..) |{s}, {s}| {s}[{s}] = {s}; break :{s} {s}; }})", .{
                    lbl, sv, x.code, ov, dst_zt, sv, sv, ev, iv, ov, iv, elem_c.code, lbl, finish,
                }), .ty = target };
            }
        }
        if (target.* == .seq and x.ty.* == .tuple and target.seq.* == .any) {
            const lbl = try c.fresh("b");
            const tv = try c.fresh("t");
            var elems: std.ArrayList(u8) = .empty;
            for (x.ty.tuple, 0..) |et, i| {
                if (i > 0) try elems.appendSlice(c.a, ", ");
                const ex_i = Ex{ .code = try c.pr("{s}.@\"{d}\"", .{ tv, i }), .ty = et };
                try elems.appendSlice(c.a, try c.boxVal(ex_i));
            }
            return .{ .code = try c.pr("({s}: {{ const {s} = {s}; break :{s} @as([]const rt.Val, try c.a.dupe(rt.Val, &[_]rt.Val{{ {s} }})); }})", .{ lbl, tv, x.code, lbl, elems.items }), .ty = target };
        }
        if (target.* == .func and x.ty.* == .func and (target.func.k.* == .any or target.func.v.* == .any)) {
            if (target.func.k.* == .any and target.func.v.* == .any) {
                return .{ .code = try c.pr("(try rt.boxFn({s}, \"{s}\", {s}, \"{s}\", c.a, names, {s}))", .{ try c.zt(x.ty.func.k), try c.shapeStr(x.ty.func.k), try c.zt(x.ty.func.v), try c.shapeStr(x.ty.func.v), x.code }), .ty = target };
            }
            const lbl = try c.fresh("b");
            const fv = try c.fresh("f");
            if (tyEql(target.func.k, x.ty.func.k) and target.func.v.* == .any and x.ty.func.v.* != .any) {
                return .{ .code = try c.pr("({s}: {{ const {s} = {s}; break :{s} rt.Fn({s}, rt.Val){{ .keys = {s}.keys, .vals = try rt.boxSlice({s}, \"{s}\", true, c.a, names, {s}.vals) }}; }})", .{
                    lbl, fv, x.code, lbl, try c.zt(target.func.k), fv, try c.zt(x.ty.func.v), try c.shapeStr(x.ty.func.v), fv,
                }), .ty = target };
            }
            if (target.func.k.* == .any and x.ty.func.k.* != .any and tyEql(target.func.v, x.ty.func.v)) {
                return .{ .code = try c.pr("({s}: {{ const {s} = {s}; break :{s} try rt.makeFn(rt.Val, {s}, c.a, try c.a.dupe(rt.Val, try rt.boxSlice({s}, \"{s}\", true, c.a, names, {s}.keys)), try c.a.dupe({s}, {s}.vals)); }})", .{
                    lbl, fv, x.code, lbl, try c.zt(target.func.v), try c.zt(x.ty.func.k), try c.shapeStr(x.ty.func.k), fv, try c.zt(target.func.v), fv,
                }), .ty = target };
            }
        }
        return x;
    }

    /// x, the code of n, as a value of type t = meet(x.ty, ..).
    fn as(c: *Compiler, x: Ex, n: *Node, env: Env, path: ?*const Path, t: T) Err!Ex {
        if (!c.final or !clash(x.ty, t)) return x;
        if (t.* == .any) return .{ .code = try c.boxVal(x), .ty = t_any };
        const y = try c.expr(n, env, path, t);
        // the second attempt (see emit) builds it as a sequence
        if (!c.seqs and t.* == .seq and y.ty.* == .func) return c.fail(n.line, "type clash: {s} vs {s}", .{ try c.describe(y.ty), try c.describe(t) });
        const y2 = try c.coerce(n.line, y, t);
        if (!clash(y2.ty, t)) return y2;
        if (y2.ty.* == .tuple and t.* == .seq) {
            const fits = for (y2.ty.tuple) |e| {
                if (clash(e, t.seq)) break false;
            } else true;
            if (fits) return .{ .code = try c.pr("(try rt.tupleSeq({s}, c.a, {s}))", .{ try c.zt(t.seq), y2.code }), .ty = t };
        }
        if (clash(y2.ty, t)) return c.fail(n.line, "type clash: {s} vs {s}", .{ try c.describe(y2.ty), try c.describe(t) });
        return y2;
    }

    fn join(c: *Compiler, line: u32, a: T, b: T) Err!T {
        if (a.* == .unknown) return b;
        if (b.* == .unknown) return a;
        if (a.* == .any or b.* == .any) return t_any;
        if (tyEql(a, b)) return a;
        switch (a.*) {
            .bitset => |d1| switch (b.*) {
                .bitset => |d2| if (d1 == d2) return a else return c.mk(.{ .set = try c.join(line, c.doms.items[d1].elem, c.doms.items[d2].elem) }),
                .set => |x| if (x.* == .unknown) return a else return c.mk(.{ .set = try c.join(line, c.doms.items[d1].elem, x) }),
                else => {},
            },
            .set => |x| switch (b.*) {
                .bitset => |d2| if (x.* == .unknown) return b else return c.mk(.{ .set = try c.join(line, x, c.doms.items[d2].elem) }),
                .set => return c.mk(.{ .set = try c.join(line, x, b.set) }),
                else => {},
            },
            .dom_fn => |f| switch (b.*) {
                .dom_fn => |g| if (f.dom == g.dom) return c.mk(.{ .dom_fn = .{ .dom = f.dom, .v = try c.join(line, f.v, g.v) } }) else return c.mk(.{ .func = .{ .k = try c.join(line, c.doms.items[f.dom].elem, c.doms.items[g.dom].elem), .v = try c.join(line, f.v, g.v) } }),
                .func => |g| return c.mk(.{ .func = .{ .k = try c.join(line, c.doms.items[f.dom].elem, g.k), .v = try c.join(line, f.v, g.v) } }),
                .tuple => |ys| if (ys.len == 0)
                    return c.mk(.{ .func = .{ .k = c.doms.items[f.dom].elem, .v = f.v } })
                else if (c.doms.items[f.dom].elem == t_int) {
                    var v = f.v;
                    for (ys) |y| v = try c.join(line, v, y);
                    return c.mk(.{ .func = .{ .k = t_int, .v = v } });
                },
                .seq => |y| if ((!c.final or c.meeting) and c.doms.items[f.dom].elem == t_int)
                    return c.mk(.{ .seq = try c.join(line, f.v, y) }),
                .rec => |fs| if (c.doms.items[f.dom].elem == t_str) return c.demote(line, fs, try c.mk(.{ .func = .{ .k = t_str, .v = f.v } })),
                else => {},
            },
            .seq => |x| switch (b.*) {
                .seq => |y| return c.mk(.{ .seq = try c.join(line, x, y) }),
                .tuple => |ys| {
                    var e = x;
                    for (ys) |y| e = try c.join(line, e, y);
                    return c.mk(.{ .seq = e });
                },
                // [i \in 1..n |-> e] in a place that holds sequences: when the
                // place is known to want one, it is built as one (buildFunc)
                .func => |f| if ((!c.final or c.meeting) and (f.k.* == .int or f.k.* == .unknown))
                    return c.mk(.{ .seq = try c.join(line, x, f.v) }),
                .dom_fn => |f| if ((!c.final or c.meeting) and c.doms.items[f.dom].elem == t_int)
                    return c.mk(.{ .seq = try c.join(line, x, f.v) }),
                else => {},
            },
            .tuple => |xs| switch (b.*) {
                .seq => return c.join(line, b, a),
                .dom_fn => return c.join(line, b, a),
                .tuple => |ys| {
                    if (xs.len == ys.len) {
                        const out = try c.a.alloc(T, xs.len);
                        for (out, xs, ys) |*o, x, y| o.* = try c.join(line, x, y);
                        return c.mk(.{ .tuple = out });
                    }
                    // different lengths: a sequence
                    var e: T = t_unknown;
                    for (xs) |x| e = try c.join(line, e, x);
                    for (ys) |y| e = try c.join(line, e, y);
                    return c.mk(.{ .seq = e });
                },
                // <<>> is also the empty function, of any domain
                .func => |f| if (xs.len == 0) {
                    return b;
                } else if (f.k.* == .int or f.k.* == .unknown) {
                    // <<a, b>> is [i \in 1..2 |-> ..]: a function on integers
                    var v = f.v;
                    for (xs) |x| v = try c.join(line, v, x);
                    return c.mk(.{ .func = .{ .k = t_int, .v = v } });
                },
                else => {},
            },
            .rec => |fs| if (b.* == .rec) {
                if (b.rec.len == fs.len and isVariant(fs) == isVariant(b.rec)) {
                    const out = try c.a.alloc(RF, fs.len);
                    for (out, fs, b.rec) |*o, x, y| {
                        if (x.id != y.id) break;
                        o.* = .{ .id = x.id, .ty = try c.join(line, x.ty, y.ty), .opt = x.opt };
                    } else return c.recOrFunc(line, out);
                }
                // records with different fields (or the same in another order)
                return c.variantJoin(line, fs, b.rec);
            },
            .func => |f| switch (b.*) {
                .func => |g| return c.mk(.{ .func = .{ .k = try c.join(line, f.k, g.k), .v = try c.join(line, f.v, g.v) } }),
                .dom_fn => return c.join(line, b, a),
                .tuple => |ys| if (ys.len == 0 or f.k.* == .int or f.k.* == .unknown) return c.join(line, b, a),
                .seq => if (!c.final or c.meeting) return c.join(line, b, a),
                else => {},
            },
            else => {},
        }
        // a record meeting a function on strings: they are both functions
        if (a.* == .rec and b.* == .dom_fn and c.doms.items[b.dom_fn.dom].elem == t_str) return c.demote(line, a.rec, try c.mk(.{ .func = .{ .k = t_str, .v = b.dom_fn.v } }));
        if (a.* == .rec and b.* == .func and (b.func.k.* == .str or b.func.k.* == .unknown)) return c.demote(line, a.rec, b);
        if (b.* == .rec and a.* == .func and (a.func.k.* == .str or a.func.k.* == .unknown)) return c.demote(line, b.rec, a);
        // keep the seqs=true retry for Seq vs [1..n -> V] in final round so sequences stay unboxed
        if (c.final and !c.seqs and ((a.* == .seq and ((b.* == .func and (b.func.k.* == .int or b.func.k.* == .unknown)) or (b.* == .dom_fn and c.doms.items[b.dom_fn.dom].elem == t_int))) or
            (b.* == .seq and ((a.* == .func and (a.func.k.* == .int or a.func.k.* == .unknown)) or (a.* == .dom_fn and c.doms.items[a.dom_fn.dom].elem == t_int)))))
        {
            return c.fail(line, "type clash: {s} vs {s}", .{ try c.describe(a), try c.describe(b) });
        }
        // Heterogeneous fallback: widen only this conflicting slot to rt.Val
        return t_any;
    }

    fn isDemoted(c: *Compiler, fs: []const RF) bool {
        outer: for (c.demoted.items) |ids| {
            if (ids.len != fs.len) continue;
            for (ids, fs) |id, f| if (id != f.id) continue :outer;
            return true;
        }
        return false;
    }

    /// A record type, or a function on its field names when the shape is demoted.
    fn recOrFunc(c: *Compiler, line: u32, fs: []const RF) Err!T {
        if (!c.isDemoted(fs)) {
            if (!isVariant(fs)) if (c.familyOf(fs)) |k| {
                return c.intoFamily(line, k, fs) catch |e| switch (e) {
                    error.CompileFailed => c.mk(.{ .rec = fs }),
                    else => e,
                };
            };
            return c.mk(.{ .rec = fs });
        }
        var v: T = t_unknown;
        for (fs) |f| v = try c.join(line, v, f.ty);
        return c.mk(.{ .func = .{ .k = t_str, .v = v } });
    }

    fn demote(c: *Compiler, line: u32, fs: []const RF, f: T) Err!T {
        if (!c.isDemoted(fs)) {
            const ids = try c.a.alloc(u32, fs.len);
            for (ids, fs) |*id, x| id.* = x.id;
            try c.demoted.append(c.a, ids);
            c.restart = true;
        }
        var v = f.func.v;
        for (fs) |x| v = try c.join(line, v, x.ty);
        return c.mk(.{ .func = .{ .k = try c.join(line, t_str, f.func.k), .v = v } });
    }

    /// The variant family whose fields include all of fs's, if any.
    fn familyOf(c: *Compiler, fs: []const RF) ?usize {
        for (c.variants.items, 0..) |v, k| {
            const all = for (fs) |f| {
                if (fieldIndex(v.rec, f.id) == null) break false;
            } else true;
            if (all) return k;
        }
        return null;
    }

    /// Does t hold a variant that shares a field with the family `fam`, so that
    /// the two are one family? With `plain`, also a record with no field but
    /// the family's.
    fn holdsFamily(c: *Compiler, fam: []const RF, t: T, plain: bool) bool {
        return switch (t.*) {
            .unknown, .any, .boolean, .int, .str, .model, .bitset => false,
            .set, .seq => |x| c.holdsFamily(fam, x, plain),
            .tuple => |xs| for (xs) |x| {
                if (c.holdsFamily(fam, x, plain)) break true;
            } else false,
            .func => |f| c.holdsFamily(fam, f.k, plain) or c.holdsFamily(fam, f.v, plain),
            .dom_fn => |f| c.holdsFamily(fam, f.v, plain),
            .rec => |fs| blk: {
                var shared: usize = 0;
                for (fs) |f| {
                    if (fieldIndex(fam, f.id) != null) shared += 1;
                    if (c.holdsFamily(fam, f.ty, plain)) break :blk true;
                }
                break :blk if (isVariant(fs)) shared > 0 else plain and shared == fs.len;
            },
        };
    }

    /// A family with a field that holds the family again has no finite type:
    /// joining its fields would never end.
    fn failNested(c: *Compiler, line: u32, id: u32) Err {
        return c.fail(line, "a record whose field {s} holds a record of the same kind (records with different fields that meet in one place) is not supported when compiling", .{c.name(id)});
    }

    /// The family's type, with the types of the fields fs has joined in.
    fn intoFamily(c: *Compiler, line: u32, k: usize, fs: []const RF) Err!T {
        const ft = c.variants.items[k];
        const out = try c.a.dupe(RF, ft.rec);
        for (fs) |f| {
            const j = fieldIndex(out, f.id).?;
            if (tyEql(out[j].ty, f.ty)) continue;
            if (c.holdsFamily(ft.rec, out[j].ty, true) or c.holdsFamily(ft.rec, f.ty, true)) return c.failNested(line, f.id);
            out[j].ty = try c.join(line, out[j].ty, f.ty);
        }
        const t = try c.mk(.{ .rec = out });
        if (!tyEql(t, ft)) {
            c.variants.items[k] = t;
            c.changed = true;
        }
        return t;
    }

    /// Two records with different fields: both become one variant type, whose
    /// fields are all of theirs (and of the families they belong to).
    fn variantJoin(c: *Compiler, line: u32, xs: []const RF, ys: []const RF) Err!T {
        var fields: std.ArrayList(RF) = .empty;
        const add = struct {
            fn f(cc: *Compiler, out: *std.ArrayList(RF), src: []const RF) Err!void {
                for (src) |x| if (fieldIndex(out.items, x.id) == null)
                    try out.append(cc.a, .{ .id = x.id, .ty = t_unknown, .opt = true });
            }
        }.f;
        try add(c, &fields, xs);
        try add(c, &fields, ys);
        // absorb the families that share a field with it
        var parts: std.ArrayList([]const RF) = .empty;
        try parts.appendSlice(c.a, &.{ xs, ys });
        var rest: std.ArrayList(T) = .empty;
        try rest.appendSlice(c.a, c.variants.items);
        var k: usize = 0;
        var max_old: usize = 0;
        while (k < rest.items.len) {
            const v = rest.items[k].rec;
            const shares = for (v) |f| {
                if (fieldIndex(fields.items, f.id) != null) break true;
            } else false;
            if (!shares) {
                k += 1;
                continue;
            }
            try add(c, &fields, v);
            try parts.append(c.a, v);
            max_old = @max(max_old, v.len);
            _ = rest.orderedRemove(k);
            k = 0;
        }
        for (parts.items) |fs| for (fs) |f| if (c.holdsFamily(fields.items, f.ty, false)) return c.failNested(line, f.id);
        c.variants = rest;
        for (parts.items) |fs| for (fs) |x| {
            const j = fieldIndex(fields.items, x.id).?;
            fields.items[j].ty = try c.join(line, fields.items[j].ty, x.ty);
        };
        if (fields.items.len > 63) return c.fail(line, "records with more than 63 different fields in one set", .{});
        std.mem.sort(RF, fields.items, {}, struct {
            fn lt(_: void, a: RF, b: RF) bool {
                return a.id < b.id;
            }
        }.lt);
        const t = try c.mk(.{ .rec = fields.items });
        try c.variants.append(c.a, t);
        // the records already typed must become the variant: infer again
        if (max_old != fields.items.len) c.restart = true;
        return t;
    }

    fn joinOpt(c: *Compiler, line: u32, a: T, b: ?T) Err!T {
        return if (b) |x| c.join(line, a, x) else a;
    }

    fn describe(c: *Compiler, t: T) Err![]const u8 {
        return switch (t.*) {
            .unknown => "?",
            .any => "ANY",
            .boolean => "BOOLEAN",
            .int => "Int",
            .str => "STRING",
            .model => "model value",
            .bitset => |d| c.pr("BitSet({s})", .{try c.describe(c.doms.items[d].elem)}),
            .set => |x| c.pr("set of {s}", .{try c.describe(x)}),
            .seq => |x| c.pr("Seq({s})", .{try c.describe(x)}),
            .tuple => |xs| c.pr("{d}-tuple", .{xs.len}),
            .rec => |fs| blk: {
                var s: std.ArrayList(u8) = .empty;
                try s.appendSlice(c.a, "[");
                for (fs, 0..) |f, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, c.name(f.id));
                }
                try s.appendSlice(c.a, "]");
                break :blk s.items;
            },
            .func => |f| c.pr("[{s} -> {s}]", .{ try c.describe(f.k), try c.describe(f.v) }),
            .dom_fn => |f| c.pr("[{s} -> {s}]", .{ try c.describe(c.doms.items[f.dom].elem), try c.describe(f.v) }),
        };
    }

    /// t with Int for the parts that are not known, and <<>> as a sequence.
    fn fill(c: *Compiler, t: T) Err!T {
        return switch (t.*) {
            .unknown => t_int,
            .any, .boolean, .int, .str, .model, .bitset => t,
            .set => |x| c.mk(.{ .set = try c.fill(x) }),
            .seq => |x| c.mk(.{ .seq = try c.fill(x) }),
            .tuple => |xs| {
                // always <<>>: as a sequence, so that it can meet one
                if (xs.len == 0) return c.mk(.{ .seq = t_int });
                const ys = try c.a.alloc(T, xs.len);
                for (xs, ys) |x, *y| y.* = try c.fill(x);
                return c.mk(.{ .tuple = ys });
            },
            .rec => |fs| {
                const gs = try c.a.dupe(std.meta.Child(@TypeOf(fs)), fs);
                for (gs) |*g| g.ty = try c.fill(g.ty);
                return c.mk(.{ .rec = gs });
            },
            .func => |f| c.mk(.{ .func = .{ .k = try c.fill(f.k), .v = try c.fill(f.v) } }),
            .dom_fn => |f| c.mk(.{ .dom_fn = .{ .dom = f.dom, .v = try c.fill(f.v) } }),
        };
    }

    fn setVar(c: *Compiler, line: u32, i: u32, t: T) Err!void {
        if (c.wide_var_dom[i]) |dom_id| {
            const d = c.doms.items[dom_id];
            if (c.vty[i].* == .bitset) {
                if (t.* == .unknown or (t.* == .bitset and t.bitset == dom_id) or (t.* == .set and (t.set.* == .unknown or tyEql(t.set, d.elem)))) {
                    return;
                }
            } else if (c.vty[i].* == .dom_fn and c.vty[i].dom_fn.v.* == .bitset and c.vty[i].dom_fn.v.bitset == dom_id) {
                if (t.* == .unknown) return;
                if (t.* == .dom_fn and t.dom_fn.dom == c.vty[i].dom_fn.dom) {
                    const tv = t.dom_fn.v;
                    if (tv.* == .unknown or (tv.* == .bitset and tv.bitset == dom_id) or (tv.* == .set and (tv.set.* == .unknown or tyEql(tv.set, d.elem)))) {
                        return;
                    }
                }
            }
        }
        const j = try c.join(line, c.vty[i], t);
        if (!tyEql(j, c.vty[i])) {
            c.vty[i] = j;
            c.changed = true;
        }
    }

    /// The Zig type of t.
    fn zt(c: *Compiler, t: T) Err![]const u8 {
        return switch (t.*) {
            // in the final round: the elements of a set or sequence that is always empty
            .unknown => if (c.final) "i64" else "rt.Unknown",
            .any => "rt.Val",
            .boolean => "bool",
            .int => "i64",
            .str => "rt.Str",
            .model => "rt.Model",
            .bitset => |d| blk: {
                const dm = c.doms.items[d];
                if (dm.wide) {
                    break :blk c.pr("rt.WideBitSet({s}, {s}, {d})", .{ try c.zt(dm.elem), try c.domPtr(d), dm.words() });
                }
                break :blk c.pr("rt.BitSet({s}, {s}, {d})", .{ try c.zt(dm.elem), try c.domPtr(d), dm.vals.len });
            },
            .set, .seq => |x| c.pr("[]const {s}", .{try c.zt(x)}),
            .tuple => |xs| blk: {
                var s: std.ArrayList(u8) = .empty;
                try s.appendSlice(c.a, "@Tuple(&.{");
                for (xs, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, try c.zt(x));
                }
                try s.appendSlice(c.a, "})");
                break :blk s.items;
            },
            .func => |f| c.pr("rt.Fn({s}, {s})", .{ try c.zt(f.k), try c.zt(f.v) }),
            .dom_fn => |f| c.pr("rt.DomFn({s}, {s}, {d}, {s})", .{ try c.zt(c.doms.items[f.dom].elem), try c.domPtr(f.dom), c.doms.items[f.dom].vals.len, try c.zt(f.v) }),
            .rec => blk: {
                for (c.recs.items) |r| if (tyEql(r.ty, t)) break :blk r.name;
                const nm = try c.pr("R{d}", .{c.recs.items.len});
                try c.recs.append(c.a, .{ .ty = t, .name = nm });
                break :blk nm;
            },
        };
    }

    /// The type's shape for rt.printS: which slices are sequences and which sets
    /// (the Zig types are the same). b i s m: scalars; S/Q elem: set/sequence;
    /// F key val: function; T/R fields '.': tuple/record.
    fn shape(c: *Compiler, out: *std.ArrayList(u8), t: T) Err!void {
        switch (t.*) {
            .unknown => try out.append(c.a, 'u'),
            .any => try out.append(c.a, 'v'),
            .boolean => try out.append(c.a, 'b'),
            .int => try out.append(c.a, 'i'),
            .str => try out.append(c.a, 's'),
            .model => try out.append(c.a, 'm'),
            .bitset => |d| {
                try out.append(c.a, 'S');
                try c.shape(out, c.doms.items[d].elem);
            },
            .set => |x| {
                try out.append(c.a, 'S');
                try c.shape(out, x);
            },
            .seq => |x| {
                try out.append(c.a, 'Q');
                try c.shape(out, x);
            },
            .func => |f| {
                try out.append(c.a, 'F');
                try c.shape(out, f.k);
                try c.shape(out, f.v);
            },
            .dom_fn => |f| {
                try out.append(c.a, 'F');
                try c.shape(out, c.doms.items[f.dom].elem);
                try c.shape(out, f.v);
            },
            .tuple => |xs| {
                try out.append(c.a, 'T');
                for (xs) |x| try c.shape(out, x);
                try out.append(c.a, '.');
            },
            .rec => |fs| {
                try out.append(c.a, 'R');
                for (fs) |f| try c.shape(out, f.ty);
                try out.append(c.a, '.');
            },
        }
    }

    fn elemOf(c: *const Compiler, t: T) T {
        return switch (t.*) {
            .bitset => |d| c.doms.items[d].elem,
            .set, .seq => |x| x,
            .any => t_any,
            else => t_unknown,
        };
    }

    // ----------------------------------------------------- values as code

    fn tyOfValue(c: *Compiler, v: Value) Err!T {
        return switch (v) {
            .boolean => t_bool,
            .int => t_int,
            .str => t_str,
            .model => t_str, // strings and model values share ids and a type
            .set => |xs| blk: {
                var e: T = t_unknown;
                for (xs) |x| e = try c.join(0, e, try c.tyOfValue(x));
                break :blk c.mk(.{ .set = e });
            },
            .seq => |xs| blk: {
                const ts = try c.a.alloc(T, xs.len);
                for (ts, xs) |*t, x| t.* = try c.tyOfValue(x);
                break :blk c.mk(.{ .tuple = ts });
            },
            .func => |f| blk: {
                const is_rec = f.keys.len > 0 and for (f.keys) |k| {
                    if (k != .str) break false;
                } else true;
                if (is_rec) {
                    const fs = try c.a.alloc(RF, f.keys.len);
                    for (fs, f.keys, f.vals) |*o, k, x| o.* = .{ .id = k.str, .ty = try c.tyOfValue(x) };
                    break :blk c.recOrFunc(0, fs);
                }
                var k: T = t_unknown;
                var x: T = t_unknown;
                for (f.keys) |kk| k = try c.join(0, k, try c.tyOfValue(kk));
                for (f.vals) |vv| x = try c.join(0, x, try c.tyOfValue(vv));
                break :blk c.mk(.{ .func = .{ .k = k, .v = x } });
            },
        };
    }

    /// A cfg constant's type; an empty set is taken as a set of model values
    /// (what cfg sets hold), so the code does not depend on the cfg.
    fn constTy(c: *Compiler, v: Value) Err!T {
        return c.defaultStr(try c.tyOfValue(v));
    }

    fn defaultStr(c: *Compiler, t: T) Err!T {
        return switch (t.*) {
            .unknown => t_str,
            .set => |x| c.mk(.{ .set = try c.defaultStr(x) }),
            .seq => |x| c.mk(.{ .seq = try c.defaultStr(x) }),
            .func => |f| c.mk(.{ .func = .{ .k = try c.defaultStr(f.k), .v = try c.defaultStr(f.v) } }),
            else => t,
        };
    }

    /// v as a Zig expression of type t (t has no unknowns).
    fn lit(c: *Compiler, v: Value, t: T) Err![]const u8 {
        switch (t.*) {
            .boolean => return if (v.boolean) "true" else "false",
            .int => return c.pr("@as(i64, {d})", .{v.int}),
            .str => return c.pr("@as(rt.Str, @enumFromInt({d}))", .{if (v == .model) (v.model | rt.model_bit) else v.str}),
            .model => return c.pr("@as(rt.Model, @enumFromInt({d}))", .{v.model}),
            .bitset => |d| {
                const dm = c.doms.items[d];
                const xs: []const Value = switch (v) {
                    .set => |ys| ys,
                    else => return c.fail(0, "constant is not a set", .{}),
                };
                if (dm.wide) {
                    if (xs.len == 0) return c.pr("{s}.empty()", .{try c.zt(t)});
                    const en = try c.zt(dm.elem);
                    var s: std.ArrayList(u8) = .empty;
                    try s.print(c.a, "(try {s}.fromSliceChecked(&[_]{s}{{", .{ try c.zt(t), en });
                    for (xs, 0..) |x, i| {
                        if (i > 0) try s.appendSlice(c.a, ", ");
                        try s.appendSlice(c.a, try c.lit(x, dm.elem));
                    }
                    try s.appendSlice(c.a, "}))");
                    return s.items;
                }
                var bits: u64 = 0;
                for (xs) |x| {
                    const idx = c.domIdxOfVal(d, x) orelse return c.fail(0, "constant element outside bitset domain", .{});
                    bits |= @as(u64, 1) << @intCast(idx);
                }
                return c.pr("{s}{{ .bits = {d} }}", .{ try c.zt(t), bits });
            },
            .dom_fn => |ft| {
                const f = try c.asFunc(v);
                var s: std.ArrayList(u8) = .empty;
                try s.print(c.a, "({s}{{ .vals = .{{", .{try c.zt(t)});
                for (f.vals, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, try c.lit(x, ft.v));
                }
                try s.appendSlice(c.a, "} })");
                return s.items;
            },
            .set, .seq => |e| {
                const xs: []const Value = switch (v) {
                    .set => |xs| xs,
                    .seq => |xs| xs,
                    .func => |f| if (f.keys.len == 0) &.{} else return c.fail(0, "constant is not a sequence", .{}),
                    else => return c.fail(0, "constant is not a set", .{}),
                };
                var s: std.ArrayList(u8) = .empty;
                const en = try c.zt(e);
                try s.print(c.a, "@as([]const {s}, &[_]{s}{{", .{ en, en });
                for (xs, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, try c.lit(x, e));
                }
                try s.appendSlice(c.a, "})");
                return s.items;
            },
            .tuple => |ts| {
                var s: std.ArrayList(u8) = .empty;
                try s.print(c.a, "@as({s}, .{{", .{try c.zt(t)});
                for (v.seq, ts, 0..) |x, et, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, try c.lit(x, et));
                }
                try s.appendSlice(c.a, "})");
                return s.items;
            },
            .rec => |fs| {
                var s: std.ArrayList(u8) = .empty;
                try s.print(c.a, "{s}{{", .{try c.zt(t)});
                if (isVariant(fs)) {
                    var mask: u64 = 0;
                    for (fs) |f| if (V.apply(v.func, .{ .str = f.id }) != null) {
                        mask |= fieldBit(fs, f.id).?;
                    };
                    try s.print(c.a, ".@\"$has\" = {d}, ", .{mask});
                }
                for (fs, 0..) |f, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    const x = V.apply(v.func, .{ .str = f.id }) orelse if (f.opt) {
                        try s.print(c.a, ".@\"{s}\" = rt.zero({s})", .{ c.name(f.id), try c.zt(f.ty) });
                        continue;
                    } else return c.fail(0, "record constant lacks a field", .{});
                    try s.print(c.a, ".@\"{s}\" = {s}", .{ c.name(f.id), try c.lit(x, f.ty) });
                }
                try s.appendSlice(c.a, "}");
                return s.items;
            },
            .func => |ft| {
                const f = try c.asFunc(v);
                var s: std.ArrayList(u8) = .empty;
                const kn = try c.zt(ft.k);
                const vn = try c.zt(ft.v);
                try s.print(c.a, "({s}{{ .keys = &[_]{s}{{", .{ try c.zt(t), kn });
                for (f.keys, 0..) |k, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, try c.lit(k, ft.k));
                }
                try s.print(c.a, "}}, .vals = &[_]{s}{{", .{vn});
                for (f.vals, 0..) |x, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, try c.lit(x, ft.v));
                }
                try s.appendSlice(c.a, "} })");
                return s.items;
            },
            .any => switch (v) {
                .boolean => |b| return if (b) "rt.Val{ .boolean = true }" else "rt.Val{ .boolean = false }",
                .int => |x| return c.pr("rt.Val{{ .int = @as(i64, {d}) }}", .{x}),
                .str => |s| return c.pr("rt.Val{{ .str = @as(rt.Str, @enumFromInt({d})) }}", .{s}),
                .model => |m| return c.pr("rt.Val{{ .str = @as(rt.Str, @enumFromInt({d})) }}", .{m | rt.model_bit}),
                .set => |xs| {
                    var s: std.ArrayList(u8) = .empty;
                    try s.appendSlice(c.a, "rt.Val{ .set = &[_]rt.Val{");
                    for (xs, 0..) |x, i| {
                        if (i > 0) try s.appendSlice(c.a, ", ");
                        try s.appendSlice(c.a, try c.lit(x, t_any));
                    }
                    try s.appendSlice(c.a, "} }");
                    return s.items;
                },
                .seq => |xs| {
                    var s: std.ArrayList(u8) = .empty;
                    try s.appendSlice(c.a, "rt.Val{ .seq = &[_]rt.Val{");
                    for (xs, 0..) |x, i| {
                        if (i > 0) try s.appendSlice(c.a, ", ");
                        try s.appendSlice(c.a, try c.lit(x, t_any));
                    }
                    try s.appendSlice(c.a, "} }");
                    return s.items;
                },
                .func => |f| {
                    const is_seq = f.keys.len == 0 or for (f.keys, 1..) |k, idx| {
                        if (k != .int or k.int != @as(i64, @intCast(idx))) break false;
                    } else true;
                    if (is_seq) {
                        var s: std.ArrayList(u8) = .empty;
                        try s.appendSlice(c.a, "rt.Val{ .seq = &[_]rt.Val{");
                        for (f.vals, 0..) |x, i| {
                            if (i > 0) try s.appendSlice(c.a, ", ");
                            try s.appendSlice(c.a, try c.lit(x, t_any));
                        }
                        try s.appendSlice(c.a, "} }");
                        return s.items;
                    }
                    var s: std.ArrayList(u8) = .empty;
                    try s.appendSlice(c.a, "rt.Val{ .func = .{ .keys = &[_]rt.Val{");
                    for (f.keys, 0..) |k, i| {
                        if (i > 0) try s.appendSlice(c.a, ", ");
                        try s.appendSlice(c.a, try c.lit(k, t_any));
                    }
                    try s.appendSlice(c.a, "}, .vals = &[_]rt.Val{");
                    for (f.vals, 0..) |x, i| {
                        if (i > 0) try s.appendSlice(c.a, ", ");
                        try s.appendSlice(c.a, try c.lit(x, t_any));
                    }
                    try s.appendSlice(c.a, "} } }");
                    return s.items;
                },
            },
            .unknown => return c.fail(0, "constant of unknown type", .{}),
        }
    }

    /// v as a function: a sequence is one on 1..Len.
    fn asFunc(c: *Compiler, v: Value) Err!*const V.Func {
        const xs = switch (v) {
            .func => |f| return f,
            .seq => |xs| xs,
            else => return c.fail(0, "constant is not a function", .{}),
        };
        const ks = try c.a.alloc(Value, xs.len);
        for (ks, 1..) |*k, i| k.* = .{ .int = @intCast(i) };
        const f = try c.a.create(V.Func);
        f.* = .{ .keys = ks, .vals = xs };
        return f;
    }

    /// A precomputed value as code, when its type is fully known.
    fn constEx(c: *Compiler, v: Value, expect: ?T) Err!?Ex {
        var t = try c.tyOfValue(v);
        if (expect) |e| t = c.join(0, t, e) catch t;
        if (!known(t)) return null;
        if (!c.final) return .{ .code = "", .ty = t };
        return .{ .code = try c.lit(v, t), .ty = t };
    }

    /// Wraps code so Zig gives it type t (empty literals, if branches).
    fn typed(c: *Compiler, code: []const u8, t: T) Err!Ex {
        if (!c.final or !known(t)) return .{ .code = code, .ty = t };
        return .{ .code = try c.pr("@as({s}, {s})", .{ try c.zt(t), code }), .ty = t };
    }

    /// A closed, state-independent value: a global set in setup(). `v` is
    /// its value under the cfg used when compiling, which gives its type.
    fn hoist(c: *Compiler, key: *const anyopaque, v: Value, expect: ?T, gen: anytype) Err!?Ex {
        var t = if (c.hty.get(key)) |h| h else try c.tyOfValue(v);
        if (expect) |e| t = c.join(0, t, e) catch t;
        if (!c.final) {
            // the generated code's own type too: a function on strings built by
            // [x \in S |-> ..] has a record-like value, and they must agree
            const saved_p0 = c.primed;
            const saved_i0 = c.init_mode;
            const saved_c0 = c.cur_nx;
            c.primed = false;
            c.init_mode = false;
            c.cur_nx = null;
            defer {
                c.primed = saved_p0;
                c.init_mode = saved_i0;
                c.cur_nx = saved_c0;
            }
            const gen_exp = if (expect) |e| (if (e.* == .unknown) t_unknown else e) else t_unknown;
            if (gen.run(c, gen_exp)) |g| {
                if (g.ty.* == .dom_fn and (t.* == .func or t.* == .seq or t.* == .tuple) and (expect == null or expect.?.* == .unknown or expect.?.* == .dom_fn)) {
                    t = g.ty;
                } else if (g.ty.* == .bitset and t.* == .set and allowsBitSet(expect)) {
                    t = g.ty;
                } else if (g.ty.* == .set and g.ty.set.* == .bitset and t.* == .set and t.set.* == .set and expect != null and expect.?.* == .set and expect.?.set.* == .bitset) {
                    t = g.ty;
                } else if (g.ty.* == .set and g.ty.set.* == .dom_fn and t.* == .set and (t.set.* == .func or t.set.* == .seq or t.set.* == .tuple) and (expect == null or expect.?.* == .unknown or (expect.?.* == .set and (expect.?.set.* == .unknown or expect.?.set.* == .dom_fn)))) {
                    t = g.ty;
                } else if (c.join(0, t, g.ty)) |j| t = j else |_| {}
            } else |e| if (e == error.OutOfMemory) return e;
            if (!known(t)) return null;
            const old = c.hty.get(key);
            if (old == null or !tyEql(old.?, t)) {
                try c.hty.put(c.a, key, t);
                c.changed = true;
            }
            return .{ .code = "", .ty = t, .sid = if (v == .str) v.str else null };
        }
        if (!known(t)) return null;
        if (c.hoisted.get(key)) |x| if (tyEql(x.ty, t)) return x;
        // generate its code in a closed context
        const saved_p = c.primed;
        const saved_i = c.init_mode;
        const saved_at = c.at;
        const saved_s = c.in_setup;
        const saved_c = c.cur_nx;
        c.primed = false;
        c.init_mode = false;
        c.at = null;
        c.in_setup = true;
        c.cur_nx = null;
        defer {
            c.primed = saved_p;
            c.init_mode = saved_i;
            c.at = saved_at;
            c.in_setup = saved_s;
            c.cur_nx = saved_c;
        }
        // not every closed value can be built by generated code (a function
        // set, say): then it is baked in as a literal of this cfg's value
        var code = gen.run(c, t) catch |e| switch (e) {
            error.CompileFailed => Ex{ .code = try c.lit(v, t), .ty = t },
            else => return e,
        };
        // (<<>> whose code is a sequence, and nothing said so before)
        code = try c.coerce(0, code, t);
        if (clash(t, code.ty) or clash(code.ty, t)) return null;
        // (an empty set in it, whose elements' type only t tells)
        if (!known(code.ty) and !try c.sameZig(code.ty, t)) code = .{ .code = try c.lit(v, t), .ty = t };
        const nm = try c.fresh("g");
        const tn = try c.zt(t);
        try c.globals.print(c.a, "var {s}: {s} = undefined;\n", .{ nm, tn });
        try c.setup.print(c.a, "    {s} = @as({s}, {s});\n", .{ nm, tn, code.code });
        const x = Ex{ .code = nm, .ty = t, .sid = if (v == .str) v.str else null };
        try c.hoisted.put(c.a, key, x);
        return x;
    }

    fn push(c: *Compiler, env: Env, b: Binding) Err!Env {
        const f = try c.a.create(Frame);
        f.* = .{ .b = b, .next = env };
        return f;
    }

    fn lookup(env: Env, i: u32) *Frame {
        var f = env.?;
        var k = i;
        while (k > 0) : (k -= 1) f = f.next.?;
        return f;
    }

    // -------------------------------------------------------- expressions

    fn varFieldZt(c: *Compiler, i: usize) Err![]const u8 {
        if (c.var_pack_zt[i]) |pzt| return pzt;
        return c.zt(c.vty[i]);
    }

    fn varPackHasBoundedSeq(c: *const Compiler, i: usize) bool {
        const pzt = c.var_pack_zt[i] orelse return false;
        return std.mem.indexOf(u8, pzt, "BoundedSeq(") != null;
    }

    fn readVarExpr(c: *Compiler, src: []const u8, i: usize) Err![]const u8 {
        const vname = c.p.var_names[i];
        if (c.var_pack_zt[i] == null) return c.pr("{s}.@\"{s}\"", .{ src, vname });
        if (c.vty[i].* == .int) return c.pr("@as(i64, {s}.@\"{s}\")", .{ src, vname });
        if (c.vty[i].* == .seq) return c.pr("(try rt.unpackBoundedSlice({s}, c.a, &{s}.@\"{s}\"))", .{ try c.zt(c.vty[i].seq), src, vname });
        if (c.varPackHasBoundedSeq(i)) return c.pr("(try rt.unpackValAlloc({s}, c.a, {s}.@\"{s}\"))", .{ try c.zt(c.vty[i]), src, vname });
        return c.pr("rt.unpackVal({s}, {s}.@\"{s}\")", .{ try c.zt(c.vty[i]), src, vname });
    }

    fn readCurVar(c: *Compiler, n: *const Node, i: u32) Err![]const u8 {
        if (c.cur_nx) |cur| {
            return cur[i] orelse return c.fail(n.line, "variable '{s}' not assigned by left operand of \\cdot", .{c.p.var_names[i]});
        }
        return c.readVarExpr("s", i);
    }

    fn readVar(c: *Compiler, n: *const Node, i: u32, path: ?*const Path) Err!Ex {
        const vname = c.p.var_names[i];
        if (c.init_mode or c.primed) {
            const pth = path orelse return c.fail(n.line, "primed variable '{s}' outside an action", .{vname});
            const code = pth.nx[i] orelse {
                c.unassigned = true;
                return c.fail(n.line, "variable '{s}' read before it is assigned", .{vname});
            };
            if (pth.packed_nx[i]) {
                if (c.varPackHasBoundedSeq(i)) {
                    return .{ .code = try c.pr("(try rt.unpackValAlloc({s}, c.a, {s}))", .{ try c.zt(c.vty[i]), code }), .ty = c.vty[i] };
                }
                return .{ .code = try c.pr("rt.unpackVal({s}, {s})", .{ try c.zt(c.vty[i]), code }), .ty = c.vty[i] };
            }
            return .{ .code = code, .ty = c.vty[i] };
        }
        if (c.init_mode) return c.fail(n.line, "variable '{s}' read in Init before it is assigned", .{vname});
        return .{ .code = try c.readCurVar(n, i), .ty = c.vty[i] };
    }

    fn boolEx(c: *Compiler, n: *Node, env: Env, path: ?*const Path) Err![]const u8 {
        const e = try c.expr(n, env, path, t_bool);
        if (e.ty.* == .any) return if (c.final) c.pr("(try rt.asBool(c, {d}, {s}))", .{ n.line, e.code }) else "";
        if (e.ty.* != .boolean and e.ty.* != .unknown) return c.fail(n.line, "expected a Boolean, got {s}", .{try c.describe(e.ty)});
        return e.code;
    }

    fn intEx(c: *Compiler, n: *Node, env: Env, path: ?*const Path) Err![]const u8 {
        const e = try c.expr(n, env, path, t_int);
        if (e.ty.* == .any) return if (c.final) c.pr("(try rt.asInt(c, {d}, {s}))", .{ n.line, e.code }) else "";
        if (e.ty.* != .int and e.ty.* != .unknown) return c.fail(n.line, "expected an integer, got {s}", .{try c.describe(e.ty)});
        return e.code;
    }

    fn callOp(c: *Compiler, n: *Node, d: *ast.Def, cenv: Env, args: []*Node, env: Env, path: ?*const Path, expect: ?T) Err!Ex {
        if (d.cached) |ptr| if (d.params.len == 0) {
            const v = @as(*const Value, @ptrCast(@alignCast(ptr))).*;
            const G = struct {
                d: *ast.Def,
                fn run(g: @This(), cc: *Compiler, t: T) Err!Ex {
                    if (g.d.fn_binds) |bs| return cc.buildFunc(g.d.body, bs, g.d.body, null, null, t);
                    cc.no_hoist = g.d.body;
                    return cc.expr(g.d.body, null, null, t);
                }
            };
            if (try c.hoist(d, v, expect, G{ .d = d })) |x| return x;
        };
        if (args.len != d.params.len) return c.fail(n.line, "'{s}' takes {d} arguments", .{ d.name, d.params.len });
        if (try c.tryCompileExtIntrinsic(n, d, args, env, path, expect)) |res| return res;
        if (d.fn_binds == null and c.recursive.contains(d)) return c.callRecOp(n, d, cenv, args, env, path);
        // (an operator given to a higher-order one may call that one again: only
        // its own body says that it is recursive)
        if (d.fn_binds == null and d.name.ptr != by_name.ptr and (!d.higherOrder() or mentions(*Node, d.body, d))) for (c.inlining.items) |o| if (o == d) {
            // it calls itself: start over with a function for it
            if (c.final) return c.fail(n.line, "operator '{s}' is recursive", .{d.name});
            try c.recursive.put(c.a, d, {});
            c.restart = true;
            return .{ .code = "", .ty = t_unknown };
        };
        if (c.depth > 64) return c.fail(n.line, "operator '{s}' is recursive in a way that is not supported when compiling", .{d.name});
        c.depth += 1;
        defer c.depth -= 1;
        if (d.fn_binds) |bs| {
            if (args.len != 0) return c.fail(n.line, "function definition with parameters", .{});
            return c.buildFunc(n, bs, d.body, cenv, path, expect);
        }
        // Final-pass monomorphic outlining of large pure operators so repeated calls
        // don't bloat spec.zig / LLVM compile time.
        if (c.final and cenv == null and !c.primed and !c.init_mode and !c.in_setup and c.at == null and c.enabled_lbl == null and c.cur_nx == null and
            d.name.ptr != by_name.ptr and !d.higherOrder() and (expect == null or known(expect.?)) and astSize(d.body, 20) >= 20)
        {
            var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
            if (statePred(d.body, &seen, c.a)) {
                if (try c.tryOutlineOp(d, args, env, path, expect)) |res| return res;
            }
        }
        if (args.len == 0) {
            try c.inlining.append(c.a, d);
            defer _ = c.inlining.pop();
            return c.expr(d.body, cenv, path, expect);
        }
        var decls: std.ArrayList(u8) = .empty;
        var e = cenv;
        for (args, 0..) |arg, i| e = try c.push(e, try c.argBinding(n, d, i, arg, env, path, false, &decls));
        try c.inlining.append(c.a, d);
        defer _ = c.inlining.pop();
        const body = try c.expr(d.body, e, path, expect);
        const lbl = try c.fresh("b");
        return c.typed(try c.pr("({s}: {{ {s}break :{s} {s}; }})", .{ lbl, decls.items, lbl, body.code }), body.ty);
    }

    /// Lowers standard CommunityModules (`FiniteSetsExt`, `SequencesExt`, `Folds`,
    /// `Functions`) recursive higher-order fold/quantify idioms directly into inline
    /// loops so external copies of `FiniteSetsExt.tla` / `SequencesExt.tla` compile
    /// without hitting recursive higher-order monomorphization limits (#86).
    fn isTrivialChooseArg(arg: *Node, env: Env) bool {
        const body: *Node = switch (arg.data) {
            .lambda => |d| if (d.params.len == 1) d.body else return false,
            .ident => |x| switch (x.ref) {
                .op => |d| if (d.params.len == 1) d.body else return false,
                .local => |i| blk: {
                    const f = lookup(env, i);
                    if (f.b == .op and f.b.op.d.params.len == 1) break :blk f.b.op.d.body;
                    return false;
                },
                else => return false,
            },
            else => return false,
        };
        return body.data == .choose and body.data.choose.body.data == .boolean and body.data.choose.body.data.boolean;
    }

    fn setSliceAndElem(c: *Compiler, line: u32, sx: Ex) Err!?struct { slice_code: []const u8, elem_ty: T } {
        return switch (sx.ty.*) {
            .set => |et| .{ .slice_code = sx.code, .elem_ty = et },
            .bitset => |di| .{
                .slice_code = if (c.final) try c.pr("(try ({s}).toSlice(c.a))", .{sx.code}) else "",
                .elem_ty = c.doms.items[di].elem,
            },
            .any => .{
                .slice_code = if (c.final) try c.pr("(try rt.asSet(c, {d}, {s}))", .{ line, sx.code }) else "",
                .elem_ty = t_any,
            },
            .unknown => .{ .slice_code = "", .elem_ty = t_unknown },
            else => null,
        };
    }

    fn emitSetFoldLoop(
        c: *Compiler,
        n: *Node,
        op_arg: *Node,
        base_arg: *Node,
        set_arg: *Node,
        map_arg: ?*Node,
        env: Env,
        path: ?*const Path,
        expect: ?T,
    ) Err!?Ex {
        const op_b = c.opBinding(n, op_arg, env) catch return null;
        if (op_b.op.d.params.len != 2) return null;
        const map_b: ?Binding = if (map_arg) |ma| (c.opBinding(n, ma, env) catch return null) else null;
        if (map_b) |mb| if (mb.op.d.params.len != 1) return null;

        const sx = try c.expr(set_arg, env, path, null);
        const se = (try c.setSliceAndElem(n.line, sx)) orelse return null;
        const bx = try c.expr(base_arg, env, path, expect);

        const elem_nm = try c.fresh("e");
        const acc_nm = try c.fresh("acc");

        const item_ex: Ex = if (map_b) |mb|
            try c.applyOp(n, mb.op.d, mb.op.env, &.{.{ .code = elem_nm, .ty = se.elem_ty }}, path, null)
        else
            .{ .code = elem_nm, .ty = se.elem_ty };

        var acc_ty = try c.joinOpt(n.line, bx.ty, expect);
        var step = try c.applyOp(n, op_b.op.d, op_b.op.env, &.{ item_ex, .{ .code = acc_nm, .ty = acc_ty } }, path, expect);
        const joined = try c.join(n.line, acc_ty, step.ty);
        if (!tyEql(joined, acc_ty)) {
            acc_ty = joined;
            step = try c.applyOp(n, op_b.op.d, op_b.op.env, &.{ item_ex, .{ .code = acc_nm, .ty = acc_ty } }, path, acc_ty);
        }
        if (acc_ty.* == .unknown) return try c.unknownEx(n, "FoldSet");
        if (!c.final) return .{ .code = "", .ty = acc_ty };

        const base_c = try c.coerce(base_arg.line, bx, acc_ty);
        const step_c = try c.coerce(n.line, step, acc_ty);
        const lbl = try c.fresh("b");
        const sl_nm = try c.fresh("fs");
        const idx_nm = try c.fresh("fi");
        // Reverse iteration matches `LET x == CHOOSE x \in S : TRUE IN op(x, FoldSet(op, base, S \ {x}))`.
        return .{
            .code = try c.pr(
                "({s}: {{ const {s} = {s}; var {s}: {s} = {s}; var {s}: usize = {s}.len; while ({s} > 0) {{ {s} -= 1; const {s} = {s}[{s}]; rt.touch({s}); {s} = {s}; }} break :{s} {s}; }})",
                .{ lbl, sl_nm, se.slice_code, acc_nm, try c.zt(acc_ty), base_c.code, idx_nm, sl_nm, idx_nm, idx_nm, elem_nm, sl_nm, idx_nm, elem_nm, acc_nm, step_c.code, lbl, acc_nm },
            ),
            .ty = acc_ty,
        };
    }

    fn tryCompileExtIntrinsic(c: *Compiler, n: *Node, d: *ast.Def, args: []*Node, env: Env, path: ?*const Path, expect: ?T) Err!?Ex {
        if (d.fn_binds != null or d.name.ptr == by_name.ptr) return null;
        const is_rec = mentions(*Node, d.body, d);

        // FoldSet(op(_, _), base, set)
        if (std.mem.eql(u8, d.name, "FoldSet") and args.len == 3 and d.opParam(0) and !d.opParam(1) and !d.opParam(2) and is_rec) {
            return c.emitSetFoldLoop(n, args[0], args[1], args[2], null, env, path, expect);
        }
        // ReduceSet(op(_, _), set, acc)
        if (std.mem.eql(u8, d.name, "ReduceSet") and args.len == 3 and d.opParam(0) and !d.opParam(1) and !d.opParam(2) and is_rec) {
            return c.emitSetFoldLoop(n, args[0], args[2], args[1], null, env, path, expect);
        }
        // MapThenFoldSet(op(_, _), base, f(_), choose(_), set)
        if (std.mem.eql(u8, d.name, "MapThenFoldSet") and args.len == 5 and d.opParam(0) and d.opParam(2) and d.opParam(3) and is_rec) {
            if (isTrivialChooseArg(args[3], env)) {
                return c.emitSetFoldLoop(n, args[0], args[1], args[4], args[2], env, path, expect);
            }
        }
        // Quantify(S, P(_)) == Cardinality({s \in S : P(s)})
        if (std.mem.eql(u8, d.name, "Quantify") and args.len == 2 and !d.opParam(0) and d.opParam(1)) {
            const op_b = c.opBinding(n, args[1], env) catch return null;
            if (op_b.op.d.params.len != 1) return null;
            const sx = try c.expr(args[0], env, path, null);
            const se = (try c.setSliceAndElem(n.line, sx)) orelse return null;
            const elem_nm = try c.fresh("q");
            const pred = try c.applyOp(n, op_b.op.d, op_b.op.env, &.{.{ .code = elem_nm, .ty = se.elem_ty }}, path, t_bool);
            if (pred.ty.* != .boolean and pred.ty.* != .unknown and pred.ty.* != .any) return null;
            if (!c.final) return .{ .code = "", .ty = t_int };
            const pred_c = try c.coerce(n.line, pred, t_bool);
            const lbl = try c.fresh("b");
            const cnt = try c.fresh("cnt");
            return .{
                .code = try c.pr("({s}: {{ var {s}: i64 = 0; for ({s}) |{s}| {{ rt.touch({s}); if ({s}) {s} += 1; }} break :{s} {s}; }})", .{
                    lbl, cnt, se.slice_code, elem_nm, elem_nm, pred_c.code, cnt, lbl, cnt,
                }),
                .ty = t_int,
            };
        }
        // FoldLeft(op(_, _), base, seq)
        if (std.mem.eql(u8, d.name, "FoldLeft") and args.len == 3 and d.opParam(0) and !d.opParam(1) and !d.opParam(2) and is_rec) {
            const op_b = c.opBinding(n, args[0], env) catch return null;
            if (op_b.op.d.params.len != 2) return null;
            const sq = try c.seqArg(n, args[2], env, path, null);
            const bx = try c.expr(args[1], env, path, expect);
            const elem_nm = try c.fresh("e");
            const acc_nm = try c.fresh("acc");
            var acc_ty = try c.joinOpt(n.line, bx.ty, expect);
            var step = try c.applyOp(n, op_b.op.d, op_b.op.env, &.{ .{ .code = acc_nm, .ty = acc_ty }, .{ .code = elem_nm, .ty = c.elemOf(sq.ty) } }, path, expect);
            const joined = try c.join(n.line, acc_ty, step.ty);
            if (!tyEql(joined, acc_ty)) {
                acc_ty = joined;
                step = try c.applyOp(n, op_b.op.d, op_b.op.env, &.{ .{ .code = acc_nm, .ty = acc_ty }, .{ .code = elem_nm, .ty = c.elemOf(sq.ty) } }, path, acc_ty);
            }
            if (acc_ty.* == .unknown) return try c.unknownEx(n, "FoldLeft");
            if (!c.final) return .{ .code = "", .ty = acc_ty };
            const base_c = try c.coerce(args[1].line, bx, acc_ty);
            const step_c = try c.coerce(n.line, step, acc_ty);
            const lbl = try c.fresh("b");
            return .{
                .code = try c.pr("({s}: {{ var {s}: {s} = {s}; for ({s}) |{s}| {{ rt.touch({s}); {s} = {s}; }} break :{s} {s}; }})", .{
                    lbl, acc_nm, try c.zt(acc_ty), base_c.code, sq.code, elem_nm, elem_nm, acc_nm, step_c.code, lbl, acc_nm,
                }),
                .ty = acc_ty,
            };
        }
        // FoldRight(op(_, _), seq, base)
        if (std.mem.eql(u8, d.name, "FoldRight") and args.len == 3 and d.opParam(0) and !d.opParam(1) and !d.opParam(2) and is_rec) {
            const op_b = c.opBinding(n, args[0], env) catch return null;
            if (op_b.op.d.params.len != 2) return null;
            const sq = try c.seqArg(n, args[1], env, path, null);
            const bx = try c.expr(args[2], env, path, expect);
            const elem_nm = try c.fresh("e");
            const acc_nm = try c.fresh("acc");
            var acc_ty = try c.joinOpt(n.line, bx.ty, expect);
            var step = try c.applyOp(n, op_b.op.d, op_b.op.env, &.{ .{ .code = elem_nm, .ty = c.elemOf(sq.ty) }, .{ .code = acc_nm, .ty = acc_ty } }, path, expect);
            const joined = try c.join(n.line, acc_ty, step.ty);
            if (!tyEql(joined, acc_ty)) {
                acc_ty = joined;
                step = try c.applyOp(n, op_b.op.d, op_b.op.env, &.{ .{ .code = elem_nm, .ty = c.elemOf(sq.ty) }, .{ .code = acc_nm, .ty = acc_ty } }, path, acc_ty);
            }
            if (acc_ty.* == .unknown) return try c.unknownEx(n, "FoldRight");
            if (!c.final) return .{ .code = "", .ty = acc_ty };
            const base_c = try c.coerce(args[2].line, bx, acc_ty);
            const step_c = try c.coerce(n.line, step, acc_ty);
            const lbl = try c.fresh("b");
            const sl_nm = try c.fresh("fq");
            const idx_nm = try c.fresh("fi");
            return .{
                .code = try c.pr(
                    "({s}: {{ const {s} = {s}; var {s}: {s} = {s}; var {s}: usize = {s}.len; while ({s} > 0) {{ {s} -= 1; const {s} = {s}[{s}]; rt.touch({s}); {s} = {s}; }} break :{s} {s}; }})",
                    .{ lbl, sl_nm, sq.code, acc_nm, try c.zt(acc_ty), base_c.code, idx_nm, sl_nm, idx_nm, idx_nm, elem_nm, sl_nm, idx_nm, elem_nm, acc_nm, step_c.code, lbl, acc_nm },
                ),
                .ty = acc_ty,
            };
        }
        return null;
    }

    fn tryOutlineOp(c: *Compiler, d: *ast.Def, args: []*Node, env: Env, path: ?*const Path, expect: ?T) Err!?Ex {
        // Check if all arguments can be passed as plain typed Zig values (no lambdas/op params/sid-dependent literals).
        for (args, 0..) |arg, i| {
            if (d.opParam(i) or arg.data == .lambda) return null;
            if (arg.data == .ident and arg.data.ident.ref == .local) {
                const f = lookup(env, arg.data.ident.ref.local);
                if (f.b == .op and f.b.op.d.name.ptr == by_name.ptr) return null;
            }
        }
        const evaled = try c.a.alloc(Ex, args.len);
        const zts = try c.a.alloc([]const u8, args.len);
        var key_buf: std.ArrayList(u8) = .empty;
        try key_buf.print(c.a, "{x}:", .{@intFromPtr(d)});
        for (args, 0..) |arg, i| {
            const x = try c.expr(arg, env, path, null);
            if (!known(x.ty) or x.sid != null or x.dom != null) return null;
            evaled[i] = x;
            zts[i] = try c.zt(x.ty);
            if (i > 0) try key_buf.append(c.a, ',');
            try key_buf.appendSlice(c.a, zts[i]);
        }
        try key_buf.append(c.a, '|');
        if (expect) |e| try key_buf.appendSlice(c.a, try c.zt(e)) else try key_buf.append(c.a, '_');
        const key = key_buf.items;

        const out_op = if (c.out_ops.get(key)) |existing|
            existing
        else blk: {
            var benv: Env = null;
            var params: std.ArrayList(u8) = .empty;
            var touches: std.ArrayList(u8) = .empty;
            for (evaled, zts, 0..) |x, tz, i| {
                const pnm = try c.pr("q{d}", .{i});
                benv = try c.push(benv, .{ .val = .{ .code = pnm, .ty = x.ty } });
                try params.print(c.a, ", {s}: {s}", .{ pnm, tz });
                try touches.print(c.a, "rt.touch({s}); ", .{pnm});
            }
            try c.inlining.append(c.a, d);
            defer _ = c.inlining.pop();
            const body = try c.expr(d.body, benv, null, expect);
            if (c.restart or !known(body.ty)) {
                // Fall back to inline expression without caching
                if (args.len == 0) return body;
                var decls: std.ArrayList(u8) = .empty;
                for (evaled, 0..) |x, i| try decls.print(c.a, "const q{d} = {s}; rt.touch(q{d}); ", .{ i, x.code, i });
                const lbl = try c.fresh("b");
                return try c.typed(try c.pr("({s}: {{ {s}break :{s} {s}; }})", .{ lbl, decls.items, lbl, body.code }), body.ty);
            }
            const fn_name = try c.fresh("out");
            const noinl: []const u8 = if (body.code.len > 1500) "noinline " else "";
            try c.fn_decls.print(c.a, "{s}fn {s}(c: *rt.Ctx, s: *const State{s}) anyerror!{s} {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    {s}\n    return {s};\n}}\n\n", .{ noinl, fn_name, params.items, try c.zt(body.ty), touches.items, body.code });
            const entry = OutOp{ .name = fn_name, .ty = body.ty, .sid = body.sid };
            try c.out_ops.put(c.a, key, entry);
            break :blk entry;
        };
        var call_args: std.ArrayList(u8) = .empty;
        for (evaled) |x| try call_args.print(c.a, ", {s}", .{x.code});
        return Ex{ .code = try c.pr("(try {s}(c, s{s}))", .{ out_op.name, call_args.items }), .ty = out_op.ty, .sid = out_op.sid };
    }

    /// What parameter i of d is bound to for the argument arg, as the
    /// interpreter does: the operator it names (P(_) parameters, LAMBDA), arg
    /// itself by name (`lazy`: an action's argument that may read the next
    /// state), or its value, declared in `decls`.
    fn argBinding(c: *Compiler, n: *const Node, d: *const ast.Def, i: usize, arg: *Node, env: Env, path: ?*const Path, lazy: bool, decls: *std.ArrayList(u8)) Err!Binding {
        if (d.opParam(i) or arg.data == .lambda) return c.opBinding(n, arg, env);
        if (arg.data == .ident and arg.data.ident.ref == .local) {
            const f = lookup(env, arg.data.ident.ref.local);
            if (f.b == .op and f.b.op.d.name.ptr == by_name.ptr) return f.b; // passed on, still by name
            if (lazy and f.b == .op and f.b.op.d.no_action != .yes) return c.byName(arg, env);
        }
        if (lazy and (E.hasPrime(arg) or (c.init_mode and E.readsState(arg)))) return c.byName(arg, env);
        const x = try c.expr(arg, env, path, null);
        // an empty set or sequence on its own: its type is that of where it is used
        if (c.final and !known(x.ty)) return c.byName(arg, env);
        const nm = try c.fresh("a");
        try decls.print(c.a, "const {s} = {s}; rt.touch({s}); ", .{ nm, x.code, nm });
        return .{ .val = .{ .code = nm, .ty = x.ty, .sid = x.sid, .dom = x.dom, .dom_idx = x.dom_idx } };
    }

    fn byName(c: *Compiler, arg: *Node, env: Env) Err!Binding {
        const d = try c.a.create(ast.Def);
        d.* = .{ .name = by_name, .params = &.{}, .body = arg, .line = arg.line };
        return .{ .op = .{ .d = d, .env = env } };
    }

    /// The operator an argument names: a definition, an operator parameter, or a LAMBDA.
    fn opBinding(c: *Compiler, n: *const Node, arg: *Node, env: Env) Err!Binding {
        switch (arg.data) {
            .lambda => |d| return .{ .op = .{ .d = d, .env = env } },
            .ident => |x| switch (x.ref) {
                .op => |d| return .{ .op = .{ .d = d, .env = null } },
                .local => |i| {
                    const f = lookup(env, i);
                    if (f.b == .op) return f.b;
                },
                else => {},
            },
            else => {},
        }
        return c.fail(n.line, "expected an operator (a name or a LAMBDA) as argument", .{});
    }

    /// Op(vals) for an operator binding.
    fn applyOp(c: *Compiler, n: *const Node, d: *ast.Def, cenv: Env, vals: []const Ex, path: ?*const Path, expect: ?T) Err!Ex {
        if (d.fn_binds != null or c.recursive.contains(d)) return c.fail(n.line, "'{s}' as an operator argument is not supported when compiling", .{d.name});
        if (c.depth > 64) return c.fail(n.line, "operator '{s}' is recursive in a way that is not supported when compiling", .{d.name});
        c.depth += 1;
        defer c.depth -= 1;
        var e = cenv;
        for (vals) |v| e = try c.push(e, .{ .val = v });
        try c.inlining.append(c.a, d);
        defer _ = c.inlining.pop();
        return c.expr(d.body, e, path, expect);
    }

    /// Does what the operator (or what its LET siblings) computes depend on the state?
    fn opReadsState(d: *const ast.Def, cenv: Env) bool {
        if (E.readsState(d.body)) return true;
        var f = cenv;
        while (f) |x| : (f = x.next) if (x.b == .op and x.b.op.d != d and E.readsState(x.b.op.d.body)) return true;
        return false;
    }

    /// A call of a recursive operator: a Zig function, with the values the
    /// operator captures as its first parameters.
    fn callRecOp(c: *Compiler, n: *Node, d: *ast.Def, cenv: Env, args: []*Node, env: Env, path: ?*const Path) Err!Ex {
        // the function reads the current state only
        if ((c.primed or c.init_mode or c.cur_nx != null) and opReadsState(d, cenv)) return c.fail(n.line, "the recursive operator '{s}' reads the state where it is primed (not supported when compiling)", .{d.name});
        var ec = EnvCopy{};
        const body_env = try c.copyEnv(cenv, &ec);
        // an operator argument is part of what is compiled: one function for each
        const ops = try c.a.alloc(?Binding, args.len);
        for (args, ops, 0..) |arg, *o, i| {
            o.* = null;
            if (!d.opParam(i) and arg.data != .lambda) continue;
            const b = (try c.opBinding(n, arg, env)).op;
            if ((c.primed or c.init_mode or c.cur_nx != null) and opReadsState(b.d, b.env)) return c.fail(n.line, "an operator given to '{s}' reads the state where it is primed (not supported when compiling)", .{d.name});
            try ec.ops.append(c.a, opKey(b.d));
            o.* = .{ .op = .{ .d = b.d, .env = try c.copyEnv(b.env, &ec) } };
        }
        const idx = for (c.recops.items, 0..) |r, i| {
            if (r.d == d and r.caps.len == ec.caps.items.len and std.mem.eql(usize, r.ops, ec.ops.items)) break i;
        } else blk: {
            if (c.final) return c.fail(n.line, "operator '{s}' is recursive", .{d.name});
            if (c.recops.items.len > 500) return c.fail(n.line, "the recursive operator '{s}' is given a new operator by each call (not supported when compiling)", .{d.name});
            const r = RecOp{ .d = d, .ops = ec.ops.items, .name = try c.pr("op{d}", .{c.recops.items.len}), .params = try c.a.alloc(T, args.len), .caps = try c.a.alloc(T, ec.caps.items.len) };
            @memset(r.params, t_unknown);
            @memset(r.caps, t_unknown);
            try c.recops.append(c.a, r);
            break :blk c.recops.items.len - 1;
        };
        var call: std.ArrayList(u8) = .empty;
        for (ec.caps.items, 0..) |x, j| {
            try c.widen(n.line, &c.recops.items[idx].caps[j], x.ty);
            const x2 = try c.coerce(n.line, x, c.recops.items[idx].caps[j]);
            try call.print(c.a, "{s}, ", .{x2.code});
        }
        for (args, 0..) |arg, j| if (ops[j] == null) {
            const pt = c.recops.items[idx].params[j];
            var x = try c.expr(arg, env, path, pt);
            x = try c.as(x, arg, env, path, try c.meet(arg.line, x.ty, pt));
            try c.widen(arg.line, &c.recops.items[idx].params[j], x.ty);
            x = try c.coerce(arg.line, x, c.recops.items[idx].params[j]);
            try call.print(c.a, "{s}, ", .{x.code});
        };
        if (c.recops.items[idx].round != c.round) {
            c.recops.items[idx].round = c.round;
            // (a constant's code may be given up and baked in, see hoist)
            errdefer c.recops.items[idx].round = 0;
            try c.recOpBody(n, d, idx, body_env, &ec, ops);
        }
        const r = c.recops.items[idx];
        const sarg = if (c.in_setup or c.init_mode) "undefined" else "s";
        return .{ .code = try c.pr("(try {s}(c, {s}, {s}))", .{ r.name, sarg, call.items }), .ty = r.vt };
    }

    fn sameZig(c: *Compiler, a: T, b: T) Err!bool {
        return tyEql(a, b) or std.mem.eql(u8, try c.zt(a), try c.zt(b));
    }

    /// slot := slot joined with t; in the last round they must be the same.
    fn widen(c: *Compiler, line: u32, slot: *T, t: T) Err!void {
        const j = try c.join(line, slot.*, t);
        if (c.final and slot.*.* != .any and !(try c.sameZig(j, t) and try c.sameZig(j, slot.*))) return c.fail(line, "a recursive operator used with different types: {s} vs {s}", .{ try c.describe(slot.*), try c.describe(t) });
        if (tyEql(j, slot.*)) return;
        slot.* = j;
        c.changed = true;
    }

    fn recOpBody(c: *Compiler, n: *Node, d: *ast.Def, idx: usize, body_env: Env, ec: *const EnvCopy, ops: []const ?Binding) Err!void {
        const saved = .{ c.primed, c.init_mode, c.at, c.in_setup, c.inlining, c.enabled_lbl, c.depth, c.cur_nx };
        defer c.primed, c.init_mode, c.at, c.in_setup, c.inlining, c.enabled_lbl, c.depth, c.cur_nx = saved;
        c.primed = false;
        c.init_mode = false;
        c.at = null;
        c.in_setup = false;
        c.inlining = .empty;
        c.enabled_lbl = null;
        c.depth = 0;
        c.cur_nx = null;
        var params: std.ArrayList(u8) = .empty;
        var touches: std.ArrayList(u8) = .empty;
        for (c.recops.items[idx].caps, 0..) |t, j| {
            // the copied frames hold the types of this call
            var it = ec.map.valueIterator();
            const nm = try c.pr("p{d}", .{j});
            while (it.next()) |f| if (f.*.b == .val and std.mem.eql(u8, f.*.b.val.code, nm)) {
                f.*.b.val.ty = t;
            };
            if (c.final) try params.print(c.a, "{s}: {s}, ", .{ nm, try c.zt(t) });
            try touches.print(c.a, "rt.touch({s}); ", .{nm});
        }
        var benv = body_env;
        for (c.recops.items[idx].params, 0..) |t, j| {
            if (ops[j]) |o| {
                benv = try c.push(benv, o);
                continue;
            }
            const nm = try c.pr("q{d}", .{j});
            benv = try c.push(benv, .{ .val = .{ .code = nm, .ty = t } });
            if (c.final) try params.print(c.a, "{s}: {s}, ", .{ nm, try c.zt(t) });
            try touches.print(c.a, "rt.touch({s}); ", .{nm});
        }
        const body0 = try c.expr(d.body, benv, null, c.recops.items[idx].vt);
        try c.widen(n.line, &c.recops.items[idx].vt, body0.ty);
        if (!c.final) return;
        const r = c.recops.items[idx];
        const body = try c.coerce(n.line, body0, r.vt);
        if (r.vt.* == .unknown) return c.fail(n.line, "cannot infer the result type of '{s}'", .{d.name});
        try c.fn_decls.print(c.a, "fn {s}(c: *rt.Ctx, s: *const State, {s}) anyerror!{s} {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    {s}\n    return {s};\n}}\n\n", .{ r.name, params.items, try c.zt(r.vt), touches.items, body.code });
    }

    /// ENABLED A: A's successors are enumerated until there is one. Variables
    /// that A does not assign may take any value.
    fn enabled(c: *Compiler, n: *Node, e: *Node, env: Env) Err!Ex {
        if (c.init_mode or c.primed) return c.fail(n.line, "ENABLED where there is no current state", .{});
        const saved = .{ c.at, c.enabled_lbl, c.lab_on, c.in_fair };
        defer c.at, c.enabled_lbl, c.lab_on, c.in_fair = saved;
        const lbl = try c.fresh("b");
        c.at = null;
        c.enabled_lbl = lbl;
        c.lab_on = false;
        c.in_fair = 0;
        var pth = try c.freshPath();
        const code = try c.act(e, env, null, &pth);
        return .{ .code = try c.pr("({s}: {{ {s}break :{s} false; }})", .{ lbl, code, lbl }), .ty = t_bool };
    }

    /// An argument that must be a sequence, as code of type []const elem (in `ty`: Seq(elem)).
    fn seqArg(c: *Compiler, n: *Node, arg: *Node, env: Env, path: ?*const Path, expect: ?T) Err!Ex {
        var x = try c.expr(arg, env, path, expect);
        const et: T = switch (x.ty.*) {
            .seq, .unknown => return x,
            .any => return .{ .code = if (c.final) try c.pr("(try rt.asSeq(c, {d}, {s}))", .{ n.line, x.code }) else "", .ty = try c.mk(.{ .seq = t_any }) },
            .tuple => |ts| blk: {
                var e: T = t_unknown;
                for (ts) |t| e = try c.join(n.line, e, t);
                break :blk e;
            },
            .func => |f| if (f.k.* == .int or f.k.* == .unknown) f.v else return c.fail(n.line, "a {s} where a sequence is expected", .{try c.describe(x.ty)}),
            .dom_fn => |f| if (c.doms.items[f.dom].elem == t_int) f.v else return c.fail(n.line, "a {s} where a sequence is expected", .{try c.describe(x.ty)}),
            else => return c.fail(n.line, "a {s} where a sequence is expected", .{try c.describe(x.ty)}),
        };
        const st = try c.mk(.{ .seq = et });
        x = try c.expr(arg, env, path, st);
        if (x.ty.* == .seq or !c.final) return .{ .code = x.code, .ty = if (x.ty.* == .seq) x.ty else st };
        const x2 = try c.coerce(n.line, x, st);
        if (x2.ty.* == .seq) return x2;
        const en = try c.zt(et);
        return .{ .code = if (x.ty.* == .func)
            try c.pr("(rt.fnSeq({s}, {s}) orelse return c.fail({d}, \"expected a sequence\"))", .{ en, x.code, n.line })
        else if (x.ty.* == .dom_fn)
            try c.pr("(rt.fnSeq({s}, try {s}.toFn(c.a)) orelse return c.fail({d}, \"expected a sequence\"))", .{ en, x.code, n.line })
        else
            try c.pr("(try rt.tupleSeq({s}, c.a, {s}))", .{ en, x.code }), .ty = st };
    }

    /// Is the set written 1..e? Then a function on it is a sequence.
    fn fromOne(s: *const Node) bool {
        return s.data == .binop and s.data.binop.op == .dotdot and (constIndex(s.data.binop.l) orelse 0) == 1;
    }

    const Opened = struct { open: []const u8, close: []const u8, env: Env };

    /// Loops binding each name of a bind list, outermost first.
    fn openBinds(c: *Compiler, bs: []ast.Bind, env0: Env, path: ?*const Path) Err!Opened {
        var open: std.ArrayList(u8) = .empty;
        var close: std.ArrayList(u8) = .empty;
        var env = env0;
        for (bs) |b| {
            if (try c.domOfNode(b.set)) |dom_id| {
                const sn = try c.domSlice(dom_id);
                const et = c.doms.items[dom_id].elem;
                for (b.names) |_| {
                    const x = try c.fresh("x");
                    const xi = try c.fresh("xi");
                    try open.print(c.a, "for ({s}, 0..) |{s}, {s}| {{ rt.touch({s}); rt.touch({s}); ", .{ sn, x, xi, x, xi });
                    try close.appendSlice(c.a, "} ");
                    env = try c.push(env, .{ .val = .{ .code = x, .ty = et, .dom = dom_id, .dom_idx = xi } });
                }
                continue;
            }
            const is_range = b.set.kval == null and b.set.data == .binop and b.set.data.binop.op == .dotdot;
            if (is_range) {
                const lo = try c.intEx(b.set.data.binop.l, env0, path);
                const hi = try c.intEx(b.set.data.binop.r, env0, path);
                for (b.names) |_| {
                    const x = try c.fresh("x");
                    const xi = try c.fresh("xi");
                    const h = try c.fresh("h");
                    try open.print(c.a, "{{ const {s}: i128 = {s}; var {s}: i128 = {s}; while ({s} <= {s}) : ({s} += 1) {{ const {s}: i64 = @intCast({s}); ", .{ h, hi, xi, lo, xi, h, xi, x, xi });
                    try close.appendSlice(c.a, "} } ");
                    env = try c.push(env, .{ .val = .{ .code = x, .ty = t_int } });
                }
            } else {
                const s = try c.expr(b.set, env0, path, null);
                if (s.ty.* == .bitset) {
                    const dom_id = s.ty.bitset;
                    const dm = c.doms.items[dom_id];
                    const sn = try c.fresh("s");
                    const dom_sl = try c.domSlice(dom_id);
                    const et = dm.elem;
                    if (dm.wide) {
                        try open.print(c.a, "{{ const {s} = {s}; ", .{ sn, s.code });
                        for (b.names) |_| {
                            const wi = try c.fresh("wi");
                            const m = try c.fresh("m");
                            const xi = try c.fresh("xi");
                            const x = try c.fresh("x");
                            try open.print(c.a, "inline for (0..{d}) |{s}| {{ var {s}: u64 = {s}.words[{s}]; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = {s} * 64 + @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); ", .{ dm.words(), wi, m, sn, wi, m, m, m, xi, wi, m, x, dom_sl, xi, x, xi });
                            try close.appendSlice(c.a, "} } ");
                            env = try c.push(env, .{ .val = .{ .code = x, .ty = et, .dom = dom_id, .dom_idx = xi } });
                        }
                        try close.appendSlice(c.a, "} ");
                        continue;
                    }
                    try open.print(c.a, "{{ const {s} = {s}.bits; ", .{ sn, s.code });
                    for (b.names) |_| {
                        const m = try c.fresh("m");
                        const xi = try c.fresh("xi");
                        const x = try c.fresh("x");
                        try open.print(c.a, "var {s}: u64 = {s}; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); ", .{ m, sn, m, m, m, xi, m, x, dom_sl, xi, x, xi });
                        try close.appendSlice(c.a, "} ");
                        env = try c.push(env, .{ .val = .{ .code = x, .ty = et, .dom = dom_id, .dom_idx = xi } });
                    }
                    try close.appendSlice(c.a, "} ");
                    continue;
                }
                if (s.ty.* != .set and s.ty.* != .any and s.ty.* != .unknown) return c.fail(b.set.line, "expected a set, got {s}", .{try c.describe(s.ty)});
                const sn = try c.fresh("s");
                const scode = if (s.ty.* == .any and c.final) try c.pr("(try rt.asSet(c, {d}, {s}))", .{ b.set.line, s.code }) else s.code;
                try open.print(c.a, "{{ const {s} = {s}; ", .{ sn, scode });
                for (b.names) |_| {
                    const x = try c.fresh("x");
                    try open.print(c.a, "for ({s}) |{s}| {{ rt.touch({s}); ", .{ sn, x, x });
                    try close.appendSlice(c.a, "} ");
                    env = try c.push(env, .{ .val = .{ .code = x, .ty = c.elemOf(s.ty) } });
                }
                try close.appendSlice(c.a, "} ");
            }
        }
        return .{ .open = open.items, .close = close.items, .env = env };
    }

    fn isLocalZero(n: *const Node) bool {
        return n.data == .ident and n.data.ident.ref == .local and n.data.ident.ref.local == 0;
    }

    fn matchApplyLocalZero(n: *const Node) ?*Node {
        if (n.data != .apply) return null;
        const ap = n.data.apply;
        if (ap.args.len != 1 or !isLocalZero(ap.args[0])) return null;
        if (!E.closedIn(ap.f, 0, 1)) return null;
        return ap.f;
    }

    fn isPureSimpleExpr(n: *const Node) bool {
        return switch (n.data) {
            .ident => true,
            .dot => |d| isPureSimpleExpr(d.e),
            else => false,
        };
    }

    /// Lowers single-variable BitSet membership quantifiers (`\E x \in A : x \in B`,
    /// `\A x \in A : x \notin B`, etc.) to branchless bitwise ops, and uniform full-domain
    /// `DomFn` comparisons (`\A x \in D : f[x] = c`, `\E x \in D : f[x] >= k`) to SIMD `@Vector`.
    fn tryBranchlessQuant(c: *Compiler, is_e: bool, set_node: *Node, body0: *Node, env: Env, path: ?*const Path) Err!?Ex {
        var body = body0;
        var neg = false;
        while (body.data == .unop and body.data.unop.op == .lnot) {
            neg = !neg;
            body = body.data.unop.e;
        }
        if (body.data != .binop) return null;
        const b = body.data.binop;
        var dummy = Frame{ .b = .{ .val = .{ .code = "undefined", .ty = t_unknown } }, .next = env };

        // 1. Same-domain BitSet / WideBitSet membership quantifier
        if ((b.op == .in or b.op == .notin) and isLocalZero(b.l) and E.closedIn(b.r, 0, 1)) {
            const a_ex = try c.expr(set_node, env, path, null);
            if (a_ex.ty.* == .bitset) {
                const b_ex = try c.expr(b.r, &dummy, path, a_ex.ty);
                if (b_ex.ty.* == .bitset and b_ex.ty.bitset == a_ex.ty.bitset) {
                    const want_in = (b.op == .in) != neg;
                    const code = if (is_e and want_in)
                        try c.pr("(({s}).intersects({s}))", .{ a_ex.code, b_ex.code })
                    else if (is_e and !want_in)
                        try c.pr("(!({s}).subseteq({s}))", .{ a_ex.code, b_ex.code })
                    else if (!is_e and want_in)
                        try c.pr("(({s}).subseteq({s}))", .{ a_ex.code, b_ex.code })
                    else
                        try c.pr("(!({s}).intersects({s}))", .{ a_ex.code, b_ex.code });
                    return .{ .code = code, .ty = t_bool };
                }
            }
            return null;
        }

        // 2. Full-domain SIMD DomFn reduction: \A x \in D : f[x] op c  /  \E x \in D : f[x] op c
        const is_cmp = switch (b.op) {
            .eq, .neq, .lt, .le, .gt, .ge => true,
            else => false,
        };
        if (!is_cmp) return null;
        var f_node: ?*Node = null;
        var val_node: ?*Node = null;
        var flipped = false;
        if (matchApplyLocalZero(b.l)) |fn0| {
            if (E.closedIn(b.r, 0, 1)) {
                f_node = fn0;
                val_node = b.r;
            }
        } else if (matchApplyLocalZero(b.r)) |fn0| {
            if (E.closedIn(b.l, 0, 1)) {
                f_node = fn0;
                val_node = b.l;
                flipped = true;
            }
        }
        if (f_node == null or val_node == null) return null;

        const f_ex = try c.expr(f_node.?, &dummy, path, null);
        if (f_ex.ty.* != .dom_fn) return null;
        const ft = f_ex.ty.dom_fn;
        const vty = ft.v;
        const ordered_op = b.op != .eq and b.op != .neq;
        const simd_ok = switch (vty.*) {
            .int => true,
            .str, .boolean => !ordered_op,
            else => false,
        };
        if (!simd_ok) return null;

        // Verify set_node covers the exact full domain `ft.dom`
        var full_dom = false;
        if (try c.domOfNode(set_node)) |did| {
            if (did == ft.dom) full_dom = true;
        } else if (set_node.data == .unop and set_node.data.unop.op == .domain and isPureSimpleExpr(set_node.data.unop.e)) {
            const ds = try c.expr(set_node.data.unop.e, env, path, null);
            if (ds.ty.* == .dom_fn and ds.ty.dom_fn.dom == ft.dom) full_dom = true;
        }
        if (!full_dom) return null;

        const val_ex = try c.expr(val_node.?, &dummy, path, vty);
        if (std.meta.activeTag(val_ex.ty.*) != std.meta.activeTag(vty.*)) return null;

        var eff_op = b.op;
        if (flipped) eff_op = switch (eff_op) {
            .lt => .gt,
            .le => .ge,
            .gt => .lt,
            .ge => .le,
            else => eff_op,
        };
        if (neg) eff_op = switch (eff_op) {
            .eq => .neq,
            .neq => .eq,
            .lt => .ge,
            .le => .gt,
            .gt => .le,
            .ge => .lt,
            else => eff_op,
        };
        const op_tag = switch (eff_op) {
            .eq => ".eq",
            .neq => ".neq",
            .lt => ".lt",
            .le => ".le",
            .gt => ".gt",
            .ge => ".ge",
            else => return null,
        };
        const method = if (is_e) "anyCmp" else "allCmp";
        if (c.final and !c.init_mode and !c.primed and c.cur_nx == null and f_node.?.data == .ident and f_node.?.data.ident.ref == .variable) {
            const vi = f_node.?.data.ident.ref.variable;
            if (c.var_pack_zt[vi] != null) {
                const pmethod = if (is_e) "anyCmpVal" else "allCmpVal";
                return .{
                    .code = try c.pr("((s.@\"{s}\").{s}({s}, {s}))", .{ c.p.var_names[vi], pmethod, op_tag, val_ex.code }),
                    .ty = t_bool,
                };
            }
        }
        return .{
            .code = try c.pr("(({s}).{s}({s}, {s}))", .{ f_ex.code, method, op_tag, val_ex.code }),
            .ty = t_bool,
        };
    }

    /// Lowers `{x \in A : x \in B}` and `{x \in A : x \notin B}` on same-domain
    /// `BitSet` / `WideBitSet` directly to `A.cap(B)` / `A.minus(B)`.
    fn tryBranchlessFilter(c: *Compiler, set_node: *Node, pred0: *Node, env: Env, path: ?*const Path, expect: ?T) Err!?Ex {
        var pred = pred0;
        var neg = false;
        while (pred.data == .unop and pred.data.unop.op == .lnot) {
            neg = !neg;
            pred = pred.data.unop.e;
        }
        if (pred.data != .binop) return null;
        const b = pred.data.binop;
        if ((b.op != .in and b.op != .notin) or !isLocalZero(b.l) or !E.closedIn(b.r, 0, 1)) return null;
        const a_ex = try c.expr(set_node, env, path, expect);
        if (a_ex.ty.* != .bitset) return null;
        var dummy = Frame{ .b = .{ .val = .{ .code = "undefined", .ty = t_unknown } }, .next = env };
        const b_ex = try c.expr(b.r, &dummy, path, a_ex.ty);
        if (b_ex.ty.* != .bitset or b_ex.ty.bitset != a_ex.ty.bitset) return null;
        const want_in = (b.op == .in) != neg;
        const method = if (want_in) "cap" else "minus";
        return .{
            .code = try c.pr("(({s}).{s}({s}))", .{ a_ex.code, method, b_ex.code }),
            .ty = a_ex.ty,
        };
    }

    fn buildFunc(c: *Compiler, n: *Node, bs: []ast.Bind, body: *Node, env: Env, path: ?*const Path, expect: ?T) Err!Ex {
        if (bs.len != 1 or bs[0].names.len != 1) return c.fail(n.line, "functions of several arguments are not supported when compiling", .{});
        const as_seq: ?T = if (expect) |e| switch (e.*) {
            .seq => |x| x,
            .func => null,
            else => if (c.seqs) t_unknown else null,
        } else if (c.seqs) t_unknown else null;
        if (as_seq) |elem| if (fromOne(bs[0].set)) {
            const hi = try c.intEx(bs[0].set.data.binop.r, env, path);
            const x = try c.fresh("x");
            const b = try c.expr(body, try c.push(env, .{ .val = .{ .code = x, .ty = t_int } }), path, elem);
            const st = try c.mk(.{ .seq = b.ty });
            if (!c.final) return .{ .code = "", .ty = st };
            const vn = try c.zt(b.ty);
            const lbl = try c.fresh("b");
            const h = try c.fresh("h");
            const vs = try c.fresh("v");
            return .{ .code = try c.pr("({s}: {{ const {s}: i64 = {s}; const {s} = try c.a.alloc({s}, if ({s} < 1) 0 else @intCast({s})); for ({s}, 1..) |*v_{s}, i_{s}| {{ const {s}: i64 = @intCast(i_{s}); rt.touch({s}); v_{s}.* = {s}; }} break :{s} @as([]const {s}, {s}); }})", .{
                lbl, h, hi, vs, vn, h, h, vs, x, x, x, x, x, x, b.code, lbl, vn, vs,
            }), .ty = st };
        };
        const want_dom_fn = if (expect) |e| (e.* == .unknown or e.* == .dom_fn) else true;
        if (want_dom_fn) if (try c.domOfNode(bs[0].set)) |dom_id| {
            const d = c.doms.items[dom_id];
            const x = try c.fresh("x");
            const xi = try c.fresh("xi");
            const env2 = try c.push(env, .{ .val = .{ .code = x, .ty = d.elem, .dom = dom_id, .dom_idx = xi } });
            const vexp: ?T = if (expect) |e| (if (e.* == .dom_fn) e.dom_fn.v else null) else null;
            var b = try c.expr(body, env2, path, vexp);
            if (vexp) |ve| if (ve.* == .any) {
                b = try c.coerce(body.line, b, t_any);
                if (!c.final) b.ty = t_any;
            };
            const ft = try c.mk(.{ .dom_fn = .{ .dom = dom_id, .v = b.ty } });
            if (!c.final) return .{ .code = "", .ty = ft };
            if (vexp) |ve| b = try c.coerce(body.line, b, ve);
            const lbl = try c.fresh("b");
            const out_f = try c.fresh("f");
            const sl = try c.domSlice(dom_id);
            return .{ .code = try c.pr("({s}: {{ var {s}: {s} = undefined; for ({s}, 0..) |{s}, {s}| {{ rt.touch({s}); rt.touch({s}); {s}.vals[{s}] = {s}; }} break :{s} {s}; }})", .{
                lbl, out_f, try c.zt(ft), sl, x, xi, x, xi, out_f, xi, b.code, lbl, out_f,
            }), .ty = ft };
        };
        const sx0 = blk: {
            const st = bs[0].set;
            if (st.kval == null and st.data == .binop and st.data.binop.op == .dotdot) {
                const lo = try c.intEx(st.data.binop.l, env, path);
                const hi = try c.intEx(st.data.binop.r, env, path);
                break :blk Ex{ .code = try c.pr("(try rt.range(c.a, {s}, {s}))", .{ lo, hi }), .ty = try c.mk(.{ .set = t_int }) };
            }
            const d = try c.expr(st, env, path, if (expect) |e| (if (e.* == .func) try c.mk(.{ .set = e.func.k }) else null) else null);
            // [x \in {} |-> e]: only where it is used tells its domain
            if (c.final and !known(d.ty)) if (expect) |e| if (e.* == .func)
                break :blk try c.expr(st, env, path, try c.mk(.{ .set = e.func.k }));
            break :blk d;
        };
        const sx = if (sx0.ty.* == .any and c.final)
            Ex{ .code = try c.pr("(try rt.asSet(c, {d}, {s}))", .{ bs[0].set.line, sx0.code }), .ty = try c.mk(.{ .set = t_any }) }
        else if (sx0.ty.* == .bitset and c.final)
            Ex{ .code = try c.pr("(try {s}.toSlice(c.a))", .{sx0.code}), .ty = try c.mk(.{ .set = c.doms.items[sx0.ty.bitset].elem }) }
        else
            sx0;
        const kt = c.elemOf(sx.ty);
        const x = try c.fresh("x");
        const env2 = try c.push(env, .{ .val = .{ .code = x, .ty = kt } });
        const vexp: ?T = if (expect) |e| (if (e.* == .func) e.func.v else null) else null;
        var b = try c.expr(body, env2, path, vexp);
        if (vexp) |ve| if (ve.* == .any) {
            b = try c.coerce(body.line, b, t_any);
            if (!c.final) b.ty = t_any;
        };
        const ft = try c.mk(.{ .func = .{ .k = kt, .v = b.ty } });
        if (!c.final) return .{ .code = "", .ty = ft };
        const kn = try c.zt(kt);
        const vn = try c.zt(b.ty);
        const lbl = try c.fresh("b");
        const ks = try c.fresh("k");
        const vs = try c.fresh("v");
        return .{ .code = try c.pr("({s}: {{ const {s}: []const {s} = {s}; const {s} = try c.a.alloc({s}, {s}.len); for ({s}, {s}) |{s}, *v_{s}| {{ rt.touch({s}); v_{s}.* = {s}; }} break :{s} rt.Fn({s}, {s}){{ .keys = {s}, .vals = {s} }}; }})", .{
            lbl, ks, kn, sx.code, vs, vn, ks, ks, vs, x, x, x, x, b.code, lbl, kn, vn, ks, vs,
        }), .ty = ft };
    }

    pub fn expr(c: *Compiler, n: *Node, env: Env, path: ?*const Path, expect: ?T) Err!Ex {
        if (n.line != 0) c.line = n.line;
        if (n.kval) |kp| if (c.no_hoist != n) {
            const kv = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            const ci: ?u32 = if (n.data == .ident and n.data.ident.ref == .constant) n.data.ident.ref.constant else null;
            if (allowsBitSet(expect)) if (try c.registerDom(kv, ci)) |dom_id| if (c.asBits(dom_id)) {
                const bt = try c.mk(.{ .bitset = dom_id });
                return .{ .code = if (c.final) try c.pr("{s}.full()", .{try c.zt(bt)}) else "", .ty = bt };
            };
            const G = struct {
                n: *Node,
                fn run(g: @This(), cc: *Compiler, t: T) Err!Ex {
                    cc.no_hoist = g.n;
                    return cc.expr(g.n, null, null, t);
                }
            };
            if (try c.hoist(n, kv, expect, G{ .n = n })) |x| return x;
        };
        if (c.no_hoist == n) c.no_hoist = null;
        switch (n.data) {
            .num => |x| return .{ .code = try c.pr("@as(i64, {d})", .{x}), .ty = t_int },
            .str => |s| return .{ .code = try c.pr("@as(rt.Str, @enumFromInt({d}))", .{s.id}), .ty = t_str, .sid = s.id },
            .boolean => |b| return .{ .code = if (b) "true" else "false", .ty = t_bool },
            .boolean_set => return .{ .code = "@as([]const bool, &[_]bool{ false, true })", .ty = try c.mk(.{ .set = t_bool }) },
            .at => return c.at orelse c.fail(n.line, "@ outside EXCEPT", .{}),
            .ident => |x| switch (x.ref) {
                .variable => |i| return c.readVar(n, i, path),
                .constant => |i| {
                    if (allowsBitSet(expect)) if (try c.registerDom(c.p.consts[i], i)) |dom_id| if (c.asBits(dom_id)) {
                        const bt = try c.mk(.{ .bitset = dom_id });
                        return .{ .code = if (c.final) try c.pr("{s}.full()", .{try c.zt(bt)}) else "", .ty = bt };
                    };
                    const t = try c.constTy(c.p.consts[i]);
                    if (!known(t)) return c.fail(n.line, "cannot infer the type of constant '{s}'", .{x.name});
                    return .{ .code = try c.pr("k{d}", .{i}), .ty = t };
                },
                .op => |d| return c.callOp(n, d, null, &.{}, env, path, expect),
                .local => |i| {
                    const f = lookup(env, i);
                    return switch (f.b) {
                        .val => |v| v,
                        .op => |o| c.callOp(n, o.d, o.env, &.{}, env, path, expect),
                    };
                },
                .builtin => return c.fail(n.line, "'{s}' is not a finite value", .{x.name}),
                .unresolved => unreachable,
            },
            .app => |x| switch (x.ref) {
                .op => |d| return c.callOp(n, d, null, x.args, env, path, expect),
                .local => |i| {
                    const f = lookup(env, i);
                    if (f.b != .op) return c.fail(n.line, "'{s}' is not an operator", .{x.name});
                    return c.callOp(n, f.b.op.d, f.b.op.env, x.args, env, path, expect);
                },
                .builtin => |b| return c.builtin(n, b, x.args, env, path, expect),
                else => return c.fail(n.line, "'{s}' is not an operator", .{x.name}),
            },
            .prime => |e| {
                if (c.init_mode) return c.fail(n.line, "prime in an initial predicate", .{});
                const saved = c.primed;
                c.primed = true;
                defer c.primed = saved;
                return c.expr(e, env, path, expect);
            },
            .unop => |x| return c.unop(n, x.op, x.e, env, path, expect),
            .binop => |x| return c.binop(n, x.op, x.l, x.r, env, path, expect),
            .conj, .disj => |xs| {
                var s: std.ArrayList(u8) = .empty;
                try s.appendSlice(c.a, "(");
                for (xs, 0..) |e, i| {
                    if (i > 0) try s.appendSlice(c.a, if (n.data == .conj) " and " else " or ");
                    try s.print(c.a, "({s})", .{try c.boolEx(e, env, path)});
                }
                try s.appendSlice(c.a, ")");
                return .{ .code = s.items, .ty = t_bool };
            },
            .if_ => |x| {
                const cond = try c.boolEx(x.c, env, path);
                const t = try c.expr(x.t, env, path, expect);
                const e = try c.expr(x.e, env, path, try c.joinOpt(n.line, t.ty, expect));
                const ty = try c.meet(n.line, t.ty, e.ty);
                const t2 = try c.as(t, x.t, env, path, ty);
                const e2 = try c.as(e, x.e, env, path, ty);
                return c.typed(try c.pr("(if ({s}) {s} else {s})", .{ cond, t2.code, e2.code }), ty);
            },
            .case_ => |x| {
                const conds = try c.a.alloc([]const u8, x.arms.len);
                const vals = try c.a.alloc(Ex, x.arms.len);
                var ty: T = expect orelse t_unknown;
                for (x.arms, 0..) |arm, i| {
                    conds[i] = try c.boolEx(arm.cond, env, path);
                    vals[i] = try c.expr(arm.val, env, path, ty);
                    ty = try c.meet(n.line, ty, vals[i].ty);
                }
                const other_v: ?Ex = if (x.other) |o| blk: {
                    const v = try c.expr(o, env, path, ty);
                    ty = try c.meet(n.line, ty, v.ty);
                    break :blk v;
                } else null;
                var s: std.ArrayList(u8) = .empty;
                for (x.arms, 0..) |arm, i| {
                    const v2 = try c.as(vals[i], arm.val, env, path, ty);
                    try s.print(c.a, "if ({s}) {s} else ", .{ conds[i], v2.code });
                }
                if (x.other) |o| {
                    const v2 = try c.as(other_v.?, o, env, path, ty);
                    try s.appendSlice(c.a, v2.code);
                } else try s.print(c.a, "return c.fail({d}, \"no CASE arm applies\")", .{n.line});
                return c.typed(try c.pr("({s})", .{s.items}), ty);
            },
            .let => |x| {
                var decls: std.ArrayList(u8) = .empty;
                const e2 = try c.letEnvMemo(x.defs, x.body, env, path, &decls);
                const b = try c.expr(x.body, e2, path, expect);
                if (decls.items.len == 0 or !c.final) return b;
                const lbl = try c.fresh("b");
                return c.typed(try c.pr("({s}: {{ {s}break :{s} {s}; }})", .{ lbl, decls.items, lbl, b.code }), b.ty);
            },
            .exists, .forall => {
                const is_e = n.data == .exists;
                const q = if (is_e) n.data.exists else n.data.forall;
                if (c.final) {
                    if (try c.tryConstBitSetQuorum(n, env)) |fast| return fast;
                }
                if (c.final and q.binds.len == 1 and q.binds[0].names.len == 1 and q.binds[0].pattern == null) {
                    if (try c.tryBranchlessQuant(is_e, q.binds[0].set, q.body, env, path)) |fast| return fast;
                    if (is_e) {
                        const s_ex = try c.expr(q.binds[0].set, env, path, null);
                        if (s_ex.ty.* == .bitset) {
                            const dom_id = s_ex.ty.bitset;
                            if (try c.peelBitSetConstPreds(dom_id, q.body)) |peeled| {
                                const masked = try c.pr("(({s}).cap({s}))", .{ s_ex.code, peeled.mask_lit });
                                if (peeled.rem.len == 0) {
                                    if (c.doms.items[dom_id].wide) return .{ .code = try c.pr("(!({s}).isEmpty())", .{masked}), .ty = t_bool };
                                    return .{ .code = try c.pr("(({s}).bits != 0)", .{masked}), .ty = t_bool };
                                }
                                const o = try c.openBitSetCode(dom_id, masked, env);
                                var conds: std.ArrayList(u8) = .empty;
                                for (peeled.rem, 0..) |rn, ri| {
                                    if (ri > 0) try conds.appendSlice(c.a, " and ");
                                    try conds.print(c.a, "({s})", .{try c.boolEx(rn, o.env, path)});
                                }
                                const lbl = try c.fresh("b");
                                return .{ .code = try c.pr("({s}: {{ {s}if ({s}) break :{s} true; {s}break :{s} false; }})", .{
                                    lbl, o.open, conds.items, lbl, o.close, lbl,
                                }), .ty = t_bool };
                            }
                        }
                    }
                }
                const o = try c.openBinds(q.binds, env, path);
                const body = try c.boolEx(q.body, o.env, path);
                const lbl = try c.fresh("b");
                return .{ .code = try c.pr("({s}: {{ {s}if ({s}({s})) break :{s} {s}; {s}break :{s} {s}; }})", .{
                    lbl, o.open, if (is_e) "" else "!", body, lbl, if (is_e) "true" else "false", o.close, lbl, if (is_e) "false" else "true",
                }), .ty = t_bool };
            },
            .choose => |x| {
                var b = [_]ast.Bind{.{ .names = &.{x.name}, .set = x.set }};
                const o = try c.openBinds(&b, env, path);
                const body = try c.boolEx(x.body, o.env, path);
                const v = o.env.?.b.val;
                const lbl = try c.fresh("b");
                return c.typed(try c.pr("({s}: {{ {s}if ({s}) break :{s} {s}; {s}return c.fail({d}, \"CHOOSE found no value\"); }})", .{
                    lbl, o.open, body, lbl, v.code, o.close, n.line,
                }), v.ty);
            },
            .set_enum => |xs| {
                if (xs.len == 0) {
                    if (expect) |e| if (e.* == .bitset) {
                        return .{ .code = if (c.final) try c.pr("{s}.empty()", .{try c.zt(e)}) else "", .ty = e };
                    };
                    const et0: ?T = if (expect) |e| (if (e.* == .set) e.set else null) else null;
                    return c.typed("(&.{})", try c.mk(.{ .set = et0 orelse t_unknown }));
                }
                const want_bs_dom: ?u32 = if (expect) |e| (if (e.* == .bitset) e.bitset else null) else null;
                const allow_bs = allowsBitSet(expect);
                const et0: ?T = if (expect) |e| (if (e.* == .set) e.set else if (e.* == .bitset) c.doms.items[e.bitset].elem else null) else null;
                var et: T = et0 orelse t_unknown;
                const codes = try c.a.alloc([]const u8, xs.len);
                const vs = try c.a.alloc(Ex, xs.len);
                var cand_dom: ?u32 = want_bs_dom;
                for (xs, vs) |e, *v| {
                    v.* = try c.expr(e, env, path, et);
                    et = try c.meet(e.line, et, v.ty);
                    if (cand_dom == null and v.dom != null) cand_dom = v.dom;
                }
                if (allow_bs) if (cand_dom) |dom_id| if (c.asBits(dom_id)) {
                    const dm = c.doms.items[dom_id];
                    if (dm.wide) {
                        if (want_bs_dom == dom_id and !clash(et, dm.elem)) {
                            const bt = try c.mk(.{ .bitset = dom_id });
                            if (!c.final) return .{ .code = "", .ty = bt };
                            for (xs, vs, codes) |e, v, *code| code.* = (try c.as(v, e, env, path, dm.elem)).code;
                            if (xs.len == 1) {
                                return .{ .code = try c.pr("(try rt.inDom({d}, {s}.empty().addChecked({s})))", .{ dom_id, try c.zt(bt), codes[0] }), .ty = bt };
                            }
                            const en = try c.zt(dm.elem);
                            var s: std.ArrayList(u8) = .empty;
                            try s.print(c.a, "(try rt.inDom({d}, {s}.fromSliceChecked(&[_]{s}{{ ", .{ dom_id, try c.zt(bt), en });
                            for (codes, 0..) |code, i| {
                                if (i > 0) try s.appendSlice(c.a, ", ");
                                try s.appendSlice(c.a, code);
                            }
                            try s.appendSlice(c.a, " })))");
                            return .{ .code = s.items, .ty = bt };
                        }
                    } else {
                        var bits_parts: std.ArrayList([]const u8) = .empty;
                        var all_in_dom = true;
                        for (xs, vs) |e, v| {
                            if (v.dom == dom_id) {
                                if (v.dom_idx) |di| {
                                    try bits_parts.append(c.a, try c.pr("(@as(u64, 1) << @intCast({s}))", .{di}));
                                } else {
                                    try bits_parts.append(c.a, try c.pr("(@as(u64, 1) << @intCast(rt.indexOf({s}, {s}, {s}).?))", .{ try c.zt(dm.elem), try c.domSlice(dom_id), v.code }));
                                }
                            } else if (c.constValOf(e)) |cv| {
                                if (c.domIdxOfVal(dom_id, cv)) |ci| {
                                    try bits_parts.append(c.a, try c.pr("@as(u64, {d})", .{@as(u64, 1) << @intCast(ci)}));
                                } else {
                                    all_in_dom = false;
                                    break;
                                }
                            } else {
                                all_in_dom = false;
                                break;
                            }
                        }
                        if (all_in_dom) {
                            const bt = try c.mk(.{ .bitset = dom_id });
                            if (!c.final) return .{ .code = "", .ty = bt };
                            var expr_b: std.ArrayList(u8) = .empty;
                            for (bits_parts.items, 0..) |bp, i| {
                                if (i > 0) try expr_b.appendSlice(c.a, " | ");
                                try expr_b.appendSlice(c.a, bp);
                            }
                            return .{ .code = try c.pr("{s}{{ .bits = @intCast({s}) }}", .{ try c.zt(bt), expr_b.items }), .ty = bt };
                        }
                    }
                };
                for (xs, vs, codes) |e, v, *code| code.* = (try c.as(v, e, env, path, et)).code;
                const st = try c.mk(.{ .set = et });
                if (!c.final) return .{ .code = "", .ty = st };
                const en = try c.zt(et);
                var s: std.ArrayList(u8) = .empty;
                try s.print(c.a, "(try rt.setOf({s}, c.a, &[_]{s}{{ ", .{ en, en });
                for (codes, 0..) |code, i| {
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, code);
                }
                try s.appendSlice(c.a, " }))");
                return .{ .code = s.items, .ty = st };
            },
            .set_filter => |x| {
                if (c.final and allowsBitSet(expect)) {
                    if (try c.tryBranchlessFilter(x.set, x.pred, env, path, expect)) |fast| return fast;
                }
                if (c.final and allowsBitSet(expect)) {
                    const s_ex = try c.expr(x.set, env, path, null);
                    if (s_ex.ty.* == .bitset) {
                        const dom_id = s_ex.ty.bitset;
                        if (try c.peelBitSetConstPreds(dom_id, x.pred)) |peeled| {
                            const bt = s_ex.ty;
                            const masked = try c.pr("(({s}).cap({s}))", .{ s_ex.code, peeled.mask_lit });
                            if (peeled.rem.len == 0) return .{ .code = masked, .ty = bt };
                            const o = try c.openBitSetCode(dom_id, masked, env);
                            var conds: std.ArrayList(u8) = .empty;
                            for (peeled.rem, 0..) |rn, ri| {
                                if (ri > 0) try conds.appendSlice(c.a, " and ");
                                try conds.print(c.a, "({s})", .{try c.boolEx(rn, o.env, path)});
                            }
                            const di = o.env.?.b.val.dom_idx.?;
                            const lbl = try c.fresh("b");
                            const out = try c.fresh("o");
                            if (c.doms.items[dom_id].wide) {
                                return .{ .code = try c.pr("({s}: {{ var {s} = {s}.empty(); {s}if ({s}) {s}.words[{s} >> 6] |= @as(u64, 1) << @intCast({s} & 63); {s}break :{s} {s}; }})", .{
                                    lbl, out, try c.zt(bt), o.open, conds.items, out, di, di, o.close, lbl, out,
                                }), .ty = bt };
                            }
                            return .{ .code = try c.pr("({s}: {{ var {s}: u64 = 0; {s}if ({s}) {s} |= @as(u64, 1) << @intCast({s}); {s}break :{s} {s}{{ .bits = @intCast({s}) }}; }})", .{
                                lbl, out, o.open, conds.items, out, di, o.close, lbl, try c.zt(bt), out,
                            }), .ty = bt };
                        }
                    }
                }
                var b = [_]ast.Bind{.{ .names = &.{x.name}, .set = x.set }};
                const o = try c.openBinds(&b, env, path);
                const pred = try c.boolEx(x.pred, o.env, path);
                const v = o.env.?.b.val;
                if (allowsBitSet(expect)) if (v.dom) |dom_id| if (v.dom_idx) |di| if (c.asBits(dom_id)) {
                    const bt = try c.mk(.{ .bitset = dom_id });
                    if (!c.final) return .{ .code = "", .ty = bt };
                    const lbl = try c.fresh("b");
                    const out = try c.fresh("o");
                    if (c.doms.items[dom_id].wide) {
                        return .{ .code = try c.pr("({s}: {{ var {s} = {s}.empty(); {s}if ({s}) {s}.words[{s} >> 6] |= @as(u64, 1) << @intCast({s} & 63); {s}break :{s} {s}; }})", .{
                            lbl, out, try c.zt(bt), o.open, pred, out, di, di, o.close, lbl, out,
                        }), .ty = bt };
                    }
                    return .{ .code = try c.pr("({s}: {{ var {s}: u64 = 0; {s}if ({s}) {s} |= @as(u64, 1) << @intCast({s}); {s}break :{s} {s}{{ .bits = @intCast({s}) }}; }})", .{
                        lbl, out, o.open, pred, out, di, o.close, lbl, try c.zt(bt), out,
                    }), .ty = bt };
                };
                const st = try c.mk(.{ .set = v.ty });
                if (!c.final) return .{ .code = "", .ty = st };
                const en = try c.zt(v.ty);
                const lbl = try c.fresh("b");
                const out = try c.fresh("o");
                return .{ .code = try c.pr("({s}: {{ var {s}: std.ArrayList({s}) = .empty; {s}if ({s}) try {s}.append(c.a, {s}); {s}break :{s} @as([]const {s}, {s}.items); }})", .{
                    lbl, out, en, o.open, pred, out, v.code, o.close, lbl, en, out,
                }), .ty = st };
            },
            .set_map => |x| {
                const o = try c.openBinds(x.binds, env, path);
                const et0: ?T = if (expect) |e| (if (e.* == .set) e.set else null) else null;
                const v = try c.expr(x.e, o.env, path, et0);
                const st = try c.mk(.{ .set = v.ty });
                if (!c.final) return .{ .code = "", .ty = st };
                const en = try c.zt(v.ty);
                const lbl = try c.fresh("b");
                const out = try c.fresh("o");
                return .{ .code = try c.pr("({s}: {{ var {s}: std.ArrayList({s}) = .empty; {s}try {s}.append(c.a, {s}); {s}break :{s} @as([]const {s}, rt.normalize({s}, {s}.items)); }})", .{
                    lbl, out, en, o.open, out, v.code, o.close, lbl, en, en, out,
                }), .ty = st };
            },
            .product => |xs| {
                const ets = try c.a.alloc(T, xs.len);
                var bs = try c.a.alloc(ast.Bind, xs.len);
                for (xs, bs, 0..) |e, *b, i| b.* = .{ .names = &.{try c.pr("_p{d}", .{i})}, .set = e };
                const o = try c.openBinds(bs, env, path);
                // innermost name is frame 0
                var codes = try c.a.alloc([]const u8, xs.len);
                var f = o.env;
                var i = xs.len;
                while (i > 0) {
                    i -= 1;
                    codes[i] = f.?.b.val.code;
                    ets[i] = f.?.b.val.ty;
                    f = f.?.next;
                }
                const tt = try c.mk(.{ .tuple = ets });
                const st = try c.mk(.{ .set = tt });
                if (!c.final) return .{ .code = "", .ty = st };
                const tn = try c.zt(tt);
                var tup: std.ArrayList(u8) = .empty;
                for (codes, 0..) |code, k| {
                    if (k > 0) try tup.appendSlice(c.a, ", ");
                    try tup.appendSlice(c.a, code);
                }
                const lbl = try c.fresh("b");
                const out = try c.fresh("o");
                _ = &bs;
                return .{ .code = try c.pr("({s}: {{ var {s}: std.ArrayList({s}) = .empty; {s}try {s}.append(c.a, .{{ {s} }}); {s}break :{s} @as([]const {s}, rt.normalize({s}, {s}.items)); }})", .{
                    lbl, out, tn, o.open, out, tup.items, o.close, lbl, tn, tn, out,
                }), .ty = st };
            },
            .tuple => |xs| {
                const want_seq = if (expect) |e| e.* == .seq else false;
                if (want_seq or (xs.len == 0 and expect != null and expect.?.* == .seq)) {
                    var et: T = expect.?.seq;
                    const vs = try c.a.alloc(Ex, xs.len);
                    for (xs, vs) |e, *v| {
                        v.* = try c.expr(e, env, path, et);
                        et = try c.join(e.line, et, v.ty);
                    }
                    const st = try c.mk(.{ .seq = et });
                    if (!c.final) return .{ .code = "", .ty = st };
                    if (xs.len == 0) return c.typed("(&.{})", st);
                    const en = try c.zt(et);
                    var s: std.ArrayList(u8) = .empty;
                    try s.print(c.a, "(try c.a.dupe({s}, &[_]{s}{{ ", .{ en, en });
                    for (xs, vs, 0..) |e, v, i| {
                        if (i > 0) try s.appendSlice(c.a, ", ");
                        try s.appendSlice(c.a, (try c.coerce(e.line, v, et)).code);
                    }
                    try s.appendSlice(c.a, " }))");
                    return .{ .code = s.items, .ty = st };
                }
                if (expect) |e| if (e.* == .func and xs.len == 0) return c.typed(".{ .keys = &.{}, .vals = &.{} }", e);
                if (expect) |e| if (e.* == .func and e.func.k.* == .int) {
                    // where a function on 1..n is expected: one
                    var vt: T = e.func.v;
                    const vs = try c.a.alloc(Ex, xs.len);
                    for (xs, vs) |x_, *v| {
                        v.* = try c.expr(x_, env, path, vt);
                        vt = try c.join(x_.line, vt, v.ty);
                    }
                    const ft = try c.mk(.{ .func = .{ .k = t_int, .v = vt } });
                    if (!c.final) return .{ .code = "", .ty = ft };
                    const vn = try c.zt(vt);
                    var s: std.ArrayList(u8) = .empty;
                    try s.print(c.a, "(rt.Fn(i64, {s}){{ .keys = try rt.range(c.a, 1, {d}), .vals = try c.a.dupe({s}, &[_]{s}{{ ", .{ vn, xs.len, vn, vn });
                    for (xs, vs, 0..) |x_, v, i| {
                        if (i > 0) try s.appendSlice(c.a, ", ");
                        try s.appendSlice(c.a, (try c.coerce(x_.line, v, vt)).code);
                    }
                    try s.appendSlice(c.a, " }) })");
                    return .{ .code = s.items, .ty = ft };
                };
                const ets = try c.a.alloc(T, xs.len);
                var s: std.ArrayList(u8) = .empty;
                try s.appendSlice(c.a, ".{ ");
                for (xs, ets, 0..) |e, *et, i| {
                    const ex: ?T = if (expect) |t| (if (t.* == .tuple and t.tuple.len == xs.len) t.tuple[i] else null) else null;
                    var v = try c.expr(e, env, path, ex);
                    if (ex) |target| v = try c.coerce(e.line, v, target);
                    et.* = v.ty;
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.appendSlice(c.a, v.code);
                }
                try s.appendSlice(c.a, " }");
                return c.typed(s.items, try c.mk(.{ .tuple = ets }));
            },
            .record => |fs| {
                const rfs = try c.a.alloc(RF, fs.len);
                const vals = try c.a.alloc(Ex, fs.len);
                // the variant it belongs to gives the fields' types
                const fam: ?[]const RF = blk: {
                    if (expect) |t| if (t.* == .rec and isVariant(t.rec)) break :blk t.rec;
                    for (c.variants.items) |v| {
                        const all = for (fs) |f| {
                            if (fieldIndex(v.rec, f.id) == null) break false;
                        } else true;
                        if (all) break :blk v.rec;
                    }
                    break :blk null;
                };
                for (fs, rfs, vals, 0..) |f, *rf, *val, i| {
                    const ex: ?T = if (fam) |vf| (if (fieldIndex(vf, f.id)) |j| vf[j].ty else null) else if (expect) |t| (if (t.* == .rec and t.rec.len == fs.len) t.rec[i].ty else if (t.* == .func) t.func.v else null) else null;
                    var v = try c.expr(f.e, env, path, ex);
                    if (ex) |target| v = try c.coerce(f.e.line, v, target);
                    val.* = v;
                    rf.* = .{ .id = f.id, .ty = v.ty };
                }
                const rt_ = try c.recOrFunc(n.line, rfs);
                if (!c.final) return .{ .code = "", .ty = rt_ };
                var s: std.ArrayList(u8) = .empty;
                for (fs, vals, 0..) |f, val, i| {
                    const target: ?T = switch (rt_.*) {
                        .rec => |tfs| if (fieldIndex(tfs, f.id)) |j| tfs[j].ty else null,
                        .func => |ft| ft.v,
                        else => null,
                    };
                    const v2 = if (target) |tgt| try c.coerce(f.e.line, val, tgt) else val;
                    if (i > 0) try s.appendSlice(c.a, ", ");
                    try s.print(c.a, ".@\"{s}\" = {s}", .{ f.name, v2.code });
                }
                if (rt_.* == .func) return .{ .code = try c.funcOfFields(rt_, rfs, s.items), .ty = rt_ };
                return .{ .code = try c.recInit(rt_, rfs, s.items), .ty = rt_ };
            },
            .record_set => |fs| {
                const bs = try c.a.alloc(ast.Bind, fs.len);
                for (fs, bs) |f, *b| b.* = .{ .names = &.{f.name}, .set = f.e };
                const o = try c.openBinds(bs, env, path);
                const rfs = try c.a.alloc(RF, fs.len);
                const codes = try c.a.alloc([]const u8, fs.len);
                var f = o.env;
                var i = fs.len;
                while (i > 0) {
                    i -= 1;
                    codes[i] = f.?.b.val.code;
                    rfs[i] = .{ .id = fs[i].id, .ty = f.?.b.val.ty };
                    f = f.?.next;
                }
                const rty = try c.recOrFunc(n.line, rfs);
                const st = try c.mk(.{ .set = rty });
                if (!c.final) return .{ .code = "", .ty = st };
                const rn = try c.zt(rty);
                var init_: std.ArrayList(u8) = .empty;
                for (fs, codes, 0..) |fl, code, k| {
                    if (k > 0) try init_.appendSlice(c.a, ", ");
                    try init_.print(c.a, ".@\"{s}\" = {s}", .{ fl.name, code });
                }
                const elem = if (rty.* == .func) try c.funcOfFields(rty, rfs, init_.items) else try c.recInit(rty, rfs, init_.items);
                const lbl = try c.fresh("b");
                const out = try c.fresh("o");
                return .{ .code = try c.pr("({s}: {{ var {s}: std.ArrayList({s}) = .empty; {s}try {s}.append(c.a, {s}); {s}break :{s} @as([]const {s}, rt.normalize({s}, {s}.items)); }})", .{
                    lbl, out, rn, o.open, out, elem, o.close, lbl, rn, rn, out,
                }), .ty = st };
            },
            .func => |x| return c.buildFunc(n, x.binds, x.body, env, path, expect),
            .func_set => |fs| {
                const want_dom_fn = if (expect) |e| (e.* == .unknown or (e.* == .set and (e.set.* == .unknown or e.set.* == .dom_fn))) else true;
                const rexp: ?T = if (expect) |e| blk: {
                    if (e.* == .set) switch (e.set.*) {
                        .dom_fn => |df| break :blk try c.mk(.{ .set = df.v }),
                        .func => |ft| break :blk try c.mk(.{ .set = ft.v }),
                        else => {},
                    };
                    break :blk null;
                } else null;
                const rng0 = try c.expr(fs.rng, env, path, rexp);
                const vt = c.elemOf(rng0.ty);
                if (want_dom_fn) if (try c.domOfNode(fs.dom)) |dom_id| {
                    const df = try c.mk(.{ .dom_fn = .{ .dom = dom_id, .v = vt } });
                    const st = try c.mk(.{ .set = df });
                    if (!c.final) return .{ .code = "", .ty = st };
                    const rng_sl = if (rng0.ty.* == .bitset)
                        try c.pr("(try ({s}).toSlice(c.a))", .{rng0.code})
                    else if (rng0.ty.* == .any)
                        try c.pr("(try rt.asSet(c, {d}, {s}))", .{ fs.rng.line, rng0.code })
                    else
                        rng0.code;
                    return .{ .code = try c.pr("(try rt.domFuncSet({s}, c.a, {s}))", .{ try c.zt(df), rng_sl }), .ty = st };
                };
                const dom0 = try c.expr(fs.dom, env, path, null);
                const kt = c.elemOf(dom0.ty);
                const ft = try c.mk(.{ .func = .{ .k = kt, .v = vt } });
                const st = try c.mk(.{ .set = ft });
                if (!c.final) return .{ .code = "", .ty = st };
                const dom_sl = if (dom0.ty.* == .bitset)
                    try c.pr("(try ({s}).toSlice(c.a))", .{dom0.code})
                else if (dom0.ty.* == .any)
                    try c.pr("(try rt.asSet(c, {d}, {s}))", .{ fs.dom.line, dom0.code })
                else
                    dom0.code;
                const rng_sl = if (rng0.ty.* == .bitset)
                    try c.pr("(try ({s}).toSlice(c.a))", .{rng0.code})
                else if (rng0.ty.* == .any)
                    try c.pr("(try rt.asSet(c, {d}, {s}))", .{ fs.rng.line, rng0.code })
                else
                    rng0.code;
                return .{ .code = try c.pr("(try rt.funcSet({s}, {s}, c.a, {s}, {s}))", .{ try c.zt(kt), try c.zt(vt), dom_sl, rng_sl }), .ty = st };
            },
            .apply => |x| {
                if (x.args.len == 1) if (recTarget(x.f, env)) |rt_| return c.callRec(n, rt_.d, rt_.env, x.args[0], env, path);
                if (c.final and !c.init_mode and !c.primed and c.cur_nx == null and x.args.len == 1) {
                    if (try c.tryPackedStateApply(n, x.f, x.args[0], env, path)) |res| return res;
                }
                const f = try c.expr(x.f, env, path, null);
                if (f.ty.* == .rec and x.args.len == 1) {
                    const kx = try c.expr(x.args[0], env, path, t_str);
                    if (kx.sid orelse strLit(x.args[0])) |id| {
                        for (f.ty.rec) |fl| if (fl.id == id) return .{ .code = if (c.final) try c.fieldGet(n.line, f.ty.rec, f.code, id) else "", .ty = fl.ty };
                        if (!c.final) return c.unknownEx(n, "a record field");
                        return c.fail(n.line, "record has no field {s}", .{c.name(id)});
                    }
                }
                if (x.args.len != 1) return c.fail(n.line, "f[a, b] is not supported when compiling", .{});
                switch (f.ty.*) {
                    .any => {
                        const k = try c.expr(x.args[0], env, path, t_any);
                        if (!c.final) return .{ .code = "", .ty = t_any };
                        return .{ .code = try c.pr("(try rt.valApply(c, {d}, {s}, {s}))", .{ n.line, f.code, try c.boxVal(k) }), .ty = t_any };
                    },
                    .dom_fn => |ft| {
                        const d = c.doms.items[ft.dom];
                        var k = try c.expr(x.args[0], env, path, d.elem);
                        if (!c.final) return .{ .code = "", .ty = ft.v };
                        k = try c.coerce(x.args[0].line, k, d.elem);
                        if (k.dom == ft.dom) if (k.dom_idx) |di| {
                            return .{ .code = try c.pr("({s}).vals[{s}]", .{ f.code, di }), .ty = ft.v };
                        };
                        if (c.constValOf(x.args[0])) |cv| if (c.domIdxOfVal(ft.dom, cv)) |ci| {
                            return .{ .code = try c.pr("({s}).vals[{d}]", .{ f.code, ci }), .ty = ft.v };
                        };
                        if (d.elem == t_int) {
                            const lbl = try c.fresh("b");
                            const fv = try c.fresh("f");
                            return .{ .code = try c.pr("({s}: {{ const {s} = {s}; break :{s} {s}.applyKey({s}) orelse return c.fail({d}, rt.domainMsg({s})); }})", .{
                                lbl, fv, f.code, lbl, fv, k.code, n.line, try c.domSlice(ft.dom),
                            }), .ty = ft.v };
                        }
                        return .{ .code = try c.pr("(({s}).applyKey({s}) orelse return c.fail({d}, \"argument outside the function's domain\"))", .{
                            f.code, k.code, n.line,
                        }), .ty = ft.v };
                    },
                    .func => |ft| {
                        var k = try c.expr(x.args[0], env, path, ft.k);
                        if (!c.final) return .{ .code = "", .ty = ft.v };
                        k = try c.coerce(x.args[0].line, k, ft.k);
                        if (ft.k.* == .int) {
                            // the interpreter holds a function on 1..n as a sequence: its message
                            const lbl = try c.fresh("b");
                            const fv = try c.fresh("f");
                            return .{ .code = try c.pr("({s}: {{ const {s} = {s}; break :{s} rt.apply(i64, {s}, {s}, {s}) orelse return c.fail({d}, rt.domainMsg({s}.keys)); }})", .{
                                lbl, fv, f.code, lbl, try c.zt(ft.v), fv, k.code, n.line, fv,
                            }), .ty = ft.v };
                        }
                        return .{ .code = try c.pr("(rt.apply({s}, {s}, {s}, {s}) orelse return c.fail({d}, \"argument outside the function's domain\"))", .{
                            try c.zt(ft.k), try c.zt(ft.v), f.code, k.code, n.line,
                        }), .ty = ft.v };
                    },
                    .tuple => |ts| {
                        if (constIndex(x.args[0])) |idx| {
                            if (idx < 1 or idx > ts.len) return c.fail(n.line, "tuple index out of range", .{});
                            return .{ .code = try c.pr("{s}.@\"{d}\"", .{ f.code, idx - 1 }), .ty = ts[@intCast(idx - 1)] };
                        }
                        // an index known only at run time (a function on 1..n): one
                        // branch per element, boxing to rt.Val if elements differ in type
                        const et = try c.tupleElem(n.line, ts);
                        const k = try c.intEx(x.args[0], env, path);
                        if (!c.final) return .{ .code = "", .ty = et };
                        const lbl = try c.fresh("b");
                        if (ts.len == 0) return .{ .code = try c.pr("({s}: {{ if (c.on) return c.fail({d}, \"sequence index out of range\"); break :{s} @as(i64, 0); }})", .{ lbl, n.line, lbl }), .ty = et };
                        const tn = try c.fresh("t");
                        var arms: std.ArrayList(u8) = .empty;
                        for (ts, 0..) |ft_, i| {
                            const arm_ex = try c.coerce(n.line, .{ .code = try c.pr("{s}.@\"{d}\"", .{ tn, i }), .ty = ft_ }, et);
                            try arms.print(c.a, "{d} => {s}, ", .{ i + 1, arm_ex.code });
                        }
                        return .{ .code = try c.pr("({s}: {{ const {s} = {s}; break :{s} switch ({s}) {{ {s}else => return c.fail({d}, \"sequence index out of range\"), }}; }})", .{
                            lbl, tn, f.code, lbl, k, arms.items, n.line,
                        }), .ty = et };
                    },
                    .seq => |et| {
                        const k = try c.intEx(x.args[0], env, path);
                        const lbl = try c.fresh("b");
                        const sn = try c.fresh("q");
                        const kn = try c.fresh("i");
                        return .{ .code = try c.pr("({s}: {{ const {s} = {s}; const {s} = {s}; if ({s} < 1 or {s} > {s}.len) return c.fail({d}, \"sequence index out of range\"); break :{s} {s}[@intCast({s} - 1)]; }})", .{
                            lbl, sn, f.code, kn, k, kn, kn, sn, n.line, lbl, sn, kn,
                        }), .ty = et };
                    },
                    .rec => |fs| {
                        // a function on strings, typed as a record: needs one value type
                        const k = try c.expr(x.args[0], env, path, t_str);
                        var vt: T = t_unknown;
                        for (fs) |fl| vt = try c.join(n.line, vt, fl.ty);
                        if (!c.final) return .{ .code = "", .ty = vt };
                        const kn = try c.fresh("k");
                        const rn = try c.fresh("r");
                        const lbl = try c.fresh("b");
                        var arms: std.ArrayList(u8) = .empty;
                        for (fs) |fl| {
                            const arm_ex = try c.coerce(n.line, .{ .code = try c.pr("{s}.@\"{s}\"", .{ rn, c.name(fl.id) }), .ty = fl.ty }, vt);
                            try arms.print(c.a, "if ({s} == @as(rt.Str, @enumFromInt({d})){s}) break :{s} {s}; ", .{ kn, fl.id, if (isVariant(fs)) try c.pr(" and {s}.@\"$has\" & {d} != 0", .{ rn, fieldBit(fs, fl.id).? }) else "", lbl, arm_ex.code });
                        }
                        return .{ .code = try c.pr("({s}: {{ const {s} = {s}; const {s} = {s}; {s}return c.fail({d}, \"argument outside the function's domain\"); }})", .{
                            lbl, rn, f.code, kn, k.code, arms.items, n.line,
                        }), .ty = vt };
                    },
                    .unknown => return c.unknownEx(n, "a function application"),
                    else => {
                        // During inference, a variable holding a sentinel (e.g. NULL) may widen to
                        // `any` once another branch assigns a function/record. In the final pass,
                        // emit runtime `rt.valApply` so short-circuited guards (`f /= NULL /\ f[k]`) work.
                        if (!c.final) return c.unknownEx(n, "a function application");
                        const kv = try c.expr(x.args[0], env, path, null);
                        return .{ .code = try c.pr("(try rt.valApply(c, {d}, {s}, {s}))", .{ n.line, try c.boxVal(f), try c.boxVal(kv) }), .ty = t_any };
                    },
                }
            },
            .dot => |x| {
                const r = try c.expr(x.e, env, path, null);
                switch (r.ty.*) {
                    .any => return .{ .code = if (c.final) try c.pr("(try rt.valField(c, {d}, {s}, {d}))", .{ n.line, r.code, x.id }) else "", .ty = t_any },
                    .rec => |fs| for (fs) |f| {
                        if (f.id == x.id) return .{ .code = if (c.final) try c.fieldGet(n.line, fs, r.code, x.id) else "", .ty = f.ty };
                    } else if (!c.final) return c.unknownEx(n, "a record field") else return c.fail(n.line, "record has no field {s}", .{x.field}),
                    .dom_fn => |ft| {
                        if (!c.final) return .{ .code = "", .ty = ft.v };
                        if (c.domIdxOfVal(ft.dom, .{ .str = x.id })) |ci| {
                            return .{ .code = try c.pr("({s}).vals[{d}]", .{ r.code, ci }), .ty = ft.v };
                        }
                        return .{ .code = try c.pr("(({s}).applyKey(@as(rt.Str, @enumFromInt({d}))) orelse return c.fail({d}, \"record has no field {s}\"))", .{
                            r.code, x.id, n.line, x.field,
                        }), .ty = ft.v };
                    },
                    .func => |ft| {
                        if (!c.final) return .{ .code = "", .ty = ft.v };
                        return .{ .code = try c.pr("(rt.apply(rt.Str, {s}, {s}, @as(rt.Str, @enumFromInt({d}))) orelse return c.fail({d}, \"record has no field {s}\"))", .{
                            try c.zt(ft.v), r.code, x.id, n.line, x.field,
                        }), .ty = ft.v };
                    },
                    .unknown => return c.unknownEx(n, "a record field"),
                    else => {
                        // Allow sentinel values (e.g. `msg = NULL` in Init, `msg' = [type |-> ...]` in Next)
                        // to defer until type inference joins the variable into `any`, and allow
                        // short-circuited dead guards (`msg /= NULL /\ msg.type = ...`) at runtime.
                        if (!c.final) return c.unknownEx(n, "a record field");
                        return .{ .code = try c.pr("(try rt.valField(c, {d}, {s}, {d}))", .{ n.line, try c.boxVal(r), x.id }), .ty = t_any };
                    },
                }
            },
            .except => |x| {
                var f = try c.expr(x.f, env, path, expect);
                for (x.updates) |u| f = try c.update(n, f, u.path, u.val, env, path);
                return f;
            },
            .action_sq => |x| {
                const a_code = try c.boolEx(x.a, env, path);
                const pn = try c.a.create(Node);
                pn.* = .{ .line = n.line, .data = .{ .prime = x.sub } };
                const eq_n = try c.a.create(Node);
                eq_n.* = .{ .line = n.line, .data = .{ .binop = .{ .op = .eq, .l = pn, .r = x.sub } } };
                const u_code = try c.boolEx(eq_n, env, path);
                return .{ .code = try c.pr("(({s}) or ({s}))", .{ a_code, u_code }), .ty = t_bool };
            },
            .action_angle => |x| {
                const a_code = try c.boolEx(x.a, env, path);
                const pn = try c.a.create(Node);
                pn.* = .{ .line = n.line, .data = .{ .prime = x.sub } };
                const neq_n = try c.a.create(Node);
                neq_n.* = .{ .line = n.line, .data = .{ .binop = .{ .op = .neq, .l = pn, .r = x.sub } } };
                const ch_code = try c.boolEx(neq_n, env, path);
                return .{ .code = try c.pr("(({s}) and ({s}))", .{ a_code, ch_code }), .ty = t_bool };
            },
            .fairness => return c.fail(n.line, "temporal formula in an expression", .{}),
            .lambda => return c.fail(n.line, "LAMBDA is not supported by the compiler yet", .{}),
        }
    }

    /// The id of a constant string argument (r["field"]).
    fn strLit(n: *const Node) ?u32 {
        if (n.data == .str) return n.data.str.id;
        if (n.kval) |kp| {
            const v = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            if (v == .str) return v.str;
        }
        return null;
    }

    /// The value of a constant integer argument (t[2]).
    fn constIndex(n: *const Node) ?i64 {
        if (n.data == .num) return n.data.num;
        if (n.kval) |kp| {
            const v = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            if (v == .int) return v.int;
        }
        return null;
    }

    /// The one type of a tuple's elements, for an index known only at run time.
    fn tupleElem(c: *Compiler, line: u32, ts: []const T) Err!T {
        var et: T = t_unknown;
        for (ts) |t| et = try c.join(line, et, t);
        if (c.final and et.* != .any) for (ts) |t| if (!tyEql(t, et))
            return c.fail(line, "a tuple whose elements differ in type, indexed by a value known only at run time", .{});
        return et;
    }

    const RecTarget = struct { d: *ast.Def, env: Env };

    /// f in f[e] when f is a function definition f[x \in S] == ...
    fn recTarget(f: *const Node, env: Env) ?RecTarget {
        if (f.data != .ident) return null;
        switch (f.data.ident.ref) {
            .op => |d| if (d.fn_binds != null and d.params.len == 0) return .{ .d = d, .env = null },
            .local => |i| {
                const fr = lookup(env, i);
                if (fr.b == .op and fr.b.op.d.fn_binds != null and fr.b.op.d.params.len == 0) return .{ .d = fr.b.op.d, .env = fr.b.op.env };
            },
            else => {},
        }
        return null;
    }

    const EnvCopy = struct {
        map: std.AutoHashMapUnmanaged(*Frame, *Frame) = .empty,
        caps: std.ArrayList(Ex) = .empty, // captured values, in parameter order
        /// the operators captured: a definition compiled for one LAMBDA must not
        /// serve a call with another
        ops: std.ArrayList(usize) = .empty,
    };

    fn opKey(d: *const ast.Def) usize {
        // the definition of an argument passed by name is made anew every time
        return if (d.name.ptr == by_name.ptr) @intFromPtr(d.body) else @intFromPtr(d);
    }

    /// The chain with every captured value replaced by a parameter p<i>.
    fn copyEnv(c: *Compiler, e: Env, ec: *EnvCopy) Err!Env {
        const f = e orelse return null;
        if (ec.map.get(f)) |x| return x;
        const g = try c.a.create(Frame);
        try ec.map.put(c.a, f, g);
        g.next = try c.copyEnv(f.next, ec);
        switch (f.b) {
            .val => |v| {
                g.b = .{ .val = .{ .code = try c.pr("p{d}", .{ec.caps.items.len}), .ty = v.ty } };
                try ec.caps.append(c.a, v);
            },
            .op => |o| {
                try ec.ops.append(c.a, opKey(o.d));
                g.b = .{ .op = .{ .d = o.d, .env = try c.copyEnv(o.env, ec) } };
            },
        }
        return g;
    }

    fn callRec(c: *Compiler, n: *Node, d: *ast.Def, denv: Env, arg: *Node, env: Env, path: ?*const Path) Err!Ex {
        const bs = d.fn_binds.?;
        if (bs.len != 1 or bs[0].names.len != 1) return c.fail(n.line, "functions of several arguments are not supported when compiling", .{});
        const k = try c.expr(arg, env, path, null);
        var ec = EnvCopy{};
        const body_env0 = try c.copyEnv(denv, &ec);
        const caps = try c.a.alloc(T, ec.caps.items.len);
        for (caps, ec.caps.items) |*t, x| t.* = x.ty;
        const idx = for (c.recfns.items, 0..) |r, i| {
            if (r.d == d and tyEql(r.kt, k.ty) and r.caps.len == caps.len and std.mem.eql(usize, r.ops, ec.ops.items) and for (r.caps, caps) |x, y| {
                if (!tyEql(x, y)) break false;
            } else true) break i;
        } else blk: {
            const i = c.recfns.items.len;
            try c.recfns.append(c.a, .{ .d = d, .kt = k.ty, .caps = caps, .ops = ec.ops.items, .vt = t_unknown, .name = try c.pr("fr{d}", .{i}) });
            errdefer c.recfns.items[i].failed = true;
            // its body, until the result type is stable (recursive calls see the guess)
            const saved_p = c.primed;
            const saved_i = c.init_mode;
            const saved_at = c.at;
            const saved_s = c.in_setup;
            const saved_c = c.cur_nx;
            c.primed = false;
            c.init_mode = false;
            c.at = null;
            c.in_setup = false;
            c.cur_nx = null;
            defer {
                c.primed = saved_p;
                c.init_mode = saved_i;
                c.at = saved_at;
                c.in_setup = saved_s;
                c.cur_nx = saved_c;
            }
            const benv = try c.push(body_env0, .{ .val = .{ .code = "farg", .ty = k.ty } });
            var body: Ex = undefined;
            // the result type first, without writing code (recursive calls see the guess)
            const was_final = c.final;
            c.final = false;
            var tries: usize = 0;
            while (tries < 6) : (tries += 1) {
                body = c.expr(d.body, benv, null, c.recfns.items[i].vt) catch |e| {
                    c.final = was_final;
                    return e;
                };
                const vt = try c.join(n.line, c.recfns.items[i].vt, body.ty);
                if (tyEql(vt, c.recfns.items[i].vt) and known(vt)) break;
                c.recfns.items[i].vt = vt;
            }
            c.final = was_final;
            if (c.final) {
                if (c.recfns.items[i].vt.* == .unknown) return c.fail(n.line, "cannot infer the result type of '{s}'", .{d.name});
                const can_memo = caps.len == 0 and (k.ty.* == .int or k.ty.* == .boolean or k.ty.* == .str or k.ty.* == .model);
                const saved_rec = c.cur_recfn;
                if (can_memo) c.cur_recfn = i;
                defer c.cur_recfn = saved_rec;
                const dom_check = try c.inSet(.{ .code = "farg", .ty = k.ty }, bs[0].set, body_env0, null);
                body = try c.expr(d.body, benv, null, c.recfns.items[i].vt);
                var params: std.ArrayList(u8) = .empty;
                var touches: std.ArrayList(u8) = .empty;
                for (caps, 0..) |t, j| {
                    try params.print(c.a, "p{d}: {s}, ", .{ j, try c.zt(t) });
                    try touches.print(c.a, "rt.touch(p{d}); ", .{j});
                }
                const kt_s = try c.zt(k.ty);
                const vt_s = try c.zt(c.recfns.items[i].vt);
                if (can_memo) {
                    try c.fn_decls.print(c.a, "fn {s}_memo(c: *rt.Ctx, s: *const State, memo: *std.AutoHashMapUnmanaged({s}, {s}), farg: {s}) anyerror!{s} {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(farg);\n    if (memo.get(farg)) |hit| return hit;\n    if (!{s}) return c.fail({d}, \"argument outside the function's domain\");\n    const res = {s};\n    try memo.put(c.a, farg, res);\n    return res;\n}}\n\nfn {s}(c: *rt.Ctx, s: *const State, farg: {s}) anyerror!{s} {{\n    var memo: std.AutoHashMapUnmanaged({s}, {s}) = .empty;\n    return {s}_memo(c, s, &memo, farg);\n}}\n\n", .{
                        c.recfns.items[i].name, kt_s, vt_s, kt_s, vt_s, dom_check,              d.line, body.code,
                        c.recfns.items[i].name, kt_s, vt_s, kt_s, vt_s, c.recfns.items[i].name,
                    });
                } else {
                    try c.fn_decls.print(c.a, "fn {s}(c: *rt.Ctx, s: *const State, {s}farg: {s}) anyerror!{s} {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(farg);\n    {s}\n    if (!{s}) return c.fail({d}, \"argument outside the function's domain\");\n    return {s};\n}}\n\n", .{
                        c.recfns.items[i].name, params.items, kt_s, vt_s, touches.items, dom_check, d.line, body.code,
                    });
                }
            }
            break :blk i;
        };
        const r = c.recfns.items[idx];
        if (r.failed) return c.fail(n.line, "'{s}' is not supported when compiling", .{d.name});
        var args: std.ArrayList(u8) = .empty;
        for (ec.caps.items) |x| try args.print(c.a, "{s}, ", .{x.code});
        const sarg = if (c.in_setup or c.init_mode) "undefined" else "s";
        if (c.cur_recfn != null and c.cur_recfn.? == idx) {
            return .{ .code = try c.pr("(try {s}_memo(c, {s}, memo, {s}))", .{ r.name, sarg, k.code }), .ty = r.vt };
        }
        return .{ .code = try c.pr("(try {s}(c, {s}, {s}{s}))", .{ r.name, sarg, args.items, k.code }), .ty = r.vt };
    }

    /// A demoted record value: keys are the field names (sorted ids), `inits`
    /// the `.@"f" = code` list in field order.
    /// A record value of type t with the fields fs (inits: `.@"f" = code, ...`);
    /// a variant also gets its mask, and zeroes for the fields it lacks.
    fn recInit(c: *Compiler, t: T, fs: []const RF, inits: []const u8) Err![]const u8 {
        // in parentheses: `T{ .. }.field` is not Zig
        if (!isVariant(t.rec)) return c.pr("({s}{{ {s} }})", .{ try c.zt(t), inits });
        var mask: u64 = 0;
        var s: std.ArrayList(u8) = .empty;
        for (fs) |f| mask |= fieldBit(t.rec, f.id).?;
        try s.print(c.a, "({s}{{ .@\"$has\" = {d}", .{ try c.zt(t), mask });
        if (inits.len > 0) try s.print(c.a, ", {s}", .{inits});
        for (t.rec) |f| if (fieldIndex(fs, f.id) == null) try s.print(c.a, ", .@\"{s}\" = rt.zero({s})", .{ c.name(f.id), try c.zt(f.ty) });
        try s.appendSlice(c.a, " })");
        return s.items;
    }

    /// r.f of a record: a variant's field may be missing.
    fn fieldGet(c: *Compiler, line: u32, fs: []const RF, code: []const u8, id: u32) Err![]const u8 {
        if (!isVariant(fs)) return c.pr("{s}.@\"{s}\"", .{ code, c.name(id) });
        const lbl = try c.fresh("b");
        const r = try c.fresh("r");
        return c.pr("({s}: {{ const {s} = {s}; if ({s}.@\"$has\" & {d} == 0) return c.fail({d}, \"record has no field {s}\"); break :{s} {s}.@\"{s}\"; }})", .{
            lbl, r, code, r, fieldBit(fs, id).?, line, c.name(id), lbl, r, c.name(id),
        });
    }

    fn funcOfFields(c: *Compiler, t: T, fs: []const RF, inits: []const u8) Err![]const u8 {
        const vn = try c.zt(t.func.v);
        var keys: std.ArrayList(u8) = .empty;
        for (fs, 0..) |f, i| {
            if (i > 0) try keys.appendSlice(c.a, ", ");
            try keys.print(c.a, "@as(rt.Str, @enumFromInt({d}))", .{f.id});
        }
        // the values in order: reuse the struct literal through an anonymous struct
        const tmp = try c.fresh("t");
        var vals: std.ArrayList(u8) = .empty;
        for (fs, 0..) |f, i| {
            if (i > 0) try vals.appendSlice(c.a, ", ");
            try vals.print(c.a, "@as({s}, {s}.@\"{s}\")", .{ vn, tmp, c.name(f.id) });
        }
        const lbl = try c.fresh("b");
        return c.pr("({s}: {{ const {s} = .{{ {s} }}; break :{s} rt.Fn(rt.Str, {s}){{ .keys = &[_]rt.Str{{ {s} }}, .vals = try c.a.dupe({s}, &[_]{s}{{ {s} }}) }}; }})", .{
            lbl, tmp, inits, lbl, vn, keys.items, vn, vn, vals.items,
        });
    }

    fn packRecHasField(c: *Compiler, vi: usize, field_name: []const u8) Err!bool {
        const pzt = c.var_pack_zt[vi] orelse return false;
        // Extract trailing `P<n>` identifier before closing `)`s
        var end = pzt.len;
        while (end > 0 and pzt[end - 1] == ')') : (end -= 1) {}
        var start = end;
        while (start > 0 and (std.ascii.isAlphanumeric(pzt[start - 1]) or pzt[start - 1] == '_')) : (start -= 1) {}
        const leaf = pzt[start..end];
        if (leaf.len < 2 or leaf[0] != 'P') return false;
        const needle = try c.pr("@\"{s}\":", .{field_name});
        for (c.pack_recs.items) |prec| {
            if (std.mem.eql(u8, prec.name, leaf)) {
                return std.mem.indexOf(u8, prec.body, needle) != null;
            }
        }
        return false;
    }

    fn bindNameCount(bs: []ast.Bind) u32 {
        var n: u32 = 0;
        for (bs) |b| n += @intCast(b.names.len);
        return n;
    }

    fn hasActionConstruct(n: *const Node) bool {
        return switch (n.data) {
            .prime, .action_sq, .action_angle, .fairness => true,
            .unop => |u| u.op == .unchanged or hasActionConstruct(u.e),
            .ident => |x| x.ref == .op and x.ref.op.no_action != .yes,
            .app => |x| (x.ref == .builtin and x.ref.builtin == .cdot) or (x.ref == .op and x.ref.op.no_action != .yes) or for (x.args) |a| {
                if (hasActionConstruct(a)) break true;
            } else false,
            .binop => |b| hasActionConstruct(b.l) or hasActionConstruct(b.r),
            .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| {
                if (hasActionConstruct(e)) break true;
            } else false,
            .if_ => |x| hasActionConstruct(x.c) or hasActionConstruct(x.t) or hasActionConstruct(x.e),
            .case_ => |x| blk: {
                for (x.arms) |arm| if (hasActionConstruct(arm.cond) or hasActionConstruct(arm.val)) break :blk true;
                break :blk if (x.other) |o| hasActionConstruct(o) else false;
            },
            .let => |x| blk: {
                for (x.defs) |d| {
                    if (d.fn_binds) |bs| for (bs) |b| if (hasActionConstruct(b.set)) break :blk true;
                    if (hasActionConstruct(d.body)) break :blk true;
                }
                break :blk hasActionConstruct(x.body);
            },
            .exists, .forall => |x| blk: {
                for (x.binds) |b| if (hasActionConstruct(b.set)) break :blk true;
                break :blk hasActionConstruct(x.body);
            },
            .choose => |x| hasActionConstruct(x.set) or hasActionConstruct(x.body),
            .set_filter => |x| hasActionConstruct(x.set) or hasActionConstruct(x.pred),
            .set_map => |x| blk: {
                for (x.binds) |b| if (hasActionConstruct(b.set)) break :blk true;
                break :blk hasActionConstruct(x.e);
            },
            .func => |x| blk: {
                for (x.binds) |b| if (hasActionConstruct(b.set)) break :blk true;
                break :blk hasActionConstruct(x.body);
            },
            .record, .record_set => |fs| for (fs) |f| {
                if (hasActionConstruct(f.e)) break true;
            } else false,
            .func_set => |x| hasActionConstruct(x.dom) or hasActionConstruct(x.rng),
            .apply => |x| hasActionConstruct(x.f) or for (x.args) |a| {
                if (hasActionConstruct(a)) break true;
            } else false,
            .dot => |x| hasActionConstruct(x.e),
            .except => |x| blk: {
                if (hasActionConstruct(x.f)) break :blk true;
                for (x.updates) |u| {
                    if (hasActionConstruct(u.val)) break :blk true;
                    for (u.path) |pe| if (pe == .index) for (pe.index) |e| if (hasActionConstruct(e)) break :blk true;
                }
                break :blk false;
            },
            .lambda => |d| hasActionConstruct(d.body),
            else => false,
        };
    }

    fn usedUnderPrime(n: *const Node, depth: u32, in_prime: bool) bool {
        return switch (n.data) {
            .ident => |x| in_prime and x.ref == .local and x.ref.local == depth,
            .prime => |e| usedUnderPrime(e, depth, true),
            .unop => |u| usedUnderPrime(u.e, depth, in_prime),
            .binop => |b| usedUnderPrime(b.l, depth, in_prime) or usedUnderPrime(b.r, depth, in_prime),
            .app => |x| (in_prime and x.ref == .local and x.ref.local == depth) or for (x.args) |a| {
                if (usedUnderPrime(a, depth, in_prime)) break true;
            } else false,
            .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| {
                if (usedUnderPrime(e, depth, in_prime)) break true;
            } else false,
            .if_ => |x| usedUnderPrime(x.c, depth, in_prime) or usedUnderPrime(x.t, depth, in_prime) or usedUnderPrime(x.e, depth, in_prime),
            .case_ => |x| blk: {
                for (x.arms) |arm| if (usedUnderPrime(arm.cond, depth, in_prime) or usedUnderPrime(arm.val, depth, in_prime)) break :blk true;
                break :blk if (x.other) |o| usedUnderPrime(o, depth, in_prime) else false;
            },
            .let => |x| blk: {
                const nd: u32 = @intCast(x.defs.len);
                for (x.defs, 0..) |d, i| {
                    const vis: u32 = @intCast(i + 1);
                    const extra: u32 = @intCast(d.params.len + if (d.fn_binds) |bs| bindNameCount(bs) else 0);
                    if (usedUnderPrime(d.body, depth + vis + extra, in_prime)) break :blk true;
                }
                break :blk usedUnderPrime(x.body, depth + nd, in_prime);
            },
            .exists, .forall => |x| blk: {
                for (x.binds) |b| if (usedUnderPrime(b.set, depth, in_prime)) break :blk true;
                break :blk usedUnderPrime(x.body, depth + bindNameCount(x.binds), in_prime);
            },
            .choose => |x| usedUnderPrime(x.set, depth, in_prime) or usedUnderPrime(x.body, depth + 1, in_prime),
            .set_filter => |x| usedUnderPrime(x.set, depth, in_prime) or usedUnderPrime(x.pred, depth + 1, in_prime),
            .set_map => |x| blk: {
                for (x.binds) |b| if (usedUnderPrime(b.set, depth, in_prime)) break :blk true;
                break :blk usedUnderPrime(x.e, depth + bindNameCount(x.binds), in_prime);
            },
            .func => |x| blk: {
                for (x.binds) |b| if (usedUnderPrime(b.set, depth, in_prime)) break :blk true;
                break :blk usedUnderPrime(x.body, depth + bindNameCount(x.binds), in_prime);
            },
            .record, .record_set => |fs| for (fs) |f| {
                if (usedUnderPrime(f.e, depth, in_prime)) break true;
            } else false,
            .func_set => |x| usedUnderPrime(x.dom, depth, in_prime) or usedUnderPrime(x.rng, depth, in_prime),
            .apply => |x| usedUnderPrime(x.f, depth, in_prime) or for (x.args) |a| {
                if (usedUnderPrime(a, depth, in_prime)) break true;
            } else false,
            .dot => |x| usedUnderPrime(x.e, depth, in_prime),
            .except => |x| blk: {
                if (usedUnderPrime(x.f, depth, in_prime)) break :blk true;
                for (x.updates) |u| {
                    if (usedUnderPrime(u.val, depth, in_prime)) break :blk true;
                    for (u.path) |pe| if (pe == .index) for (pe.index) |e| if (usedUnderPrime(e, depth, in_prime)) break :blk true;
                }
                break :blk false;
            },
            .lambda => |d| usedUnderPrime(d.body, depth + @as(u32, @intCast(d.params.len)), in_prime),
            else => false,
        };
    }

    fn letEnvMemo(c: *Compiler, defs: []*ast.Def, body: *const Node, env: Env, path: ?*const Path, decls: *std.ArrayList(u8)) Err!Env {
        var e = env;
        const can_memo = c.final and c.at == null and !c.primed and !c.init_mode and !c.in_setup and c.cur_nx == null;
        for (defs, 0..) |d, di| {
            if (can_memo and d.params.len == 0 and d.fn_binds == null and d.cached == null and E.closedIn(d.body, 0, 1) and !hasActionConstruct(d.body) and astSize(d.body, 4) >= 3) {
                const body_idx: u32 = @intCast(defs.len - 1 - di);
                var under_p = d.elsewhere or usedUnderPrime(body, body_idx, false);
                if (!under_p) {
                    for (defs[di + 1 ..], 1..) |d2, step| {
                        const extra: u32 = @intCast(d2.params.len + if (d2.fn_binds) |bs| bindNameCount(bs) else 0);
                        if (usedUnderPrime(d2.body, @as(u32, @intCast(step)) + extra, false)) {
                            under_p = true;
                            break;
                        }
                    }
                }
                if (!under_p) {
                    // Temporarily push a dummy self frame so De Bruijn indices inside `d.body` align
                    const saved_e = e;
                    const self_f = try c.a.create(Frame);
                    self_f.* = .{ .b = .{ .op = .{ .d = d, .env = null } }, .next = saved_e };
                    self_f.b.op.env = self_f;
                    const maybe_v: ?Ex = c.expr(d.body, self_f, path, null) catch |err| switch (err) {
                        error.CompileFailed => blk: {
                            c.err_msg = "";
                            c.unassigned = false;
                            break :blk null;
                        },
                        else => return err,
                    };
                    if (maybe_v) |vx| if (known(vx.ty)) {
                        const lm = try c.fresh("lm");
                        const lbl = try c.fresh("b");
                        const vt = try c.zt(vx.ty);
                        try decls.print(c.a, "var {s}: ?{s} = null; _ = &{s}; ", .{ lm, vt, lm });
                        const lazy_code = try c.pr("({s} orelse ({s}: {{ const _v: {s} = {s}; {s} = _v; break :{s} _v; }}))", .{
                            lm, lbl, vt, vx.code, lm, lbl,
                        });
                        e = try c.push(saved_e, .{ .val = .{ .code = lazy_code, .ty = vx.ty, .sid = vx.sid, .dom = vx.dom, .dom_idx = vx.dom_idx } });
                        continue;
                    };
                }
            }
            const f = try c.a.create(Frame);
            f.* = .{ .b = .{ .op = .{ .d = d, .env = null } }, .next = e };
            f.b.op.env = f; // the definition sees itself
            e = f;
        }
        return e;
    }

    /// Evaluates a constant-level predicate `pred(m)` (closed except for local 0)
    /// against every element of `c.doms[dom_id].vals` at compile time. Returns a
    /// bitmask of matching domain indices, or null if any element errors/isn't bool.
    fn evalBitSetConstMask(c: *Compiler, dom_id: u32, pred: *Node) ?[8]u64 {
        if (E.readsState(pred) or !E.closedIn(pred, 1, std.math.maxInt(u32))) return null;
        const dm = c.doms.items[dom_id];
        if (dm.vals.len == 0 or dm.vals.len > 512) return null;
        var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer scratch.deinit();
        var ec = E.Ctx{ .p = c.p, .a = scratch.allocator(), .next = &.{}, .precompute = true };
        var words: [8]u64 = @splat(0);
        for (dm.vals, 0..) |val, idx| {
            var frame = E.Frame{ .b = .{ .val = val }, .next = null };
            const res = ec.eval(pred, &frame) catch return null;
            if (res != .boolean) return null;
            if (res.boolean) {
                words[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
            }
        }
        return words;
    }

    fn formatBitSetMaskLit(c: *Compiler, dom_id: u32, words: [8]u64) Err![]const u8 {
        const dm = c.doms.items[dom_id];
        const bt = try c.mk(.{ .bitset = dom_id });
        const bs_t = try c.zt(bt);
        if (!dm.wide) {
            return c.pr("{s}{{ .bits = @intCast(@as(u64, {d})) }}", .{ bs_t, words[0] });
        }
        var out: std.ArrayList(u8) = .empty;
        try out.print(c.a, "{s}{{ .words = .{{ ", .{bs_t});
        for (0..dm.words()) |wi| {
            if (wi > 0) try out.appendSlice(c.a, ", ");
            try out.print(c.a, "{d}", .{words[wi]});
        }
        try out.appendSlice(c.a, " } }");
        return out.items;
    }

    fn openBitSetCode(c: *Compiler, dom_id: u32, bs_code: []const u8, env0: Env) Err!Opened {
        const dm = c.doms.items[dom_id];
        const sn = try c.fresh("s");
        const dom_sl = try c.domSlice(dom_id);
        const m = try c.fresh("m");
        const xi = try c.fresh("xi");
        const x = try c.fresh("x");
        const env = try c.push(env0, .{ .val = .{ .code = x, .ty = dm.elem, .dom = dom_id, .dom_idx = xi } });
        if (dm.wide) {
            const wi = try c.fresh("wi");
            const open = try c.pr("{{ const {s} = {s}; inline for (0..{d}) |{s}| {{ var {s}: u64 = {s}.words[{s}]; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = {s} * 64 + @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); ", .{
                sn, bs_code, dm.words(), wi, m, sn, wi, m, m, m, xi, wi, m, x, dom_sl, xi, x, xi,
            });
            return .{ .open = open, .close = "} } } ", .env = env };
        }
        const open = try c.pr("{{ const {s} = ({s}).bits; var {s}: u64 = {s}; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); ", .{
            sn, bs_code, m, sn, m, m, m, xi, m, x, dom_sl, xi, x, xi,
        });
        return .{ .open = open, .close = "} } ", .env = env };
    }

    /// Splits a conjunction over a BitSet/WideBitSet bound variable (local 0) into
    /// a compile-time constant bitmask (for conjuncts that only inspect `m` & constants)
    /// plus remaining dynamic conjuncts.
    fn peelBitSetConstPreds(c: *Compiler, dom_id: u32, body: *Node) Err!?struct { mask_lit: []const u8, rem: []*Node } {
        var cs: std.ArrayList(*Node) = .empty;
        try flattenConj(c.a, body, &cs);
        var combined: [8]u64 = @splat(~@as(u64, 0));
        var peeled = false;
        var rem: std.ArrayList(*Node) = .empty;
        for (cs.items) |ch| {
            if (c.evalBitSetConstMask(dom_id, ch)) |mw| {
                for (0..8) |wi| combined[wi] &= mw[wi];
                peeled = true;
            } else {
                try rem.append(c.a, ch);
            }
        }
        if (!peeled) return null;
        return .{ .mask_lit = try c.formatBitSetMaskLit(dom_id, combined), .rem = rem.items };
    }

    const QuorumRes = union(enum) {
        const_bool: bool,
        bit: usize,
        subset_mask: [8]u64,
        any_mask: [8]u64,
        code: []const u8,
    };

    fn quorumResToCode(c: *Compiler, dom_id: u32, var_expr: []const u8, qr: QuorumRes) Err![]const u8 {
        return switch (qr) {
            .const_bool => |b| if (b) "true" else "false",
            .bit => |ci| c.pr("(({s}).hasBit({d}))", .{ var_expr, ci }),
            .subset_mask => |w| blk: {
                const ml = try c.formatBitSetMaskLit(dom_id, w);
                break :blk c.pr("(({s}).subseteq({s}))", .{ ml, var_expr });
            },
            .any_mask => |w| blk: {
                const ml = try c.formatBitSetMaskLit(dom_id, w);
                if (c.doms.items[dom_id].wide) break :blk c.pr("(!(({s}).cap({s})).isEmpty())", .{ var_expr, ml });
                break :blk c.pr("((({s}).cap({s})).bits != 0)", .{ var_expr, ml });
            },
            .code => |s| s,
        };
    }

    fn evalBitSetQuorum(
        c: *Compiler,
        n: *Node,
        vi: u32,
        dom_id: u32,
        var_expr: []const u8,
        c_env: Env,
        e_env: E.Env,
        e_depth: u32,
        scratch: std.mem.Allocator,
        budget: *usize,
    ) Err!?QuorumRes {
        if (budget.* == 0) return null;
        switch (n.data) {
            .binop => |b| {
                if (b.op == .in and b.r.data == .ident and b.r.data.ident.ref == .variable and b.r.data.ident.ref.variable == vi) {
                    if (E.readsState(b.l) or !E.closed(b.l, e_depth)) return null;
                    var ec = E.Ctx{ .p = c.p, .a = scratch, .next = &.{}, .precompute = true };
                    const cv = ec.eval(b.l, e_env) catch return null;
                    budget.* -= 1;
                    if (c.domIdxOfVal(dom_id, cv)) |ci| return .{ .bit = ci };
                    return .{ .const_bool = false };
                }
                return null;
            },
            .app => |ap| {
                const target: ?struct { d: *ast.Def, env: Env } = switch (ap.ref) {
                    .op => |d| .{ .d = d, .env = null },
                    .local => |i| blk: {
                        const f = lookup(c_env, i);
                        break :blk if (f.b == .op) .{ .d = f.b.op.d, .env = f.b.op.env } else null;
                    },
                    else => null,
                };
                const t = target orelse return null;
                if (t.d.fn_binds != null or ap.args.len != t.d.params.len) return null;
                var ec = E.Ctx{ .p = c.p, .a = scratch, .next = &.{}, .precompute = true };
                var next_e: E.Env = null;
                var next_c: Env = t.env;
                for (ap.args) |arg| {
                    if (E.readsState(arg) or !E.closed(arg, e_depth)) return null;
                    const av = ec.eval(arg, e_env) catch return null;
                    const ef = try scratch.create(E.Frame);
                    ef.* = .{ .b = .{ .val = av }, .next = next_e };
                    next_e = ef;
                    next_c = try c.push(next_c, .{ .val = .{ .code = "", .ty = t_unknown } });
                }
                return c.evalBitSetQuorum(t.d.body, vi, dom_id, var_expr, next_c, next_e, @intCast(ap.args.len), scratch, budget);
            },
            .forall, .exists => {
                const is_e = n.data == .exists;
                const q = if (is_e) n.data.exists else n.data.forall;
                // Expand multi-bind quantifiers one binder at a time
                return c.evalBitSetQuorumBinds(is_e, q.binds, 0, 0, q.body, vi, dom_id, var_expr, c_env, e_env, e_depth, scratch, budget);
            },
            else => return null,
        }
    }

    fn evalBitSetQuorumBinds(
        c: *Compiler,
        is_e: bool,
        binds: []ast.Bind,
        bi: usize,
        ni: usize,
        body: *Node,
        vi: u32,
        dom_id: u32,
        var_expr: []const u8,
        c_env: Env,
        e_env: E.Env,
        e_depth: u32,
        scratch: std.mem.Allocator,
        budget: *usize,
    ) Err!?QuorumRes {
        if (bi >= binds.len) {
            return c.evalBitSetQuorum(body, vi, dom_id, var_expr, c_env, e_env, e_depth, scratch, budget);
        }
        const b = binds[bi];
        if (b.pattern != null) return null;
        if (E.readsState(b.set) or !E.closed(b.set, e_depth)) return null;
        var ec = E.Ctx{ .p = c.p, .a = scratch, .next = &.{}, .precompute = true };
        const sv = ec.eval(b.set, e_env) catch return null;
        if (sv != .set or sv.set.len > 16) return null;
        const next_bi = if (ni + 1 < b.names.len) bi else bi + 1;
        const next_ni = if (ni + 1 < b.names.len) ni + 1 else 0;
        if (sv.set.len == 0) return .{ .const_bool = !is_e };

        var all_mask = true;
        var mask: [8]u64 = @splat(0);
        var parts: std.ArrayList([]const u8) = .empty;
        for (sv.set) |elem| {
            const ef = try scratch.create(E.Frame);
            ef.* = .{ .b = .{ .val = elem }, .next = e_env };
            const cf = try c.push(c_env, .{ .val = .{ .code = "", .ty = t_unknown } });
            const sub = (try c.evalBitSetQuorumBinds(is_e, binds, next_bi, next_ni, body, vi, dom_id, var_expr, cf, ef, e_depth + 1, scratch, budget)) orelse return null;
            switch (sub) {
                .const_bool => |cb| {
                    if (is_e and cb) return .{ .const_bool = true };
                    if (!is_e and !cb) return .{ .const_bool = false };
                },
                .bit => |ci| {
                    mask[ci >> 6] |= @as(u64, 1) << @intCast(ci & 63);
                    try parts.append(c.a, try c.quorumResToCode(dom_id, var_expr, sub));
                },
                .subset_mask => |mw| {
                    if (!is_e) {
                        for (0..8) |wi| mask[wi] |= mw[wi];
                    } else {
                        all_mask = false;
                    }
                    try parts.append(c.a, try c.quorumResToCode(dom_id, var_expr, sub));
                },
                .any_mask => |mw| {
                    if (is_e) {
                        for (0..8) |wi| mask[wi] |= mw[wi];
                    } else {
                        all_mask = false;
                    }
                    try parts.append(c.a, try c.quorumResToCode(dom_id, var_expr, sub));
                },
                .code => |cd| {
                    all_mask = false;
                    try parts.append(c.a, cd);
                },
            }
        }
        if (parts.items.len == 0) return .{ .const_bool = !is_e };
        if (all_mask) return if (is_e) .{ .any_mask = mask } else .{ .subset_mask = mask };
        var out: std.ArrayList(u8) = .empty;
        try out.append(c.a, '(');
        for (parts.items, 0..) |p, pi| {
            if (pi > 0) try out.appendSlice(c.a, if (is_e) " or " else " and ");
            try out.appendSlice(c.a, p);
        }
        try out.append(c.a, ')');
        return .{ .code = out.items };
    }

    fn tryConstBitSetQuorum(c: *Compiler, n: *Node, env: Env) Err!?Ex {
        if (!c.final or c.init_mode or c.primed or c.cur_nx != null or c.in_setup) return null;
        // Collect candidate BitSet/WideBitSet state variable read by `n` (including via local LET ops)
        var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
        var mask = varReadMaskRec(c.a, n, &seen) catch return null;
        if (mask == 0) {
            var f = env;
            while (f) |fr| : (f = fr.next) {
                if (fr.b == .op) mask |= varReadMaskRec(c.a, fr.b.op.d.body, &seen) catch 0;
            }
        }
        if (mask == 0 or (mask & (mask - 1)) != 0) return null;
        const vi: u32 = @ctz(mask);
        if (vi >= c.vty.len or c.vty[vi].* != .bitset) return null;
        const dom_id = c.vty[vi].bitset;
        const var_expr = try c.pr("s.@\"{s}\"", .{c.p.var_names[vi]});
        var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer scratch.deinit();
        var budget: usize = 96;
        const qr = (try c.evalBitSetQuorum(n, vi, dom_id, var_expr, env, null, 0, scratch.allocator(), &budget)) orelse return null;
        return .{ .code = try c.quorumResToCode(dom_id, var_expr, qr), .ty = t_bool };
    }

    fn letEnv(c: *Compiler, defs: []*ast.Def, env: Env) Err!Env {
        var e = env;
        for (defs) |d| {
            const f = try c.a.create(Frame);
            f.* = .{ .b = .{ .op = .{ .d = d, .env = null } }, .next = e };
            f.b.op.env = f; // the definition sees itself
            e = f;
        }
        return e;
    }

    fn update(c: *Compiler, n: *Node, base: Ex, path_: []ast.PathElem, val: *Node, env: Env, path: ?*const Path) Err!Ex {
        if (path_.len == 0) {
            const saved = c.at;
            c.at = base;
            defer c.at = saved;
            const v = try c.expr(val, env, path, base.ty);
            const ty = try c.join(n.line, base.ty, v.ty);
            return .{ .code = (try c.coerce(n.line, v, ty)).code, .ty = ty };
        }
        const lbl = try c.fresh("b");
        switch (path_[0]) {
            .field => |fl| {
                if (base.ty.* == .any) {
                    const fv = try c.fresh("f");
                    const kv = try c.fresh("k");
                    const iv = try c.fresh("i");
                    const inner = try c.update(n, .{ .code = try c.pr("{s}.func.vals[{s}]", .{ fv, iv }), .ty = t_any }, path_[1..], val, env, path);
                    if (!c.final) return .{ .code = "", .ty = t_any };
                    return .{ .code = try c.pr("({s}: {{ const {s}: rt.Val = {s}; if ({s} != .func) return c.fail({d}, \"EXCEPT on a non-record\"); const {s} = rt.Val{{ .str = @enumFromInt({d}) }}; const {s} = rt.indexOf(rt.Val, {s}.func.keys, {s}) orelse break :{s} {s}; break :{s} rt.Val{{ .func = try rt.fnSet(rt.Val, rt.Val, c.a, {s}.func, {s}, {s}) }}; }})", .{
                        lbl, fv, base.code, fv, n.line, kv, fl.id, iv, fv, kv, lbl, fv, lbl, fv, iv, (try c.coerce(n.line, inner, t_any)).code,
                    }), .ty = t_any };
                }
                if (base.ty.* == .func or base.ty.* == .dom_fn) {
                    const kn = try c.a.create(Node);
                    kn.* = .{ .line = n.line, .data = .{ .str = .{ .text = fl.name, .id = fl.id } } };
                    const args = try c.a.alloc(*Node, 1);
                    args[0] = kn;
                    const rest = try c.a.alloc(ast.PathElem, path_.len);
                    rest[0] = .{ .index = args };
                    @memcpy(rest[1..], path_[1..]);
                    return c.update(n, base, rest, val, env, path);
                }
                const fs = switch (base.ty.*) {
                    .rec => |fs| fs,
                    .unknown => return c.unknownEx(n, "an EXCEPT base"),
                    else => return c.fail(n.line, "EXCEPT !.{s} on a {s}", .{ fl.name, try c.describe(base.ty) }),
                };
                const fi = for (fs, 0..) |f, i| {
                    if (f.id == fl.id) break i;
                } else {
                    // the record's type may still grow into a variant
                    if (!c.final) return .{ .code = "", .ty = base.ty };
                    return c.fail(n.line, "record has no field {s}", .{fl.name});
                };
                const r = try c.fresh("r");
                const inner = try c.update(n, .{ .code = try c.pr("{s}.@\"{s}\"", .{ r, fl.name }), .ty = fs[fi].ty }, path_[1..], val, env, path);
                var ty = base.ty;
                const fty = try c.join(n.line, fs[fi].ty, inner.ty);
                if (!tyEql(fty, fs[fi].ty)) {
                    // the new value says more about the field's type
                    if (c.final) return c.fail(n.line, "EXCEPT changes the type of field {s}", .{fl.name});
                    const one = [_]RF{.{ .id = fl.id, .ty = fty, .opt = isVariant(fs) }};
                    if (isVariant(fs)) {
                        if (c.familyOf(fs)) |k| ty = try c.intoFamily(n.line, k, &one);
                    } else {
                        const out = try c.a.dupe(RF, fs);
                        out[fi] = one[0];
                        ty = try c.recOrFunc(n.line, out);
                    }
                }
                if (!c.final) return .{ .code = "", .ty = ty };
                // EXCEPT on a field the record lacks leaves it as it is
                const has_guard = if (isVariant(fs)) try c.pr("if ({s}.@\"$has\" & {d} != 0) ", .{ r, fieldBit(fs, fl.id).? }) else "";
                return .{ .code = try c.pr("({s}: {{ var {s}: {s} = {s}; {s}{s}.@\"{s}\" = {s}; break :{s} {s}; }})", .{
                    lbl, r, try c.zt(base.ty), base.code, has_guard, r, fl.name, inner.code, lbl, r,
                }), .ty = base.ty };
            },
            .index => |args| {
                if (args.len != 1) return c.fail(n.line, "EXCEPT ![a, b] is not supported when compiling", .{});
                if (base.ty.* == .rec) {
                    const kx = try c.expr(args[0], env, path, t_str);
                    if (kx.sid orelse strLit(args[0])) |id| {
                        const rest = try c.a.alloc(ast.PathElem, path_.len);
                        rest[0] = .{ .field = .{ .name = c.name(id), .id = id } };
                        @memcpy(rest[1..], path_[1..]);
                        return c.update(n, base, rest, val, env, path);
                    }
                    // a key known only at run time: one branch per field
                    const fs = base.ty.rec;
                    const r = try c.fresh("r");
                    const kn = try c.fresh("k");
                    var arms: std.ArrayList(u8) = .empty;
                    for (fs) |fl| {
                        const inner = try c.update(n, .{ .code = try c.pr("{s}.@\"{s}\"", .{ r, c.name(fl.id) }), .ty = fl.ty }, path_[1..], val, env, path);
                        if (!tyEql(inner.ty, fl.ty) and known(inner.ty)) return c.fail(n.line, "EXCEPT with a run-time key on a record whose fields differ in type", .{});
                        try arms.print(c.a, "if ({s} == @as(rt.Str, @enumFromInt({d})){s}) {{ {s}.@\"{s}\" = {s}; }} ", .{ kn, fl.id, if (isVariant(fs)) try c.pr(" and {s}.@\"$has\" & {d} != 0", .{ r, fieldBit(fs, fl.id).? }) else "", r, c.name(fl.id), inner.code });
                    }
                    if (!c.final) return .{ .code = "", .ty = base.ty };
                    return .{ .code = try c.pr("({s}: {{ var {s}: {s} = {s}; const {s}: rt.Str = {s}; {s}break :{s} {s}; }})", .{
                        lbl, r, try c.zt(base.ty), base.code, kn, kx.code, arms.items, lbl, r,
                    }), .ty = base.ty };
                }
                switch (base.ty.*) {
                    .any => {
                        const k = try c.expr(args[0], env, path, t_any);
                        const fv = try c.fresh("f");
                        const kv = try c.fresh("k");
                        const iv = try c.fresh("i");
                        const cur = try c.fresh("cur");
                        const inner = try c.update(n, .{ .code = cur, .ty = t_any }, path_[1..], val, env, path);
                        if (!c.final) return .{ .code = "", .ty = t_any };
                        const nv = (try c.coerce(n.line, inner, t_any)).code;
                        return .{ .code = try c.pr("({s}: {{ const {s}: rt.Val = {s}; const {s}: rt.Val = {s}; switch ({s}) {{ .func => |fnv| {{ const {s} = rt.indexOf(rt.Val, fnv.keys, {s}) orelse break :{s} {s}; const {s} = fnv.vals[{s}]; rt.touch({s}); break :{s} rt.Val{{ .func = try rt.fnSet(rt.Val, rt.Val, c.a, fnv, {s}, {s}) }}; }}, .seq => |xs| {{ if ({s} != .int or {s}.int < 1 or {s}.int > @as(i64, @intCast(xs.len))) break :{s} {s}; const {s}: usize = @intCast({s}.int - 1); const {s} = xs[{s}]; rt.touch({s}); const out_s = try c.a.dupe(rt.Val, xs); out_s[{s}] = {s}; break :{s} rt.Val{{ .seq = out_s }}; }}, else => return c.fail({d}, \"EXCEPT on a non-function\"), }} }})", .{
                            lbl, fv,  base.code, kv, try c.boxVal(k), fv,
                            iv,  kv,  lbl,       fv, cur,             iv,
                            cur, lbl, iv,        nv, kv,              kv,
                            kv,  lbl, fv,        iv, kv,              cur,
                            iv,  cur, iv,        nv, lbl,             n.line,
                        }), .ty = t_any };
                    },
                    .dom_fn => |ft| {
                        const d = c.doms.items[ft.dom];
                        var k = try c.expr(args[0], env, path, d.elem);
                        const fv = try c.fresh("f");
                        const iv = try c.fresh("i");
                        const inner = try c.update(n, .{ .code = try c.pr("{s}.vals[{s}]", .{ fv, iv }), .ty = ft.v }, path_[1..], val, env, path);
                        const new_v = if (ft.v.* == .bitset and inner.ty.* == .set and !clash(inner.ty.set, c.doms.items[ft.v.bitset].elem))
                            ft.v
                        else
                            try c.join(n.line, ft.v, inner.ty);
                        const ty = try c.mk(.{ .dom_fn = .{ .dom = ft.dom, .v = new_v } });
                        if (!c.final) return .{ .code = "", .ty = ty };
                        const inner2 = try c.coerce(n.line, inner, ty.dom_fn.v);
                        if (k.ty.* == .any) {
                            const kv = try c.fresh("k");
                            const tag = switch (d.elem.*) {
                                .str => "str",
                                .int => "int",
                                .boolean => "boolean",
                                else => null,
                            };
                            if (tag) |tg| {
                                return .{ .code = try c.pr("({s}: {{ const {s} = {s}; const {s}: rt.Val = {s}; if ({s} != .{s}) break :{s} {s}; const {s} = rt.indexOf({s}, {s}, {s}.{s}) orelse break :{s} {s}; break :{s} {s}.setAt({s}, {s}); }})", .{
                                    lbl, fv, base.code, kv, k.code, kv, tg, lbl, fv, iv, try c.zt(d.elem), try c.domSlice(ft.dom), kv, tg, lbl, fv, lbl, fv, iv, inner2.code,
                                }), .ty = ty };
                            }
                        }
                        k = try c.coerce(args[0].line, k, d.elem);
                        if (k.dom == ft.dom) if (k.dom_idx) |di| {
                            return .{ .code = try c.pr("({s}: {{ const {s} = {s}; const {s}: usize = {s}; break :{s} {s}.setAt({s}, {s}); }})", .{
                                lbl, fv, base.code, iv, di, lbl, fv, iv, inner2.code,
                            }), .ty = ty };
                        };
                        if (c.constValOf(args[0])) |cv| if (c.domIdxOfVal(ft.dom, cv)) |ci| {
                            return .{ .code = try c.pr("({s}: {{ const {s} = {s}; const {s}: usize = {d}; break :{s} {s}.setAt({s}, {s}); }})", .{
                                lbl, fv, base.code, iv, ci, lbl, fv, iv, inner2.code,
                            }), .ty = ty };
                        };
                        return .{ .code = try c.pr("({s}: {{ const {s} = {s}; const {s} = rt.indexOf({s}, {s}, {s}) orelse break :{s} {s}; break :{s} {s}.setAt({s}, {s}); }})", .{
                            lbl, fv, base.code, iv, try c.zt(d.elem), try c.domSlice(ft.dom), k.code, lbl, fv, lbl, fv, iv, inner2.code,
                        }), .ty = ty };
                    },
                    .func => |ft| {
                        var k = try c.expr(args[0], env, path, ft.k);
                        const fv = try c.fresh("f");
                        const iv = try c.fresh("i");
                        const inner = try c.update(n, .{ .code = try c.pr("{s}.vals[{s}]", .{ fv, iv }), .ty = ft.v }, path_[1..], val, env, path);
                        const keep_k = ft.k.* != .unknown and ft.k.* != .any and k.ty.* == .any;
                        const ty = try c.mk(.{ .func = .{ .k = if (keep_k) ft.k else try c.join(n.line, ft.k, k.ty), .v = try c.join(n.line, ft.v, inner.ty) } });
                        if (!c.final) return .{ .code = "", .ty = ty };
                        const inner2 = try c.coerce(n.line, inner, ty.func.v);
                        const kn = try c.zt(ty.func.k);
                        const vn = try c.zt(ty.func.v);
                        if (keep_k) {
                            const kv = try c.fresh("k");
                            const tag = switch (ty.func.k.*) {
                                .str => "str",
                                .int => "int",
                                .boolean => "boolean",
                                else => null,
                            };
                            if (tag) |tg| {
                                return .{ .code = try c.pr("({s}: {{ const {s}: rt.Fn({s}, {s}) = {s}; const {s}: rt.Val = {s}; if ({s} != .{s}) break :{s} {s}; const {s} = rt.indexOf({s}, {s}.keys, {s}.{s}) orelse break :{s} {s}; break :{s} try rt.fnSet({s}, {s}, c.a, {s}, {s}, {s}); }})", .{
                                    lbl, fv, kn, vn, base.code, kv, k.code, kv, tg, lbl, fv, iv, kn, fv, kv, tg, lbl, fv, lbl, kn, vn, fv, iv, inner2.code,
                                }), .ty = ty };
                            }
                        }
                        k = try c.coerce(args[0].line, k, ty.func.k);
                        return .{ .code = try c.pr("({s}: {{ const {s}: rt.Fn({s}, {s}) = {s}; const {s} = rt.indexOf({s}, {s}.keys, {s}) orelse break :{s} {s}; break :{s} try rt.fnSet({s}, {s}, c.a, {s}, {s}, {s}); }})", .{
                            lbl, fv, kn, vn, base.code, iv, kn, fv, k.code, lbl, fv, lbl, kn, vn, fv, iv, inner2.code,
                        }), .ty = ty };
                    },
                    .seq => |et| {
                        const k = try c.intEx(args[0], env, path);
                        const qv = try c.fresh("q");
                        const iv = try c.fresh("i");
                        const inner = try c.update(n, .{ .code = try c.pr("{s}[{s}]", .{ qv, iv }), .ty = et }, path_[1..], val, env, path);
                        if (!c.final) return .{ .code = "", .ty = base.ty };
                        const en = try c.zt(et);
                        return .{ .code = try c.pr("({s}: {{ const {s}: []const {s} = {s}; const k_{s}: i64 = {s}; if (k_{s} < 1 or k_{s} > {s}.len) break :{s} {s}; const {s}: usize = @intCast(k_{s} - 1); const o_{s} = try c.a.dupe({s}, {s}); o_{s}[{s}] = {s}; break :{s} @as([]const {s}, o_{s}); }})", .{
                            lbl, qv, en, base.code, iv, k, iv, iv, qv, lbl, qv, iv, iv, iv, en, qv, iv, iv, inner.code, lbl, en, iv,
                        }), .ty = base.ty };
                    },
                    .tuple => |ts| {
                        const r = try c.fresh("r");
                        if (constIndex(args[0])) |idx| {
                            // outside the domain: EXCEPT leaves the function as it is
                            if (idx < 1 or idx > ts.len) return base;
                            const i: usize = @intCast(idx - 1);
                            const inner = try c.update(n, .{ .code = try c.pr("{s}.@\"{d}\"", .{ r, i }), .ty = ts[i] }, path_[1..], val, env, path);
                            const out = try c.a.dupe(T, ts);
                            out[i] = try c.join(n.line, ts[i], inner.ty);
                            const ty = try c.mk(.{ .tuple = out });
                            if (!c.final) return .{ .code = "", .ty = ty };
                            if (!tyEql(ty, base.ty)) return c.fail(n.line, "EXCEPT changes the type of a tuple's element", .{});
                            return .{ .code = try c.pr("({s}: {{ var {s}: {s} = {s}; {s}.@\"{d}\" = {s}; break :{s} {s}; }})", .{
                                lbl, r, try c.zt(base.ty), base.code, r, i, inner.code, lbl, r,
                            }), .ty = base.ty };
                        }
                        // an index known only at run time: read the element, update
                        // it, write it back (one branch per index)
                        const et = try c.tupleElem(n.line, ts);
                        const k = try c.intEx(args[0], env, path);
                        const ev = try c.fresh("e");
                        const inner = try c.update(n, .{ .code = ev, .ty = et }, path_[1..], val, env, path);
                        const nt = try c.join(n.line, et, inner.ty);
                        const out = try c.a.alloc(T, ts.len);
                        for (out, ts) |*o, t| o.* = try c.join(n.line, t, nt);
                        const ty = try c.mk(.{ .tuple = out });
                        if (!c.final) return .{ .code = "", .ty = ty };
                        if (!tyEql(ty, base.ty)) return c.fail(n.line, "EXCEPT changes the type of a tuple's elements", .{});
                        const kn = try c.fresh("k");
                        var reads: std.ArrayList(u8) = .empty;
                        var writes: std.ArrayList(u8) = .empty;
                        for (0..ts.len) |i| {
                            try reads.print(c.a, "{d} => {s}.@\"{d}\", ", .{ i + 1, r, i });
                            try writes.print(c.a, "{d} => {s}.@\"{d}\" = v_{s}, ", .{ i + 1, r, i, ev });
                        }
                        return .{ .code = try c.pr("({s}: {{ var {s}: {s} = {s}; const {s}: i64 = {s}; const {s}: {s} = switch ({s}) {{ {s}else => break :{s} {s}, }}; rt.touch({s}); const v_{s}: {s} = {s}; switch ({s}) {{ {s}else => unreachable, }} break :{s} {s}; }})", .{
                            lbl, r,  try c.zt(base.ty), base.code,  kn, k,            ev,  try c.zt(et), kn, reads.items, lbl, r,
                            ev,  ev, try c.zt(et),      inner.code, kn, writes.items, lbl, r,
                        }), .ty = base.ty };
                    },
                    .unknown => return c.unknownEx(n, "an EXCEPT base"),
                    else => return c.fail(n.line, "EXCEPT ![..] on a {s}", .{try c.describe(base.ty)}),
                }
            },
        }
    }

    fn unop(c: *Compiler, n: *Node, op: ast.Unop, e: *Node, env: Env, path: ?*const Path, expect: ?T) Err!Ex {
        switch (op) {
            .lnot => return .{ .code = try c.pr("(!{s})", .{try c.boolEx(e, env, path)}), .ty = t_bool },
            .neg => return .{ .code = try c.pr("(try rt.neg(c, {d}, {s}))", .{ n.line, try c.intEx(e, env, path) }), .ty = t_int },
            .domain => {
                const f = try c.expr(e, env, path, null);
                return switch (f.ty.*) {
                    .any => .{ .code = if (c.final) try c.pr("(try rt.valDomain(c, {d}, {s}))", .{ n.line, f.code }) else "", .ty = try c.mk(.{ .set = t_any }) },
                    .dom_fn => |ft| blk: {
                        if (allowsBitSet(expect) and c.asBits(ft.dom)) {
                            const bt = try c.mk(.{ .bitset = ft.dom });
                            break :blk .{ .code = if (c.final) try c.pr("{s}.full()", .{try c.zt(bt)}) else "", .ty = bt };
                        }
                        break :blk .{ .code = try c.domSlice(ft.dom), .ty = try c.mk(.{ .set = c.doms.items[ft.dom].elem }) };
                    },
                    .func => |ft| .{ .code = try c.pr("{s}.keys", .{f.code}), .ty = try c.mk(.{ .set = ft.k }) },
                    .seq => .{ .code = try c.pr("(try rt.range(c.a, 1, @intCast({s}.len)))", .{f.code}), .ty = try c.mk(.{ .set = t_int }) },
                    .tuple => |ts| .{ .code = try c.pr("(try rt.range(c.a, 1, {d}))", .{ts.len}), .ty = try c.mk(.{ .set = t_int }) },
                    .rec => |fs| blk: {
                        const ty = try c.mk(.{ .set = t_str });
                        if (!c.final) break :blk .{ .code = "", .ty = ty };
                        if (!isVariant(fs)) {
                            var out: std.ArrayList(u8) = .empty;
                            try out.appendSlice(c.a, "@as([]const rt.Str, &.{ ");
                            for (fs, 0..) |fld, i| {
                                if (i > 0) try out.appendSlice(c.a, ", ");
                                try out.print(c.a, "@enumFromInt({d})", .{fld.id});
                            }
                            try out.appendSlice(c.a, " })");
                            break :blk .{ .code = out.items, .ty = ty };
                        }
                        const lbl = try c.fresh("dom");
                        const rv = try c.fresh("rv");
                        var out: std.ArrayList(u8) = .empty;
                        try out.print(c.a, "({s}: {{ const {s} = {s}; const _ks = try c.a.alloc(rt.Str, {d}); var _n: usize = 0; ", .{ lbl, rv, f.code, fs.len });
                        for (fs) |fld| {
                            try out.print(c.a, "if ({s}.@\"$has\" & {d} != 0) {{ _ks[_n] = @enumFromInt({d}); _n += 1; }} ", .{ rv, fieldBit(fs, fld.id).?, fld.id });
                        }
                        try out.print(c.a, "break :{s} @as([]const rt.Str, _ks[0.._n]); }})", .{lbl});
                        break :blk .{ .code = out.items, .ty = ty };
                    },
                    .unknown => c.unknownEx(n, "DOMAIN"),
                    else => c.fail(n.line, "DOMAIN of a {s}", .{try c.describe(f.ty)}),
                };
            },
            .subset => {
                const sexp: ?T = if (expect) |ex| (if (ex.* == .set and ex.set.* == .bitset) ex.set else null) else null;
                var s = try c.expr(e, env, path, sexp);
                if (sexp) |bs| if (s.ty.* == .set and !clash(s.ty.set, c.doms.items[bs.bitset].elem)) {
                    if (!c.final) return .{ .code = "", .ty = try c.mk(.{ .set = bs }) };
                    s = try c.coerce(e.line, s, bs);
                };
                if (s.ty.* == .any) {
                    if (!c.final) return .{ .code = "", .ty = t_any };
                    return .{ .code = try c.pr("(try rt.valPowerset(c, {d}, {s}))", .{ n.line, s.code }), .ty = t_any };
                }
                if (s.ty.* == .bitset) {
                    const ty = try c.mk(.{ .set = s.ty });
                    if (!c.final) return .{ .code = "", .ty = ty };
                    const fn_name = if (c.doms.items[s.ty.bitset].wide) "wideBitsetPowerset" else "bitsetPowerset";
                    return .{ .code = try c.pr("(try rt.{s}({s}, c.a, {s}))", .{ fn_name, try c.zt(s.ty), s.code }), .ty = ty };
                }
                const et = c.elemOf(s.ty);
                const ty = try c.mk(.{ .set = s.ty });
                if (!c.final) return .{ .code = "", .ty = ty };
                return .{ .code = try c.pr("(try rt.powerset({s}, c.a, {s}))", .{ try c.zt(et), s.code }), .ty = ty };
            },
            .unchanged => {
                const before = try c.expr(e, env, path, null);
                const saved = c.primed;
                c.primed = true;
                defer c.primed = saved;
                const after = try c.expr(e, env, path, before.ty);
                if (!c.final) return .{ .code = "", .ty = t_bool };
                return .{ .code = try c.pr("rt.eql({s}, {s}, {s})", .{ try c.zt(before.ty), before.code, after.code }), .ty = t_bool };
            },
            .union_ => {
                const s = try c.expr(e, env, path, if (expect) |t| try c.mk(.{ .set = t }) else null);
                if (s.ty.* == .any) {
                    if (!c.final) return .{ .code = "", .ty = t_any };
                    return .{ .code = try c.pr("(try rt.valBigUnion(c, {d}, {s}))", .{ n.line, s.code }), .ty = t_any };
                }
                const ty = switch (s.ty.*) {
                    .set => |x| if (x.* == .set or x.* == .bitset) x else if (x.* == .any) try c.mk(.{ .set = t_any }) else if (x.* == .unknown) try c.mk(.{ .set = t_unknown }) else return c.fail(n.line, "UNION of a {s}", .{try c.describe(s.ty)}),
                    .unknown => s.ty,
                    else => return c.fail(n.line, "UNION of a {s}", .{try c.describe(s.ty)}),
                };
                if (!c.final) return .{ .code = "", .ty = ty };
                if (ty.* == .bitset) {
                    const fn_name = if (c.doms.items[ty.bitset].wide) "wideBitsetBigUnion" else "bitsetBigUnion";
                    return .{ .code = try c.pr("rt.{s}({s}, {s})", .{ fn_name, try c.zt(ty), s.code }), .ty = ty };
                }
                if (s.ty.* == .set and s.ty.set.* == .any) {
                    return .{ .code = try c.pr("(try rt.valBigUnion(c, {d}, rt.Val{{ .set = {s} }})).set", .{ n.line, s.code }), .ty = ty };
                }
                return .{ .code = try c.pr("(try rt.bigUnion({s}, c.a, {s}))", .{ try c.zt(c.elemOf(ty)), s.code }), .ty = ty };
            },
            .enabled => return c.enabled(n, e, env),
            .box, .diamond => return c.fail(n.line, "operator not supported when compiling", .{}),
        }
    }

    fn isEmptyLit(n: *const Node) bool {
        if (n.data == .set_enum and n.data.set_enum.len == 0) return true;
        if (n.kval) |kp| {
            const v = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            return v == .set and v.set.len == 0;
        }
        return false;
    }

    fn isEmptySeqLit(n: *const Node) bool {
        if (n.data == .tuple and n.data.tuple.len == 0) return true;
        if (n.kval) |kp| {
            const v = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            return v == .seq and v.seq.len == 0;
        }
        return false;
    }

    fn tryPackedBoundedSeqPtr(c: *Compiler, n: *Node, env: Env, path: ?*const Path) Err!?struct { ptr_code: []const u8, elem_ty: T } {
        if (!c.final or c.init_mode or c.primed or c.cur_nx != null) return null;
        if (n.data == .ident and n.data.ident.ref == .variable) {
            const vi = n.data.ident.ref.variable;
            if (!c.varPackHasBoundedSeq(vi) or c.vty[vi].* != .seq) return null;
            return .{ .ptr_code = try c.pr("&(s.@\"{s}\")", .{c.p.var_names[vi]}), .elem_ty = c.vty[vi].seq };
        }
        if (n.data != .apply or n.data.apply.args.len != 1) return null;
        const f = n.data.apply.f;
        const a1 = n.data.apply.args[0];
        if (f.data == .ident and f.data.ident.ref == .variable) {
            const vi = f.data.ident.ref.variable;
            if (!c.varPackHasBoundedSeq(vi) or c.vty[vi].* != .dom_fn or c.vty[vi].dom_fn.v.* != .seq) return null;
            const idx1 = try c.domIdxOptCode(c.vty[vi].dom_fn.dom, a1, env, path);
            if (idx1.opt) return null;
            return .{ .ptr_code = try c.pr("&(s.@\"{s}\".vals[{s}])", .{ c.p.var_names[vi], idx1.code }), .elem_ty = c.vty[vi].dom_fn.v.seq };
        }
        if (f.data == .apply and f.data.apply.args.len == 1 and f.data.apply.f.data == .ident and f.data.apply.f.data.ident.ref == .variable) {
            const vi = f.data.apply.f.data.ident.ref.variable;
            if (!c.varPackHasBoundedSeq(vi) or c.vty[vi].* != .dom_fn or c.vty[vi].dom_fn.v.* != .dom_fn or c.vty[vi].dom_fn.v.dom_fn.v.* != .seq) return null;
            const idx1 = try c.domIdxOptCode(c.vty[vi].dom_fn.dom, f.data.apply.args[0], env, path);
            if (idx1.opt) return null;
            const idx2 = try c.domIdxOptCode(c.vty[vi].dom_fn.v.dom_fn.dom, a1, env, path);
            if (idx2.opt) return null;
            return .{ .ptr_code = try c.pr("&(s.@\"{s}\".vals[{s}].vals[{s}])", .{ c.p.var_names[vi], idx1.code, idx2.code }), .elem_ty = c.vty[vi].dom_fn.v.dom_fn.v.seq };
        }
        return null;
    }

    fn packedInCode(c: *Compiler, vi: u32, code: []const u8, ty: T, s0: *Node, env0: Env, path: ?*const Path) Err!?[]const u8 {
        var s = s0;
        var env = env0;
        if (s.data == .ident and s.data.ident.ref == .op) {
            const d = s.data.ident.ref.op;
            if (d.params.len == 0 and d.fn_binds == null) switch (d.body.data) {
                .func_set, .record_set, .product => {
                    s = d.body;
                    env = null;
                },
                .unop => |u| if (u.op == .subset) {
                    s = d.body;
                    env = null;
                },
                else => {},
            };
        }
        if (ty.* == .dom_fn and s.data == .func_set) {
            const df = ty.dom_fn;
            const fs = s.data.func_set;
            const d = c.doms.items[df.dom];
            const e = try c.fresh("e");
            const inner = (try c.packedInCode(vi, try c.pr("{s}.*", .{e}), df.v, fs.rng, env, path)) orelse return null;
            const lbl = try c.fresh("b");
            if (c.domMatchesNode(df.dom, fs.dom)) {
                return try c.pr("({s}: {{ for (&({s}).vals) |*{s}| {{ if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                    lbl, code, e, inner, lbl, lbl,
                });
            }
            const dom = try c.coerce(fs.dom.line, try c.expr(fs.dom, env, path, try c.mk(.{ .set = d.elem })), try c.mk(.{ .set = d.elem }));
            return try c.pr("({s}: {{ if (!rt.eql([]const {s}, {s}, {s})) break :{s} false; for (&({s}).vals) |*{s}| {{ if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                lbl, try c.zt(d.elem), try c.domSlice(df.dom), dom.code, lbl, code, e, inner, lbl, lbl,
            });
        }
        if (ty.* == .seq and c.varPackHasBoundedSeq(vi) and s.data == .app and s.data.app.ref == .builtin and s.data.app.ref.builtin == .seq_set and s.data.app.args.len == 1) {
            const lbl = try c.fresh("b");
            const q = try c.fresh("q");
            const e = try c.fresh("e");
            const m = try c.fresh("m");
            const inner = try c.inCode(.{ .code = m, .ty = ty.seq }, s.data.app.args[0], env, path);
            return try c.pr("({s}: {{ const {s} = &({s}); for ({s}.items[0..{s}.len]) |{s}| {{ const {s} = rt.unpackVal({s}, {s}); rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                lbl, q, code, q, q, e, m, try c.zt(ty.seq), e, m, inner, lbl, lbl,
            });
        }
        if (c.varPackHasBoundedSeq(vi) and (ty.* == .seq or ty.* == .dom_fn)) return null;
        const lbl = try c.fresh("b");
        const m = try c.fresh("m");
        const inner = try c.inCode(.{ .code = m, .ty = ty }, s, env, path);
        return try c.pr("({s}: {{ const {s} = rt.unpackVal({s}, {s}); rt.touch({s}); break :{s} {s}; }})", .{
            lbl, m, try c.zt(ty), code, m, lbl, inner,
        });
    }

    fn binop(c: *Compiler, n: *Node, op: ast.Binop, l: *Node, r: *Node, env: Env, path: ?*const Path, expect: ?T) Err!Ex {
        switch (op) {
            .implies => return .{ .code = try c.pr("(!{s} or {s})", .{ try c.boolEx(l, env, path), try c.boolEx(r, env, path) }), .ty = t_bool },
            .equiv => return .{ .code = try c.pr("({s} == {s})", .{ try c.boolEx(l, env, path), try c.boolEx(r, env, path) }), .ty = t_bool },
            .eq, .neq => {
                const neg = if (op == .neq) "!" else "";
                // Packed BoundedSeq = <<>> / # <<>> without slice allocation
                if (c.final and (isEmptySeqLit(r) or isEmptySeqLit(l))) {
                    const other = if (isEmptySeqLit(r)) l else r;
                    if (try c.tryPackedBoundedSeqPtr(other, env, path)) |bp| {
                        return .{ .code = try c.pr("{s}(({s}).len == 0)", .{ neg, bp.ptr_code }), .ty = t_bool };
                    }
                }
                // S = {} as a length test (only when S is actually a set)
                if (isEmptyLit(r) or isEmptyLit(l)) {
                    const x = try c.expr(if (isEmptyLit(r)) l else r, env, path, null);
                    if (x.ty.* == .bitset) {
                        if (c.doms.items[x.ty.bitset].wide) return .{ .code = try c.pr("{s}(({s}).isEmpty())", .{ neg, x.code }), .ty = t_bool };
                        return .{ .code = try c.pr("{s}(({s}).bits == 0)", .{ neg, x.code }), .ty = t_bool };
                    }
                    if (x.ty.* == .set) return .{ .code = try c.pr("{s}({s}.len == 0)", .{ neg, x.code }), .ty = t_bool };
                    if (x.ty.* == .any) return .{ .code = if (c.final) try c.pr("{s}({s} == .set and {s}.set.len == 0)", .{ neg, x.code, x.code }) else "", .ty = t_bool };
                    if (x.ty.* == .unknown) return .{ .code = if (c.final) (if (op == .eq) "false" else "true") else "", .ty = t_bool };
                    return .{ .code = if (op == .eq) "false" else "true", .ty = t_bool };
                }
                const a = try c.expr(l, env, path, null);
                const b = try c.expr(r, env, path, a.ty);
                const t = try c.meet(n.line, a.ty, b.ty);
                if (!c.final) return .{ .code = "", .ty = t_bool };
                if (clash(a.ty, t) or clash(b.ty, t)) {
                    const a2 = try c.as(a, l, env, path, t);
                    const b2 = try c.as(b, r, env, path, t);
                    return .{ .code = try c.pr("{s}rt.eql({s}, {s}, {s})", .{ neg, try c.zt(t), a2.code, b2.code }), .ty = t_bool };
                }
                if (isScalar(t)) return .{ .code = try c.pr("{s}({s} == {s})", .{ neg, a.code, b.code }), .ty = t_bool };
                return .{ .code = try c.pr("{s}rt.eql({s}, {s}, {s})", .{ neg, try c.zt(t), a.code, b.code }), .ty = t_bool };
            },
            .lt, .gt, .le, .ge => {
                const sym = switch (op) {
                    .lt => "<",
                    .gt => ">",
                    .le => "<=",
                    else => ">=",
                };
                return .{ .code = try c.pr("({s} {s} {s})", .{ try c.intEx(l, env, path), sym, try c.intEx(r, env, path) }), .ty = t_bool };
            },
            .in, .notin => {
                if (c.final and !c.init_mode and !c.primed and c.cur_nx == null and l.data == .ident and l.data.ident.ref == .variable) {
                    const vi = l.data.ident.ref.variable;
                    if (c.var_pack_zt[vi] != null) {
                        if (try c.packedInCode(vi, try c.pr("s.@\"{s}\"", .{c.p.var_names[vi]}), c.vty[vi], r, env, path)) |pcode| {
                            return .{ .code = if (op == .in) pcode else try c.pr("(!{s})", .{pcode}), .ty = t_bool };
                        }
                    }
                }
                // Compile-time constant element lookup in BitSet / WideBitSet -> 1-instruction hasBit(ci)
                if (c.final) if (c.evalConstNode(l)) |cv| {
                    const st_probe = c.expr(r, env, path, null) catch |err| switch (err) {
                        error.CompileFailed => blk: {
                            c.err_msg = "";
                            c.unassigned = false;
                            break :blk null;
                        },
                        else => return err,
                    };
                    if (st_probe) |st| if (st.ty.* == .bitset) {
                        const code = if (c.domIdxOfVal(st.ty.bitset, cv)) |ci|
                            try c.pr("(({s}).hasBit({d}))", .{ st.code, ci })
                        else
                            "false";
                        return .{ .code = if (op == .in) code else try c.pr("(!{s})", .{code}), .ty = t_bool };
                    };
                };
                var x = try c.expr(l, env, path, null);
                if (c.final and r.data == .set_enum and r.data.set_enum.len > 0) {
                    const st = try c.expr(r, env, path, try c.mk(.{ .set = x.ty }));
                    x = try c.as(x, l, env, path, try c.meet(n.line, x.ty, c.elemOf(st.ty)));
                }
                const code = try c.inSet(x, r, env, path);
                return .{ .code = if (op == .in) code else try c.pr("(!{s})", .{code}), .ty = t_bool };
            },
            .cup, .cap, .setminus => {
                const a = try c.expr(l, env, path, expect);
                // Fast paths for BitSet/WideBitSet singleton add/remove: `s \cup {m}`, `s \ {m}`
                if (op == .cup and a.ty.* == .bitset and r.data == .set_enum and r.data.set_enum.len == 1) {
                    const dm = c.doms.items[a.ty.bitset];
                    const elem_n = r.data.set_enum[0];
                    const mv = try c.expr(elem_n, env, path, dm.elem);
                    if (!clash(mv.ty, dm.elem)) {
                        if (!c.final) return .{ .code = "", .ty = a.ty };
                        if (!dm.wide and mv.dom == a.ty.bitset and mv.dom_idx != null) {
                            return .{ .code = try c.pr("(({s}).cup({s}.bit({s})))", .{ a.code, try c.zt(a.ty), mv.dom_idx.? }), .ty = a.ty };
                        }
                        if (c.evalConstNode(elem_n)) |cv| if (c.domIdxOfVal(a.ty.bitset, cv)) |ci| {
                            return .{ .code = try c.pr("(({s}).cup({s}.bit({d})))", .{ a.code, try c.zt(a.ty), ci }), .ty = a.ty };
                        };
                        const mv2 = try c.as(mv, elem_n, env, path, dm.elem);
                        return .{ .code = try c.pr("(try rt.inDom({d}, ({s}).addChecked({s})))", .{ a.ty.bitset, a.code, mv2.code }), .ty = a.ty };
                    }
                }
                if (op == .setminus and a.ty.* == .bitset and r.data == .set_enum and r.data.set_enum.len == 1) {
                    const dm = c.doms.items[a.ty.bitset];
                    const elem_n = r.data.set_enum[0];
                    const mv = try c.expr(elem_n, env, path, dm.elem);
                    if (!clash(mv.ty, dm.elem)) {
                        if (!c.final) return .{ .code = "", .ty = a.ty };
                        if (!dm.wide and mv.dom == a.ty.bitset and mv.dom_idx != null) {
                            return .{ .code = try c.pr("(({s}).minus({s}.bit({s})))", .{ a.code, try c.zt(a.ty), mv.dom_idx.? }), .ty = a.ty };
                        }
                        const mv2 = try c.as(mv, elem_n, env, path, dm.elem);
                        return .{ .code = try c.pr("(({s}).removeElem({s}))", .{ a.code, mv2.code }), .ty = a.ty };
                    }
                }
                const b = try c.expr(r, env, path, try c.joinOpt(n.line, a.ty, expect));
                if (op == .cup and b.ty.* == .bitset and l.data == .set_enum and l.data.set_enum.len == 1) {
                    const dm = c.doms.items[b.ty.bitset];
                    const elem_n = l.data.set_enum[0];
                    const mv = try c.expr(elem_n, env, path, dm.elem);
                    if (!clash(mv.ty, dm.elem)) {
                        if (!c.final) return .{ .code = "", .ty = b.ty };
                        if (!dm.wide and mv.dom == b.ty.bitset and mv.dom_idx != null) {
                            return .{ .code = try c.pr("(({s}).cup({s}.bit({s})))", .{ b.code, try c.zt(b.ty), mv.dom_idx.? }), .ty = b.ty };
                        }
                        const mv2 = try c.as(mv, elem_n, env, path, dm.elem);
                        return .{ .code = try c.pr("(try rt.inDom({d}, ({s}).addChecked({s})))", .{ b.ty.bitset, b.code, mv2.code }), .ty = b.ty };
                    }
                }
                // BitSet/WideBitSet \cup set -> checked union staying BitSet
                if (op == .cup and a.ty.* == .bitset and b.ty.* == .set and !clash(b.ty.set, c.doms.items[a.ty.bitset].elem)) {
                    if (!c.final) return .{ .code = "", .ty = a.ty };
                    const bs_t = try c.zt(a.ty);
                    return .{ .code = try c.pr("(({s}).cup(try rt.inDom({d}, {s}.fromSliceChecked({s}))))", .{ a.code, a.ty.bitset, bs_t, b.code }), .ty = a.ty };
                }
                if (op == .cup and b.ty.* == .bitset and a.ty.* == .set and !clash(a.ty.set, c.doms.items[b.ty.bitset].elem)) {
                    if (!c.final) return .{ .code = "", .ty = b.ty };
                    const bs_t = try c.zt(b.ty);
                    return .{ .code = try c.pr("(({s}).cup(try rt.inDom({d}, {s}.fromSliceChecked({s}))))", .{ b.code, b.ty.bitset, bs_t, a.code }), .ty = b.ty };
                }
                // Special case: bitset \ set or bitset \cap set stays bitset (result is always ⊆ a's domain)!
                if (op != .cup and a.ty.* == .bitset and b.ty.* == .set and tyEql(c.doms.items[a.ty.bitset].elem, b.ty.set)) {
                    if (!c.final) return .{ .code = "", .ty = a.ty };
                    const bs_t = try c.zt(a.ty);
                    const f = if (op == .cap) "cap" else "minus";
                    return .{ .code = try c.pr("(({s}).{s}({s}.fromSlice({s})))", .{ a.code, f, bs_t, b.code }), .ty = a.ty };
                }
                const t = try c.meet(n.line, a.ty, b.ty);
                if (!c.final) return .{ .code = "", .ty = t };
                if (t.* == .bitset) {
                    const a2 = try c.as(a, l, env, path, t);
                    const b2 = try c.as(b, r, env, path, t);
                    const f = switch (op) {
                        .cup => "cup",
                        .cap => "cap",
                        else => "minus",
                    };
                    return .{ .code = try c.pr("(({s}).{s}({s}))", .{ a2.code, f, b2.code }), .ty = t };
                }
                if (t.* == .any) {
                    const vf = switch (op) {
                        .cup => "valCup",
                        .cap => "valCap",
                        else => "valMinus",
                    };
                    return .{ .code = try c.pr("(try rt.{s}(c, {d}, {s}, {s}))", .{ vf, n.line, try c.boxVal(a), try c.boxVal(b) }), .ty = t_any };
                }
                const a2 = try c.as(a, l, env, path, t);
                const b2 = try c.as(b, r, env, path, t);
                const f = switch (op) {
                    .cup => "cup",
                    .cap => "cap",
                    else => "minus",
                };
                return .{ .code = try c.pr("(try rt.{s}({s}, c.a, {s}, {s}))", .{ f, try c.zt(c.elemOf(t)), a2.code, b2.code }), .ty = t };
            },
            .subseteq => {
                const a = try c.expr(l, env, path, null);
                if (a.ty.* == .bitset) {
                    const dom_id = a.ty.bitset;
                    const dm = c.doms.items[dom_id];
                    if (c.domMatchesNode(dom_id, r)) return .{ .code = "true", .ty = t_bool };
                    const b = try c.expr(r, env, path, a.ty);
                    if (b.ty.* == .bitset and b.ty.bitset == a.ty.bitset) {
                        if (!c.final) return .{ .code = "", .ty = t_bool };
                        return .{ .code = try c.pr("(({s}).subseteq({s}))", .{ a.code, b.code }), .ty = t_bool };
                    }
                    const dom_sl = try c.domSlice(dom_id);
                    const m = try c.fresh("m");
                    const xi = try c.fresh("xi");
                    const xn = try c.fresh("x");
                    const inner = try c.inSet(.{ .code = xn, .ty = dm.elem, .dom = dom_id, .dom_idx = xi }, r, env, path);
                    const lbl = try c.fresh("b");
                    if (dm.wide) {
                        const wi = try c.fresh("wi");
                        const sn = try c.fresh("s");
                        return .{ .code = try c.pr("({s}: {{ const {s} = {s}; inline for (0..{d}) |{s}| {{ var {s}: u64 = {s}.words[{s}]; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = {s} * 64 + @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); if (!{s}) break :{s} false; }} }} break :{s} true; }})", .{
                            lbl, sn, a.code, dm.words(), wi, m, sn, wi, m, m, m, xi, wi, m, xn, dom_sl, xi, xn, xi, inner, lbl, lbl,
                        }), .ty = t_bool };
                    }
                    return .{ .code = try c.pr("({s}: {{ var {s}: u64 = ({s}).bits; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                        lbl, m, a.code, m, m, m, xi, m, xn, dom_sl, xi, xn, xi, inner, lbl, lbl,
                    }), .ty = t_bool };
                }
                const xn = try c.fresh("x");
                const inner = try c.inSet(.{ .code = xn, .ty = c.elemOf(a.ty) }, r, env, path);
                const lbl = try c.fresh("b");
                const acode = if (a.ty.* == .any and c.final) try c.pr("(try rt.asSet(c, {d}, {s}))", .{ l.line, a.code }) else a.code;
                return .{ .code = try c.pr("({s}: {{ for ({s}) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{ lbl, acode, xn, xn, inner, lbl, lbl }), .ty = t_bool };
            },
            .dotdot => return .{ .code = try c.pr("(try rt.range(c.a, {s}, {s}))", .{ try c.intEx(l, env, path), try c.intEx(r, env, path) }), .ty = try c.mk(.{ .set = t_int }) },
            .plus, .minus, .times => {
                const fname = switch (op) {
                    .plus => "add",
                    .minus => "sub",
                    else => "mul",
                };
                return .{ .code = try c.pr("(try rt.{s}(c, {d}, {s}, {s}))", .{ fname, n.line, try c.intEx(l, env, path), try c.intEx(r, env, path) }), .ty = t_int };
            },
            .div => return .{ .code = try c.pr("(try rt.divFloor(c, {d}, {s}, {s}))", .{ n.line, try c.intEx(l, env, path), try c.intEx(r, env, path) }), .ty = t_int },
            .mod => return .{ .code = try c.pr("(try rt.modPos(c, {d}, {s}, {s}))", .{ n.line, try c.intEx(l, env, path), try c.intEx(r, env, path) }), .ty = t_int },
            .pow => return .{ .code = try c.pr("(std.math.powi(i64, {s}, {s}) catch return c.fail({d}, \"integer overflow in ^\"))", .{ try c.intEx(l, env, path), try c.intEx(r, env, path), n.line }), .ty = t_int },
            .leadsto => return c.fail(n.line, "~> in an expression", .{}),
            .fn_single => {
                const ek: ?T = if (expect) |t| if (t.* == .func) t.func.k else null else null;
                const ev: ?T = if (expect) |t| if (t.* == .func) t.func.v else null else null;
                const kx = try c.expr(l, env, path, ek);
                const vx = try c.expr(r, env, path, ev);
                const ty = try c.mk(.{ .func = .{ .k = kx.ty, .v = vx.ty } });
                if (!c.final) return .{ .code = "", .ty = ty };
                return .{ .code = try c.pr("(try rt.fnSingle({s}, {s}, c.a, {s}, {s}))", .{ try c.zt(kx.ty), try c.zt(vx.ty), kx.code, vx.code }), .ty = ty };
            },
            .fn_merge => {
                var a = try c.expr(l, env, path, expect);
                var b = try c.expr(r, env, path, try c.joinOpt(n.line, a.ty, expect));
                if (a.ty.* == .seq) {
                    const ft = try c.mk(.{ .func = .{ .k = t_int, .v = a.ty.seq } });
                    a = .{ .code = if (c.final) try c.pr("(try rt.seqFn({s}, c.a, {s}))", .{ try c.zt(a.ty.seq), a.code }) else "", .ty = ft };
                }
                if (b.ty.* == .seq) {
                    const ft = try c.mk(.{ .func = .{ .k = t_int, .v = b.ty.seq } });
                    b = .{ .code = if (c.final) try c.pr("(try rt.seqFn({s}, c.a, {s}))", .{ try c.zt(b.ty.seq), b.code }) else "", .ty = ft };
                }
                if (a.ty.* == .dom_fn) {
                    const d = c.doms.items[a.ty.dom_fn.dom];
                    const ft = try c.mk(.{ .func = .{ .k = d.elem, .v = a.ty.dom_fn.v } });
                    a = .{ .code = if (c.final) try c.pr("(try ({s}).toFn(c.a))", .{a.code}) else "", .ty = ft };
                }
                if (b.ty.* == .dom_fn) {
                    const d = c.doms.items[b.ty.dom_fn.dom];
                    const ft = try c.mk(.{ .func = .{ .k = d.elem, .v = b.ty.dom_fn.v } });
                    b = .{ .code = if (c.final) try c.pr("(try ({s}).toFn(c.a))", .{b.code}) else "", .ty = ft };
                }
                // Static non-variant record merge: `[a |-> 1] @@ [b |-> 2]` stays packed as a struct.
                if (a.ty.* == .rec and b.ty.* == .rec and !isVariant(a.ty.rec) and !isVariant(b.ty.rec)) {
                    var merged: std.ArrayList(RF) = .empty;
                    for (a.ty.rec) |af| try merged.append(c.a, .{ .id = af.id, .ty = af.ty });
                    for (b.ty.rec) |bf| {
                        if (fieldIndex(a.ty.rec, bf.id) == null) try merged.append(c.a, .{ .id = bf.id, .ty = bf.ty });
                    }
                    std.mem.sort(RF, merged.items, {}, struct {
                        fn lt(_: void, x: RF, y: RF) bool {
                            return x.id < y.id;
                        }
                    }.lt);
                    const res_ty = try c.recOrFunc(n.line, merged.items);
                    if (!c.final) return .{ .code = "", .ty = res_ty };
                    if (res_ty.* == .rec) {
                        const lbl = try c.fresh("b");
                        const an = try c.fresh("ra");
                        const bn = try c.fresh("rb");
                        var fields_buf: std.ArrayList(u8) = .empty;
                        for (merged.items, 0..) |mf, mi| {
                            if (mi > 0) try fields_buf.appendSlice(c.a, ", ");
                            const src_name = if (fieldIndex(a.ty.rec, mf.id) != null) an else bn;
                            const src_ty = if (fieldIndex(a.ty.rec, mf.id)) |ai_| a.ty.rec[ai_].ty else b.ty.rec[fieldIndex(b.ty.rec, mf.id).?].ty;
                            const tgt_ty = if (fieldIndex(res_ty.rec, mf.id)) |ti| res_ty.rec[ti].ty else mf.ty;
                            const fex = try c.coerce(n.line, .{ .code = try c.pr("{s}.@\"{s}\"", .{ src_name, c.name(mf.id) }), .ty = src_ty }, tgt_ty);
                            try fields_buf.print(c.a, ".@\"{s}\" = {s}", .{ c.name(mf.id), fex.code });
                        }
                        const init_expr = try c.recInit(res_ty, merged.items, fields_buf.items);
                        return .{
                            .code = try c.pr("({s}: {{ const {s} = {s}; const {s} = {s}; rt.touch({s}); rt.touch({s}); break :{s} {s}; }})", .{
                                lbl, an, a.code, bn, b.code, an, bn, lbl, init_expr,
                            }),
                            .ty = res_ty,
                        };
                    }
                }
                // Mixed record / function / tuple / boxed merge: fall back cleanly to `rt.valMerge`.
                if (a.ty.* == .rec or b.ty.* == .rec or a.ty.* == .tuple or b.ty.* == .tuple) {
                    if (!c.final) return .{ .code = "", .ty = t_any };
                    return .{ .code = try c.pr("(try rt.valMerge(c, {d}, {s}, {s}))", .{ n.line, try c.boxVal(a), try c.boxVal(b) }), .ty = t_any };
                }
                const ty = try c.join(n.line, a.ty, b.ty);
                if (ty.* == .unknown) return c.unknownEx(n, "@@");
                if (ty.* == .any) {
                    if (!c.final) return .{ .code = "", .ty = t_any };
                    return .{ .code = try c.pr("(try rt.valMerge(c, {d}, {s}, {s}))", .{ n.line, try c.boxVal(a), try c.boxVal(b) }), .ty = t_any };
                }
                if (ty.* != .func) return c.fail(n.line, "@@ on {s}", .{try c.describe(ty)});
                if (!c.final) return .{ .code = "", .ty = ty };
                const a2 = try c.coerce(l.line, a, ty);
                const b2 = try c.coerce(r.line, b, ty);
                return .{ .code = try c.pr("(try rt.fnMerge({s}, {s}, c.a, {s}, {s}))", .{ try c.zt(ty.func.k), try c.zt(ty.func.v), a2.code, b2.code }), .ty = ty };
            },
        }
    }

    /// x \in S as a Boolean, without building S when its shape allows.
    fn inSet(c: *Compiler, x: Ex, s: *Node, env: Env, path: ?*const Path) Err![]const u8 {
        const xn = try c.fresh("m");
        const inner = try c.inCode(.{ .code = xn, .ty = x.ty, .sid = x.sid, .dom = x.dom, .dom_idx = x.dom_idx }, s, env, path);
        const lbl = try c.fresh("b");
        return c.pr("({s}: {{ const {s} = {s}; rt.touch({s}); break :{s} {s}; }})", .{ lbl, xn, x.code, xn, lbl, inner });
    }

    fn inCode(c: *Compiler, x: Ex, s: *Node, env: Env, path: ?*const Path) Err![]const u8 {
        switch (s.data) {
            .ident => |id| switch (id.ref) {
                .builtin => |b| switch (b) {
                    .nat => return if (x.ty.* == .int) c.pr("({s} >= 0)", .{x.code}) else if (x.ty.* == .any) c.pr("({s} == .int and {s}.int >= 0)", .{ x.code, x.code }) else if (x.ty.* == .unknown) "true" else "false",
                    .int => return if (x.ty.* == .int or x.ty.* == .unknown) "true" else if (x.ty.* == .any) c.pr("({s} == .int)", .{x.code}) else "false",
                    .string_set => return if (x.ty.* == .str) c.pr("(!rt.isModel({s}))", .{x.code}) else if (x.ty.* == .any) c.pr("({s} == .str and !rt.isModel({s}.str))", .{ x.code, x.code }) else if (x.ty.* == .unknown) "true" else "false",
                    else => {},
                },
                .op => |d| if (d.params.len == 0 and d.fn_binds == null) switch (d.body.data) {
                    .func_set, .record_set, .product => return c.inCode(x, d.body, null, path),
                    .unop => |u| if (u.op == .subset) return c.inCode(x, d.body, null, path),
                    else => {},
                },
                else => {},
            },
            .app => |ap| if (ap.ref == .builtin and ap.ref.builtin == .seq_set) {
                switch (x.ty.*) {
                    .unknown => return "true",
                    .any => {
                        const e = try c.fresh("e");
                        const inner = try c.inCode(.{ .code = e, .ty = t_any }, ap.args[0], env, path);
                        const lbl = try c.fresh("b");
                        return c.pr("({s}: {{ if ({s} != .seq) break :{s} false; for ({s}.seq) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{ lbl, x.code, lbl, x.code, e, e, inner, lbl, lbl });
                    },
                    .seq => |et| {
                        const e = try c.fresh("e");
                        const inner = try c.inCode(.{ .code = e, .ty = et }, ap.args[0], env, path);
                        const lbl = try c.fresh("b");
                        return c.pr("({s}: {{ for ({s}) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{ lbl, x.code, e, e, inner, lbl, lbl });
                    },
                    .tuple => |ts| {
                        var out: std.ArrayList(u8) = .empty;
                        try out.appendSlice(c.a, "(true");
                        for (ts, 0..) |et, i| {
                            try out.print(c.a, " and {s}", .{try c.inCode(.{ .code = try c.pr("{s}.@\"{d}\"", .{ x.code, i }), .ty = et }, ap.args[0], env, path)});
                        }
                        try out.appendSlice(c.a, ")");
                        return out.items;
                    },
                    .func => |f| {
                        if (f.k.* != .int) return "false";
                        if (!c.final) return "";
                        const q = try c.fresh("q");
                        const e = try c.fresh("e");
                        const inner = try c.inCode(.{ .code = e, .ty = f.v }, ap.args[0], env, path);
                        const lbl = try c.fresh("b");
                        return c.pr("({s}: {{ const {s} = rt.fnSeq({s}, {s}) orelse break :{s} false; for ({s}) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{ lbl, q, try c.zt(f.v), x.code, lbl, q, e, e, inner, lbl, lbl });
                    },
                    else => return "false",
                }
            },
            .boolean_set => return if (x.ty.* == .boolean or x.ty.* == .unknown) "true" else if (x.ty.* == .any) c.pr("({s} == .boolean)", .{x.code}) else "false",
            .product => |xs| {
                if (x.ty.* == .any) {
                    var out: std.ArrayList(u8) = .empty;
                    try out.print(c.a, "({s} == .seq and {s}.seq.len == {d}", .{ x.code, x.code, xs.len });
                    for (xs, 0..) |e, i| {
                        try out.print(c.a, " and {s}", .{try c.inCode(.{ .code = try c.pr("{s}.seq[{d}]", .{ x.code, i }), .ty = t_any }, e, env, path)});
                    }
                    try out.appendSlice(c.a, ")");
                    return out.items;
                }
                if (x.ty.* != .tuple or x.ty.tuple.len != xs.len) {
                    if (x.ty.* == .unknown) return "true";
                    return "false";
                }
                var out: std.ArrayList(u8) = .empty;
                try out.appendSlice(c.a, "(true");
                for (xs, x.ty.tuple, 0..) |e, et, i| {
                    try out.print(c.a, " and {s}", .{try c.inCode(.{ .code = try c.pr("{s}.@\"{d}\"", .{ x.code, i }), .ty = et }, e, env, path)});
                }
                try out.appendSlice(c.a, ")");
                return out.items;
            },
            .func_set => |fs| {
                switch (x.ty.*) {
                    .func => {},
                    .dom_fn => |df| {
                        const d = c.doms.items[df.dom];
                        const dom_ok = c.domMatchesNode(df.dom, fs.dom);
                        const dom = if (!dom_ok) try c.expr(fs.dom, env, path, try c.mk(.{ .set = d.elem })) else Ex{ .code = "", .ty = try c.mk(.{ .set = d.elem }) };
                        const e = try c.fresh("e");
                        const inner = try c.inCode(.{ .code = e, .ty = df.v }, fs.rng, env, path);
                        const lbl = try c.fresh("b");
                        if (!c.final) return "";
                        if (dom_ok) {
                            return c.pr("({s}: {{ for (({s}).vals) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                                lbl, x.code, e, e, inner, lbl, lbl,
                            });
                        }
                        const dom2 = try c.coerce(fs.dom.line, dom, try c.mk(.{ .set = d.elem }));
                        return c.pr("({s}: {{ if (!rt.eql([]const {s}, {s}, {s})) break :{s} false; for (({s}).vals) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                            lbl, try c.zt(d.elem), try c.domSlice(df.dom), dom2.code, lbl, x.code, e, e, inner, lbl, lbl,
                        });
                    },
                    .unknown => return "true",
                    .any => {
                        const dom = try c.expr(fs.dom, env, path, try c.mk(.{ .set = t_any }));
                        const e = try c.fresh("e");
                        const inner = try c.inCode(.{ .code = e, .ty = t_any }, fs.rng, env, path);
                        const lbl = try c.fresh("b");
                        if (!c.final) return "";
                        const d2 = try c.coerce(fs.dom.line, dom, try c.mk(.{ .set = t_any }));
                        return c.pr("({s}: {{ const _ks = rt.valDomain(c, {d}, {s}) catch break :{s} false; if (!rt.eql([]const rt.Val, _ks, {s})) break :{s} false; const _vs = switch ({s}) {{ .func => |fnv| fnv.vals, .seq => |qs| qs, else => break :{s} false }}; for (_vs) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                            lbl, s.line, x.code, lbl, d2.code, lbl, x.code, lbl, e, e, inner, lbl, lbl,
                        });
                    },
                    .rec => |rfs| if (!isVariant(rfs)) {
                        // a function on the names of its fields
                        const dom = try c.expr(fs.dom, env, path, try c.mk(.{ .set = t_str }));
                        _ = try c.join(s.line, dom.ty, try c.mk(.{ .set = t_str }));
                        var ids: std.ArrayList(u8) = .empty;
                        var vals: std.ArrayList(u8) = .empty;
                        for (rfs) |f| {
                            try ids.print(c.a, "@enumFromInt({d}), ", .{f.id});
                            try vals.print(c.a, " and {s}", .{try c.inCode(.{ .code = try c.pr("{s}.@\"{s}\"", .{ x.code, c.name(f.id) }), .ty = f.ty }, fs.rng, env, path)});
                        }
                        return c.pr("(rt.eql([]const rt.Str, {s}, try rt.setOf(rt.Str, c.a, &[_]rt.Str{{ {s} }})){s})", .{ dom.code, ids.items, vals.items });
                    } else return c.fail(s.line, "\\in [D -> R] of records with different fields", .{}),
                    .seq => |et| {
                        const dom = try c.expr(fs.dom, env, path, try c.mk(.{ .set = t_int }));
                        _ = try c.join(s.line, dom.ty, try c.mk(.{ .set = t_int }));
                        const e = try c.fresh("e");
                        const inner = try c.inCode(.{ .code = e, .ty = et }, fs.rng, env, path);
                        const lbl = try c.fresh("b");
                        return c.pr("({s}: {{ if (!rt.eql([]const i64, {s}, try rt.range(c.a, 1, @intCast({s}.len)))) break :{s} false; for ({s}) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                            lbl, dom.code, x.code, lbl, x.code, e, e, inner, lbl, lbl,
                        });
                    },
                    .tuple => |ts| if (ts.len == 0)
                        // <<>>: the domain is empty
                        return c.pr("({s}.len == 0)", .{(try c.expr(fs.dom, env, path, null)).code})
                    else
                        return c.fail(s.line, "\\in [D -> R] of a {d}-tuple", .{ts.len}),
                    else => return c.fail(s.line, "\\in [D -> R] of a {s}", .{try c.describe(x.ty)}),
                }
                const dom = try c.expr(fs.dom, env, path, try c.mk(.{ .set = x.ty.func.k }));
                const e = try c.fresh("e");
                const inner = try c.inCode(.{ .code = e, .ty = x.ty.func.v }, fs.rng, env, path);
                const lbl = try c.fresh("b");
                if (!c.final) return "";
                return c.pr("({s}: {{ if (!rt.eql([]const {s}, {s}.keys, {s})) break :{s} false; for ({s}.vals) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                    lbl, try c.zt(x.ty.func.k), x.code, dom.code, lbl, x.code, e, e, inner, lbl, lbl,
                });
            },
            .record_set => |fs| {
                if (x.ty.* == .any) {
                    var out: std.ArrayList(u8) = .empty;
                    try out.print(c.a, "({s} == .func and {s}.func.keys.len == {d}", .{ x.code, x.code, fs.len });
                    for (fs, 0..) |f, i| {
                        try out.print(c.a, " and {s}.func.keys[{d}] == .str and @intFromEnum({s}.func.keys[{d}].str) == {d} and {s}", .{
                            x.code, i, x.code, i, f.id, try c.inCode(.{ .code = try c.pr("{s}.func.vals[{d}]", .{ x.code, i }), .ty = t_any }, f.e, env, path),
                        });
                    }
                    try out.appendSlice(c.a, ")");
                    return out.items;
                }
                if (x.ty.* == .func) {
                    var out: std.ArrayList(u8) = .empty;
                    try out.print(c.a, "({s}.keys.len == {d}", .{ x.code, fs.len });
                    for (fs, 0..) |f, i| {
                        try out.print(c.a, " and @intFromEnum({s}.keys[{d}]) == {d} and {s}", .{ x.code, i, f.id, try c.inCode(.{ .code = try c.pr("{s}.vals[{d}]", .{ x.code, i }), .ty = x.ty.func.v }, f.e, env, path) });
                    }
                    try out.appendSlice(c.a, ")");
                    return out.items;
                }
                const rfs = switch (x.ty.*) {
                    .rec => |r| r,
                    .unknown => return "true",
                    else => return "false",
                };
                if (isVariant(rfs)) {
                    var mask: u64 = 0;
                    for (fs) |f| mask |= fieldBit(rfs, f.id) orelse return "false";
                    var out: std.ArrayList(u8) = .empty;
                    try out.print(c.a, "({s}.@\"$has\" == {d}", .{ x.code, mask });
                    for (fs) |f| try out.print(c.a, " and {s}", .{try c.inCode(.{ .code = try c.pr("{s}.@\"{s}\"", .{ x.code, f.name }), .ty = rfs[fieldIndex(rfs, f.id).?].ty }, f.e, env, path)});
                    try out.appendSlice(c.a, ")");
                    return out.items;
                }
                if (rfs.len != fs.len) return "false";
                var out: std.ArrayList(u8) = .empty;
                try out.appendSlice(c.a, "(true");
                for (fs, rfs) |f, rf| {
                    if (f.id != rf.id) return "false";
                    try out.print(c.a, " and {s}", .{try c.inCode(.{ .code = try c.pr("{s}.@\"{s}\"", .{ x.code, f.name }), .ty = rf.ty }, f.e, env, path)});
                }
                try out.appendSlice(c.a, ")");
                return out.items;
            },
            .unop => |u| if (u.op == .subset) {
                if (x.ty.* == .bitset) {
                    const dom_id = x.ty.bitset;
                    const dm = c.doms.items[dom_id];
                    if (c.domMatchesNode(dom_id, u.e)) return "true";
                    const sup = try c.expr(u.e, env, path, x.ty);
                    if (sup.ty.* == .bitset and sup.ty.bitset == x.ty.bitset) {
                        return if (c.final) c.pr("(({s}).subseteq({s}))", .{ x.code, sup.code }) else "";
                    }
                    const dom_sl = try c.domSlice(dom_id);
                    const m = try c.fresh("m");
                    const xi = try c.fresh("xi");
                    const e = try c.fresh("e");
                    const inner = try c.inCode(.{ .code = e, .ty = dm.elem, .dom = dom_id, .dom_idx = xi }, u.e, env, path);
                    const lbl = try c.fresh("b");
                    if (dm.wide) {
                        const wi = try c.fresh("wi");
                        const sn = try c.fresh("s");
                        return c.pr("({s}: {{ const {s} = {s}; inline for (0..{d}) |{s}| {{ var {s}: u64 = {s}.words[{s}]; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = {s} * 64 + @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); if (!{s}) break :{s} false; }} }} break :{s} true; }})", .{
                            lbl, sn, x.code, dm.words(), wi, m, sn, wi, m, m, m, xi, wi, m, e, dom_sl, xi, e, xi, inner, lbl, lbl,
                        });
                    }
                    return c.pr("({s}: {{ var {s}: u64 = ({s}).bits; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = @ctz({s}); const {s} = {s}[{s}]; rt.touch({s}); rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{
                        lbl, m, x.code, m, m, m, xi, m, e, dom_sl, xi, e, xi, inner, lbl, lbl,
                    });
                }
                const e = try c.fresh("e");
                const inner = try c.inCode(.{ .code = e, .ty = c.elemOf(x.ty) }, u.e, env, path);
                const lbl = try c.fresh("b");
                if (x.ty.* == .any) return c.pr("({s}: {{ if ({s} != .set) break :{s} false; for ({s}.set) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{ lbl, x.code, lbl, x.code, e, e, inner, lbl, lbl });
                return c.pr("({s}: {{ for ({s}) |{s}| {{ rt.touch({s}); if (!{s}) break :{s} false; }} break :{s} true; }})", .{ lbl, x.code, e, e, inner, lbl, lbl });
            },
            .set_enum => |xs| if (xs.len <= 16) {
                if (xs.len == 0) return "false";
                var out: std.ArrayList(u8) = .empty;
                try out.appendSlice(c.a, "(");
                var any_ok = false;
                for (xs) |e| {
                    const v = try c.expr(e, env, path, x.ty);
                    const t = try c.meet(e.line, x.ty, v.ty);
                    if (!c.final) continue;
                    if (clash(x.ty, t) and t.* != .any) continue;
                    const x2 = try c.coerce(e.line, x, t);
                    const v2 = try c.as(v, e, env, path, t);
                    if (clash(x2.ty, t) or clash(v2.ty, t)) continue;
                    if (any_ok) try out.appendSlice(c.a, " or ");
                    any_ok = true;
                    if (isScalar(t)) {
                        try out.print(c.a, "({s} == {s})", .{ x2.code, v2.code });
                    } else {
                        try out.print(c.a, "rt.eql({s}, {s}, {s})", .{ try c.zt(t), x2.code, v2.code });
                    }
                }
                if (!c.final) return "";
                if (!any_ok) return "false";
                try out.appendSlice(c.a, ")");
                return out.items;
            },
            .binop => |b| switch (b.op) {
                .dotdot => {
                    const lo = try c.intEx(b.l, env, path);
                    const hi = try c.intEx(b.r, env, path);
                    if (x.ty.* == .unknown) return "true";
                    if (x.ty.* == .any) return c.pr("({s} == .int and {s}.int >= {s} and {s}.int <= {s})", .{ x.code, x.code, lo, x.code, hi });
                    if (x.ty.* != .int) return "false";
                    return c.pr("({s} >= {s} and {s} <= {s})", .{ x.code, lo, x.code, hi });
                },
                .cup => return c.pr("({s} or {s})", .{ try c.inCode(x, b.l, env, path), try c.inCode(x, b.r, env, path) }),
                else => {},
            },
            else => {},
        }
        const st = try c.expr(s, env, path, if (x.dom) |d| (if (c.asBits(d)) try c.mk(.{ .bitset = d }) else null) else null);
        if (st.ty.* == .bitset) {
            const dom_id = st.ty.bitset;
            const de = c.doms.items[dom_id].elem;
            if (!c.final) return "";
            if (x.dom == dom_id) if (x.dom_idx) |di| {
                return c.pr("(({s}).hasBit({s}))", .{ st.code, di });
            };
            if (tyEql(x.ty, de)) {
                return c.pr("(({s}).has({s}))", .{ st.code, x.code });
            }
            const xc = try c.coerce(s.line, x, de);
            if (tyEql(xc.ty, de)) {
                return c.pr("(({s}).has({s}))", .{ st.code, xc.code });
            }
            if (x.ty.* == .any) {
                return switch (de.*) {
                    .boolean => c.pr("({s} == .boolean and ({s}).has({s}.boolean))", .{ x.code, st.code, x.code }),
                    .int => c.pr("({s} == .int and ({s}).has({s}.int))", .{ x.code, st.code, x.code }),
                    .str => c.pr("({s} == .str and ({s}).has({s}.str))", .{ x.code, st.code, x.code }),
                    else => "false",
                };
            }
            return "false";
        }
        if (st.ty.* == .any) {
            if (!c.final) return "";
            return c.pr("rt.member(rt.Val, try rt.asSet(c, {d}, {s}), {s})", .{ s.line, st.code, try c.boxVal(x) });
        }
        const et = try c.meet(s.line, x.ty, c.elemOf(st.ty));
        if (!c.final) return "";
        if (et.* == .any) {
            const st2 = try c.coerce(s.line, st, try c.mk(.{ .set = t_any }));
            return c.pr("rt.member(rt.Val, {s}, {s})", .{ st2.code, try c.boxVal(x) });
        }
        if (clash(c.elemOf(st.ty), et)) return c.fail(s.line, "type clash: {s} vs {s}", .{ try c.describe(x.ty), try c.describe(c.elemOf(st.ty)) });
        if (clash(x.ty, et)) {
            const x2 = try c.coerce(s.line, x, et);
            if (!clash(x2.ty, et)) return c.pr("rt.member({s}, {s}, {s})", .{ try c.zt(et), st.code, x2.code });
            if (et.* == .seq) switch (x.ty.*) {
                .tuple => |ts| {
                    const fits = for (ts) |e| {
                        if (clash(e, et.seq)) break false;
                    } else true;
                    if (fits) return c.pr("rt.member({s}, {s}, try rt.tupleSeq({s}, c.a, {s}))", .{ try c.zt(et), st.code, try c.zt(et.seq), x.code });
                },
                // a function is in a set of sequences when it is one
                .func => |f| if (!clash(f.v, et.seq)) {
                    const q = try c.fresh("q");
                    return c.pr("(if (rt.fnSeq({s}, {s})) |{s}| rt.member({s}, {s}, {s}) else false)", .{ try c.zt(et.seq), x.code, q, try c.zt(et), st.code, q });
                },
                else => {},
            };
            return c.fail(s.line, "type clash: {s} vs {s}", .{ try c.describe(x.ty), try c.describe(et) });
        }
        return c.pr("rt.member({s}, {s}, {s})", .{ try c.zt(et), st.code, x.code });
    }

    fn builtin(c: *Compiler, n: *Node, b: ast.Builtin, args: []*Node, env: Env, path: ?*const Path, expect: ?T) Err!Ex {
        switch (b) {
            .cardinality => {
                if (c.final and args[0].data == .set_filter) {
                    const sf = args[0].data.set_filter;
                    if (try c.tryBranchlessFilter(sf.set, sf.pred, env, path, null)) |fast| {
                        return .{ .code = try c.pr("({s}).card()", .{fast.code}), .ty = t_int };
                    }
                    var b_arr = [_]ast.Bind{.{ .names = &.{sf.name}, .set = sf.set }};
                    const o = try c.openBinds(&b_arr, env, path);
                    const pred = try c.boolEx(sf.pred, o.env, path);
                    const lbl = try c.fresh("b");
                    const cnt = try c.fresh("cnt");
                    return .{ .code = try c.pr("({s}: {{ var {s}: i64 = 0; {s}if ({s}) {s} += 1; {s}break :{s} {s}; }})", .{
                        lbl, cnt, o.open, pred, cnt, o.close, lbl, cnt,
                    }), .ty = t_int };
                }
                const s = try c.expr(args[0], env, path, null);
                if (s.ty.* == .bitset) return .{ .code = if (c.final) try c.pr("({s}).card()", .{s.code}) else "", .ty = t_int };
                if (s.ty.* == .any) return .{ .code = if (c.final) try c.pr("(try rt.valCard(c, {d}, {s}))", .{ n.line, s.code }) else "", .ty = t_int };
                if (s.ty.* != .set and s.ty.* != .unknown) return c.fail(n.line, "Cardinality of a {s}", .{try c.describe(s.ty)});
                return .{ .code = try c.pr("@as(i64, @intCast({s}.len))", .{s.code}), .ty = t_int };
            },
            .len => {
                if (try c.tryPackedBoundedSeqPtr(args[0], env, path)) |bp| {
                    return .{ .code = try c.pr("@as(i64, @intCast(({s}).len))", .{bp.ptr_code}), .ty = t_int };
                }
                var s = try c.expr(args[0], env, path, null);
                if (s.ty.* == .any) return .{ .code = if (c.final) try c.pr("(try rt.valLen(c, {d}, {s}))", .{ n.line, s.code }) else "", .ty = t_int };
                if (s.ty.* == .tuple) return .{ .code = try c.pr("@as(i64, {d})", .{s.ty.tuple.len}), .ty = t_int };
                if (s.ty.* == .func or s.ty.* == .dom_fn) s = try c.seqArg(n, args[0], env, path, null);
                if (s.ty.* != .seq and s.ty.* != .unknown) return c.fail(n.line, "Len of a {s}", .{try c.describe(s.ty)});
                return .{ .code = try c.pr("@as(i64, @intCast({s}.len))", .{s.code}), .ty = t_int };
            },
            .is_finite_set => {
                const arg = args[0];
                if (arg.data == .ident and arg.data.ident.ref == .builtin) switch (arg.data.ident.ref.builtin) {
                    .nat, .int, .string_set => return .{ .code = "false", .ty = t_bool },
                    else => {},
                };
                if (arg.data == .app and arg.data.app.ref == .builtin and arg.data.app.ref.builtin == .seq_set) {
                    const inner = try c.expr(arg.data.app.args[0], env, path, null);
                    if (inner.ty.* == .bitset) {
                        if (c.doms.items[inner.ty.bitset].wide) return .{ .code = if (c.final) try c.pr("(({s}).isEmpty())", .{inner.code}) else "", .ty = t_bool };
                        return .{ .code = if (c.final) try c.pr("(({s}).bits == 0)", .{inner.code}) else "", .ty = t_bool };
                    }
                    if (inner.ty.* == .any) return .{ .code = if (c.final) try c.pr("((try rt.asSet(c, {d}, {s})).len == 0)", .{ n.line, inner.code }) else "", .ty = t_bool };
                    if (inner.ty.* != .set and inner.ty.* != .unknown) return c.fail(n.line, "Seq of a {s}", .{try c.describe(inner.ty)});
                    return .{ .code = try c.pr("({s}.len == 0)", .{inner.code}), .ty = t_bool };
                }
                const s = try c.expr(arg, env, path, null);
                if (s.ty.* == .bitset) return .{ .code = "true", .ty = t_bool };
                if (s.ty.* == .any) return .{ .code = if (c.final) try c.pr("blk: {{ _ = try rt.asSet(c, {d}, {s}); break :blk true; }}", .{ n.line, s.code }) else "", .ty = t_bool };
                if (s.ty.* != .set and s.ty.* != .unknown) return c.fail(n.line, "IsFiniteSet of a {s}", .{try c.describe(s.ty)});
                return .{ .code = "true", .ty = t_bool };
            },
            .assert => {
                const cond = try c.boolEx(args[0], env, path);
                const msg = try c.expr(args[1], env, path, null);
                if (!c.final) return .{ .code = "", .ty = t_bool };
                return .{ .code = try c.pr("(try rt.assertCond(c, {d}, {s}, {s}, {s}, names))", .{ n.line, try c.zt(msg.ty), cond, msg.code }), .ty = t_bool };
            },
            .cdot => {
                if (c.init_mode or c.primed) return c.fail(n.line, "\\cdot outside an action", .{});
                const pth = path orelse return c.fail(n.line, "\\cdot outside an action", .{});
                const saved = .{ c.at, c.enabled_lbl, c.lab_on, c.in_fair };
                defer c.at, c.enabled_lbl, c.lab_on, c.in_fair = saved;
                const lbl = try c.fresh("b");
                c.at = null;
                c.enabled_lbl = null;
                c.lab_on = false;
                c.in_fair = 0;
                const k = try c.a.create(Cont);
                k.* = .{ .kind = .{ .cdot_test = .{ .b = args[1], .env = env, .outer_path = pth, .lbl = lbl } } };
                var pA = try c.freshPath();
                const code = try c.act(args[0], env, k, &pA);
                return .{ .code = try c.pr("({s}: {{ {s}break :{s} false; }})", .{ lbl, code, lbl }), .ty = t_bool };
            },
            .print, .print_t, .to_string, .tlc_get, .tlc_set, .random_element, .permutations, .sort_seq, .none_of, .unbounded, .tlz_recoverable, .tlz_within_leadsto, .tlz_within_eventually => return c.fail(n.line, "the TLC operator {s} is not supported by the compiler", .{@tagName(b)}),
            .concat => {
                const s1 = try c.seqArg(n, args[0], env, path, expect);
                const s2 = try c.seqArg(n, args[1], env, path, try c.joinOpt(n.line, s1.ty, expect));
                const et = try c.join(n.line, c.elemOf(s1.ty), c.elemOf(s2.ty));
                const st = try c.mk(.{ .seq = et });
                if (!c.final) return .{ .code = "", .ty = st };
                const s1c = try c.coerce(args[0].line, s1, st);
                const s2c = try c.coerce(args[1].line, s2, st);
                const en = try c.zt(et);
                return .{ .code = try c.pr("@as([]const {s}, try std.mem.concat(c.a, {s}, &.{{ @as([]const {s}, {s}), @as([]const {s}, {s}) }}))", .{ en, en, en, s1c.code, en, s2c.code }), .ty = st };
            },
            .append => {
                const sq = try c.seqArg(n, args[0], env, path, expect);
                const x = try c.expr(args[1], env, path, if (sq.ty.* == .seq) sq.ty.seq else null);
                const et = try c.join(n.line, c.elemOf(sq.ty), x.ty);
                const st = try c.mk(.{ .seq = et });
                if (!c.final) return .{ .code = "", .ty = st };
                const sqc = try c.coerce(args[0].line, sq, st);
                const xc = try c.coerce(args[1].line, x, et);
                const en = try c.zt(et);
                return .{ .code = try c.pr("(try rt.append({s}, c.a, @as([]const {s}, {s}), {s}))", .{ en, en, sqc.code, xc.code }), .ty = st };
            },
            .head, .tail => {
                if (b == .head) {
                    if (try c.tryPackedBoundedSeqPtr(args[0], env, path)) |bp| {
                        const lbl = try c.fresh("b");
                        const qn = try c.fresh("q");
                        return .{ .code = try c.pr("({s}: {{ const {s} = {s}; if ({s}.len == 0) return c.fail({d}, \"Head of <<>>\"); break :{s} rt.unpackVal({s}, {s}.items[0]); }})", .{
                            lbl, qn, bp.ptr_code, qn, n.line, lbl, try c.zt(bp.elem_ty), qn,
                        }), .ty = bp.elem_ty };
                    }
                }
                const sq = try c.seqArg(n, args[0], env, path, if (b == .tail) expect else null);
                const et = c.elemOf(sq.ty);
                const lbl = try c.fresh("b");
                const qn = try c.fresh("q");
                const what = if (b == .head) "Head" else "Tail";
                const res = if (b == .head) try c.pr("{s}[0]", .{qn}) else try c.pr("{s}[1..]", .{qn});
                return .{ .code = try c.pr("({s}: {{ const {s} = {s}; if ({s}.len == 0) return c.fail({d}, \"{s} of <<>>\"); break :{s} {s}; }})", .{
                    lbl, qn, sq.code, qn, n.line, what, lbl, res,
                }), .ty = if (b == .head) et else sq.ty };
            },
            .subseq => {
                const sq = try c.seqArg(n, args[0], env, path, expect);
                const lo = try c.intEx(args[1], env, path);
                const hi = try c.intEx(args[2], env, path);
                if (!c.final) return .{ .code = "", .ty = sq.ty };
                return .{ .code = try c.pr("(rt.subSeq({s}, {s}, {s}, {s}) orelse return c.fail({d}, \"SubSeq out of range\"))", .{ try c.zt(c.elemOf(sq.ty)), sq.code, lo, hi, n.line }), .ty = sq.ty };
            },
            .select_seq => {
                const sq = try c.seqArg(n, args[0], env, path, expect);
                const op = (try c.opBinding(n, args[1], env)).op;
                if (op.d.params.len != 1) return c.fail(n.line, "'{s}' takes {d} arguments", .{ op.d.name, op.d.params.len });
                const x = try c.fresh("x");
                const test_ = try c.applyOp(n, op.d, op.env, &.{.{ .code = x, .ty = c.elemOf(sq.ty) }}, path, t_bool);
                if (test_.ty.* != .boolean and test_.ty.* != .unknown) return c.fail(n.line, "SelectSeq: the test must give a Boolean", .{});
                if (!c.final) return .{ .code = "", .ty = sq.ty };
                const en = try c.zt(c.elemOf(sq.ty));
                const lbl = try c.fresh("b");
                const out = try c.fresh("o");
                return .{ .code = try c.pr("({s}: {{ var {s}: std.ArrayList({s}) = .empty; for ({s}) |{s}| {{ rt.touch({s}); if ({s}) try {s}.append(c.a, {s}); }} break :{s} @as([]const {s}, {s}.items); }})", .{
                    lbl, out, en, sq.code, x, x, test_.code, out, x, lbl, en, out,
                }), .ty = sq.ty };
            },
            .nat, .int, .string_set, .seq_set => return c.fail(n.line, "builtin not supported when compiling", .{}),
        }
    }

    // ------------------------------------------------------------ actions

    fn copyPath(c: *Compiler, p: *const Path) Err!Path {
        return .{
            .nx = try c.a.dupe(?[]const u8, p.nx),
            .same = try c.a.dupe(bool, p.same),
            .packed_nx = try c.a.dupe(bool, p.packed_nx),
        };
    }

    fn domIdxCode(c: *Compiler, line: u32, dom_id: u32, arg: *Node, env: Env, path: ?*const Path) Err!struct { code: []const u8, known: bool } {
        const d = c.doms.items[dom_id];
        var k = try c.expr(arg, env, path, d.elem);
        k = try c.coerce(arg.line, k, d.elem);
        if (k.dom == dom_id) if (k.dom_idx) |di| {
            return .{ .code = di, .known = true };
        };
        if (c.constValOf(arg)) |cv| if (c.domIdxOfVal(dom_id, cv)) |ci| {
            return .{ .code = try c.pr("{d}", .{ci}), .known = true };
        };
        if (d.elem == t_int) {
            return .{ .code = try c.pr("(rt.indexOf(i64, {s}, {s}) orelse return c.fail({d}, rt.domainMsg({s})))", .{
                try c.domSlice(dom_id), k.code, line, try c.domSlice(dom_id),
            }), .known = false };
        }
        return .{ .code = try c.pr("(rt.indexOf({s}, {s}, {s}) orelse return c.fail({d}, \"argument outside the function's domain\"))", .{
            try c.zt(d.elem), try c.domSlice(dom_id), k.code, line,
        }), .known = false };
    }

    fn unpackLeafExpr(c: *Compiler, vi: usize, leaf_ty: T, ptr_expr: []const u8, val_expr: []const u8) Err![]const u8 {
        if (leaf_ty.* == .seq) {
            return c.pr("(try rt.unpackBoundedSlice({s}, c.a, &({s})))", .{ try c.zt(leaf_ty.seq), ptr_expr });
        }
        if (c.varPackHasBoundedSeq(vi)) {
            return c.pr("(try rt.unpackValAlloc({s}, c.a, {s}))", .{ try c.zt(leaf_ty), val_expr });
        }
        return c.pr("rt.unpackVal({s}, {s})", .{ try c.zt(leaf_ty), val_expr });
    }

    /// Direct indexed read of a 1D or 2D packed `DomFn` state variable (`s.v[k]` or `s.v[k1][k2]`)
    /// without unpacking the entire array.
    fn tryPackedStateApply(c: *Compiler, n: *const Node, f_node: *Node, arg: *Node, env: Env, path: ?*const Path) Err!?Ex {
        // 1D: s.v[k]
        if (f_node.data == .ident and f_node.data.ident.ref == .variable) {
            const vi = f_node.data.ident.ref.variable;
            if (c.var_pack_zt[vi] == null or c.vty[vi].* != .dom_fn) return null;
            const ft = c.vty[vi].dom_fn;
            const idx = try c.domIdxCode(n.line, ft.dom, arg, env, path);
            const vname = c.p.var_names[vi];
            if (idx.known) {
                const elem_ref = try c.pr("s.@\"{s}\".vals[{s}]", .{ vname, idx.code });
                return .{ .code = try c.unpackLeafExpr(vi, ft.v, elem_ref, elem_ref), .ty = ft.v };
            }
            const lbl = try c.fresh("b");
            const iv = try c.fresh("i");
            const elem_ref = try c.pr("s.@\"{s}\".vals[{s}]", .{ vname, iv });
            const unp = try c.unpackLeafExpr(vi, ft.v, elem_ref, elem_ref);
            return .{ .code = try c.pr("({s}: {{ const {s}: usize = {s}; break :{s} {s}; }})", .{ lbl, iv, idx.code, lbl, unp }), .ty = ft.v };
        }
        // 2D: s.v[k1][k2]
        if (f_node.data == .apply and f_node.data.apply.args.len == 1 and
            f_node.data.apply.f.data == .ident and f_node.data.apply.f.data.ident.ref == .variable)
        {
            const vi = f_node.data.apply.f.data.ident.ref.variable;
            if (c.var_pack_zt[vi] == null or c.vty[vi].* != .dom_fn or c.vty[vi].dom_fn.v.* != .dom_fn) return null;
            const ft1 = c.vty[vi].dom_fn;
            const ft2 = ft1.v.dom_fn;
            const idx1 = try c.domIdxCode(f_node.line, ft1.dom, f_node.data.apply.args[0], env, path);
            const idx2 = try c.domIdxCode(n.line, ft2.dom, arg, env, path);
            const vname = c.p.var_names[vi];
            if (idx1.known and idx2.known) {
                const elem_ref = try c.pr("s.@\"{s}\".vals[{s}].vals[{s}]", .{ vname, idx1.code, idx2.code });
                return .{ .code = try c.unpackLeafExpr(vi, ft2.v, elem_ref, elem_ref), .ty = ft2.v };
            }
            const lbl = try c.fresh("b");
            const iv1 = try c.fresh("i");
            const iv2 = try c.fresh("i");
            const elem_ref = try c.pr("s.@\"{s}\".vals[{s}].vals[{s}]", .{ vname, iv1, iv2 });
            const unp = try c.unpackLeafExpr(vi, ft2.v, elem_ref, elem_ref);
            return .{ .code = try c.pr("({s}: {{ const {s}: usize = {s}; const {s}: usize = {s}; break :{s} {s}; }})", .{
                lbl, iv1, idx1.code, iv2, idx2.code, lbl, unp,
            }), .ty = ft2.v };
        }
        return null;
    }

    fn domIdxOptCode(c: *Compiler, dom_id: u32, arg: *Node, env: Env, path: ?*const Path) Err!struct { code: []const u8, opt: bool } {
        const d = c.doms.items[dom_id];
        var k = try c.expr(arg, env, path, d.elem);
        if (k.ty.* == .any) {
            const tag = switch (d.elem.*) {
                .str => "str",
                .int => "int",
                .boolean => "boolean",
                else => null,
            };
            if (tag) |tg| {
                const lbl = try c.fresh("b");
                const kv = try c.fresh("k");
                return .{
                    .code = try c.pr("({s}: {{ const {s}: rt.Val = {s}; break :{s} if ({s} == .{s}) rt.indexOf({s}, {s}, {s}.{s}) else null; }})", .{
                        lbl, kv, k.code, lbl, kv, tg, try c.zt(d.elem), try c.domSlice(dom_id), kv, tg,
                    }),
                    .opt = true,
                };
            }
        }
        k = try c.coerce(arg.line, k, d.elem);
        if (k.dom == dom_id) if (k.dom_idx) |di| {
            return .{ .code = di, .opt = false };
        };
        if (c.constValOf(arg)) |cv| if (c.domIdxOfVal(dom_id, cv)) |ci| {
            return .{ .code = try c.pr("{d}", .{ci}), .opt = false };
        };
        return .{ .code = try c.pr("rt.indexOf({s}, {s}, {s})", .{ try c.zt(d.elem), try c.domSlice(dom_id), k.code }), .opt = true };
    }

    /// Direct in-place packed `EXCEPT` for `v' = [v EXCEPT ![k] = ..., ![k1][k2] = ..., ![k1][k2].f = ...]`
    /// on packed `DomFn` variables — avoids unpacking and re-packing the entire array.
    fn tryPackedExceptAssign(c: *Compiler, vi: usize, exc: *const Node, env: Env, path: *const Path) Err!?[]const u8 {
        if (!c.final or c.init_mode or c.cur_nx != null) return null;
        if (c.var_pack_zt[vi] == null or c.vty[vi].* != .dom_fn) return null;
        if (exc.data != .except) return null;
        const ex = exc.data.except;
        if (ex.f.data != .ident or ex.f.data.ident.ref != .variable or ex.f.data.ident.ref.variable != vi) return null;
        const ft1 = c.vty[vi].dom_fn;
        // Validate every update clause fits our supported 1D / 2D / +non-variant-field patterns
        for (ex.updates) |u| {
            if (u.path.len == 0 or u.path.len > 3) return null;
            if (u.path[0] != .index or u.path[0].index.len != 1) return null;
            if (u.path.len == 1) {
                continue;
            } else if (u.path.len == 2) {
                if (u.path[1] == .index) {
                    if (u.path[1].index.len != 1 or ft1.v.* != .dom_fn) return null;
                } else {
                    if (ft1.v.* != .rec) return null;
                    const fid = u.path[1].field.id;
                    if (isVariant(ft1.v.rec) and !try c.packRecHasField(vi, c.name(fid))) return null;
                    const has = for (ft1.v.rec) |rf| {
                        if (rf.id == fid) break true;
                    } else false;
                    if (!has) return null;
                }
            } else {
                // len == 3: ![k1][k2].fld
                if (u.path[1] != .index or u.path[1].index.len != 1 or ft1.v.* != .dom_fn) return null;
                const ft2 = ft1.v.dom_fn;
                if (u.path[2] != .field or ft2.v.* != .rec) return null;
                const fid = u.path[2].field.id;
                if (isVariant(ft2.v.rec) and !try c.packRecHasField(vi, c.name(fid))) return null;
                const has = for (ft2.v.rec) |rf| {
                    if (rf.id == fid) break true;
                } else false;
                if (!has) return null;
            }
        }

        const lbl = try c.fresh("b");
        const pf = try c.fresh("pf");
        var out: std.ArrayList(u8) = .empty;
        try out.print(c.a, "({s}: {{ var {s} = s.@\"{s}\"; ", .{ lbl, pf, c.p.var_names[vi] });
        for (ex.updates) |u| {
            const cl = try c.fresh("c");
            const idx1 = try c.domIdxOptCode(ft1.dom, u.path[0].index[0], env, path);
            const has_idx2 = (u.path.len == 2 and u.path[1] == .index) or u.path.len == 3;
            const idx2_opt = if (has_idx2) try c.domIdxOptCode(ft1.v.dom_fn.dom, u.path[1].index[0], env, path) else null;
            const need_lbl = idx1.opt or (if (idx2_opt) |x2| x2.opt else false);
            const iv1 = try c.fresh("i");
            if (need_lbl) {
                try out.print(c.a, "{s}: {{ ", .{cl});
            } else {
                try out.appendSlice(c.a, "{ ");
            }
            if (idx1.opt) {
                try out.print(c.a, "const {s}: usize = {s} orelse break :{s}; ", .{ iv1, idx1.code, cl });
            } else {
                try out.print(c.a, "const {s}: usize = {s}; ", .{ iv1, idx1.code });
            }
            var target_expr: []const u8 = undefined;
            var leaf_ty: T = undefined;
            if (u.path.len == 1) {
                target_expr = try c.pr("{s}.vals[{s}]", .{ pf, iv1 });
                leaf_ty = ft1.v;
            } else if (u.path.len == 2 and u.path[1] == .index) {
                const ft2 = ft1.v.dom_fn;
                const idx2 = idx2_opt.?;
                const iv2 = try c.fresh("i");
                if (idx2.opt) {
                    try out.print(c.a, "const {s}: usize = {s} orelse break :{s}; ", .{ iv2, idx2.code, cl });
                } else {
                    try out.print(c.a, "const {s}: usize = {s}; ", .{ iv2, idx2.code });
                }
                target_expr = try c.pr("{s}.vals[{s}].vals[{s}]", .{ pf, iv1, iv2 });
                leaf_ty = ft2.v;
            } else if (u.path.len == 2 and u.path[1] == .field) {
                const fid = u.path[1].field.id;
                const fty = for (ft1.v.rec) |rf| {
                    if (rf.id == fid) break rf.ty;
                } else unreachable;
                target_expr = try c.pr("{s}.vals[{s}].@\"{s}\"", .{ pf, iv1, c.name(fid) });
                leaf_ty = fty;
            } else {
                const ft2 = ft1.v.dom_fn;
                const idx2 = idx2_opt.?;
                const iv2 = try c.fresh("i");
                if (idx2.opt) {
                    try out.print(c.a, "const {s}: usize = {s} orelse break :{s}; ", .{ iv2, idx2.code, cl });
                } else {
                    try out.print(c.a, "const {s}: usize = {s}; ", .{ iv2, idx2.code });
                }
                const fid = u.path[2].field.id;
                const fty = for (ft2.v.rec) |rf| {
                    if (rf.id == fid) break rf.ty;
                } else unreachable;
                target_expr = try c.pr("{s}.vals[{s}].vals[{s}].@\"{s}\"", .{ pf, iv1, iv2, c.name(fid) });
                leaf_ty = fty;
            }
            const old_at = c.at;
            c.at = .{ .code = try c.unpackLeafExpr(vi, leaf_ty, target_expr, target_expr), .ty = leaf_ty };
            defer c.at = old_at;
            // In-place Tail(@) and Append(@, elem) on packed BoundedSeq slots (zero heap allocation)
            if (leaf_ty.* == .seq and c.varPackHasBoundedSeq(vi) and u.val.data == .app and u.val.data.app.ref == .builtin) {
                const bi = u.val.data.app.ref.builtin;
                if (bi == .tail and u.val.data.app.args.len == 1 and u.val.data.app.args[0].data == .at) {
                    const q = try c.fresh("q");
                    try out.print(c.a, "const {s} = &({s}); if ({s}.len == 0) return c.fail({d}, \"Tail of <<>>\"); {s}.len -= 1; for (0..{s}.len) |_ti| {s}.items[_ti] = {s}.items[_ti + 1]; }} ", .{
                        q, target_expr, q, u.val.line, q, q, q, q,
                    });
                    continue;
                }
                if (bi == .append and u.val.data.app.args.len == 2 and u.val.data.app.args[0].data == .at) {
                    const q = try c.fresh("q");
                    var ev = try c.expr(u.val.data.app.args[1], env, path, leaf_ty.seq);
                    ev = try c.coerce(u.val.data.app.args[1].line, ev, leaf_ty.seq);
                    try out.print(c.a, "const {s} = &({s}); if ({s}.len >= {s}.items.len) return rt.outOfVar({d}); {s}.items[{s}.len] = try rt.inVar({d}, rt.packVal(@TypeOf({s}.items[0]), {s})); {s}.len += 1; }} ", .{
                        q, target_expr, q, q, vi, q, q, vi, q, ev.code, q,
                    });
                    continue;
                }
            }
            var nv = try c.expr(u.val, env, path, leaf_ty);
            nv = try c.coerce(u.val.line, nv, leaf_ty);
            try out.print(c.a, "{s} = try rt.inVar({d}, rt.packVal(@TypeOf({s}), {s})); }} ", .{ target_expr, vi, target_expr, nv.code });
        }
        try out.print(c.a, "break :{s} {s}; }})", .{ lbl, pf });
        return out.items;
    }

    fn assignedCount(path: *const Path) usize {
        var n: usize = 0;
        for (path.nx) |x| if (x != null) {
            n += 1;
        };
        return n;
    }

    fn deferNode(c: *Compiler, n: *Node, env: Env, rest: *const Cont, mark: usize) Err!*const Cont {
        const inserted = try c.a.create(Cont);
        inserted.* = .{ .kind = .{ .node = .{ .n = n, .env = env, .deferred_at = mark } }, .next = null };
        var head: ?*Cont = null;
        var prev: ?*Cont = null;
        var cur: ?*const Cont = rest;
        while (cur) |r| : (cur = r.next) {
            if (r.kind != .node) break;
            const copy = try c.a.create(Cont);
            copy.* = .{ .kind = r.kind, .next = null };
            if (prev) |pv| pv.next = copy else head = copy;
            prev = copy;
        }
        inserted.next = cur;
        if (prev) |pv| pv.next = inserted else head = inserted;
        return head.?;
    }

    fn canDefer(c: *Compiler, err: Err, rest: ?*const Cont, path: *const Path, deferred_at: usize) bool {
        return err == error.CompileFailed and c.unassigned and rest != null and rest.?.kind == .node and assignedCount(path) != deferred_at;
    }

    fn runDeferred(c: *Compiler, n: *Node, env: Env, rest: *const Cont, path: *Path) Err![]const u8 {
        c.unassigned = false;
        c.err_msg = "";
        return c.cont(try c.deferNode(n, env, rest, assignedCount(path)), path);
    }

    fn cont(c: *Compiler, rest: ?*const Cont, path: *Path) Err![]const u8 {
        if (rest) |r| switch (r.kind) {
            .node => |nd| return c.actWithDefer(nd.n, nd.env, r.next, path, nd.deferred_at),
            .cdot_b => |cb| {
                const saved_cur = c.cur_nx;
                c.cur_nx = path.nx;
                defer c.cur_nx = saved_cur;
                var pB = try c.copyPath(cb.outer_path);
                const k_done = try c.a.create(Cont);
                k_done.* = .{ .kind = .{ .cdot_done = .{ .outer_cur = cb.outer_cur, .outer_rest = cb.outer_rest } } };
                return c.act(cb.b, cb.env, k_done, &pB);
            },
            .cdot_done => |cd| {
                const saved_cur = c.cur_nx;
                c.cur_nx = cd.outer_cur;
                defer c.cur_nx = saved_cur;
                return c.cont(cd.outer_rest, path);
            },
            .cdot_test => |ct| {
                const saved_cur = c.cur_nx;
                c.cur_nx = path.nx;
                defer c.cur_nx = saved_cur;
                const cond = try c.boolEx(ct.b, ct.env, ct.outer_path);
                if (!c.final) return "";
                return c.pr("if ({s}) break :{s} true; ", .{ cond, ct.lbl });
            },
        };
        // (c.on is always TRUE: what follows must not be unreachable code)
        if (c.enabled_lbl) |l| return c.pr("if (c.on) break :{s} true; ", .{l});
        // a complete successor
        var s: std.ArrayList(u8) = .empty;
        try s.appendSlice(c.a, "try w.emit(.{ ");
        for (path.nx, 0..) |nx, i| {
            const code = nx orelse if (c.in_fair > 0)
                return c.fail(c.in_fair, "a fairness action that leaves '{s}' unassigned is not supported by the compiler yet", .{c.p.var_names[i]})
            else
                return c.pr("if (c.on) return c.fail(0, \"successor state does not assign variable '{s}'\"); ", .{c.p.var_names[i]});
            if (path.same[i]) {
                try s.print(c.a, ".@\"{s}\" = s.@\"{s}\", ", .{ c.p.var_names[i], c.p.var_names[i] });
            } else if (!path.packed_nx[i] and c.var_pack_zt[i] != null) {
                try s.print(c.a, ".@\"{s}\" = (try rt.inVar({d}, rt.packVal({s}, {s}))), ", .{ c.p.var_names[i], i, c.var_pack_zt[i].?, code });
            } else {
                try s.print(c.a, ".@\"{s}\" = {s}, ", .{ c.p.var_names[i], code });
            }
        }
        var mask_buf: std.ArrayList(u8) = .empty;
        if (path.same.len == 0) {
            try mask_buf.append(c.a, '0');
        } else {
            try mask_buf.appendSlice(c.a, "0b");
            var bi = path.same.len;
            while (bi > 0) {
                bi -= 1;
                try mask_buf.append(c.a, if (path.same[bi]) '1' else '0');
            }
        }
        if (c.lab_on and c.lab != 0) {
            for (c.labs_used.items) |l| {
                if (l == c.lab) break;
            } else try c.labs_used.append(c.a, c.lab);
        }
        try s.print(c.a, "}}, {s}, {d}); ", .{ mask_buf.items, if (c.lab_on) c.lab else 0 });
        return s.items;
    }

    fn assignTarget(c: *Compiler, l: *Node, env: Env, path: *const Path) ?u32 {
        if (l.data == .ident and l.data.ident.ref == .local) {
            // a parameter bound to x' (by name)
            const f = lookup(env, l.data.ident.ref.local);
            if (f.b != .op or f.b.op.d.name.ptr != by_name.ptr) return null;
            return c.assignTarget(f.b.op.d.body, f.b.op.env, path);
        }
        const id = switch (l.data) {
            .prime => |e| if (c.init_mode) return null else e,
            .ident => if (c.init_mode) l else return null,
            else => return null,
        };
        if (id.data != .ident) return null;
        return switch (id.data.ident.ref) {
            .variable => |i| if (path.nx[i] == null) i else null,
            else => null,
        };
    }

    fn guard(c: *Compiler, n: *Node, env: Env, rest: ?*const Cont, path: *Path, deferred_at: usize) Err![]const u8 {
        c.unassigned = false;
        const cond = c.boolEx(n, env, path) catch |e| {
            if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
            return e;
        };
        const body = try c.cont(rest, path);
        return c.pr("if ({s}) {{ {s}}} ", .{ cond, body });
    }

    fn flattenConj(a: std.mem.Allocator, n: *Node, out: *std.ArrayList(*Node)) Err!void {
        if (n.data == .conj) {
            for (n.data.conj) |ch| try flattenConj(a, ch, out);
        } else {
            try out.append(a, n);
        }
    }

    /// Lowers `\E r \in SUBSET S : ... /\ r \subseteq U /\ L \subseteq r /\ ...`
    /// over a 1-word (<= 64-element) BitSet/WideBitSet domain `S` into a branchless
    /// bitmask submask iteration `sub = (sub - 1) & (hi & ~lo)` instead of scanning
    /// all 2^|S| heap-allocated subsets.
    fn tryExistsSubmask(c: *Compiler, x: ast.Quant, env: Env, rest: ?*const Cont, path: *Path) Err!?[]const u8 {
        if (x.binds.len != 1 or x.binds[0].names.len != 1) return null;
        const set_n = unwrapHint(x.binds[0].set, 0);
        if (set_n.data != .unop or set_n.data.unop.op != .subset) return null;
        const sup_n = set_n.data.unop.e;
        const dom_id: u32 = blk: {
            for (c.doms.items, 0..) |dm, i| {
                if (dm.vals.len == 0 or dm.vals.len > 64) continue;
                if (dm.wide and dm.words() != 1) continue;
                if (!c.asBits(@intCast(i))) continue;
                if (c.domMatchesNode(@intCast(i), sup_n)) break :blk @intCast(i);
            }
            return null;
        };
        const dm = c.doms.items[dom_id];
        const bt = try c.mk(.{ .bitset = dom_id });
        const bs_t = try c.zt(bt);

        var cs: std.ArrayList(*Node) = .empty;
        try flattenConj(c.a, x.body, &cs);
        if (cs.items.len == 0) return null;

        var dummy = Frame{ .b = .{ .val = .{ .code = "undefined", .ty = bt } }, .next = env };
        var hi_parts: std.ArrayList([]const u8) = .empty;
        var lo_parts: std.ArrayList([]const u8) = .empty;
        var rem: std.ArrayList(*Node) = .empty;

        for (cs.items) |ch| {
            if (ch.data == .binop and ch.data.binop.op == .subseteq) {
                const b = ch.data.binop;
                if (isLocalZero(b.l) and E.closedIn(b.r, 0, 1)) {
                    const u_ex = c.expr(b.r, &dummy, path, bt) catch |e| {
                        if (e == error.CompileFailed) {
                            c.err_msg = "";
                            c.unassigned = false;
                            return null;
                        }
                        return e;
                    };
                    if (u_ex.ty.* == .bitset and u_ex.ty.bitset == dom_id) {
                        const bits_code = if (dm.wide)
                            try c.pr("({s}).words[0]", .{u_ex.code})
                        else
                            try c.pr("@as(u64, ({s}).bits)", .{u_ex.code});
                        try hi_parts.append(c.a, bits_code);
                        continue;
                    } else if (u_ex.ty.* == .set and !clash(u_ex.ty.set, dm.elem)) {
                        const bits_code = if (dm.wide)
                            try c.pr("({s}.fromSlice({s})).words[0]", .{ bs_t, u_ex.code })
                        else
                            try c.pr("@as(u64, ({s}.fromSlice({s})).bits)", .{ bs_t, u_ex.code });
                        try hi_parts.append(c.a, bits_code);
                        continue;
                    }
                } else if (isLocalZero(b.r) and E.closedIn(b.l, 0, 1)) {
                    const l_ex = c.expr(b.l, &dummy, path, bt) catch |e| {
                        if (e == error.CompileFailed) {
                            c.err_msg = "";
                            c.unassigned = false;
                            return null;
                        }
                        return e;
                    };
                    if (l_ex.ty.* == .bitset and l_ex.ty.bitset == dom_id) {
                        const bits_code = if (dm.wide)
                            try c.pr("({s}).words[0]", .{l_ex.code})
                        else
                            try c.pr("@as(u64, ({s}).bits)", .{l_ex.code});
                        try lo_parts.append(c.a, bits_code);
                        continue;
                    }
                }
            }
            try rem.append(c.a, ch);
        }
        if (hi_parts.items.len == 0 and lo_parts.items.len == 0) return null;

        const full_mask: u64 = if (dm.vals.len == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(dm.vals.len)) - 1;
        const hi_v = try c.fresh("hi");
        const lo_v = try c.fresh("lo");
        const diff_v = try c.fresh("df");
        const sub_v = try c.fresh("sb");
        const r_v = try c.fresh("r");

        var head: std.ArrayList(u8) = .empty;
        try head.print(c.a, "{{ var {s}: u64 = {d}; ", .{ hi_v, full_mask });
        for (hi_parts.items) |hp| try head.print(c.a, "{s} &= {s}; ", .{ hi_v, hp });
        try head.print(c.a, "var {s}: u64 = 0; ", .{lo_v});
        for (lo_parts.items) |lp| try head.print(c.a, "{s} |= {s}; ", .{ lo_v, lp });
        const ctor = if (dm.wide)
            try c.pr("{s}{{ .words = .{{ {s} | {s} }} }}", .{ bs_t, lo_v, sub_v })
        else
            try c.pr("{s}{{ .bits = @intCast({s} | {s}) }}", .{ bs_t, lo_v, sub_v });
        try head.print(c.a, "if (({s} & ~{s}) == 0) {{ const {s}: u64 = {s} & ~{s}; var {s}: u64 = {s}; while (true) {{ const {s}: {s} = {s}; rt.touch({s}); ", .{
            lo_v, hi_v, diff_v, hi_v, lo_v, sub_v, diff_v, r_v, bs_t, ctor, r_v,
        });

        const env2 = try c.push(env, .{ .val = .{ .code = r_v, .ty = bt } });
        var p2 = try c.copyPath(path);
        const body_code = if (rem.items.len == 0)
            try c.cont(rest, &p2)
        else blk: {
            var r_cont = rest;
            var i = rem.items.len;
            while (i > 1) {
                i -= 1;
                const k = try c.a.create(Cont);
                k.* = .{ .kind = .{ .node = .{ .n = rem.items[i], .env = env2 } }, .next = r_cont };
                r_cont = k;
            }
            break :blk try c.act(rem.items[0], env2, r_cont, &p2);
        };
        return try c.pr("{s}{{ {s}}} if ({s} == 0) break; {s} = ({s} - 1) & {s}; }} }} }} ", .{
            head.items, body_code, sub_v, sub_v, sub_v, diff_v,
        });
    }

    fn act(c: *Compiler, n: *Node, env: Env, rest: ?*const Cont, path: *Path) Err![]const u8 {
        return c.actWithDefer(n, env, rest, path, std.math.maxInt(usize));
    }

    fn actWithDefer(c: *Compiler, n: *Node, env: Env, rest: ?*const Cont, path: *Path, deferred_at: usize) Err![]const u8 {
        if (c.lab_on and !c.lab_fixed and !E.passesName(n)) {
            const saved = c.lab;
            if (saved == 0 and c.lab_branch) c.lab = E.lineLabel(n.line);
            c.lab_fixed = true;
            defer {
                c.lab_fixed = false;
                c.lab = saved;
            }
            return c.actWithDefer(n, env, rest, path, deferred_at);
        }
        switch (n.data) {
            .conj => |xs| {
                var r = rest;
                var i = xs.len;
                while (i > 1) {
                    i -= 1;
                    const k = try c.a.create(Cont);
                    k.* = .{ .kind = .{ .node = .{ .n = xs[i], .env = env } }, .next = r };
                    r = k;
                }
                return c.actWithDefer(xs[0], env, r, path, deferred_at);
            },
            .disj => |xs| {
                const saved = c.lab_branch;
                if (c.lab_on) c.lab_branch = true;
                defer c.lab_branch = saved;
                const split_top = c.final and !c.init_mode and c.in_fair == 0 and c.enabled_lbl == null and c.cur_nx == null and rest == null and env == null and xs.len > 1 and isEmptyPath(path);
                var s: std.ArrayList(u8) = .empty;
                for (xs) |x| {
                    var p2 = try c.copyPath(path);
                    const sub = try c.act(x, env, rest, &p2);
                    if (split_top and sub.len > 512) {
                        const fn_name = try c.fresh("act");
                        const noinl: []const u8 = if (sub.len > 1500) "noinline " else "";
                        try c.fn_decls.print(c.a, "{s}fn {s}(c: *rt.Ctx, s: *const State, w: anytype) anyerror!void {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(w);\n    {s}\n}}\n\n", .{ noinl, fn_name, sub });
                        try s.print(c.a, "try {s}(c, s, w); ", .{fn_name});
                    } else {
                        try s.print(c.a, "{{ {s}}} ", .{sub});
                    }
                }
                return s.items;
            },
            .exists => |x| {
                const saved = c.lab_branch;
                if (c.lab_on) c.lab_branch = true;
                defer c.lab_branch = saved;
                if (c.final) {
                    if (try c.tryExistsSubmask(x, env, rest, path)) |fast| return fast;
                    if (x.binds.len == 1 and x.binds[0].names.len == 1 and x.binds[0].pattern == null) {
                        const s_ex = c.expr(x.binds[0].set, env, path, null) catch |e| switch (e) {
                            error.CompileFailed => blk: {
                                c.err_msg = "";
                                c.unassigned = false;
                                break :blk null;
                            },
                            else => return e,
                        };
                        if (s_ex) |se| if (se.ty.* == .bitset) {
                            const dom_id = se.ty.bitset;
                            if (try c.peelBitSetConstPreds(dom_id, x.body)) |peeled| {
                                const masked = try c.pr("(({s}).cap({s}))", .{ se.code, peeled.mask_lit });
                                const o = try c.openBitSetCode(dom_id, masked, env);
                                var p2 = try c.copyPath(path);
                                const body_code = if (peeled.rem.len == 0)
                                    try c.cont(rest, &p2)
                                else blk: {
                                    var r_cont = rest;
                                    var ri = peeled.rem.len;
                                    while (ri > 1) {
                                        ri -= 1;
                                        const k = try c.a.create(Cont);
                                        k.* = .{ .kind = .{ .node = .{ .n = peeled.rem[ri], .env = o.env } }, .next = r_cont };
                                        r_cont = k;
                                    }
                                    break :blk try c.act(peeled.rem[0], o.env, r_cont, &p2);
                                };
                                return c.pr("{s}{s}{s}", .{ o.open, body_code, o.close });
                            }
                        };
                    }
                }
                c.unassigned = false;
                const o = c.openBinds(x.binds, env, path) catch |e| {
                    if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                    return e;
                };
                var p2 = try c.copyPath(path);
                return c.pr("{s}{s}{s}", .{ o.open, try c.act(x.body, o.env, rest, &p2), o.close });
            },
            .if_ => |x| {
                c.unassigned = false;
                const cond = c.boolEx(x.c, env, path) catch |e| {
                    if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                    return e;
                };
                var p1 = try c.copyPath(path);
                var p2 = try c.copyPath(path);
                return c.pr("if ({s}) {{ {s}}} else {{ {s}}} ", .{ cond, try c.act(x.t, env, rest, &p1), try c.act(x.e, env, rest, &p2) });
            },
            .case_ => |x| {
                var s: std.ArrayList(u8) = .empty;
                for (x.arms) |arm| {
                    c.unassigned = false;
                    const cond = c.boolEx(arm.cond, env, path) catch |e| {
                        if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                        return e;
                    };
                    var p2 = try c.copyPath(path);
                    try s.print(c.a, "if ({s}) {{ {s}}} else ", .{ cond, try c.act(arm.val, env, rest, &p2) });
                }
                if (x.other) |o| {
                    var p2 = try c.copyPath(path);
                    try s.print(c.a, "{{ {s}}} ", .{try c.act(o, env, rest, &p2)});
                } else try s.print(c.a, "{{ if (c.on) return c.fail({d}, \"no CASE arm applies\"); }} ", .{n.line});
                return s.items;
            },
            .let => |x| {
                var decls: std.ArrayList(u8) = .empty;
                const e2 = try c.letEnvMemo(x.defs, x.body, env, path, &decls);
                const body = try c.actWithDefer(x.body, e2, rest, path, deferred_at);
                if (decls.items.len == 0 or !c.final) return body;
                return c.pr("{{ {s}{s}}} ", .{ decls.items, body });
            },
            .ident, .app => {
                const ref, const args: []*Node = switch (n.data) {
                    .ident => |x| .{ x.ref, &.{} },
                    .app => |x| .{ x.ref, x.args },
                    else => unreachable,
                };
                if (ref == .builtin and ref.builtin == .cdot) {
                    if (args.len != 2) return c.fail(n.line, "'\\cdot' takes 2 arguments", .{});
                    if (c.init_mode) return c.fail(n.line, "\\cdot outside an action", .{});
                    const saved_path = try c.a.create(Path);
                    saved_path.* = try c.copyPath(path);
                    const k_b = try c.a.create(Cont);
                    k_b.* = .{ .kind = .{ .cdot_b = .{ .b = args[1], .env = env, .outer_path = saved_path, .outer_cur = c.cur_nx, .outer_rest = rest } } };
                    var pA = try c.freshPath();
                    return c.act(args[0], env, k_b, &pA);
                }
                const target: ?struct { d: *ast.Def, env: Env } = switch (ref) {
                    .op => |d| .{ .d = d, .env = null },
                    .local => |i| blk: {
                        const f = lookup(env, i);
                        break :blk if (f.b == .op) .{ .d = f.b.op.d, .env = f.b.op.env } else null;
                    },
                    else => null,
                };
                if (target) |t| if (t.d.fn_binds == null) {
                    if (args.len != t.d.params.len) return c.fail(n.line, "'{s}' takes {d} arguments", .{ t.d.name, t.d.params.len });
                    if (c.depth > 64) return c.fail(n.line, "action '{s}' is recursive", .{t.d.name});
                    c.depth += 1;
                    defer c.depth -= 1;
                    const saved_lab = c.lab;
                    defer c.lab = saved_lab;
                    if (c.lab_on and !c.lab_fixed and t.d != c.lab_root) c.lab = E.defLabel(t.d);
                    var decls: std.ArrayList(u8) = .empty;
                    var e = t.env;
                    for (args, 0..) |arg, i| {
                        c.unassigned = false;
                        const b = c.argBinding(n, t.d, i, arg, env, path, true, &decls) catch |err| {
                            if (c.canDefer(err, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                            return err;
                        };
                        e = try c.push(e, b);
                    }
                    return c.pr("{{ {s}{s}}} ", .{ decls.items, try c.actWithDefer(t.d.body, e, rest, path, deferred_at) });
                };
                return c.guard(n, env, rest, path, deferred_at);
            },
            .binop => |x| {
                // P => Q in an action is IF P THEN Q ELSE TRUE (Q may branch), as TLC
                if (x.op == .implies) {
                    c.unassigned = false;
                    const cond = c.boolEx(x.l, env, path) catch |e| {
                        if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                        return e;
                    };
                    var p1 = try c.copyPath(path);
                    var p2 = try c.copyPath(path);
                    return c.pr("if ({s}) {{ {s}}} else {{ {s}}} ", .{ cond, try c.act(x.r, env, rest, &p1), try c.cont(rest, &p2) });
                }
                if (x.op == .eq or x.op == .in) if (c.assignTarget(x.l, env, path)) |i| {
                    if (x.op == .eq) {
                        c.unassigned = false;
                        if (c.final) if (c.tryPackedExceptAssign(i, x.r, env, path) catch |e| {
                            if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                            return e;
                        }) |pcode| {
                            const nm = try c.fresh("n");
                            var p2 = try c.copyPath(path);
                            p2.nx[i] = nm;
                            p2.same[i] = false;
                            p2.packed_nx[i] = true;
                            const body = try c.cont(rest, &p2);
                            return c.pr("{{ const {s}: {s} = {s}; rt.touch({s}); {s}}} ", .{ nm, c.var_pack_zt[i].?, pcode, nm, body });
                        };
                        var v = c.expr(x.r, env, path, c.vty[i]) catch |e| {
                            if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                            return e;
                        };
                        try c.setVar(n.line, i, v.ty);
                        const nm = try c.fresh("n");
                        var p2 = try c.copyPath(path);
                        p2.nx[i] = nm;
                        p2.same[i] = false;
                        p2.packed_nx[i] = false;
                        const body = try c.cont(rest, &p2);
                        if (!c.final) return "";
                        v = try c.coerce(n.line, v, c.vty[i]);
                        return c.pr("{{ const {s}: {s} = {s}; rt.touch({s}); {s}}} ", .{ nm, try c.zt(c.vty[i]), v.code, nm, body });
                    } else {
                        c.unassigned = false;
                        var sv = c.expr(x.r, env, path, try c.mk(.{ .set = c.vty[i] })) catch |e| {
                            if (c.canDefer(e, rest, path, deferred_at)) return c.runDeferred(n, env, rest.?, path);
                            return e;
                        };
                        try c.setVar(n.line, i, c.elemOf(sv.ty));
                        const nm = try c.fresh("n");
                        var p2 = try c.copyPath(path);
                        p2.nx[i] = nm;
                        p2.same[i] = false;
                        p2.packed_nx[i] = false;
                        const body = try c.cont(rest, &p2);
                        if (!c.final) return "";
                        if (sv.ty.* == .bitset) {
                            const dom_id = sv.ty.bitset;
                            const dm = c.doms.items[dom_id];
                            const dom_sl = try c.domSlice(dom_id);
                            const m = try c.fresh("m");
                            const xi = try c.fresh("xi");
                            const elem_ex = try c.coerce(x.r.line, .{ .code = try c.pr("{s}[{s}]", .{ dom_sl, xi }), .ty = dm.elem }, c.vty[i]);
                            if (dm.wide) {
                                const wi = try c.fresh("wi");
                                const sn = try c.fresh("s");
                                return c.pr("{{ const {s} = {s}; inline for (0..{d}) |{s}| {{ var {s}: u64 = {s}.words[{s}]; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = {s} * 64 + @ctz({s}); const {s}: {s} = {s}; rt.touch({s}); {s}}} }} }} ", .{
                                    sn, sv.code, dm.words(), wi, m, sn, wi, m, m, m, xi, wi, m, nm, try c.zt(c.vty[i]), elem_ex.code, nm, body,
                                });
                            }
                            return c.pr("{{ var {s}: u64 = ({s}).bits; while ({s} != 0) : ({s} &= {s} - 1) {{ const {s}: usize = @ctz({s}); const {s}: {s} = {s}; rt.touch({s}); {s}}} }} ", .{
                                m, sv.code, m, m, m, xi, m, nm, try c.zt(c.vty[i]), elem_ex.code, nm, body,
                            });
                        }
                        if (sv.ty.* == .any) {
                            sv = .{ .code = try c.pr("(try rt.asSet(c, {d}, {s}))", .{ x.r.line, sv.code }), .ty = try c.mk(.{ .set = t_any }) };
                        }
                        sv = try c.coerce(x.r.line, sv, try c.mk(.{ .set = c.vty[i] }));
                        return c.pr("for (@as([]const {s}, {s})) |{s}| {{ rt.touch({s}); {s}}} ", .{ try c.zt(c.vty[i]), sv.code, nm, nm, body });
                    }
                };
                return c.guard(n, env, rest, path, deferred_at);
            },
            .unop => |x| {
                if (x.op == .unchanged and !c.init_mode) {
                    var l: std.ArrayList(u32) = .empty;
                    E.unchangedVars(c.a, x.e, &l) catch return c.fail(n.line, "UNCHANGED of a non-variable", .{});
                    var p2 = try c.copyPath(path);
                    var conds: std.ArrayList(u8) = .empty;
                    for (l.items) |i| {
                        if (p2.nx[i]) |nx| {
                            if (c.final) {
                                if (p2.packed_nx[i] and c.cur_nx == null) {
                                    try conds.print(c.a, "{s}rt.eql({s}, {s}, s.@\"{s}\")", .{ if (conds.items.len > 0) " and " else "", c.var_pack_zt[i].?, nx, c.p.var_names[i] });
                                } else {
                                    const cur = try c.readCurVar(n, i);
                                    const lhs = if (p2.packed_nx[i])
                                        try c.pr("(try rt.unpackValAlloc({s}, c.a, {s}))", .{ try c.zt(c.vty[i]), nx })
                                    else
                                        nx;
                                    try conds.print(c.a, "{s}rt.eql({s}, {s}, {s})", .{ if (conds.items.len > 0) " and " else "", try c.zt(c.vty[i]), lhs, cur });
                                }
                            }
                        } else {
                            p2.nx[i] = try c.readCurVar(n, i);
                            p2.same[i] = c.cur_nx == null;
                            p2.packed_nx[i] = false;
                        }
                    }
                    const body = try c.cont(rest, &p2);
                    if (conds.items.len == 0) return body;
                    return c.pr("if ({s}) {{ {s}}} ", .{ conds.items, body });
                }
                return c.guard(n, env, rest, path, deferred_at);
            },
            .action_sq => |x| {
                var p1 = try c.copyPath(path);
                var p2 = try c.copyPath(path);
                const c1 = try c.act(x.a, env, rest, &p1);
                const u = try c.a.create(Node);
                u.* = .{ .line = n.line, .data = .{ .unop = .{ .op = .unchanged, .e = x.sub } } };
                const c2 = try c.act(u, env, rest, &p2);
                return c.pr("{{ {s}}} {{ {s}}} ", .{ c1, c2 });
            },
            .action_angle => |x| {
                const pn = try c.a.create(Node);
                pn.* = .{ .line = n.line, .data = .{ .prime = x.sub } };
                const neq_n = try c.a.create(Node);
                neq_n.* = .{ .line = n.line, .data = .{ .binop = .{ .op = .neq, .l = pn, .r = x.sub } } };
                const k = Cont{ .kind = .{ .node = .{ .n = neq_n, .env = env } }, .next = rest };
                return c.act(x.a, env, &k, path);
            },
            else => return c.guard(n, env, rest, path, deferred_at),
        }
    }

    // ------------------------------------------------------------ program

    fn freshPath(c: *Compiler) Err!Path {
        const n = c.p.var_names.len;
        const p = Path{
            .nx = try c.a.alloc(?[]const u8, n),
            .same = try c.a.alloc(bool, n),
            .packed_nx = try c.a.alloc(bool, n),
        };
        @memset(p.nx, null);
        @memset(p.same, false);
        @memset(p.packed_nx, false);
        return p;
    }

    const Parts = struct {
        init: []const u8,
        next: []const u8,
        invs: []const []const u8,
        acs: []const []const u8,
        /// liveness: the state predicates, the fairness actions (statements that
        /// call w.emit) and, for those whose subscript is not every variable,
        /// the Boolean "the subscript changed" over (s, t)
        preds: []const []const u8 = &.{},
        fair: []const []const u8 = &.{},
        subs: []const []const u8 = &.{},
        fair_fallback: []const bool = &.{},
        /// [][A]_v properties: the Boolean [A]_v over (s, t)
        acts: []const []const u8 = &.{},
        /// action atoms for tableau properties / WF-SF inside properties: Boolean over (s, t)
        atoms: []const []const u8 = &.{},
        /// the cfg's VIEW, over s
        view: ?Ex = null,
        /// Per-mutant compiled Next bodies (single-binary `tlz audit --mutate`)
        mutant_nexts: []const []const u8 = &.{},
        /// #54 (-por): compiled per-action bodies for top-level Next disjuncts
        por_acts: []const []const u8 = &.{},
    };

    /// An interpreter environment (values bound by \A over constant sets) as
    /// the compiler's, with each value as a literal.
    fn liveEnv(c: *Compiler, e: E.Env) Err!Env {
        const f = e orelse return null;
        const rest = try c.liveEnv(f.next);
        switch (f.b) {
            .val => |v| {
                const x = (try c.constEx(v, null)) orelse return c.fail(0, "a value bound in a temporal formula has no inferable type", .{});
                return c.push(rest, .{ .val = x });
            },
            .op, .expr => return c.fail(0, "an operator bound in a temporal formula is not supported when compiling", .{}),
        }
    }

    /// Every variable's next value read from t: an action as a Boolean over (s, t).
    fn stepPath(c: *Compiler) Err!Path {
        const pth = try c.freshPath();
        for (pth.nx, 0..) |*nx, vi| nx.* = try c.readVarExpr("t", vi);
        return pth;
    }

    /// The Boolean "v' # v" over (s, t) for the subscript of a fairness action.
    fn subChanged(c: *Compiler, sub: *Node, env: Env) Err![]const u8 {
        var l: std.ArrayList(u32) = .empty;
        if (E.unchangedVars(c.a, sub, &l)) |_| {
            if (l.items.len == 0) return "false";
            var s: std.ArrayList(u8) = .empty;
            for (l.items, 0..) |i, k| {
                if (k > 0) try s.appendSlice(c.a, " or ");
                try s.print(c.a, "!rt.eql({s}, s.@\"{s}\", t.@\"{s}\")", .{ try c.varFieldZt(i), c.p.var_names[i], c.p.var_names[i] });
            }
            return s.items;
        } else |_| {}
        const pn = try c.a.create(Node);
        pn.* = .{ .line = sub.line, .data = .{ .prime = sub } };
        const nn = try c.a.create(Node);
        nn.* = .{ .line = sub.line, .data = .{ .binop = .{ .op = .neq, .l = sub, .r = pn } } };
        var pth = try c.stepPath();
        return (try c.expr(nn, env, &pth, t_bool)).code;
    }

    fn genLive(c: *Compiler, lv: *const L.Live, out: *Parts) Err!void {
        const acts = try c.a.alloc([]const u8, lv.acts.len);
        for (lv.acts, acts) |ap, *code| {
            const env = try c.liveEnv(ap.env);
            var pth = try c.stepPath();
            const holds = try c.boolEx(ap.a, env, &pth);
            code.* = try c.pr("!({s}) or ({s})", .{ if (ap.all_vars) "!same" else try c.subChanged(ap.sub, env), holds });
        }
        out.acts = acts;
        const preds = try c.a.alloc([]const u8, lv.preds.len);
        for (lv.preds, preds) |pd, *code| {
            const e = try c.expr(pd.node, try c.liveEnv(pd.env), null, t_bool);
            if (e.ty.* == .any) {
                code.* = if (c.final) try c.pr("(try rt.asBool(c, {d}, {s}))", .{ pd.node.line, e.code }) else "";
                continue;
            }
            if (e.ty.* != .boolean and e.ty.* != .unknown) return c.fail(pd.node.line, "a temporal formula's state predicate is not a Boolean", .{});
            code.* = e.code;
        }
        const fair = try c.a.alloc([]const u8, lv.fair.len);
        const subs = try c.a.alloc([]const u8, lv.fair.len);
        const fbs = try c.a.alloc(bool, lv.fair.len);
        for (lv.fair, fair, subs, fbs) |f, *code, *sub, *fb| {
            const env = try c.liveEnv(f.env);
            var pth = try c.freshPath();
            c.in_fair = @max(f.a.line, 1);
            defer c.in_fair = 0;
            const saved_msg = c.err_msg;
            const saved_line = c.err_line;
            if (c.act(f.a, env, null, &pth)) |act_code| {
                code.* = act_code;
                sub.* = if (f.all_vars) "" else try c.subChanged(f.sub, env);
                fb.* = false;
            } else |er| {
                if (er != error.CompileFailed or f.cond or f.step_atom == null) return er;
                c.err_msg = saved_msg;
                c.err_line = saved_line;
                code.* = "";
                sub.* = "";
                fb.* = true;
            }
        }
        const atoms = try c.a.alloc([]const u8, lv.atoms.len);
        for (lv.atoms, atoms) |at, *code| {
            const env = try c.liveEnv(at.env);
            var pth = try c.stepPath();
            const holds = try c.boolEx(at.a, env, &pth);
            code.* = switch (at.kind) {
                .plain => holds,
                .angle => try c.pr("({s}) and ({s})", .{ holds, try c.subChanged(at.sub.?, env) }),
                .square => try c.pr("!({s}) or ({s})", .{ try c.subChanged(at.sub.?, env), holds }),
            };
        }
        out.preds = preds;
        out.fair = fair;
        out.subs = subs;
        out.fair_fallback = fbs;
        out.atoms = atoms;
    }

    fn genAll(c: *Compiler) Err!Parts {
        c.uniq = 0;
        c.labs_used.clearRetainingCapacity();
        c.recfns.clearRetainingCapacity();
        c.round += 1;
        c.fn_decls.clearRetainingCapacity();
        c.out_ops.clearRetainingCapacity();
        c.init_mode = true;
        var p0 = try c.freshPath();
        const init = try c.act(c.p.init, null, null, &p0);
        c.init_mode = false;
        var p1 = try c.freshPath();
        c.lab_on = true;
        c.lab = 0;
        c.lab_branch = false;
        c.lab_fixed = false;
        c.lab_root = E.coverageRoot(c.p);
        const next = c.act(c.p.next, null, null, &p1) catch |e| {
            c.lab_on = false;
            return e;
        };
        c.lab_on = false;
        const invs = try c.a.alloc([]const u8, c.cands.items.len);
        // Check cfg invariants/constraints first (strict), then optional candidates.
        for (c.cands.items, invs, 0..) |cd, *code, i| {
            if (cd.excluded or !cd.in_cfg) continue;
            c.cur_cand = i;
            const e = try c.expr(cd.node, null, null, t_bool);
            if (e.ty.* == .any) {
                code.* = if (c.final) try c.pr("(try rt.asBool(c, {d}, {s}))", .{ cd.node.line, e.code }) else "";
                continue;
            }
            if (e.ty.* != .boolean and e.ty.* != .unknown) return c.fail(cd.node.line, "invariant {s} is not a Boolean", .{cd.name});
            code.* = e.code;
        }
        // Optional (non-cfg) candidates are compiled only after inference stabilizes
        // so non-boolean helpers never cause O(K^2) restarts or hit the iter cap.
        if (c.final) {
            for (c.cands.items, invs, 0..) |*cd, *code, i| {
                if (cd.excluded or cd.in_cfg) continue;
                c.cur_cand = i;
                const saved_restart = c.restart;
                const e = c.expr(cd.node, null, null, t_bool) catch |err| {
                    if (err == error.CompileFailed) {
                        cd.excluded = true;
                        c.restart = saved_restart;
                        continue;
                    }
                    return err;
                };
                if (e.ty.* != .boolean or c.restart) {
                    cd.excluded = true;
                    c.restart = saved_restart;
                    continue;
                }
                code.* = e.code;
            }
        }
        c.cur_cand = null;
        // action constraints: x' is t.x, x is s.x
        const acs = try c.a.alloc([]const u8, c.acands.items.len);
        for (c.acands.items, acs) |cd, *code| {
            var pth = try c.stepPath();
            const e = try c.expr(cd.node, null, &pth, t_bool);
            if (e.ty.* == .any) {
                code.* = if (c.final) try c.pr("(try rt.asBool(c, {d}, {s}))", .{ cd.node.line, e.code }) else "";
                continue;
            }
            if (e.ty.* != .boolean and e.ty.* != .unknown) return c.fail(cd.node.line, "action constraint {s} is not a Boolean", .{cd.name});
            code.* = e.code;
        }
        var parts = Parts{ .init = init, .next = next, .invs = invs, .acs = acs };
        if (c.final) if (c.p.por) |pp| {
            const pacts = try c.a.alloc([]const u8, pp.actions.len);
            for (pp.actions, pacts) |anode, *code| {
                var pa = try c.freshPath();
                c.lab_on = true;
                c.lab = 0;
                c.lab_branch = false;
                c.lab_fixed = false;
                c.lab_root = E.coverageRoot(c.p);
                code.* = c.act(anode, null, null, &pa) catch |e| {
                    c.lab_on = false;
                    return e;
                };
                c.lab_on = false;
            }
            parts.por_acts = pacts;
        };
        if (c.final and c.mutants.len > 0) {
            const mnexts = try c.a.alloc([]const u8, c.mutants.len);
            for (c.mutants, mnexts) |mnode, *code| {
                var pm = try c.freshPath();
                c.lab_on = true;
                c.lab = 0;
                c.lab_branch = false;
                c.lab_fixed = false;
                c.lab_root = E.coverageRoot(c.p);
                code.* = c.act(mnode, null, null, &pm) catch |e| blk: {
                    c.lab_on = false;
                    if (e == error.CompileFailed) break :blk "return error.EvalFailed;";
                    return e;
                };
                c.lab_on = false;
            }
            parts.mutant_nexts = mnexts;
        }
        if (c.p.view) |vn| {
            parts.view = try c.expr(vn, null, null, null);
            if (c.final and !known(parts.view.?.ty)) return c.fail(vn.line, "cannot infer the type of the VIEW", .{});
        }
        if (c.live) |lv| try c.genLive(lv, &parts);
        return parts;
    }
};

/// TRUE when n (and what it calls) has no prime or temporal operator.
pub fn statePred(n: *const Node, seen: *std.AutoHashMapUnmanaged(*const ast.Def, void), a: std.mem.Allocator) bool {
    switch (n.data) {
        .prime, .action_sq, .action_angle, .fairness => return false,
        .unop => |u| return switch (u.op) {
            .box, .diamond, .enabled, .unchanged => false,
            else => statePred(u.e, seen, a),
        },
        .binop => |b| return b.op != .leadsto and statePred(b.l, seen, a) and statePred(b.r, seen, a),
        .ident => |x| return refOk(x.ref, seen, a),
        .app => |x| {
            if (!refOk(x.ref, seen, a)) return false;
            for (x.args) |e| if (!statePred(e, seen, a)) return false;
            return true;
        },
        .conj, .disj, .set_enum, .tuple, .product => |xs| {
            for (xs) |e| if (!statePred(e, seen, a)) return false;
            return true;
        },
        .if_ => |x| return statePred(x.c, seen, a) and statePred(x.t, seen, a) and statePred(x.e, seen, a),
        .case_ => |x| {
            for (x.arms) |arm| if (!statePred(arm.cond, seen, a) or !statePred(arm.val, seen, a)) return false;
            return if (x.other) |o| statePred(o, seen, a) else true;
        },
        .let => |x| {
            for (x.defs) |d| if (!statePred(d.body, seen, a)) return false;
            return statePred(x.body, seen, a);
        },
        .exists, .forall => |x| {
            for (x.binds) |b| if (!statePred(b.set, seen, a)) return false;
            return statePred(x.body, seen, a);
        },
        .choose => |x| return statePred(x.set, seen, a) and statePred(x.body, seen, a),
        .set_filter => |x| return statePred(x.set, seen, a) and statePred(x.pred, seen, a),
        .set_map => |x| {
            for (x.binds) |b| if (!statePred(b.set, seen, a)) return false;
            return statePred(x.e, seen, a);
        },
        .record, .record_set => |fs| {
            for (fs) |f| if (!statePred(f.e, seen, a)) return false;
            return true;
        },
        .func => |x| {
            for (x.binds) |b| if (!statePred(b.set, seen, a)) return false;
            return statePred(x.body, seen, a);
        },
        .func_set => |x| return statePred(x.dom, seen, a) and statePred(x.rng, seen, a),
        .apply => |x| {
            if (!statePred(x.f, seen, a)) return false;
            for (x.args) |e| if (!statePred(e, seen, a)) return false;
            return true;
        },
        .dot => |x| return statePred(x.e, seen, a),
        .except => |x| {
            if (!statePred(x.f, seen, a)) return false;
            for (x.updates) |u| if (!statePred(u.val, seen, a)) return false;
            return true;
        },
        else => return true,
    }
}

fn refOk(r: ast.Ref, seen: *std.AutoHashMapUnmanaged(*const ast.Def, void), a: std.mem.Allocator) bool {
    if (r != .op) return true;
    const d = r.op;
    if (seen.contains(d)) return true;
    seen.put(a, d, {}) catch return false;
    if (d.fn_binds) |bs| for (bs) |b| if (!statePred(b.set, seen, a)) return false;
    return statePred(d.body, seen, a);
}

/// Candidates: the cfg's invariants, and every zero-arity definition that
/// reads the state and is a state predicate.
fn findCands(c: *Compiler) Err!void {
    for (c.p.m.defs) |d| {
        if (d.params.len != 0 or d.fn_binds != null) continue;
        const in_cfg = for (c.p.invariant_names) |nm| {
            if (std.mem.eql(u8, nm, d.name)) break true;
        } else for (c.p.constraint_names) |nm| {
            if (std.mem.eql(u8, nm, d.name)) break true;
        } else false;
        if (!in_cfg) {
            if (!E.readsState(d.body)) continue;
            var seen: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
            if (!statePred(d.body, &seen, c.a)) continue;
        }
        // a definition may appear twice (later wins, as findDef)
        if (c.p.m.findDef(d.name) != d) continue;
        const n = try c.a.create(Node);
        n.* = .{ .line = d.line, .data = .{ .ident = .{ .name = d.name, .ref = .{ .op = d } } } };
        try c.cands.append(c.a, .{ .name = d.name, .node = n, .in_cfg = in_cfg });
    }
    for (c.p.invariant_names) |nm| {
        const found = for (c.cands.items) |cd| {
            if (std.mem.eql(u8, cd.name, nm)) break true;
        } else false;
        if (!found) return c.fail(0, "invariant {s} is not a definition", .{nm});
    }
    for (c.p.constraint_names) |nm| {
        const found = for (c.cands.items) |cd| {
            if (std.mem.eql(u8, cd.name, nm)) break true;
        } else false;
        if (!found) return c.fail(0, "constraint {s} is not a definition", .{nm});
    }
    for (c.p.action_constraint_names) |nm| {
        const d = c.p.m.findDef(nm) orelse return c.fail(0, "action constraint {s} is not a definition", .{nm});
        if (d.params.len != 0 or d.fn_binds != null) return c.fail(d.line, "action constraint {s} takes arguments", .{nm});
        const n = try c.a.create(Node);
        n.* = .{ .line = d.line, .data = .{ .ident = .{ .name = d.name, .ref = .{ .op = d } } } };
        try c.acands.append(c.a, .{ .name = d.name, .node = n, .in_cfg = true });
    }
}

fn resetGen(c: *Compiler) void {
    @memset(c.vty, t_unknown);
    c.recs.clearRetainingCapacity();
    c.hoisted.clearRetainingCapacity();
    c.globals.clearRetainingCapacity();
    c.setup.clearRetainingCapacity();
    c.final = false;
    c.primed = false;
    c.init_mode = false;
    c.at = null;
    c.in_setup = false;
    c.no_hoist = null;
    c.depth = 0;
    c.inlining.clearRetainingCapacity();
    c.recops.clearRetainingCapacity();
    c.recfns.clearRetainingCapacity();
    c.fn_decls.clearRetainingCapacity();
    c.cur_recfn = null;
    c.enabled_lbl = null;
    c.lab_on = false;
    c.in_fair = 0;
    c.cur_cand = null;
}

/// Runs genAll; a failing candidate that the cfg does not name is dropped
/// (and null returned, so the caller starts over).
fn genOrDrop(c: *Compiler) Err!?Compiler.Parts {
    return c.genAll() catch |e| {
        if (e == error.CompileFailed) if (c.cur_cand) |i| if (!c.cands.items[i].in_cfg) {
            c.cands.items[i].excluded = true;
            resetGen(c);
            return null;
        };
        return e;
    };
}

fn quoted(a: std.mem.Allocator, s: []const u8) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    try out.append(a, '"');
    for (s) |ch| switch (ch) {
        '"', '\\' => {
            try out.append(a, '\\');
            try out.append(a, ch);
        },
        '\n' => try out.appendSlice(a, "\\n"),
        else => try out.append(a, ch),
    };
    try out.append(a, '"');
    return out.items;
}

fn putVar(out: *std.ArrayList(u8), a: std.mem.Allocator, x0: u64) !void {
    var x = x0;
    while (x >= 0x80) {
        try out.append(a, @as(u8, @truncate(x)) | 0x80);
        x >>= 7;
    }
    try out.append(a, @truncate(x));
}

/// v in rt's encoding for type t.
fn encodeValue(c: *Compiler, out: *std.ArrayList(u8), v: Value, t: T) Err!void {
    const a = c.a;
    switch (t.*) {
        .boolean => try out.append(a, @intFromBool(v.boolean)),
        .int => try putVar(out, a, @bitCast((v.int << 1) ^ (v.int >> 63))),
        .str => try putVar(out, a, rt.encodeAtom(if (v == .model) (v.model | rt.model_bit) else v.str)),
        .model => try putVar(out, a, v.model),
        .bitset => |d| {
            const dm = c.doms.items[d];
            const xs: []const Value = switch (v) {
                .set => |ys| ys,
                else => &.{},
            };
            if (dm.wide) {
                var words: [8]u64 = @splat(0);
                for (xs) |x| if (c.domIdxOfVal(d, x)) |idx| {
                    words[idx >> 6] |= @as(u64, 1) << @intCast(idx & 63);
                };
                for (0..dm.words()) |wi| try putVar(out, a, words[wi]);
            } else {
                var bits: u64 = 0;
                for (xs) |x| if (c.domIdxOfVal(d, x)) |idx| {
                    bits |= @as(u64, 1) << @intCast(idx);
                };
                try putVar(out, a, bits);
            }
        },
        .dom_fn => |ft| {
            const f = try c.asFunc(v);
            for (f.vals) |x| try encodeValue(c, out, x, ft.v);
        },
        .set, .seq => |e| {
            const xs: []const Value = switch (v) {
                .set => |xs| xs,
                .seq => |xs| xs,
                else => &.{},
            };
            try putVar(out, a, xs.len);
            for (xs) |x| try encodeValue(c, out, x, e);
        },
        .tuple => |ts| for (v.seq, ts) |x, et| try encodeValue(c, out, x, et),
        .rec => |fs| {
            if (isVariant(fs)) {
                var mask: u64 = 0;
                for (fs) |f| if (V.apply(v.func, .{ .str = f.id }) != null) {
                    mask |= fieldBit(fs, f.id).?;
                };
                try putVar(out, a, mask); // unsigned bitmask for variant $has
            }
            for (fs) |f| {
                if (V.apply(v.func, .{ .str = f.id })) |x| try encodeValue(c, out, x, f.ty) else try encodeZero(c, out, f.ty);
            }
        },
        .func => |ft| {
            const f = try c.asFunc(v);
            try putVar(out, a, f.keys.len);
            for (f.keys) |k| try encodeValue(c, out, k, ft.k);
            try putVar(out, a, f.vals.len);
            for (f.vals) |x| try encodeValue(c, out, x, ft.v);
        },
        .any => switch (v) {
            .boolean => {
                try out.append(a, 0);
                try encodeValue(c, out, v, t_bool);
            },
            .int => {
                try out.append(a, 1);
                try encodeValue(c, out, v, t_int);
            },
            .str, .model => {
                try out.append(a, 2);
                try encodeValue(c, out, v, t_str);
            },
            .set => |xs| {
                try out.append(a, 3);
                try putVar(out, a, xs.len);
                for (xs) |x| try encodeValue(c, out, x, t_any);
            },
            .seq => |xs| {
                try out.append(a, 4);
                try putVar(out, a, xs.len);
                for (xs) |x| try encodeValue(c, out, x, t_any);
            },
            .func => |f| {
                const is_seq = f.keys.len == 0 or for (f.keys, 1..) |k, idx| {
                    if (k != .int or k.int != @as(i64, @intCast(idx))) break false;
                } else true;
                if (is_seq) {
                    try out.append(a, 4);
                    try putVar(out, a, f.vals.len);
                    for (f.vals) |x| try encodeValue(c, out, x, t_any);
                } else {
                    try out.append(a, 5);
                    try putVar(out, a, f.keys.len);
                    for (f.keys) |k| try encodeValue(c, out, k, t_any);
                    try putVar(out, a, f.vals.len);
                    for (f.vals) |x| try encodeValue(c, out, x, t_any);
                }
            },
        },
        .unknown => return c.fail(0, "constant of unknown type", .{}),
    }
}

/// rt.zero(T) in rt's encoding.
fn encodeZero(c: *Compiler, out: *std.ArrayList(u8), t: T) Err!void {
    const a = c.a;
    switch (t.*) {
        .boolean, .int, .str, .model, .set, .seq => try out.append(a, 0),
        .bitset => |d| {
            const dm = c.doms.items[d];
            const nw: usize = if (dm.wide) dm.words() else 1;
            for (0..nw) |_| try out.append(a, 0);
        },
        .dom_fn => |ft| for (0..c.doms.items[ft.dom].vals.len) |_| try encodeZero(c, out, ft.v),
        .any => try out.appendSlice(a, &.{ 1, 0 }),
        .tuple => |ts| for (ts) |et| try encodeZero(c, out, et),
        .rec => |fs| {
            if (isVariant(fs)) try out.append(a, 0);
            for (fs) |f| try encodeZero(c, out, f.ty);
        },
        .func => try out.appendSlice(a, &.{ 0, 0 }),
        .unknown => return c.fail(0, "constant of unknown type", .{}),
    }
}

/// consts.bin: the interned names, then each constant (for loadConsts).
pub fn constsBlob(c: *Compiler, check_deadlock: bool) Err![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    const names = c.p.intern.names.items;
    try putVar(&out, c.a, names.len);
    for (names) |nm| {
        try putVar(&out, c.a, nm.len);
        try out.appendSlice(c.a, nm);
    }
    for (c.p.consts) |v| {
        const t = try c.constTy(v);
        try encodeValue(c, &out, v, t);
    }
    try out.append(c.a, @intFromBool(check_deadlock));
    try putVar(&out, c.a, c.p.invariant_names.len);
    for (c.p.invariant_names) |nm| {
        const i = for (c.cands.items, 0..) |cd, i| {
            if (std.mem.eql(u8, cd.name, nm)) break i;
        } else unreachable;
        try putVar(&out, c.a, i);
    }
    try putVar(&out, c.a, c.p.constraint_names.len);
    for (c.p.constraint_names) |nm| {
        const i = for (c.cands.items, 0..) |cd, i| {
            if (std.mem.eql(u8, cd.name, nm)) break i;
        } else unreachable;
        try putVar(&out, c.a, i);
    }
    try putVar(&out, c.a, c.acands.items.len);
    for (0..c.acands.items.len) |i| try putVar(&out, c.a, i);
    // SYMMETRY: product-of-symmetric-groups orbits, plus fallback permutation tables
    try putVar(&out, c.a, c.p.sym.orbits.len);
    for (c.p.sym.orbits) |orb| {
        try putVar(&out, c.a, orb.len);
        for (orb) |x| try putVar(&out, c.a, x);
    }
    try putVar(&out, c.a, c.p.sym.maps.len);
    for (c.p.sym.maps) |m| {
        try putVar(&out, c.a, m.len);
        for (m) |x| try putVar(&out, c.a, x);
    }
    return out.items;
}

/// The liveness part of the generated program (constants and functions that
/// rt.zig's search uses when has_live).
fn emitLive(c: *Compiler, out: *std.ArrayList(u8), parts: Compiler.Parts) Err!void {
    const a = c.a;
    const lv = c.live orelse {
        try out.appendSlice(a, "pub const has_live = false;\npub const has_graph = false;\npub const nacts = 0;\npub const npreds = 0;\npub const nfair = 0;\npub const natoms = 0;\npub const live_stutter = false;\npub const live_cond_mask: u64 = ~@as(u64, 0);\npub const fair_strong = [0]bool{};\npub const fair_all = [0]bool{};\npub const fair_fallback = [0]bool{};\npub const fair_step_atom = [0]u32{};\npub const props = [0]rt.Prop{};\npub const auts = [0]rt.G.Aut{};\n\n");
        return;
    };
    try out.print(a, "pub const has_live = true;\npub const has_graph = {};\npub const nacts = {d};\npub const npreds = {d};\npub const nfair = {d};\npub const natoms = {d};\npub const live_stutter = {};\npub const live_cond_mask: u64 = 0x{x};\n", .{ lv.graph, lv.acts.len, lv.preds.len, lv.fair.len, lv.atoms.len, lv.stutter, lv.cond_mask });
    try out.print(a, "pub const fair_strong = [{d}]bool{{ ", .{lv.fair.len});
    for (lv.fair) |f| try out.print(a, "{}, ", .{f.strong});
    try out.print(a, "}};\npub const fair_all = [{d}]bool{{ ", .{lv.fair.len});
    for (lv.fair) |f| try out.print(a, "{}, ", .{f.all_vars});
    try out.print(a, "}};\npub const fair_fallback = [{d}]bool{{ ", .{lv.fair.len});
    for (parts.fair_fallback) |fb| try out.print(a, "{}, ", .{fb});
    try out.print(a, "}};\npub const fair_step_atom = [{d}]u32{{ ", .{lv.fair.len});
    for (lv.fair) |f| try out.print(a, "{d}, ", .{f.step_atom orelse 0});
    try out.print(a, "}};\npub const props = [{d}]rt.Prop{{\n", .{lv.props.len});
    for (lv.props) |pr| try out.print(a, "    .{{ .name = {s}, .kind = .{s}, .p = {d}, .q = {d}, .act = {d}, .aut = {d}, .bound = {d} }},\n", .{ try quoted(a, pr.name), @tagName(pr.kind), pr.p, pr.q, pr.act, pr.aut, pr.bound });
    try out.appendSlice(a, "};\n");
    try out.print(a, "pub const auts = [{d}]rt.G.Aut{{\n", .{lv.auts.len});
    for (lv.auts) |au| {
        try out.appendSlice(a, "    .{\n        .nodes = &[_]rt.G.ANode{\n");
        for (au.nodes) |nd| {
            try out.appendSlice(a, "            .{ .lits = &[_]rt.G.Lit{");
            for (nd.lits, 0..) |l, li| {
                if (li > 0) try out.appendSlice(a, ", ");
                try out.print(a, ".{{ .kind = .{s}, .idx = {d}, .neg = {} }}", .{ @tagName(l.kind), l.idx, l.neg });
            }
            try out.appendSlice(a, "}, .succ = &[_]u32{");
            for (nd.succ, 0..) |su, si| {
                if (si > 0) try out.appendSlice(a, ", ");
                try out.print(a, "{d}", .{su});
            }
            try out.print(a, "}}, .acc = 0x{x} }},\n", .{nd.acc});
        }
        try out.appendSlice(a, "        },\n        .init = &[_]u32{");
        for (au.init, 0..) |ini, ii| {
            if (ii > 0) try out.appendSlice(a, ", ");
            try out.print(a, "{d}", .{ini});
        }
        try out.print(a, "}},\n        .nacc = {d},\n    }},\n", .{au.nacc});
    }
    try out.appendSlice(a, "};\n\n");
    for (parts.preds, 0..) |code, i| {
        try out.print(a, "fn pred{d}(c: *rt.Ctx, s: *const State) anyerror!bool {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    return {s};\n}}\n\n", .{ i, code });
    }
    try out.appendSlice(a, "pub fn predBits(c: *rt.Ctx, s: *const State, bits: []u64) anyerror!void {\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(bits);\n");
    for (parts.preds, 0..) |_, i| try out.print(a, "    if (try pred{d}(c, s)) bits[{d}] |= @as(u64, 1) << {d};\n", .{ i, i / 64, i % 64 });
    try out.appendSlice(a, "}\n\n");
    try out.appendSlice(a, "pub fn fair(c: *rt.Ctx, s: *const State, w: anytype, k: usize) anyerror!void {\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(w);\n    switch (k) {\n");
    for (parts.fair, 0..) |code, i| try out.print(a, "        {d} => {{ {s} }},\n", .{ i, code });
    try out.appendSlice(a, "        else => unreachable,\n    }\n}\n\n");
    try out.appendSlice(a, "pub fn subChanged(c: *rt.Ctx, s: *const State, t: *const State, k: usize) anyerror!bool {\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(t);\n    switch (k) {\n");
    for (parts.subs, 0..) |code, i| if (code.len > 0) try out.print(a, "        {d} => return {s},\n", .{ i, code });
    try out.appendSlice(a, "        else => unreachable,\n    }\n}\n\n");
    try out.appendSlice(a, "pub fn actProp(c: *rt.Ctx, s: *const State, t: *const State, k: usize, same: bool) anyerror!bool {\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(t);\n    rt.touch(same);\n    switch (k) {\n");
    for (parts.acts, 0..) |code, i| try out.print(a, "        {d} => return {s},\n", .{ i, code });
    try out.appendSlice(a, "        else => unreachable,\n    }\n}\n\n");
    try out.appendSlice(a, "pub fn atomBits(c: *rt.Ctx, s: *const State, t: *const State) anyerror!u64 {\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(t);\n");
    if (parts.atoms.len == 0) {
        try out.appendSlice(a, "    return 0;\n}\n\n");
    } else {
        try out.appendSlice(a, "    var bits: u64 = 0;\n");
        for (parts.atoms, 0..) |code, j| {
            try out.print(a, "    if ({s}) bits |= @as(u64, 1) << {d};\n", .{ code, lv.fair.len + j });
        }
        try out.appendSlice(a, "    return bits;\n}\n\n");
    }
}

/// Does `name` occur as a word in the generated code?
fn usesName(code: []const u8, name: []const u8) bool {
    var at: usize = 0;
    while (std.mem.indexOfPos(u8, code, at, name)) |i| : (at = i + 1) {
        const end = i + name.len;
        const before = i > 0 and (std.ascii.isAlphanumeric(code[i - 1]) or code[i - 1] == '_' or code[i - 1] == '"');
        const after = end < code.len and (std.ascii.isAlphanumeric(code[end]) or code[end] == '_' or code[end] == '"');
        if (!before and !after) return true;
    }
    return false;
}

/// The whole generated program, or error.CompileFailed with c.err_msg set.
pub fn emit(c: *Compiler, check_deadlock: bool, spec_path: []const u8, cfg_path: []const u8) Err![]const u8 {
    const live = c.live;
    const strict_pack = c.strict_pack;
    const mutants = c.mutants;
    return emitOnce(c, check_deadlock, spec_path, cfg_path) catch |e| {
        if (e != error.CompileFailed or c.strict_pack_err) return e;
        // Functions on 1..n and sequences may have met where neither can become
        // the other: try again with such functions as sequences from the start.
        var c2 = try Compiler.create(c.a, c.p);
        c2.live = live;
        c2.strict_pack = strict_pack;
        c2.mutants = mutants;
        c2.deny = c.deny;
        c2.seqs = true;
        const code = emitOnce(&c2, check_deadlock, spec_path, cfg_path) catch |e2| return if (e2 == error.CompileFailed) e else e2;
        c.* = c2;
        return code;
    };
}

fn registerBitSetHintDom(c: *Compiler, sn: *Node, elem_ty: T) Err!?u32 {
    const v = c.evalConstNode(sn) orelse return null;
    if (v != .set or v.set.len == 0 or v.set.len > 512) return null;
    // Prefer 1-word u64 BitSet for scalar domains <= 64 elements (faster & symmetry-compatible).
    const ci: ?u32 = if (sn.data == .ident and sn.data.ident.ref == .constant) sn.data.ident.ref.constant else null;
    if (v.set.len <= 64) {
        if (try c.registerDom(v, ci)) |dom_id| {
            if (!c.asBits(dom_id)) return null;
            if (tyEql(c.doms.items[dom_id].elem, elem_ty)) return dom_id;
        }
    }
    if (!c.p.sym.isEmpty()) return null;
    const wide = try c.registerWideDom(v.set, elem_ty) orelse return null;
    return if (c.asBits(wide)) wide else null;
}

fn collectWideHints(c: *Compiler, n: *Node, depth: u32, promoted: *bool) Err!void {
    if (depth > 16) return;
    switch (n.data) {
        .conj => |xs| for (xs) |x| try collectWideHints(c, x, depth + 1, promoted),
        .ident => |x| if (x.ref == .op and x.ref.op.params.len == 0) try collectWideHints(c, x.ref.op.body, depth + 1, promoted),
        .binop => |b| {
            if (b.l.data != .ident or b.l.data.ident.ref != .variable) return;
            const vi = b.l.data.ident.ref.variable;
            if (c.wide_var_dom[vi] != null) return;
            // 1. Top-level set variable: v \in SUBSET S  or  v \subseteq S
            const set_node: ?*Node = if (b.op == .in and b.r.data == .unop and b.r.data.unop.op == .subset)
                b.r.data.unop.e
            else if (b.op == .subseteq)
                b.r
            else
                null;
            if (set_node) |sn| if (c.vty[vi].* == .set) {
                if (try registerBitSetHintDom(c, sn, c.vty[vi].set)) |dom_id| {
                    c.wide_var_dom[vi] = dom_id;
                    c.vty[vi] = try c.mk(.{ .bitset = dom_id });
                    promoted.* = true;
                }
                return;
            };
            // 2. DomFn of sets: v \in [D -> SUBSET S]
            if (b.op == .in and b.r.data == .func_set and c.vty[vi].* == .dom_fn and c.vty[vi].dom_fn.v.* == .set) {
                const rng = b.r.data.func_set.rng;
                if (rng.data == .unop and rng.data.unop.op == .subset) {
                    if (try registerBitSetHintDom(c, rng.data.unop.e, c.vty[vi].dom_fn.v.set)) |dom_id| {
                        c.wide_var_dom[vi] = dom_id;
                        c.vty[vi] = try c.mk(.{ .dom_fn = .{ .dom = c.vty[vi].dom_fn.dom, .v = try c.mk(.{ .bitset = dom_id }) } });
                        promoted.* = true;
                    }
                }
            }
        },
        else => {},
    }
}

fn promoteWideBitSets(c: *Compiler) Err!bool {
    var promoted = false;
    try collectWideHints(c, c.p.init, 0, &promoted);
    for (c.cands.items) |cd| {
        if (cd.excluded) continue;
        if (cd.in_cfg or std.mem.indexOf(u8, cd.name, "TypeOK") != null or std.mem.indexOf(u8, cd.name, "TypeInv") != null) {
            try collectWideHints(c, cd.node, 0, &promoted);
        }
    }
    return promoted;
}

pub const IntBounds = struct {
    has: bool = false,
    lo: i64 = std.math.maxInt(i64),
    hi: i64 = std.math.minInt(i64),

    fn add(b: *IntBounds, v: i64) void {
        if (!b.has) {
            b.has = true;
            b.lo = v;
            b.hi = v;
        } else {
            b.lo = @min(b.lo, v);
            b.hi = @max(b.hi, v);
        }
    }
};

const DenseField = struct { name: []const u8, spec: DenseSpec };

const DenseSpec = union(enum) {
    boolean,
    int_range: struct { lo: i64, hi: i64 },
    bitset: u32,
    str_set: []const Value,
    dom_fn: struct { dom: u32, elem: *const DenseSpec },
    tuple: []const DenseSpec,
    rec: []const DenseField,
};

const dense_max: u128 = @as(u128, 1) << 28;

fn denseCard(s: DenseSpec) ?u128 {
    return switch (s) {
        .boolean => 2,
        .int_range => |r| blk: {
            if (r.hi < r.lo) break :blk null;
            const span: i128 = @as(i128, r.hi) - @as(i128, r.lo) + 1;
            if (span < 1 or span > dense_max) break :blk null;
            break :blk @intCast(span);
        },
        .bitset => |dom_id| blk: {
            _ = dom_id;
            break :blk null;
        },
        .str_set => |vs| if (vs.len >= 1 and vs.len <= dense_max) @as(u128, vs.len) else null,
        else => null,
    };
}

fn denseCardC(c: *const Compiler, s: DenseSpec) ?u128 {
    return switch (s) {
        .boolean => 2,
        .int_range => denseCard(s),
        .bitset => |dom_id| blk: {
            const dm = c.doms.items[dom_id];
            if (dm.wide or dm.vals.len == 0 or dm.vals.len > 28) break :blk null;
            break :blk @as(u128, 1) << @intCast(dm.vals.len);
        },
        .str_set => |vs| if (vs.len >= 1 and vs.len <= dense_max) @as(u128, vs.len) else null,
        .dom_fn => |df| blk: {
            const ec = denseCardC(c, df.elem.*) orelse break :blk null;
            const n = c.doms.items[df.dom].vals.len;
            var acc: u128 = 1;
            for (0..n) |_| {
                acc *= ec;
                if (acc > dense_max) break :blk null;
            }
            break :blk acc;
        },
        .tuple => |ts| blk: {
            var acc: u128 = 1;
            for (ts) |et| {
                const ec = denseCardC(c, et) orelse break :blk null;
                acc *= ec;
                if (acc > dense_max) break :blk null;
            }
            break :blk acc;
        },
        .rec => |fs| blk: {
            var acc: u128 = 1;
            for (fs) |rf| {
                const ec = denseCardC(c, rf.spec) orelse break :blk null;
                acc *= ec;
                if (acc > dense_max) break :blk null;
            }
            break :blk acc;
        },
    };
}

fn collectDenseMemHints(c: *Compiler, n: *Node, depth: u32, hints: []?*Node) void {
    if (depth > 16) return;
    switch (n.data) {
        .conj => |xs| for (xs) |x| collectDenseMemHints(c, x, depth + 1, hints),
        .ident => |x| if (x.ref == .op and x.ref.op.params.len == 0) collectDenseMemHints(c, x.ref.op.body, depth + 1, hints),
        .binop => |b| if (b.op == .in and b.l.data == .ident and b.l.data.ident.ref == .variable) {
            const vi = b.l.data.ident.ref.variable;
            if (hints[vi] == null) hints[vi] = b.r;
        },
        else => {},
    }
}

fn collectIntBounds(c: *Compiler, n: *Node, depth: u32, bounds: []IntBounds) void {
    if (depth > 20) return;
    switch (n.data) {
        .conj => |xs| for (xs) |x| collectIntBounds(c, x, depth + 1, bounds),
        .disj => |xs| for (xs) |x| collectIntBounds(c, x, depth + 1, bounds),
        .ident => |x| if (x.ref == .op and x.ref.op.params.len == 0) collectIntBounds(c, x.ref.op.body, depth + 1, bounds),
        .exists => |q| collectIntBounds(c, q.body, depth + 1, bounds),
        .forall => |q| collectIntBounds(c, q.body, depth + 1, bounds),
        .let => |l| collectIntBounds(c, l.body, depth + 1, bounds),
        .if_ => |x| {
            collectIntBounds(c, x.c, depth + 1, bounds);
            collectIntBounds(c, x.t, depth + 1, bounds);
            collectIntBounds(c, x.e, depth + 1, bounds);
        },
        .binop => |b| switch (b.op) {
            .eq, .lt, .le, .gt, .ge => {
                if (b.l.data == .ident and b.l.data.ident.ref == .variable) {
                    if (c.evalConstNode(b.r)) |v| if (v == .int) bounds[b.l.data.ident.ref.variable].add(v.int);
                } else if (b.r.data == .ident and b.r.data.ident.ref == .variable) {
                    if (c.evalConstNode(b.l)) |v| if (v == .int) bounds[b.r.data.ident.ref.variable].add(v.int);
                }
            },
            .implies => {
                collectIntBounds(c, b.l, depth + 1, bounds);
                collectIntBounds(c, b.r, depth + 1, bounds);
            },
            else => {},
        },
        else => {},
    }
}

fn unwrapHint(n: *Node, depth: u32) *Node {
    if (depth > 8) return n;
    if (n.data == .ident and n.data.ident.ref == .op and n.data.ident.ref.op.params.len == 0) {
        return unwrapHint(n.data.ident.ref.op.body, depth + 1);
    }
    return n;
}

fn buildDenseSpec(c: *Compiler, ty: T, hint0: ?*Node, ib: ?IntBounds) Err!?DenseSpec {
    const hint = if (hint0) |h| unwrapHint(h, 0) else null;
    switch (ty.*) {
        .boolean => return .boolean,
        .bitset => |dom_id| {
            const dm = c.doms.items[dom_id];
            if (dm.wide or dm.vals.len == 0 or dm.vals.len > 28) return null;
            return .{ .bitset = dom_id };
        },
        .int => {
            if (hint) |h| {
                if (h.data == .binop and h.data.binop.op == .dotdot) {
                    if (c.evalConstNode(h.data.binop.l)) |lv| if (c.evalConstNode(h.data.binop.r)) |rv| {
                        if (lv == .int and rv == .int and rv.int >= lv.int) {
                            return .{ .int_range = .{ .lo = lv.int, .hi = rv.int } };
                        }
                    };
                }
                if (c.evalConstNode(h)) |v| if (v == .set and v.set.len >= 1) {
                    var lo: i64 = std.math.maxInt(i64);
                    var hi: i64 = std.math.minInt(i64);
                    var all_int = true;
                    for (v.set) |e| {
                        if (e != .int) {
                            all_int = false;
                            break;
                        }
                        lo = @min(lo, e.int);
                        hi = @max(hi, e.int);
                    }
                    if (all_int and hi >= lo) return .{ .int_range = .{ .lo = lo, .hi = hi } };
                };
            }
            if (ib) |b| if (b.has and b.hi >= b.lo) {
                return .{ .int_range = .{ .lo = b.lo, .hi = b.hi } };
            };
            return null;
        },
        .str => {
            const h = hint orelse return null;
            const v = c.evalConstNode(h) orelse return null;
            if (v != .set or v.set.len == 0 or v.set.len > 64) return null;
            for (v.set) |e| if (e != .str and e != .model) return null;
            return .{ .str_set = v.set };
        },
        .dom_fn => |df| {
            const sub_hint: ?*Node = if (hint) |h| (if (h.data == .func_set) h.data.func_set.rng else null) else null;
            const es = try buildDenseSpec(c, df.v, sub_hint, null) orelse return null;
            const ep = try c.a.create(DenseSpec);
            ep.* = es;
            return .{ .dom_fn = .{ .dom = df.dom, .elem = ep } };
        },
        .tuple => |ts| {
            const specs = try c.a.alloc(DenseSpec, ts.len);
            for (ts, 0..) |et, j| {
                const sub_hint: ?*Node = if (hint) |h| (if (h.data == .product and j < h.data.product.len) h.data.product[j] else null) else null;
                specs[j] = try buildDenseSpec(c, et, sub_hint, null) orelse return null;
            }
            return .{ .tuple = specs };
        },
        .rec => |fs| {
            if (isVariant(fs)) return null;
            const rfs = try c.a.alloc(DenseField, fs.len);
            for (fs, 0..) |f, j| {
                var fhint: ?*Node = null;
                if (hint) |h| if (h.data == .record_set) {
                    for (h.data.record_set) |rf| if (rf.id == f.id) {
                        fhint = rf.e;
                        break;
                    };
                };
                const fs_spec = try buildDenseSpec(c, f.ty, fhint, null) orelse return null;
                rfs[j] = .{ .name = c.name(f.id), .spec = fs_spec };
            }
            return .{ .rec = rfs };
        },
        else => return null,
    }
}

fn emitPackExpr(c: *Compiler, out: *std.ArrayList(u8), spec: DenseSpec, val_expr: []const u8, depth: usize) Err!void {
    const a = c.a;
    switch (spec) {
        .boolean => try out.print(a, "    k = k * 2 + @intFromBool({s});\n", .{val_expr}),
        .bitset => |dom_id| {
            const n = c.doms.items[dom_id].vals.len;
            try out.print(a, "    k = (k << {d}) | @as(usize, @intCast(({s}).bits));\n", .{ n, val_expr });
        },
        .int_range => |r| {
            const span: u128 = @intCast(@as(i128, r.hi) - @as(i128, r.lo) + 1);
            try out.print(a, "    {{ const _iv: i64 = @as(i64, {s}); if (_iv < {d} or _iv > {d}) return null; k = k * {d} + @as(usize, @intCast(_iv - ({d}))); }}\n", .{ val_expr, r.lo, r.hi, span, r.lo });
        },
        .str_set => |vs| {
            try out.print(a, "    k = k * {d} + switch (rt.asStrVal({s})) {{\n", .{ vs.len, val_expr });
            for (vs, 0..) |v, idx| {
                const raw: u32 = if (v == .model) (v.model | rt.model_bit) else v.str;
                try out.print(a, "        @as(rt.Str, @enumFromInt({d})) => @as(usize, {d}),\n", .{ raw, idx });
            }
            try out.appendSlice(a, "        else => return null,\n    };\n");
        },
        .dom_fn => |df| {
            const vname = try c.pr("ev_{d}", .{depth});
            try out.print(a, "    for (({s}).vals) |{s}| {{\n", .{ val_expr, vname });
            try emitPackExpr(c, out, df.elem.*, vname, depth + 1);
            try out.appendSlice(a, "    }\n");
        },
        .tuple => |ts| {
            for (ts, 0..) |et, j| {
                const sub = try c.pr("({s}).@\"{d}\"", .{ val_expr, j });
                try emitPackExpr(c, out, et, sub, depth + 1);
            }
        },
        .rec => |fs| {
            for (fs) |rf| {
                const sub = try c.pr("({s}).@\"{s}\"", .{ val_expr, rf.name });
                try emitPackExpr(c, out, rf.spec, sub, depth + 1);
            }
        },
    }
}

fn emitDensePack(c: *Compiler, out: *std.ArrayList(u8), has_view: bool) Err!void {
    const a = c.a;
    if (has_view or c.live != null or !c.p.sym.isEmpty() or c.vty.len == 0) {
        try out.appendSlice(a, "pub const dense_space: usize = 0;\npub fn packDense(_: *const State) ?usize { return null; }\n\n");
        return;
    }
    const hints = try a.alloc(?*Node, c.vty.len);
    @memset(hints, null);
    for (c.cands.items) |cd| {
        if (cd.excluded) continue;
        if (cd.in_cfg or std.mem.indexOf(u8, cd.name, "TypeOK") != null or std.mem.indexOf(u8, cd.name, "TypeInv") != null) {
            collectDenseMemHints(c, cd.node, 0, hints);
        }
    }
    collectDenseMemHints(c, c.p.init, 0, hints);
    const bounds = try a.alloc(IntBounds, c.vty.len);
    @memset(bounds, .{});
    collectIntBounds(c, c.p.init, 0, bounds);
    collectIntBounds(c, c.p.next, 0, bounds);

    const specs = try a.alloc(DenseSpec, c.vty.len);
    var total: u128 = 1;
    for (c.vty, 0..) |ty, vi| {
        const sp = try buildDenseSpec(c, ty, hints[vi], bounds[vi]) orelse {
            try out.appendSlice(a, "pub const dense_space: usize = 0;\npub fn packDense(_: *const State) ?usize { return null; }\n\n");
            return;
        };
        const card = denseCardC(c, sp) orelse {
            try out.appendSlice(a, "pub const dense_space: usize = 0;\npub fn packDense(_: *const State) ?usize { return null; }\n\n");
            return;
        };
        total *= card;
        if (total > dense_max) {
            try out.appendSlice(a, "pub const dense_space: usize = 0;\npub fn packDense(_: *const State) ?usize { return null; }\n\n");
            return;
        }
        specs[vi] = sp;
    }
    if (total < 2) {
        try out.appendSlice(a, "pub const dense_space: usize = 0;\npub fn packDense(_: *const State) ?usize { return null; }\n\n");
        return;
    }
    try out.print(a, "pub const dense_space: usize = {d};\npub fn packDense(s: *const State) ?usize {{\n    var k: usize = 0;\n", .{total});
    for (specs, c.p.var_names) |sp, nm| {
        const expr = try c.pr("s.@\"{s}\"", .{nm});
        try emitPackExpr(c, out, sp, expr, 0);
    }
    try out.appendSlice(a, "    return k;\n}\n\n");
}

fn variantHasType(nfields: usize) []const u8 {
    if (nfields <= 8) return "u8";
    if (nfields <= 16) return "u16";
    if (nfields <= 32) return "u32";
    return "u64";
}

fn narrowIntType(lo: i64, hi: i64, exact_hint: bool) ?[]const u8 {
    if (exact_hint) {
        if (lo >= 0 and hi <= 255) return "u8";
        if (lo >= -128 and hi <= 127) return "i8";
        if (lo >= 0 and hi <= 65535) return "u16";
        if (lo >= -32768 and hi <= 32767) return "i16";
        if (lo >= -2147483648 and hi <= 2147483647) return "i32";
        return null;
    }
    if (lo >= -100 and hi <= 100) return "i8";
    if (lo >= 0 and hi <= 239) return "u8";
    if (lo >= -30000 and hi <= 30000) return "i16";
    if (lo >= 0 and hi <= 65000) return "u16";
    if (lo >= -2000000000 and hi <= 2000000000) return "i32";
    return null;
}

const PackBounds = struct {
    var_b: []IntBounds,
    fn_b: []IntBounds,
    fn2_b: []IntBounds,
    seq_max: []?u32,
    field_b: std.AutoHashMapUnmanaged(u64, IntBounds) = .empty,

    fn addField(pb: *PackBounds, a: std.mem.Allocator, vi: u32, fid: u32, val: i64) !void {
        const key = (@as(u64, vi) << 32) | fid;
        const gop = try pb.field_b.getOrPut(a, key);
        if (!gop.found_existing) gop.value_ptr.* = .{};
        gop.value_ptr.add(val);
    }
};

fn collectSeqMaxBounds(c: *Compiler, n: *Node, depth: u32, seq_max: []?u32) void {
    if (depth > 16) return;
    switch (n.data) {
        .conj => |xs| for (xs) |x| collectSeqMaxBounds(c, x, depth + 1, seq_max),
        .forall => |q| collectSeqMaxBounds(c, q.body, depth + 1, seq_max),
        .ident => |x| if (x.ref == .op and x.ref.op.params.len == 0) collectSeqMaxBounds(c, x.ref.op.body, depth + 1, seq_max),
        .binop => |b| {
            // Match `Len(v) <= K`, `Len(v[p]) <= K`, `Len(v[p][q]) <= K` (and `<`, `>=`, `>`)
            var len_node: ?*Node = null;
            var bound_node: ?*Node = null;
            var strict = false;
            if ((b.op == .le or b.op == .lt) and b.l.data == .app and b.l.data.app.ref == .builtin and b.l.data.app.ref.builtin == .len) {
                len_node = b.l;
                bound_node = b.r;
                strict = (b.op == .lt);
            } else if ((b.op == .ge or b.op == .gt) and b.r.data == .app and b.r.data.app.ref == .builtin and b.r.data.app.ref.builtin == .len) {
                len_node = b.r;
                bound_node = b.l;
                strict = (b.op == .gt);
            }
            if (len_node) |ln| if (bound_node) |bn| {
                if (ln.data.app.args.len == 1) {
                    var target = ln.data.app.args[0];
                    var steps: u8 = 0;
                    while (target.data == .apply and target.data.apply.args.len == 1 and steps < 2) : (steps += 1) {
                        target = target.data.apply.f;
                    }
                    if (target.data == .ident and target.data.ident.ref == .variable) {
                        const vi = target.data.ident.ref.variable;
                        if (c.evalConstNode(bn)) |kv| if (kv == .int) {
                            const raw = kv.int - @as(i64, if (strict) 1 else 0);
                            if (raw >= 0 and raw <= 64) {
                                const cap: u32 = @intCast(raw);
                                seq_max[vi] = if (seq_max[vi]) |cur| @min(cur, cap) else cap;
                            }
                        };
                    }
                }
            };
        },
        else => {},
    }
}

fn addBoundTarget(c: *Compiler, lhs0: *Node, val: i64, pb: *PackBounds) Err!void {
    const lhs = if (lhs0.data == .prime) lhs0.data.prime else lhs0;
    switch (lhs.data) {
        .ident => |id| if (id.ref == .variable) pb.var_b[id.ref.variable].add(val),
        .apply => |ap| {
            if (ap.f.data == .ident and ap.f.data.ident.ref == .variable) {
                pb.fn_b[ap.f.data.ident.ref.variable].add(val);
            } else if (ap.f.data == .apply and ap.f.data.apply.f.data == .ident and ap.f.data.apply.f.data.ident.ref == .variable) {
                pb.fn2_b[ap.f.data.apply.f.data.ident.ref.variable].add(val);
            }
        },
        .dot => |d| if (d.e.data == .ident and d.e.data.ident.ref == .variable) {
            try pb.addField(c.a, d.e.data.ident.ref.variable, d.id, val);
        },
        else => {},
    }
}

fn collectPackBounds(c: *Compiler, n: *Node, depth: u32, pb: *PackBounds) Err!void {
    if (depth > 20) return;
    switch (n.data) {
        .conj => |xs| for (xs) |x| try collectPackBounds(c, x, depth + 1, pb),
        .disj => |xs| for (xs) |x| try collectPackBounds(c, x, depth + 1, pb),
        .ident => |x| if (x.ref == .op and x.ref.op.params.len == 0) try collectPackBounds(c, x.ref.op.body, depth + 1, pb),
        .exists => |q| try collectPackBounds(c, q.body, depth + 1, pb),
        .forall => |q| try collectPackBounds(c, q.body, depth + 1, pb),
        .let => |l| try collectPackBounds(c, l.body, depth + 1, pb),
        .if_ => |x| {
            try collectPackBounds(c, x.c, depth + 1, pb);
            try collectPackBounds(c, x.t, depth + 1, pb);
            try collectPackBounds(c, x.e, depth + 1, pb);
        },
        .binop => |b| switch (b.op) {
            .eq, .lt, .le, .gt, .ge => {
                if (c.evalConstNode(b.r)) |v| {
                    if (v == .int) try addBoundTarget(c, b.l, v.int, pb);
                } else if (c.evalConstNode(b.l)) |v| {
                    if (v == .int) try addBoundTarget(c, b.r, v.int, pb);
                }
                if (b.op == .eq and b.l.data == .ident and b.l.data.ident.ref == .variable) {
                    const vi = b.l.data.ident.ref.variable;
                    if (b.r.data == .func) {
                        if (c.evalConstNode(b.r.data.func.body)) |v| if (v == .int) pb.fn_b[vi].add(v.int);
                        if (b.r.data.func.body.data == .func) {
                            if (c.evalConstNode(b.r.data.func.body.data.func.body)) |v| if (v == .int) pb.fn2_b[vi].add(v.int);
                        }
                    } else if (b.r.data == .record) {
                        for (b.r.data.record) |rf| {
                            if (c.evalConstNode(rf.e)) |v| if (v == .int) try pb.addField(c.a, vi, rf.id, v.int);
                        }
                    }
                }
            },
            .implies => {
                try collectPackBounds(c, b.l, depth + 1, pb);
                try collectPackBounds(c, b.r, depth + 1, pb);
            },
            else => {},
        },
        else => {},
    }
}

const PackedInfo = struct {
    zt: []const u8,
    shape: ?[]const u8 = null,
};

fn inferPackedZt(c: *Compiler, ty: T, hint0: ?*Node, ib: ?IntBounds, pb: *const PackBounds, vi: u32, fn_depth: u8) Err!?PackedInfo {
    const hint = if (hint0) |h| unwrapHint(h, 0) else null;
    switch (ty.*) {
        .int => {
            if (hint) |h| {
                if (h.data == .binop and h.data.binop.op == .dotdot) {
                    if (c.evalConstNode(h.data.binop.l)) |lv| if (c.evalConstNode(h.data.binop.r)) |rv| {
                        if (lv == .int and rv == .int and rv.int >= lv.int) {
                            if (narrowIntType(lv.int, rv.int, true)) |nt| return .{ .zt = nt };
                        }
                    };
                }
                if (c.evalConstNode(h)) |v| if (v == .set and v.set.len >= 1) {
                    var lo: i64 = std.math.maxInt(i64);
                    var hi: i64 = std.math.minInt(i64);
                    var all_int = true;
                    for (v.set) |e| {
                        if (e != .int) {
                            all_int = false;
                            break;
                        }
                        lo = @min(lo, e.int);
                        hi = @max(hi, e.int);
                    }
                    if (all_int and hi >= lo) if (narrowIntType(lo, hi, true)) |nt| return .{ .zt = nt };
                };
            }
            if (ib) |b| if (b.has and b.hi > b.lo) {
                if (narrowIntType(b.lo, b.hi, false)) |nt| return .{ .zt = nt };
            };
            return null;
        },
        .str => {
            const h = hint orelse return null;
            const v = c.evalConstNode(h) orelse return null;
            if (v != .set or v.set.len == 0 or v.set.len > 64) return null;
            const ci: ?u32 = if (h.data == .ident and h.data.ident.ref == .constant) h.data.ident.ref.constant else null;
            const dom_id = try c.registerDom(v, ci) orelse return null;
            const dm = c.doms.items[dom_id];
            if (dm.elem != t_str) return null;
            var has_models = false;
            for (dm.vals) |e| if (e == .model) {
                has_models = true;
                break;
            };
            return .{ .zt = try c.pr("rt.EnumStr({s}, {})", .{ try c.domPtr(dom_id), has_models }) };
        },
        .dom_fn => |df| {
            const sub_hint: ?*Node = if (hint) |h| (if (h.data == .func_set) h.data.func_set.rng else null) else null;
            const sub_ib: ?IntBounds = if (fn_depth == 0) pb.fn_b[vi] else if (fn_depth == 1) pb.fn2_b[vi] else null;
            const sub = try inferPackedZt(c, df.v, sub_hint, sub_ib, pb, vi, fn_depth + 1) orelse return null;
            var sh_out: ?[]const u8 = null;
            if (sub.shape) |ssh| {
                var sh: std.ArrayList(u8) = .empty;
                try sh.append(c.a, 'F');
                try c.shape(&sh, c.doms.items[df.dom].elem);
                try sh.appendSlice(c.a, ssh);
                sh_out = sh.items;
            }
            return .{
                .zt = try c.pr("rt.DomFn({s}, {s}, {d}, {s})", .{
                    try c.zt(c.doms.items[df.dom].elem),
                    try c.domPtr(df.dom),
                    c.doms.items[df.dom].vals.len,
                    sub.zt,
                }),
                .shape = sh_out,
            };
        },
        .rec => |fs| {
            if (isVariant(fs)) {
                const h = hint orelse return null;
                if (h.data != .record_set or h.data.record_set.len == 0) return null;
                var mask: u64 = 0;
                for (h.data.record_set) |rf| {
                    const bit = fieldBit(fs, rf.id) orelse return null;
                    mask |= bit;
                }
                var body: std.ArrayList(u8) = .empty;
                var sh: std.ArrayList(u8) = .empty;
                try sh.append(c.a, 'R');
                for (fs) |f| {
                    var fhint: ?*Node = null;
                    for (h.data.record_set) |rf| if (rf.id == f.id) {
                        fhint = rf.e;
                        break;
                    };
                    if (fhint == null) continue;
                    const p = try inferPackedZt(c, f.ty, fhint, null, pb, vi, 2);
                    const fzt = if (p) |pi| pi.zt else try c.zt(f.ty);
                    try body.print(c.a, "@\"{s}\": {s}, ", .{ c.name(f.id), fzt });
                    if (p != null and p.?.shape != null) {
                        try sh.appendSlice(c.a, p.?.shape.?);
                    } else {
                        try c.shape(&sh, f.ty);
                    }
                }
                try sh.append(c.a, '.');
                try body.print(c.a, "pub const fixed_has_mask: u64 = {d}; ", .{mask});
                for (c.pack_recs.items) |pr| if (std.mem.eql(u8, pr.body, body.items)) return .{ .zt = pr.name, .shape = sh.items };
                const nm = try c.pr("P{d}", .{c.pack_recs.items.len});
                try c.pack_recs.append(c.a, .{ .name = nm, .body = body.items });
                return .{ .zt = nm, .shape = sh.items };
            }
            var any_packed = false;
            var any_shape = false;
            const fzts = try c.a.alloc([]const u8, fs.len);
            const fshs = try c.a.alloc(?[]const u8, fs.len);
            // If `hint` is a finite union/set of records (e.g. `Message == ReqMsg \cup AckMsg \cup RelMsg`),
            // evaluate it once to extract exact per-field integer bounds and string enum domains.
            var rec_set_vals: ?[]const Value = null;
            if (hint) |h| if (h.data != .record_set) {
                if (c.evalConstNode(h)) |hv| if (hv == .set and hv.set.len >= 1 and hv.set.len <= 256) {
                    const all_rec = for (hv.set) |rv| {
                        if (rv != .func) break false;
                    } else true;
                    if (all_rec) rec_set_vals = hv.set;
                };
            };
            for (fs, 0..) |f, j| {
                var fhint: ?*Node = null;
                if (hint) |h| if (h.data == .record_set) {
                    for (h.data.record_set) |rf| if (rf.id == f.id) {
                        fhint = rf.e;
                        break;
                    };
                };
                var packed_f: ?PackedInfo = null;
                if (rec_set_vals) |rvs| {
                    if (f.ty.* == .int) {
                        var lo: i64 = std.math.maxInt(i64);
                        var hi: i64 = std.math.minInt(i64);
                        var ok_int = true;
                        for (rvs) |rv| {
                            const fv = V.apply(rv.func, .{ .str = f.id }) orelse {
                                ok_int = false;
                                break;
                            };
                            if (fv != .int) {
                                ok_int = false;
                                break;
                            }
                            lo = @min(lo, fv.int);
                            hi = @max(hi, fv.int);
                        }
                        if (ok_int and hi >= lo) if (narrowIntType(lo, hi, true)) |nt| {
                            packed_f = .{ .zt = nt };
                        };
                    } else if (f.ty.* == .str) {
                        var strs: std.ArrayList(Value) = .empty;
                        var ok_str = true;
                        for (rvs) |rv| {
                            const fv = V.apply(rv.func, .{ .str = f.id }) orelse {
                                ok_str = false;
                                break;
                            };
                            if (fv != .str and fv != .model) {
                                ok_str = false;
                                break;
                            }
                            const dup = for (strs.items) |ex| {
                                if (V.eql(ex, fv)) break true;
                            } else false;
                            if (!dup) try strs.append(c.a, fv);
                        }
                        if (ok_str and strs.items.len >= 1 and strs.items.len <= 64) {
                            const sv = Value{ .set = V.normalize(strs.items) };
                            if (try c.registerDom(sv, null)) |dom_id| {
                                const dm = c.doms.items[dom_id];
                                if (dm.elem == t_str) {
                                    var has_models = false;
                                    for (dm.vals) |e| if (e == .model) {
                                        has_models = true;
                                        break;
                                    };
                                    packed_f = .{ .zt = try c.pr("rt.EnumStr({s}, {})", .{ try c.domPtr(dom_id), has_models }) };
                                }
                            }
                        }
                    }
                }
                const fib: ?IntBounds = if (fn_depth == 0) pb.field_b.get((@as(u64, vi) << 32) | f.id) else null;
                if (packed_f orelse try inferPackedZt(c, f.ty, fhint, fib, pb, vi, 2)) |p| {
                    fzts[j] = p.zt;
                    fshs[j] = p.shape;
                    any_packed = true;
                    if (p.shape != null) any_shape = true;
                } else {
                    fzts[j] = try c.zt(f.ty);
                    fshs[j] = null;
                }
            }
            if (!any_packed) return null;
            var body: std.ArrayList(u8) = .empty;
            for (fs, fzts) |f, fzt| try body.print(c.a, "@\"{s}\": {s}, ", .{ c.name(f.id), fzt });
            var sh_out: ?[]const u8 = null;
            if (any_shape) {
                var sh: std.ArrayList(u8) = .empty;
                try sh.append(c.a, 'R');
                for (fs, fshs) |f, fsh| {
                    if (fsh) |s| try sh.appendSlice(c.a, s) else try c.shape(&sh, f.ty);
                }
                try sh.append(c.a, '.');
                sh_out = sh.items;
            }
            for (c.pack_recs.items) |pr| if (std.mem.eql(u8, pr.body, body.items)) return .{ .zt = pr.name, .shape = sh_out };
            const nm = try c.pr("P{d}", .{c.pack_recs.items.len});
            try c.pack_recs.append(c.a, .{ .name = nm, .body = body.items });
            return .{ .zt = nm, .shape = sh_out };
        },
        .tuple => |ts| {
            var any_packed = false;
            var any_shape = false;
            const ezts = try c.a.alloc([]const u8, ts.len);
            const eshs = try c.a.alloc(?[]const u8, ts.len);
            for (ts, 0..) |et, j| {
                const sub_hint: ?*Node = if (hint) |h| (if (h.data == .product and j < h.data.product.len) h.data.product[j] else null) else null;
                if (try inferPackedZt(c, et, sub_hint, null, pb, vi, 2)) |p| {
                    ezts[j] = p.zt;
                    eshs[j] = p.shape;
                    any_packed = true;
                    if (p.shape != null) any_shape = true;
                } else {
                    ezts[j] = try c.zt(et);
                    eshs[j] = null;
                }
            }
            if (!any_packed) return null;
            var s: std.ArrayList(u8) = .empty;
            try s.appendSlice(c.a, "@Tuple(&.{");
            for (ezts, 0..) |ezt, j| {
                if (j > 0) try s.appendSlice(c.a, ", ");
                try s.appendSlice(c.a, ezt);
            }
            try s.appendSlice(c.a, "})");
            var sh_out: ?[]const u8 = null;
            if (any_shape) {
                var sh: std.ArrayList(u8) = .empty;
                try sh.append(c.a, 'T');
                for (ts, eshs) |et, esh| {
                    if (esh) |ss| try sh.appendSlice(c.a, ss) else try c.shape(&sh, et);
                }
                try sh.append(c.a, '.');
                sh_out = sh.items;
            }
            return .{ .zt = s.items, .shape = sh_out };
        },
        .seq => |et| {
            // Pack bounded `Seq[T, max: N]` (top-level or nested inside 1D/2D `DomFn`,
            // detected via `Len(v[..]) <= N` in TypeOK/invariants/constraints) when element
            // type `et` has no heap pointers. Allocate `max + 1` slots so a 1-step off-by-one
            // push reports a clean invariant violation rather than `BitSetOverflow`.
            if (fn_depth <= 2) {
                if (pb.seq_max[vi]) |cap| {
                    if (unpackedReason(et) == null) {
                        const alloc_cap = cap + 1;
                        const sub_hint: ?*Node = if (hint) |h|
                            (if (h.data == .app and h.data.app.ref == .builtin and h.data.app.ref.builtin == .seq_set and h.data.app.args.len == 1) h.data.app.args[0] else null)
                        else
                            null;
                        if (try inferPackedZt(c, et, sub_hint, null, pb, vi, 3)) |ep| {
                            var sh_out: ?[]const u8 = null;
                            if (ep.shape) |esh| {
                                sh_out = try c.pr("Q{s}", .{esh});
                            }
                            return .{ .zt = try c.pr("rt.BoundedSeq({s}, {d})", .{ ep.zt, alloc_cap }), .shape = sh_out };
                        }
                        return .{ .zt = try c.pr("rt.BoundedSeq({s}, {d})", .{ try c.zt(et), alloc_cap }) };
                    }
                }
            }
            return null;
        },
        else => return null,
    }
}

fn unpackedReason(t: T) ?[]const u8 {
    return switch (t.*) {
        .unknown => "unresolved type",
        .any => "falls back to boxed rt.Val (any)",
        .boolean, .int, .str, .model, .bitset => null,
        .set => "heap-allocated dynamic Set (provide finite SUBSET S domain <= 512 elements)",
        .seq => "heap-allocated dynamic Seq",
        .func => "heap-allocated dynamic Func (use finite domain Map[K, V] / [D -> R])",
        .dom_fn => |df| unpackedReason(df.v),
        .tuple => |xs| for (xs) |x| {
            if (unpackedReason(x)) |r| break r;
        } else null,
        .rec => |fs| for (fs) |f| {
            if (unpackedReason(f.ty)) |r| break r;
        } else null,
    };
}

fn checkStrictPack(c: *Compiler) Err!void {
    if (!c.strict_pack) return;
    var msg: std.ArrayList(u8) = .empty;
    var bad: usize = 0;
    for (c.vty, c.p.var_names, 0..) |t, nm, vi| {
        if (t.* == .seq and c.var_pack_zt[vi] != null and unpackedReason(t.seq) == null) continue;
        if (unpackedReason(t)) |reason| {
            if (bad > 0) try msg.appendSlice(c.a, "; ");
            try msg.print(c.a, "variable '{s}': {s}", .{ nm, reason });
            bad += 1;
        }
    }
    if (bad > 0) {
        c.strict_pack_err = true;
        return c.fail(0, "--strict-pack failed ({d} unpacked state variable(s)): {s}", .{ bad, msg.items });
    }
}

fn inferStatePacking(c: *Compiler) Err!void {
    @memset(c.var_pack_zt, null);
    @memset(c.var_pack_shape, null);
    c.pack_recs.clearRetainingCapacity();
    if (c.vty.len == 0) return;
    const hints = try c.a.alloc(?*Node, c.vty.len);
    @memset(hints, null);
    // Only use state-invariant hints (TypeOK/TypeInv/active cfg invariants & constraints),
    // never Init, which often restricts variables to a narrower initial subset.
    for (c.cands.items) |cd| {
        if (cd.excluded) continue;
        if (cd.in_cfg or std.mem.indexOf(u8, cd.name, "TypeOK") != null or std.mem.indexOf(u8, cd.name, "TypeInv") != null) {
            collectDenseMemHints(c, cd.node, 0, hints);
        }
    }
    var pb = PackBounds{
        .var_b = try c.a.alloc(IntBounds, c.vty.len),
        .fn_b = try c.a.alloc(IntBounds, c.vty.len),
        .fn2_b = try c.a.alloc(IntBounds, c.vty.len),
        .seq_max = try c.a.alloc(?u32, c.vty.len),
    };
    @memset(pb.var_b, .{});
    @memset(pb.fn_b, .{});
    @memset(pb.fn2_b, .{});
    @memset(pb.seq_max, null);
    for (c.cands.items) |cd| {
        if (cd.excluded) continue;
        if (cd.in_cfg or std.mem.indexOf(u8, cd.name, "TypeOK") != null or std.mem.indexOf(u8, cd.name, "TypeInv") != null) {
            collectSeqMaxBounds(c, cd.node, 0, pb.seq_max);
        }
    }
    for (c.p.constraints) |cn| collectSeqMaxBounds(c, cn, 0, pb.seq_max);
    try collectPackBounds(c, c.p.init, 0, &pb);
    try collectPackBounds(c, c.p.next, 0, &pb);
    for (c.cands.items) |cd| {
        if (cd.excluded or !cd.in_cfg) continue;
        try collectPackBounds(c, cd.node, 0, &pb);
    }
    if (c.deny.all) return;
    for (c.vty, 0..) |ty, vi| {
        if (std.mem.indexOfScalar(u32, c.deny.vars, @intCast(vi)) != null) continue;
        if (try inferPackedZt(c, ty, hints[vi], pb.var_b[vi], &pb, @intCast(vi), 0)) |p| {
            c.var_pack_zt[vi] = p.zt;
            c.var_pack_shape[vi] = p.shape;
        }
    }
}

fn emitOnce(c: *Compiler, check_deadlock: bool, spec_path: []const u8, cfg_path: []const u8) Err![]const u8 {
    const a = c.a;
    _ = check_deadlock;
    try findCands(c);
    var filled = false;
    var promoted_wide = false;
    const parts = outer: while (true) {
        // infer the variables' types
        var iter: usize = 0;
        while (true) : (iter += 1) {
            c.changed = false;
            c.restart = false;
            if (try genOrDrop(c) == null) continue;
            if (c.restart) {
                // a record shape became a function type, or records one variant:
                // infer again from scratch
                if (iter > 200) return c.fail(0, "type inference does not converge", .{});
                @memset(c.vty, t_unknown);
                @memset(c.wide_var_dom, null);
                c.recops.clearRetainingCapacity();
                continue;
            }
            if (!c.changed) break;
            if (iter > 60) return c.fail(0, "type inference does not converge", .{});
        }
        if (!filled) {
            // a set that is always {}, say: nothing says what its elements are,
            // so any type will do
            filled = true;
            var some = false;
            for (c.vty) |*t| if (t.*.* != .unknown) {
                const u = try c.fill(t.*);
                if (tyEql(u, t.*)) continue;
                t.* = u;
                some = true;
            };
            if (some) continue;
        }
        for (c.vty, c.p.var_names) |t, nm| if (!known(t))
            return c.fail(0, "cannot infer the type of variable '{s}' (it is {s})", .{ nm, try c.describe(t) });
        if (!promoted_wide) {
            promoted_wide = true;
            if (try promoteWideBitSets(c)) {
                c.hoisted.clearRetainingCapacity();
                c.hty.clearRetainingCapacity();
                c.recops.clearRetainingCapacity();
                c.recfns.clearRetainingCapacity();
                continue;
            }
        }
        try inferStatePacking(c);
        try checkStrictPack(c);
        c.final = true;
        if (try genOrDrop(c)) |p| break :outer p;
    };

    var out: std.ArrayList(u8) = .empty;
    _ = cfg_path;
    try out.print(a, "//! Generated by tlz --emit-zig from {s}. Do not edit.\n", .{std.fs.path.basename(spec_path)});
    try out.appendSlice(a,
        \\const std = @import("std");
        \\const rt = @import("rt.zig");
        \\
        \\pub fn main(pi: std.process.Init) !u8 {
        \\    return rt.main(@This(), pi);
        \\}
        \\
    );
    try out.appendSlice(a, "pub var check_deadlock = false; // from the cfg, at startup\n");
    try out.appendSlice(a, "pub var names: []const []const u8 = &.{};\n\npub const State = struct {\n");
    for (c.p.var_names, 0..) |nm, vi| try out.print(a, "    @\"{s}\": {s},\n", .{ nm, try c.varFieldZt(vi) });
    try out.appendSlice(a, "};\n\n/// the variables' shapes, for printing (rt.printS)\npub const var_shapes = [_][]const u8{ ");
    for (c.vty, 0..) |t, vi| {
        if (c.var_pack_shape[vi]) |psh| {
            try out.print(a, "\"{s}\", ", .{psh});
        } else {
            var sh: std.ArrayList(u8) = .empty;
            try c.shape(&sh, t);
            try out.print(a, "\"{s}\", ", .{sh.items});
        }
    }
    try out.appendSlice(a, "};\n");
    try out.appendSlice(a, "pub const table_vars = [_]bool{ ");
    for (0..c.p.var_names.len) |vi| {
        const is_tbl = vi < c.p.table_vars.len and c.p.table_vars[vi];
        try out.print(a, "{s}, ", .{if (is_tbl) "true" else "false"});
    }
    try out.appendSlice(a, "};\n\n// the cfg's constants, read at startup\n");
    var load: std.ArrayList(u8) = .empty;
    for (c.p.consts, 0..) |v, i| {
        const t = try c.constTy(v);
        try out.print(a, "var k{d}: {s} = undefined; // {s}\n", .{ i, try c.zt(t), c.p.m.constants[i] });
        try load.print(a, "    k{d} = try r.read({s}, al);\n", .{ i, try c.zt(t) });
    }
    var wide_setup: std.ArrayList(u8) = .empty;
    for (c.doms.items, 0..) |d, i| {
        if (d.const_idx != null) continue;
        const et = try c.zt(d.elem);
        if (d.wide) {
            try out.print(a, "var d{d}: []const {s} = &.{{}};\n", .{ i, et });
            try wide_setup.print(a, "    d{d} = try rt.setOf({s}, c.a, &[_]{s}{{ ", .{ i, et, et });
            for (d.vals, 0..) |val, j| {
                if (j > 0) try wide_setup.appendSlice(a, ", ");
                try wide_setup.appendSlice(a, try c.lit(val, d.elem));
            }
            try wide_setup.print(a, " }});\n    rt.WideBitSet({s}, &d{d}, {d}).initIndex();\n", .{ et, i, d.words() });
            continue;
        }
        try out.print(a, "const d{d}: []const {s} = &[_]{s}{{ ", .{ i, et, et });
        for (d.vals, 0..) |val, j| {
            if (j > 0) try out.appendSlice(a, ", ");
            try out.appendSlice(a, try c.lit(val, d.elem));
        }
        try out.appendSlice(a, " };\n");
    }
    try out.appendSlice(a, "\n// constant subexpressions, computed once in setup()\n");
    try out.appendSlice(a, c.globals.items);
    try out.print(a, "\npub fn loadConsts(r: *rt.Reader, al: std.mem.Allocator) !void {{\n    rt.touch(r);\n    rt.touch(al);\n{s}}}\n", .{load.items});
    try out.print(a, "\npub fn setup(c: *rt.Ctx) anyerror!void {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n{s}{s}}}\n", .{ wide_setup.items, c.setup.items });
    try emitDensePack(c, &out, parts.view != null or c.p.dead_rules.len > 0 or c.p.por != null);
    try out.print(a, "\npub fn init(c: *rt.Ctx, w: anytype) anyerror!void {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(w);\n    {s}\n}}\n\n", .{parts.init});
    if (parts.mutant_nexts.len > 0) {
        try out.print(a, "pub const num_mutants: usize = {d};\npub var active_mutant: u32 = 0;\n", .{parts.mutant_nexts.len});
        try out.print(a, "noinline fn mutNext_0(c: *rt.Ctx, s: *const State, w: anytype) anyerror!void {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c); rt.touch(s); rt.touch(w);\n    {s}\n}}\n", .{parts.next});
        for (parts.mutant_nexts, 0..) |mcode, mi| {
            try out.print(a, "noinline fn mutNext_{d}(c: *rt.Ctx, s: *const State, w: anytype) anyerror!void {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c); rt.touch(s); rt.touch(w);\n    {s}\n}}\n", .{ mi + 1, mcode });
        }
        try out.appendSlice(a, "pub fn next(c: *rt.Ctx, s: *const State, w: anytype) anyerror!void {\n    switch (active_mutant) {\n        0 => return mutNext_0(c, s, w),\n");
        for (0..parts.mutant_nexts.len) |mi| {
            try out.print(a, "        {d} => return mutNext_{d}(c, s, w),\n", .{ mi + 1, mi + 1 });
        }
        try out.appendSlice(a, "        else => unreachable,\n    }\n}\n\n");
    } else {
        try out.appendSlice(a, "pub const num_mutants: usize = 0;\n");
        try out.print(a, "pub fn next(c: *rt.Ctx, s: *const State, w: anytype) anyerror!void {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(w);\n    {s}\n}}\n\n", .{parts.next});
    }
    if (c.p.por) |pp| {
        try out.print(a, "pub const has_por = true;\npub const por_nactions: usize = {d};\npub const por_ample_ok: u64 = 0x{x};\npub const por_indep = [_]u64{{ ", .{ pp.actions.len, pp.ample_ok });
        for (pp.indep) |m| try out.print(a, "0x{x}, ", .{m});
        try out.appendSlice(a, "};\npub fn nextAction(c: *rt.Ctx, s: *const State, w: anytype, act: usize) anyerror!void {\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(w);\n    switch (act) {\n");
        for (parts.por_acts, 0..) |code, ai| {
            try out.print(a, "        {d} => {{ {s} }},\n", .{ ai, code });
        }
        try out.appendSlice(a, "        else => unreachable,\n    }\n}\n\n");
    } else {
        try out.appendSlice(a, "pub const has_por = false;\n\n");
    }
    // the names of Next's actions, for traces
    try out.appendSlice(a, "pub fn labelName(l: u32) []const u8 {\n    return switch (l) {\n");
    for (c.labs_used.items) |l| try out.print(a, "        {d} => {s},\n", .{ l, try quoted(a, E.labelName(c.p, l, a)) });
    try out.print(a, "        else => \"Next\",\n    }};\n}}\n\npub fn stepName(l: u32) []const u8 {{\n    return switch (l) {{\n", .{});
    for (c.labs_used.items) |l| try out.print(a, "        {d} => {s},\n", .{ l, try quoted(a, E.stepName(c.p, l, a)) });
    try out.print(a, "        else => {s},\n    }};\n}}\n\n", .{try quoted(a, E.stepName(c.p, 0, a))});
    // every candidate invariant; the cfg's, in its order, are active
    try out.appendSlice(a, "pub const inv_names = [_][]const u8{ ");
    for (c.cands.items) |cd| try out.print(a, "{s}, ", .{try quoted(a, cd.name)});
    try out.appendSlice(a, "};\npub const inv_reads = [_]u64{ ");
    for (c.cands.items) |cd| {
        const mask: u64 = if (cd.excluded) ~@as(u64, 0) else try varReadMask(a, cd.node);
        try out.print(a, "0x{x}, ", .{mask});
    }
    try out.appendSlice(a, "};\npub var active: []const u32 = &.{};\n\n");
    for (c.cands.items, parts.invs, 0..) |cd, code, i| {
        if (cd.excluded) continue;
        const noinl: []const u8 = if (code.len > 1500) "noinline " else "";
        try out.print(a, "{s}fn inv{d}(c: *rt.Ctx, s: *const State) anyerror!bool {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    return {s};\n}}\n\n", .{ noinl, i, code });
    }
    try out.appendSlice(a, "fn holds(c: *rt.Ctx, s: *const State, i: u32) anyerror!bool {\n    rt.touch(c);\n    rt.touch(s);\n    switch (i) {\n");
    for (c.cands.items, 0..) |cd, i| {
        if (cd.excluded) continue;
        try out.print(a, "        {d} => return inv{d}(c, s),\n", .{ i, i });
    }
    try out.appendSlice(a, "        else => return error.NotAnInvariant,\n    }\n}\n\n");
    try out.appendSlice(a, "pub fn invariant(c: *rt.Ctx, s: *const State) anyerror!?[]const u8 {\n    rt.touch(c);\n    rt.touch(s);\n    for (active) |i| if (!try holds(c, s, i)) return inv_names[i];\n");
    // PROPERTIES that are plain invariants ([]P) are checked on every state, as invariants
    if (c.live) |lv| for (lv.invs) |pi| {
        const pr = lv.props[pi];
        try out.print(a, "    if (!try pred{d}(c, s)) return {s};\n", .{ pr.p, try quoted(a, pr.name) });
    };
    try out.appendSlice(a, "    return null;\n}\n\n");
    try out.appendSlice(a, "pub fn invariantChanged(c: *rt.Ctx, s: *const State, changed: u64) anyerror!?[]const u8 {\n    rt.touch(c);\n    rt.touch(s);\n    _ = &changed;\n    for (active) |i| {\n        if ((inv_reads[i] & changed) == 0) continue;\n        if (!try holds(c, s, i)) return inv_names[i];\n    }\n");
    if (c.live) |lv| for (lv.invs) |pi| {
        const pr = lv.props[pi];
        const pred = lv.preds[pr.p];
        const pmask: u64 = if (pred.env != null) ~@as(u64, 0) else try varReadMask(a, pred.node);
        try out.print(a, "    if ((0x{x} & changed) != 0 and !try pred{d}(c, s)) return {s};\n", .{ pmask, pr.p, try quoted(a, pr.name) });
    };
    try out.appendSlice(a, "    return null;\n}\n\n");
    try emitLive(c, &out, parts);
    // CONSTRAINT (state predicates among the candidates) and ACTION_CONSTRAINT (over s and t = s')
    try out.appendSlice(a, "pub var cactive: []const u32 = &.{};\npub var aactive: []const u32 = &.{};\n\n");
    try out.appendSlice(a, "pub fn constraintOk(c: *rt.Ctx, s: *const State) anyerror!bool {\n    for (cactive) |i| if (!try holds(c, s, i)) return false;\n    return true;\n}\n\n");
    for (parts.acs, 0..) |code, i| {
        const noinl: []const u8 = if (code.len > 1500) "noinline " else "";
        try out.print(a, "{s}fn ainv{d}(c: *rt.Ctx, s: *const State, t: *const State) anyerror!bool {{\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(t);\n    return {s};\n}}\n\n", .{ noinl, i, code });
    }
    try out.appendSlice(a, "fn aholds(c: *rt.Ctx, s: *const State, t: *const State, i: u32) anyerror!bool {\n    rt.touch(c);\n    rt.touch(s);\n    rt.touch(t);\n    switch (i) {\n");
    for (parts.acs, 0..) |_, i| try out.print(a, "        {d} => return ainv{d}(c, s, t),\n", .{ i, i });
    try out.appendSlice(a, "        else => return error.NotAnActionConstraint,\n    }\n}\n\n");
    try out.appendSlice(a, "pub fn actionOk(c: *rt.Ctx, s: *const State, t: *const State) anyerror!bool {\n    for (aactive) |i| if (!try aholds(c, s, t, i)) return false;\n    return true;\n}\n\n");
    // VIEW (its value's hash) and SYMMETRY (the group's permutations, from the cfg)
    const has_dead_view = parts.view == null and c.p.dead_rules.len > 0;
    try out.print(a, "pub const has_view = {};\n", .{parts.view != null or has_dead_view});
    try out.appendSlice(a, "pub fn view(c: *rt.Ctx, s: *const State, h: u64) anyerror!u64 {\n    @setEvalBranchQuota(10_000_000);\n    rt.touch(c);\n    rt.touch(s);\n");
    if (parts.view) |v| {
        var vsh: std.ArrayList(u8) = .empty;
        try c.shape(&vsh, v.ty);
        const vt = try c.zt(v.ty);
        try out.print(a, "    const vv = {s};\n    const cv = if (sym_orbits.len > 0 or sym_maps.len > 0) try rt.canonicalVal({s}, \"{s}\", c.a, vv, sym_orbits, sym_maps) else vv;\n    return rt.hash({s}, h, cv);\n}}\n\n", .{ v.code, vt, vsh.items, vt });
    } else if (has_dead_view) {
        try out.appendSlice(a, "    const cs = if (sym_orbits.len > 0 or sym_maps.len > 0) try rt.canonical(@This(), c.a, s.*) else s.*;\n    var fp: u64 = 0x5eed_7a1a;\n");
        for (c.p.var_names, 0..) |vname, vi| {
            const fzt = try c.varFieldZt(vi);
            var has_rule = false;
            var cond_buf: std.ArrayList(u8) = .empty;
            for (c.p.dead_rules) |r| {
                if (r.var_idx != vi) continue;
                const gv_ty = c.vty[r.guard_var];
                const compat = switch (gv_ty.*) {
                    .boolean => r.guard_val == .boolean,
                    .int => r.guard_val == .int,
                    .str => r.guard_val == .str or r.guard_val == .model,
                    .model => r.guard_val == .model,
                    .any => true,
                    else => false,
                };
                if (!compat) continue;
                if (has_rule) try cond_buf.appendSlice(a, " or ");
                has_rule = true;
                const gv_expr = try c.readVarExpr("(&cs)", r.guard_var);
                const gv_zt = try c.zt(gv_ty);
                const gv_lit = try c.lit(r.guard_val, gv_ty);
                try cond_buf.print(a, "rt.eql({s}, {s}, {s})", .{ gv_zt, gv_expr, gv_lit });
            }
            if (has_rule) {
                try out.print(a, "    fp = rt.mix(fp, if ({s}) @as(u64, 0x{x}) else rt.hash({s}, h, cs.@\"{s}\"));\n", .{ cond_buf.items, reduce.deadSentinel(vi), fzt, vname });
            } else {
                try out.print(a, "    fp = rt.mix(fp, rt.hash({s}, h, cs.@\"{s}\"));\n", .{ fzt, vname });
            }
        }
        try out.appendSlice(a, "    return fp;\n}\n\n");
    } else try out.appendSlice(a, "    return h;\n}\n\n");
    try out.appendSlice(a, "pub var sym_orbits: []const []const u32 = &.{};\npub var sym_maps: []const []const u32 = &.{};\n\n");
    try out.appendSlice(a, c.fn_decls.items);
    // record types (zt may have added more while printing the above)
    var i: usize = 0;
    while (i < c.recs.items.len) : (i += 1) {
        const r = c.recs.items[i];
        if (!known(r.ty)) {
            // of an argument whose code was dropped (see argBinding)
            if (usesName(out.items, r.name)) return c.fail(0, "the type of a record's field could not be inferred", .{});
            continue;
        }
        try out.print(a, "const {s} = struct {{ ", .{r.name});
        if (isVariant(r.ty.rec)) try out.print(a, "@\"$has\": {s}, ", .{variantHasType(r.ty.rec.len)});
        for (r.ty.rec) |f| try out.print(a, "@\"{s}\": {s}, ", .{ c.name(f.id), try c.zt(f.ty) });
        try out.appendSlice(a, "};\n");
    }
    for (c.pack_recs.items) |pr| {
        try out.print(a, "const {s} = struct {{ {s}}};\n", .{ pr.name, pr.body });
    }
    return out.items;
}

/// Conservative transitive bitmask of state variables read by `n`.
/// Variable `i` maps to bit `@min(i, 63)`. Opaque constructs (e.g. `ENABLED`)
/// set all bits so delta invariant checking never skips an affected invariant.
fn varReadMask(a: std.mem.Allocator, n: *const Node) error{OutOfMemory}!u64 {
    var visited: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    defer visited.deinit(a);
    return varReadMaskRec(a, n, &visited);
}

fn varReadMaskRec(a: std.mem.Allocator, n: *const Node, visited: *std.AutoHashMapUnmanaged(*const ast.Def, void)) error{OutOfMemory}!u64 {
    switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at => return 0,
        .ident => |id| switch (id.ref) {
            .variable => |vi| return @as(u64, 1) << @intCast(@min(vi, 63)),
            .op => |d| {
                if (visited.contains(d)) return 0;
                try visited.put(a, d, {});
                var m: u64 = 0;
                if (d.fn_binds) |bs| for (bs) |b| {
                    m |= try varReadMaskRec(a, b.set, visited);
                };
                m |= try varReadMaskRec(a, d.body, visited);
                return m;
            },
            else => return 0,
        },
        .app => |ap| {
            var m: u64 = 0;
            for (ap.args) |arg| m |= try varReadMaskRec(a, arg, visited);
            if (ap.ref == .op) {
                const d = ap.ref.op;
                if (!visited.contains(d)) {
                    try visited.put(a, d, {});
                    if (d.fn_binds) |bs| for (bs) |b| {
                        m |= try varReadMaskRec(a, b.set, visited);
                    };
                    m |= try varReadMaskRec(a, d.body, visited);
                }
            }
            return m;
        },
        .prime => |e| return varReadMaskRec(a, e, visited),
        .unop => |u| {
            if (u.op == .enabled) return ~@as(u64, 0);
            return varReadMaskRec(a, u.e, visited);
        },
        .binop => |b| return (try varReadMaskRec(a, b.l, visited)) | try varReadMaskRec(a, b.r, visited),
        .conj, .disj, .set_enum, .product, .tuple => |xs| {
            var m: u64 = 0;
            for (xs) |x| m |= try varReadMaskRec(a, x, visited);
            return m;
        },
        .if_ => |x| return (try varReadMaskRec(a, x.c, visited)) | (try varReadMaskRec(a, x.t, visited)) | try varReadMaskRec(a, x.e, visited),
        .case_ => |x| {
            var m: u64 = 0;
            for (x.arms) |arm| {
                m |= try varReadMaskRec(a, arm.cond, visited);
                m |= try varReadMaskRec(a, arm.val, visited);
            }
            if (x.other) |o| m |= try varReadMaskRec(a, o, visited);
            return m;
        },
        .let => |l| {
            var m: u64 = 0;
            for (l.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| {
                    m |= try varReadMaskRec(a, b.set, visited);
                };
                m |= try varReadMaskRec(a, d.body, visited);
            }
            m |= try varReadMaskRec(a, l.body, visited);
            return m;
        },
        .exists, .forall => |q| {
            var m: u64 = 0;
            for (q.binds) |b| m |= try varReadMaskRec(a, b.set, visited);
            m |= try varReadMaskRec(a, q.body, visited);
            return m;
        },
        .choose => |ch| return (try varReadMaskRec(a, ch.set, visited)) | try varReadMaskRec(a, ch.body, visited),
        .set_filter => |x| return (try varReadMaskRec(a, x.set, visited)) | try varReadMaskRec(a, x.pred, visited),
        .set_map => |x| {
            var m: u64 = 0;
            for (x.binds) |b| m |= try varReadMaskRec(a, b.set, visited);
            m |= try varReadMaskRec(a, x.e, visited);
            return m;
        },
        .record, .record_set => |fs| {
            var m: u64 = 0;
            for (fs) |f| m |= try varReadMaskRec(a, f.e, visited);
            return m;
        },
        .func => |f| {
            var m: u64 = 0;
            for (f.binds) |b| m |= try varReadMaskRec(a, b.set, visited);
            m |= try varReadMaskRec(a, f.body, visited);
            return m;
        },
        .func_set => |fs| return (try varReadMaskRec(a, fs.dom, visited)) | try varReadMaskRec(a, fs.rng, visited),
        .apply => |ap| {
            var m = try varReadMaskRec(a, ap.f, visited);
            for (ap.args) |arg| m |= try varReadMaskRec(a, arg, visited);
            return m;
        },
        .dot => |d| return varReadMaskRec(a, d.e, visited),
        .except => |ex| {
            var m = try varReadMaskRec(a, ex.f, visited);
            for (ex.updates) |u| {
                for (u.path) |pe| if (pe == .index) for (pe.index) |ix| {
                    m |= try varReadMaskRec(a, ix, visited);
                };
                m |= try varReadMaskRec(a, u.val, visited);
            }
            return m;
        },
        .action_sq, .action_angle => |as| return (try varReadMaskRec(a, as.a, visited)) | try varReadMaskRec(a, as.sub, visited),
        .fairness => |f| return (try varReadMaskRec(a, f.sub, visited)) | try varReadMaskRec(a, f.a, visited),
        .lambda => |d| return varReadMaskRec(a, d.body, visited),
    }
}

pub const DomInfo = struct {
    elem: *const Ty,
    vals: []const Value,
    wide: bool,
};

pub const LayoutPlan = struct {
    vty: []const *const Ty,
    doms: []const DomInfo,
    seq_max: []const ?u32,
    hints: []const ?*Node,
    var_b: []const IntBounds,
    fn_b: []const IntBounds,
    fn2_b: []const IntBounds,
    field_b: std.AutoHashMapUnmanaged(u64, IntBounds),
};

/// Runs the static type, finite-domain, and packing-bound inference passes
/// without emitting Zig source, so the packed-state bytecode VM shares the
/// exact same state layout planner as `-compiled`.
pub fn inferLayout(a: std.mem.Allocator, p: *E.Program) Err!?LayoutPlan {
    var c = try Compiler.create(a, p);
    findCands(&c) catch return null;
    var filled = false;
    var promoted_wide = false;
    while (true) {
        var iter: usize = 0;
        while (true) : (iter += 1) {
            c.changed = false;
            c.restart = false;
            if ((genOrDrop(&c) catch return null) == null) continue;
            if (c.restart) {
                if (iter > 200) return null;
                @memset(c.vty, t_unknown);
                @memset(c.wide_var_dom, null);
                c.recops.clearRetainingCapacity();
                continue;
            }
            if (!c.changed) break;
            if (iter > 60) return null;
        }
        if (!filled) {
            filled = true;
            var some = false;
            for (c.vty) |*t| if (t.*.* != .unknown) {
                const u = c.fill(t.*) catch return null;
                if (tyEql(u, t.*)) continue;
                t.* = u;
                some = true;
            };
            if (some) continue;
        }
        for (c.vty) |t| if (!known(t)) return null;
        if (!promoted_wide) {
            promoted_wide = true;
            if (promoteWideBitSets(&c) catch return null) {
                c.hoisted.clearRetainingCapacity();
                c.hty.clearRetainingCapacity();
                c.recops.clearRetainingCapacity();
                c.recfns.clearRetainingCapacity();
                continue;
            }
        }
        break;
    }

    const hints = try a.alloc(?*Node, c.vty.len);
    @memset(hints, null);
    for (c.cands.items) |cd| {
        if (cd.excluded) continue;
        if (cd.in_cfg or std.mem.indexOf(u8, cd.name, "TypeOK") != null or std.mem.indexOf(u8, cd.name, "TypeInv") != null) {
            collectDenseMemHints(&c, cd.node, 0, hints);
        }
    }
    var pb = PackBounds{
        .var_b = try a.alloc(IntBounds, c.vty.len),
        .fn_b = try a.alloc(IntBounds, c.vty.len),
        .fn2_b = try a.alloc(IntBounds, c.vty.len),
        .seq_max = try a.alloc(?u32, c.vty.len),
    };
    @memset(pb.var_b, .{});
    @memset(pb.fn_b, .{});
    @memset(pb.fn2_b, .{});
    @memset(pb.seq_max, null);
    for (c.cands.items) |cd| {
        if (cd.excluded) continue;
        if (cd.in_cfg or std.mem.indexOf(u8, cd.name, "TypeOK") != null or std.mem.indexOf(u8, cd.name, "TypeInv") != null) {
            collectSeqMaxBounds(&c, cd.node, 0, pb.seq_max);
        }
    }
    for (c.p.constraints) |cn| collectSeqMaxBounds(&c, cn, 0, pb.seq_max);
    collectPackBounds(&c, c.p.init, 0, &pb) catch {};
    collectPackBounds(&c, c.p.next, 0, &pb) catch {};
    for (c.cands.items) |cd| {
        if (cd.excluded or !cd.in_cfg) continue;
        collectPackBounds(&c, cd.node, 0, &pb) catch {};
    }

    const doms = try a.alloc(DomInfo, c.doms.items.len);
    for (c.doms.items, doms) |d, *dst| {
        dst.* = .{ .elem = d.elem, .vals = d.vals, .wide = d.wide };
    }
    return .{
        .vty = c.vty,
        .doms = doms,
        .seq_max = pb.seq_max,
        .hints = hints,
        .var_b = pb.var_b,
        .fn_b = pb.fn_b,
        .fn2_b = pb.fn2_b,
        .field_b = pb.field_b,
    };
}
