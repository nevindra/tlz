//! Name resolution, expression evaluation and TLC-style action enumeration.
//!
//! Successor generation follows TLC's getNextStates: in an action, a
//! disjunction (bulleted or infix) branches, \E branches per element, IF and
//! CASE pick a branch, LET and user-defined operators are expanded in place,
//! `x' = e` / `x' \in S` assign an unassigned primed variable, UNCHANGED
//! assigns, and anything else is a guard. Every branch that assigns all
//! variables is one generated state, which is how TLC counts them.

const std = @import("std");
const hint = @import("hint.zig");
const ast = @import("ast.zig");
const Sym = @import("symmetry.zig");
const reduce = @import("reduce.zig");
const V = @import("value.zig");
const Value = V.Value;
const Node = ast.Node;

pub const Error = error{ EvalFailed, OutOfMemory };

// ---------------------------------------------------------------- interning

pub const Interner = struct {
    map: std.StringHashMapUnmanaged(u32) = .empty,
    names: std.ArrayList([]const u8) = .empty,

    pub fn id(in: *Interner, a: std.mem.Allocator, s: []const u8) !u32 {
        if (in.map.get(s)) |x| return x;
        const x: u32 = @intCast(in.names.items.len);
        try in.names.append(a, s);
        try in.map.put(a, s, x);
        return x;
    }
};

// ----------------------------------------------------------------- program

pub const SpinLock = struct {
    f: std.atomic.Value(bool) = .init(false),
    pub fn lock(l: *SpinLock) void {
        while (l.f.swap(true, .acquire)) std.atomic.spinLoopHint();
    }
    pub fn unlock(l: *SpinLock) void {
        l.f.store(false, .release);
    }
};

/// Per-Program mutable runtime state shared across worker threads of a single
/// model-checking run (zero process-global state, safe for concurrent specs).
pub const Runtime = struct {
    lazy_lock: SpinLock = .{},
    lazy_arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(std.heap.smp_allocator),
    intern_lock: SpinLock = .{},
    regs_lock: SpinLock = .{},
    regs_arena: std.heap.ArenaAllocator = std.heap.ArenaAllocator.init(std.heap.smp_allocator),
    regs: [256]?Value = @splat(null),
    random_gen: std.Random.DefaultPrng = undefined,
    random_set: bool = false,

    pub fn deinit(r: *Runtime) void {
        r.lazy_arena.deinit();
        r.regs_arena.deinit();
    }
};

pub const Program = struct {
    a: std.mem.Allocator, // lives as long as the program
    m: ast.Module,
    /// Source files for this spec (files[0] is the root module, files[1..] are
    /// EXTENDS/INSTANCE modules indexed by `line / ast.line_stride`).
    src_files: []const ast.SrcFile = &.{},
    intern: Interner = .{},
    consts: []Value = &.{},
    init: *Node = undefined,
    next: *Node = undefined,
    invariants: []*Node = &.{},
    invariant_names: []const []const u8 = &.{},
    /// the cfg's CONSTRAINT (state predicates) and ACTION_CONSTRAINT (actions)
    constraints: []*Node = &.{},
    constraint_names: []const []const u8 = &.{},
    action_constraints: []*Node = &.{},
    action_constraint_names: []const []const u8 = &.{},
    /// the module's name, for messages
    var_names: []const []const u8 = &.{},
    /// SurfaceMap: true for `.tlz` `Table[K, V]` variables lowered with `[__present, __val]` slots
    table_vars: []const bool = &.{},
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    /// the unknown name of an "unknown identifier" error, and a suggestion
    err_name: []const u8 = "",
    err_hint: ?[]const u8 = null,
    /// VIEW (cfg): states with the same value of it are the same state
    view: ?*Node = null,
    /// ALIAS (cfg): record expression rendered alongside counterexample trace steps
    alias: ?*Node = null,
    /// POSTCONDITION (cfg): predicate evaluated after the full search completes
    postcondition: ?*Node = null,
    postcondition_name: []const u8 = "",
    /// SYMMETRY (cfg): the permutation group (see symmetry.zig)
    sym: Sym.Group = .{},
    /// #72 (-auto-canonicalize): provably sound dead-variable canonicalization rules
    dead_rules: []const reduce.DeadRule = &.{},
    /// #54 (-por): sound static Partial Order Reduction plan (Sleep-Set + Ample-Set)
    por: ?reduce.PorPlan = null,
    /// RandomElement's generator (-seed)
    seed: u64 = 0,
    /// TLCGet("config"): how the run searches
    workers: u32 = 1,
    simulate: bool = false,
    /// Per-program mutable runtime state (lazy constants, string intern lock, TLC registers, PRNG).
    rt: Runtime = .{},

    pub fn deinit(p: *Program) void {
        p.rt.deinit();
    }

    pub fn failAt(p: *Program, line: u32, comptime fmt: []const u8, args: anytype) error{ResolveFailed} {
        p.err_msg = std.fmt.allocPrint(p.a, fmt, args) catch "out of memory";
        p.err_line = line;
        return error.ResolveFailed;
    }
};

const builtins = std.StaticStringMap(ast.Builtin).initComptime(.{
    .{ "Nat", .nat },
    .{ "Int", .int },
    .{ "STRING", .string_set },
    .{ "Cardinality", .cardinality },
    .{ "Len", .len },
    .{ "Append", .append },
    .{ "Head", .head },
    .{ "Tail", .tail },
    .{ "Seq", .seq_set },
    .{ "SubSeq", .subseq },
    .{ "IsFiniteSet", .is_finite_set },
    .{ "Print", .print },
    .{ "PrintT", .print_t },
    .{ "Assert", .assert },
    .{ "ToString", .to_string },
    .{ "TLCGet", .tlc_get },
    .{ "TLCSet", .tlc_set },
    .{ "RandomElement", .random_element },
    .{ "Permutations", .permutations },
    .{ "SortSeq", .sort_seq },
    .{ "SelectSeq", .select_seq },
    .{ ast.unbounded_set, .unbounded },
    .{ "\\o", .concat },
    .{ "\\circ", .concat },
    .{ "\\cdot", .cdot },
    .{ "CHOOSE x : x \\notin", .none_of },
    .{ "TLZ_RECOVERABLE", .tlz_recoverable },
    .{ "TLZ_WITHIN_LEADSTO", .tlz_within_leadsto },
    .{ "TLZ_WITHIN_EVENTUALLY", .tlz_within_eventually },
});

pub fn isBuiltin(name: []const u8) bool {
    return builtins.get(name) != null;
}

// ----------------------------------------------------------------- resolver

pub const Resolver = struct {
    p: *Program,
    scope: std.ArrayList([]const u8) = .empty,

    const RErr = error{ ResolveFailed, OutOfMemory };

    fn lookupLocal(r: *Resolver, name: []const u8) ?u32 {
        var i = r.scope.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, r.scope.items[i], name)) return @intCast(r.scope.items.len - 1 - i);
        }
        return null;
    }

    fn indexOf(list: []const []const u8, name: []const u8) ?u32 {
        for (list, 0..) |x, i| if (std.mem.eql(u8, x, name)) return @intCast(i);
        return null;
    }

    fn resolveName(r: *Resolver, name: []const u8, line: u32) RErr!ast.Ref {
        if (r.lookupLocal(name)) |i| return .{ .local = i };
        if (indexOf(r.p.m.variables, name)) |i| return .{ .variable = i };
        if (indexOf(r.p.m.constants, name)) |i| return .{ .constant = i };
        if (r.p.m.findDef(name)) |d| return .{ .op = d };
        if (builtins.get(name)) |b| return .{ .builtin = b };
        if (r.subexpression(name)) |d| return .{ .op = d };
        r.p.err_name = name;
        r.p.err_hint = r.suggest(name);
        return r.p.failAt(line, "unknown identifier '{s}'", .{name});
    }

    /// Name!k (Name!k!j ...): the k-th conjunct (or disjunct) of the
    /// definition Name, as a definition of its own.
    fn subexpression(r: *Resolver, name: []const u8) ?*ast.Def {
        const bang = std.mem.lastIndexOfScalar(u8, name, '!') orelse return null;
        const k = std.fmt.parseInt(usize, name[bang + 1 ..], 10) catch return null;
        const base = name[0..bang];
        const d = r.p.m.findDef(base) orelse r.subexpression(base) orelse return null;
        if (d.params.len != 0 or d.fn_binds != null or k == 0) return null;
        const parts = switch (d.body.data) {
            .conj => |xs| xs,
            .disj => |xs| xs,
            else => return null,
        };
        if (k > parts.len) return null;
        const sub = r.p.a.create(ast.Def) catch return null;
        sub.* = .{ .name = name, .params = &.{}, .body = parts[k - 1], .line = parts[k - 1].line };
        return sub;
    }

    /// "did you mean ...?" among the names visible here.
    fn suggest(r: *Resolver, name: []const u8) ?[]const u8 {
        const a = r.p.a;
        var cs: std.ArrayList([]const u8) = .empty;
        cs.appendSlice(a, r.scope.items) catch return null;
        cs.appendSlice(a, r.p.m.variables) catch return null;
        cs.appendSlice(a, r.p.m.constants) catch return null;
        for (r.p.m.defs) |d| cs.append(a, d.name) catch return null;
        cs.appendSlice(a, builtins.keys()) catch return null;
        return hint.didYouMean(a, name, cs.items);
    }

    fn push(r: *Resolver, name: []const u8) !void {
        try r.scope.append(r.p.a, name);
    }

    fn popN(r: *Resolver, n: usize) void {
        r.scope.items.len -= n;
    }

    fn binds(r: *Resolver, bs: []ast.Bind) RErr!usize {
        for (bs) |b| try r.node(b.set);
        var n: usize = 0;
        for (bs) |b| for (b.names) |name| {
            try r.push(name);
            n += 1;
        };
        return n;
    }

    pub fn def(r: *Resolver, d: *ast.Def) RErr!void {
        var pushed: usize = 0;
        for (d.params) |x| {
            try r.push(x);
            pushed += 1;
        }
        if (d.fn_binds) |bs| pushed += try r.binds(bs);
        try r.node(d.body);
        r.popN(pushed);
    }

    pub fn node(r: *Resolver, n: *Node) RErr!void {
        switch (n.data) {
            .num, .boolean, .boolean_set, .at => {},
            .str => |*s| s.id = try r.p.intern.id(r.p.a, s.text),
            .ident => |*x| x.ref = try r.resolveName(x.name, n.line),
            .app => |*x| {
                x.ref = try r.resolveName(x.name, n.line);
                for (x.args) |e| try r.node(e);
            },
            .prime => |e| try r.node(e),
            .unop => |x| try r.node(x.e),
            .binop => |x| {
                try r.node(x.l);
                try r.node(x.r);
            },
            .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| try r.node(e),
            .if_ => |x| {
                try r.node(x.c);
                try r.node(x.t);
                try r.node(x.e);
            },
            .case_ => |x| {
                for (x.arms) |arm| {
                    try r.node(arm.cond);
                    try r.node(arm.val);
                }
                if (x.other) |o| try r.node(o);
            },
            .let => |x| {
                for (x.defs) |d| {
                    try r.push(d.name); // visible to itself (recursive functions) and later defs
                    try r.def(d);
                }
                try r.node(x.body);
                r.popN(x.defs.len);
            },
            .exists, .forall => |x| {
                const k = try r.binds(x.binds);
                try r.node(x.body);
                r.popN(k);
            },
            .choose => |x| {
                try r.node(x.set);
                try r.push(x.name);
                try r.node(x.body);
                r.popN(1);
            },
            .set_filter => |x| {
                try r.node(x.set);
                try r.push(x.name);
                try r.node(x.pred);
                r.popN(1);
            },
            .set_map => |x| {
                const k = try r.binds(x.binds);
                try r.node(x.e);
                r.popN(k);
            },
            .func => |x| {
                const k = try r.binds(x.binds);
                try r.node(x.body);
                r.popN(k);
            },
            .record, .record_set => |fs| {
                for (fs) |*f| {
                    f.id = try r.p.intern.id(r.p.a, f.name);
                    try r.node(f.e);
                }
                // keys in value order, so building a record needs no sort
                std.sort.insertion(ast.Field, fs, {}, struct {
                    fn lt(_: void, x: ast.Field, y: ast.Field) bool {
                        return x.id < y.id;
                    }
                }.lt);
                const ks = try r.p.a.alloc(Value, fs.len);
                for (fs, ks) |f, *k| k.* = .{ .str = f.id };
                n.cache = V.shapes.intern(ks);
            },
            .func_set => |x| {
                try r.node(x.dom);
                try r.node(x.rng);
            },
            .apply => |x| {
                try r.node(x.f);
                for (x.args) |e| try r.node(e);
            },
            .dot => |*x| {
                x.id = try r.p.intern.id(r.p.a, x.field);
                try r.node(x.e);
            },
            .except => |x| {
                try r.node(x.f);
                for (x.updates) |u| {
                    for (u.path) |*pe| switch (pe.*) {
                        .index => |args| for (args) |e| try r.node(e),
                        .field => |*f| f.id = try r.p.intern.id(r.p.a, f.name),
                    };
                    try r.node(u.val);
                }
            },
            .action_sq, .action_angle => |x| {
                try r.node(x.a);
                try r.node(x.sub);
            },
            .fairness => |x| {
                try r.node(x.a);
                try r.node(x.sub);
            },
            .lambda => |d| try r.def(d),
        }
    }
};

/// TRUE when evaluating n can read a state variable.
/// Marks every module definition n refers to, directly or not, as used.
pub fn markUsed(n: *Node) void {
    walk(*Node, n);
}

pub fn markDef(d: *ast.Def) void {
    if (d.used) return;
    d.used = true;
    walk(*Node, d.body);
    if (d.fn_binds) |bs| for (bs) |b| walk(*Node, b.set);
}

/// Visits the nodes and definitions in x (a node's payload, or a part of it).
fn walk(comptime T: type, x: T) void {
    switch (@typeInfo(T)) {
        .pointer => |p| switch (p.size) {
            .one => if (p.child == Node) {
                switch (x.data) {
                    inline else => |payload| walk(@TypeOf(payload), payload),
                }
            } else if (p.child == ast.Def) markDef(x),
            .slice => if (p.child != u8 and p.child != []const u8) for (x) |e| walk(p.child, e),
            else => {},
        },
        .optional => |o| if (x) |v| walk(o.child, v),
        .@"struct" => |s| inline for (s.field_names, s.field_types) |f, FT| walk(FT, @field(x, f)),
        .@"union" => switch (x) {
            inline else => |payload| walk(@TypeOf(payload), payload),
        },
        else => {},
    }
}

pub fn readsState(n: *const Node) bool {
    return readsStateImpl(n, true);
}

/// TRUE when n genuinely depends on a state variable (ignores impure builtins
/// like RandomElement / TLCGet that are valid in constant expressions).
pub fn readsStateVar(n: *const Node) bool {
    return readsStateImpl(n, false);
}

fn readsStateImpl(n: *const Node, comptime impure: bool) bool {
    return switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at => false,
        .ident => |x| refReadsState(x.ref, impure),
        .app => |x| blk: {
            if (refReadsState(x.ref, impure)) break :blk true;
            for (x.args) |e| if (readsStateImpl(e, impure)) break :blk true;
            break :blk false;
        },
        .prime => true,
        .unop => |x| x.op == .unchanged or readsStateImpl(x.e, impure),
        .binop => |x| readsStateImpl(x.l, impure) or readsStateImpl(x.r, impure),
        .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| {
            if (readsStateImpl(e, impure)) break true;
        } else false,
        .if_ => |x| readsStateImpl(x.c, impure) or readsStateImpl(x.t, impure) or readsStateImpl(x.e, impure),
        .case_ => |x| blk: {
            for (x.arms) |arm| if (readsStateImpl(arm.cond, impure) or readsStateImpl(arm.val, impure)) break :blk true;
            break :blk if (x.other) |o| readsStateImpl(o, impure) else false;
        },
        .let => |x| blk: {
            for (x.defs) |d| {
                if (d.fn_binds) |bs| if (bindsRead(bs, impure)) break :blk true;
                if (readsStateImpl(d.body, impure)) break :blk true;
            }
            break :blk readsStateImpl(x.body, impure);
        },
        .exists, .forall => |x| bindsRead(x.binds, impure) or readsStateImpl(x.body, impure),
        .choose => |x| readsStateImpl(x.set, impure) or readsStateImpl(x.body, impure),
        .set_filter => |x| readsStateImpl(x.set, impure) or readsStateImpl(x.pred, impure),
        .set_map => |x| bindsRead(x.binds, impure) or readsStateImpl(x.e, impure),
        .func => |x| bindsRead(x.binds, impure) or readsStateImpl(x.body, impure),
        .record, .record_set => |fs| for (fs) |f| {
            if (readsStateImpl(f.e, impure)) break true;
        } else false,
        .func_set => |x| readsStateImpl(x.dom, impure) or readsStateImpl(x.rng, impure),
        .apply => |x| readsStateImpl(x.f, impure) or for (x.args) |e| {
            if (readsStateImpl(e, impure)) break true;
        } else false,
        .dot => |x| readsStateImpl(x.e, impure),
        .except => |x| blk: {
            if (readsStateImpl(x.f, impure)) break :blk true;
            for (x.updates) |u| {
                if (readsStateImpl(u.val, impure)) break :blk true;
                for (u.path) |pe| if (pe == .index) for (pe.index) |e| if (readsStateImpl(e, impure)) break :blk true;
            }
            break :blk false;
        },
        .action_sq, .action_angle, .fairness => true,
        .lambda => |d| readsStateImpl(d.body, impure),
    };
}

/// TRUE when n refers to no bound variable from outside itself and no @.
pub fn closed(n: *const Node, inner: u32) bool {
    return closedIn(n, inner, std.math.maxInt(u32));
}

/// TRUE when n refers to none of the k bound variables nearest outside it
/// (locals inner .. inner+k-1 where it stands), and has no @.
pub fn closedIn(n: *const Node, inner: u32, k: u32) bool {
    return switch (n.data) {
        .num, .str, .boolean, .boolean_set => true,
        .at => false,
        .ident => |x| x.ref != .local or !boundIn(x.ref.local, inner, k),
        .app => |x| blk: {
            if (x.ref == .local and boundIn(x.ref.local, inner, k)) break :blk false;
            for (x.args) |e| if (!closedIn(e, inner, k)) break :blk false;
            break :blk true;
        },
        .prime => |e| closedIn(e, inner, k),
        .unop => |x| closedIn(x.e, inner, k),
        .binop => |x| closedIn(x.l, inner, k) and closedIn(x.r, inner, k),
        .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| {
            if (!closedIn(e, inner, k)) break false;
        } else true,
        .if_ => |x| closedIn(x.c, inner, k) and closedIn(x.t, inner, k) and closedIn(x.e, inner, k),
        .case_ => |x| blk: {
            for (x.arms) |arm| if (!closedIn(arm.cond, inner, k) or !closedIn(arm.val, inner, k)) break :blk false;
            break :blk if (x.other) |o| closedIn(o, inner, k) else true;
        },
        .let => |x| blk: {
            const nd: u32 = @intCast(x.defs.len);
            for (x.defs, 0..) |d, i| {
                // a LET definition sees the defs before it, itself (i + 1 total), and its params
                const visible: u32 = @intCast(i + 1);
                const extra: u32 = @intCast(d.params.len + if (d.fn_binds) |bs| countBindNames(bs) else 0);
                if (!closedIn(d.body, inner + visible + extra, k)) break :blk false;
                if (d.fn_binds) |bs| for (bs) |b| if (!closedIn(b.set, inner + visible + @as(u32, @intCast(d.params.len)), k)) break :blk false;
            }
            break :blk closedIn(x.body, inner + nd, k);
        },
        .exists, .forall => |x| bindsClosed(x.binds, inner, k) and closedIn(x.body, inner + countBindNames(x.binds), k),
        .choose => |x| closedIn(x.set, inner, k) and closedIn(x.body, inner + 1, k),
        .set_filter => |x| closedIn(x.set, inner, k) and closedIn(x.pred, inner + 1, k),
        .set_map => |x| bindsClosed(x.binds, inner, k) and closedIn(x.e, inner + countBindNames(x.binds), k),
        .func => |x| bindsClosed(x.binds, inner, k) and closedIn(x.body, inner + countBindNames(x.binds), k),
        .record, .record_set => |fs| for (fs) |f| {
            if (!closedIn(f.e, inner, k)) break false;
        } else true,
        .func_set => |x| closedIn(x.dom, inner, k) and closedIn(x.rng, inner, k),
        .apply => |x| closedIn(x.f, inner, k) and for (x.args) |e| {
            if (!closedIn(e, inner, k)) break false;
        } else true,
        .dot => |x| closedIn(x.e, inner, k),
        .except => |x| blk: {
            if (!closedIn(x.f, inner, k)) break :blk false;
            for (x.updates) |u| {
                // @ inside an update value is bound by the EXCEPT itself
                if (!closedAt(u.val, inner, k)) break :blk false;
                for (u.path) |pe| if (pe == .index) for (pe.index) |e| if (!closedIn(e, inner, k)) break :blk false;
            }
            break :blk true;
        },
        .action_sq, .action_angle, .fairness => false,
        .lambda => |d| closedIn(d.body, inner + @as(u32, @intCast(d.params.len)), k),
    };
}

fn boundIn(local: u32, inner: u32, k: u32) bool {
    return local >= inner and local - inner < k;
}

fn closedAt(n: *const Node, inner: u32, k: u32) bool {
    if (n.data == .at) return true;
    return closedIn(n, inner, k);
}

fn bindsClosed(bs: []ast.Bind, inner: u32, k: u32) bool {
    for (bs) |b| if (!closedIn(b.set, inner, k)) return false;
    return true;
}

pub fn countBindNames(bs: []ast.Bind) u32 {
    var k: u32 = 0;
    for (bs) |b| k += @intCast(b.names.len);
    return k;
}

/// Computes every closed, state-independent subexpression once (top-down,
/// largest first). Evaluation errors just leave the node alone.
pub fn fold(p: *Program, n: *Node) void {
    if (n.data == .unop and n.data.unop.op == .unchanged and n.aux == null) {
        var l: std.ArrayList(u32) = .empty;
        if (unchangedVars(p.a, n.data.unop.e, &l)) |_| {
            if (p.a.create([]const u32)) |slot| {
                slot.* = l.items;
                n.aux = @ptrCast(slot);
            } else |_| {}
        } else |_| {}
    }
    if (n.data == .exists and n.aux == null) {
        if (hoistOf(p.a, n.data.exists)) |h| n.aux = @ptrCast(h) else |_| {}
    }
    switch (n.data) {
        .num, .str, .boolean, .at, .action_sq, .action_angle, .fairness => {},
        else => if (closed(n, 0) and !readsState(n) and !hasAt(n)) {
            // evaluated in scratch memory: only the value is kept
            var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer scratch.deinit();
            var c = Ctx{ .p = p, .a = scratch.allocator(), .next = &.{}, .precompute = true };
            if (c.eval(n, null)) |v| {
                const slot = p.a.create(Value) catch return;
                slot.* = V.copyTo(p.a, v) catch return;
                n.kval = slot;
                return;
            } else |_| {}
        },
    }
    forChildren(p, n);
}

fn hasAt(n: *const Node) bool {
    return switch (n.data) {
        .at => true,
        .except => true, // conservative
        else => false,
    };
}

/// The guards an action \E starts with: the leading conjuncts of its body, or
/// of the body of the operator its body calls, each with the last bound
/// variable (in binding order) it reads. A guard that reads none has the same
/// value for every binding: when it fails for the first one, the \E has no
/// step at all. One that reads only the first j+1 variables has the same value
/// while they stay: when it fails, the bindings that differ from this one
/// only in the later variables are skipped (act).
///   Spool(s, f, a) == ~queued /\ ..      under \E s, f, a: one test, not one per triple
///   \E s \in Specs, b \in Builds : Signable(s) /\ ..: one test per s, not per (s, b)
pub const Hoist = struct {
    /// the call (an operator name, or one applied to arguments) the body is,
    /// whose operator's body the guards start; null: they start the body itself
    call: ?*Node,
    guards: []const *Node,
    /// per guard: the last bound variable it reads (its position among the
    /// \E's names), none_read if none; never decreasing along the guards
    levels: []const i32,
    /// the largest level: none_read when every guard reads no bound variable
    max_level: i32,
};

pub const none_read: i32 = -1;

fn hoistOf(a: std.mem.Allocator, q: ast.Quant) !*const Hoist {
    for (q.binds) |b| if (b.pattern != null) return error.NoHoist;
    const k = countBindNames(q.binds);
    var call: ?*Node = null;
    var xs: []*Node = undefined;
    // per parameter of the called operator: the last bound variable its argument reads
    var arg_levels: []i32 = &.{};
    switch (q.body.data) {
        .conj => |cs| xs = cs,
        .ident, .app => {
            const ref, const args: []*Node = switch (q.body.data) {
                .ident => |x| .{ x.ref, &.{} },
                .app => |x| .{ x.ref, x.args },
                else => unreachable,
            };
            if (ref != .op) return error.NoHoist;
            const d = ref.op;
            if (d.fn_binds != null or args.len != d.params.len or d.body.data != .conj) return error.NoHoist;
            arg_levels = try a.alloc(i32, args.len);
            for (args, arg_levels) |arg, *l| l.* = lastRead(arg, 0, k);
            call = q.body;
            xs = d.body.data.conj;
        },
        else => return error.NoHoist,
    }
    var g = Guards{ .k = k, .inline_body = call == null, .arg_levels = arg_levels };
    _ = try g.collect(a, xs);
    if (g.guards.items.len == 0) return error.NoHoist;
    const h = try a.create(Hoist);
    h.* = .{ .call = call, .guards = g.guards.items, .levels = g.levels.items, .max_level = g.levels.items[g.levels.items.len - 1] };
    return h;
}

/// TRUE when d assigns nothing and reads no next state: no prime, UNCHANGED,
/// [A]_v, <<A>>_v or fairness in its body or in what it calls, and no
/// operator parameter. act would only test a call of it, so the call can be
/// tested as a Boolean. Kept in d.no_action; called before the search only.
pub fn defNoAction(d: *ast.Def) bool {
    switch (d.no_action) {
        .yes => return true,
        .no => return false,
        .busy => return true, // recursion: decided by the rest of the body
        .unknown => {},
    }
    if (d.higherOrder()) {
        d.no_action = .no;
        return false;
    }
    d.no_action = .busy;
    var ok = noActionIn(*Node, d.body);
    if (d.fn_binds) |bs| ok = ok and noActionIn([]ast.Bind, bs);
    d.no_action = if (ok) .yes else .no;
    return ok;
}

fn noActionIn(comptime T: type, x: T) bool {
    switch (@typeInfo(T)) {
        .pointer => |p| switch (p.size) {
            .one => {
                if (p.child == Node) return noActionNode(x);
                if (p.child == ast.Def) return defNoAction(x);
                return true;
            },
            .slice => {
                if (p.child == u8 or p.child == []const u8) return true;
                for (x) |e| if (!noActionIn(p.child, e)) return false;
                return true;
            },
            else => return true,
        },
        .optional => |o| return if (x) |v| noActionIn(o.child, v) else true,
        .@"struct" => |s| {
            inline for (s.field_names, s.field_types) |f, FT| if (!noActionIn(FT, @field(x, f))) return false;
            return true;
        },
        .@"union" => switch (x) {
            inline else => |payload| return noActionIn(@TypeOf(payload), payload),
        },
        else => return true,
    }
}

pub fn noActionNode(n: *Node) bool {
    switch (n.data) {
        .prime, .action_sq, .action_angle, .fairness => return false,
        .unop => |u| if (u.op == .unchanged) return false,
        .app => |ap| if (ap.ref == .builtin and ap.ref.builtin == .cdot) return false,
        else => {},
    }
    switch (n.data) {
        inline else => |payload| return noActionIn(@TypeOf(payload), payload),
    }
}

/// TRUE when act would only test g (see plainGuard), or g calls a definition
/// that assigns nothing (defNoAction) with arguments that are not primed.
fn testableGuard(g: *const Node, env: Env, init_mode: bool) bool {
    if (plainGuard(g, env, init_mode)) return true;
    const ref, const args: []*Node = switch (g.data) {
        .ident => |x| .{ x.ref, &.{} },
        .app => |x| .{ x.ref, x.args },
        else => return false,
    };
    if (ref != .op or ref.op.no_action != .yes) return false;
    for (args) |arg| {
        if (hasPrime(arg)) return false;
        if (arg.data == .ident and arg.data.ident.ref == .local and lookup(env, arg.data.ident.ref.local).b == .expr) return false;
    }
    return true;
}

/// The last of the k bound variables (locals inner+k-1 .. inner, in binding
/// order) that n reads, none_read if none.
fn lastRead(n: *const Node, inner: u32, k: u32) i32 {
    var j = k;
    while (j > 0) {
        j -= 1;
        if (!closedIn(n, inner + (k - 1 - j), 1)) return @intCast(j);
    }
    return none_read;
}

const Guards = struct {
    k: u32,
    inline_body: bool,
    arg_levels: []const i32,
    guards: std.ArrayList(*Node) = .empty,
    levels: std.ArrayList(i32) = .empty,

    /// Appends, in order, the conjuncts xs starts with, looking into one that is
    /// itself a conjunction (`/\ a /\ b` on one line). The list stops (FALSE) at
    /// one that reads the last bound variable (it is tested once per binding
    /// anyway), or fewer of them than the guard before it (testing it earlier
    /// could fail where that guard would have stopped first).
    fn collect(g: *Guards, a: std.mem.Allocator, xs: []*Node) !bool {
        for (xs) |x| {
            if (x.data == .conj) {
                if (!try g.collect(a, x.data.conj)) return false;
                continue;
            }
            const l = g.level(x);
            if (l == @as(i32, @intCast(g.k)) - 1) return false;
            // decided here, before the search: testableGuard only reads it
            const ref: ?ast.Ref = switch (x.data) {
                .ident => |r| r.ref,
                .app => |r| r.ref,
                else => null,
            };
            if (ref) |r| if (r == .op) {
                _ = defNoAction(r.op);
            };
            if (g.levels.items.len > 0 and l < g.levels.items[g.levels.items.len - 1]) return false;
            try g.guards.append(a, x);
            try g.levels.append(a, l);
        }
        return true;
    }

    /// The last bound variable x reads: in the body itself, directly; in the
    /// operator's body, through the arguments of the parameters it reads.
    fn level(g: *const Guards, x: *const Node) i32 {
        if (g.inline_body) return lastRead(x, 0, g.k);
        var l: i32 = none_read;
        const n = g.arg_levels.len;
        for (g.arg_levels, 0..) |al, i| {
            if (al > l and !closedIn(x, @intCast(n - 1 - i), 1)) l = al;
        }
        return l;
    }
};

fn foldBinds(p: *Program, bs: []ast.Bind) void {
    for (bs) |b| fold(p, b.set);
}

fn lazyMember(n: *const Node) bool {
    return switch (n.data) {
        .func_set, .record_set, .product => true,
        .unop => |u| u.op == .subset,
        else => false,
    };
}

fn forChildren(p: *Program, n: *Node) void {
    switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at, .ident => {},
        .app => |x| for (x.args) |e| fold(p, e),
        .prime => |e| fold(p, e),
        .unop => |x| fold(p, x.e),
        .binop => |x| {
            fold(p, x.l);
            // x \in [S -> T], SUBSET S, S \X T, [a : S]: membership is tested
            // without building the set (it can be huge), so only its parts
            // are folded; x' \in .. enumerates it, so that one is kept
            if ((x.op == .in or x.op == .notin) and !hasPrime(x.l) and lazyMember(x.r)) forChildren(p, x.r) else fold(p, x.r);
        },
        .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| fold(p, e),
        .if_ => |x| {
            fold(p, x.c);
            fold(p, x.t);
            fold(p, x.e);
        },
        .case_ => |x| {
            for (x.arms) |arm| {
                fold(p, arm.cond);
                fold(p, arm.val);
            }
            if (x.other) |o| fold(p, o);
        },
        .let => |x| {
            for (x.defs) |d| {
                if (d.fn_binds) |bs| foldBinds(p, bs);
                fold(p, d.body);
            }
            fold(p, x.body);
        },
        .exists, .forall => |x| {
            foldBinds(p, x.binds);
            fold(p, x.body);
        },
        .choose => |x| {
            fold(p, x.set);
            fold(p, x.body);
        },
        .set_filter => |x| {
            fold(p, x.set);
            fold(p, x.pred);
        },
        .set_map => |x| {
            foldBinds(p, x.binds);
            fold(p, x.e);
        },
        .func => |x| {
            foldBinds(p, x.binds);
            fold(p, x.body);
        },
        .record, .record_set => |fs| for (fs) |f| fold(p, f.e),
        .func_set => |x| {
            fold(p, x.dom);
            fold(p, x.rng);
        },
        .apply => |x| {
            fold(p, x.f);
            for (x.args) |e| fold(p, e);
        },
        .dot => |x| fold(p, x.e),
        .except => |x| {
            fold(p, x.f);
            for (x.updates) |u| {
                for (u.path) |pe| if (pe == .index) for (pe.index) |e| fold(p, e);
                fold(p, u.val);
            }
        },
        .action_sq, .action_angle => |x| fold(p, x.a),
        .fairness => |x| fold(p, x.a),
        .lambda => |d| fold(p, d.body),
    }
}

fn bindsRead(bs: []ast.Bind, comptime impure: bool) bool {
    for (bs) |b| if (readsStateImpl(b.set, impure)) return true;
    return false;
}

fn refReadsState(r: ast.Ref, comptime impure: bool) bool {
    return switch (r) {
        .variable => true,
        .op => |d| defReadsState(d, impure),
        // output and the level depend on when/where they are evaluated: never fold them
        .builtin => |b| impure and switch (b) {
            .print, .print_t, .assert, .tlc_get, .tlc_set, .random_element => true,
            else => false,
        },
        else => false,
    };
}

fn defReadsState(d: *ast.Def, comptime impure: bool) bool {
    if (impure and d.analysed) return !d.constant_level;
    if (d.analysing) return false; // recursion: decided by the rest of the body
    d.analysing = true;
    var reads = readsStateImpl(d.body, impure);
    if (d.fn_binds) |bs| reads = reads or bindsRead(bs, impure);
    d.analysing = false;
    if (impure) {
        d.analysed = true;
        d.constant_level = !reads;
    }
    return reads;
}

// ---------------------------------------------------------------- evaluation

pub const Binding = union(enum) {
    val: Value,
    op: struct { def: *ast.Def, env: Env },
    /// an argument evaluated where it is used (call by name, as TLC does), for
    /// an action operator given x' (or, in Init, a variable) before it is assigned
    expr: struct { n: *Node, env: Env },
};

/// Contains a prime (x' or an action of its own).
pub fn hasPrime(n: *const Node) bool {
    return switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at => false,
        .ident => |x| x.ref == .op and x.ref.op.no_action != .yes,
        .prime, .action_sq, .action_angle, .fairness => true,
        .unop => |x| x.op == .unchanged or hasPrime(x.e),
        .binop => |x| hasPrime(x.l) or hasPrime(x.r),
        .app => |x| (x.ref == .builtin and x.ref.builtin == .cdot) or (x.ref == .op and x.ref.op.no_action != .yes) or for (x.args) |e| {
            if (hasPrime(e)) break true;
        } else false,
        .tuple, .set_enum, .conj, .disj => |xs| for (xs) |e| {
            if (hasPrime(e)) break true;
        } else false,
        .dot => |x| hasPrime(x.e),
        .apply => |x| hasPrime(x.f) or for (x.args) |e| {
            if (hasPrime(e)) break true;
        } else false,
        else => true, // conservative: evaluated where used
    };
}
pub const Frame = struct {
    b: Binding,
    next: Env,
    /// a LET definition without parameters: its value, once computed (see memoOk)
    memo: ?Value = null,
    /// the Ctx.gen it was made in: a value is kept in memo only by the same
    /// generation, so none outlives the scratch memory it lives in
    gen: u32 = 0,
};
pub const Env = ?*Frame;

pub fn lookup(env: Env, i: u32) *Frame {
    var f = env.?;
    var k = i;
    while (k > 0) : (k -= 1) f = f.next.?;
    return f;
}

pub const not_precomputed = "not precomputed";

/// A loop over many values whose body leaves nothing behind (a Boolean, or
/// one of the values): the body runs on a copy of the Ctx with its own
/// memory, freed every few iterations.
const Scratch = struct {
    arena: *std.heap.ArenaAllocator,
    sub: Ctx,
    n: u32 = 0,

    /// the memory of the scopes at each depth, kept by each thread (a scope
    /// is entered often: a fresh arena would map and unmap pages each time)
    threadlocal var pool: [max_depth]?std.heap.ArenaAllocator = @splat(null);

    const min_len = 64;
    const every = 64;
    const max_depth = 8;

    /// A scope can be entered from c (not too deeply nested).
    fn ok(c: *const Ctx) bool {
        return c.gen + 1 < max_depth;
    }

    fn begin(sc: *Scratch, c: *const Ctx) void {
        const g = c.gen + 1;
        if (pool[g] == null) pool[g] = .init(std.heap.page_allocator);
        sc.* = .{ .arena = &pool[g].?, .sub = c.* };
        sc.sub.a = sc.arena.allocator();
        sc.sub.memo = .empty;
        sc.sub.call_memo = .empty;
        sc.sub.gen = c.gen + 1;
        sc.sub.gen_allocs[c.gen] = c.a;
        sc.sub.parent = c;
    }

    /// Between iterations.
    fn tick(sc: *Scratch) void {
        sc.n += 1;
        if (sc.n % every != 0) return;
        _ = sc.arena.reset(.retain_capacity);
        sc.sub.memo = .empty;
        sc.sub.call_memo = .empty;
    }

    /// Back to c, with what the body changed (reads of the next state, the
    /// error), but c's own memory and memos.
    fn end(sc: *Scratch, c: *Ctx) void {
        const a = c.a;
        const memo = c.memo;
        const call_memo = c.call_memo;
        const gen = c.gen;
        const parent = c.parent;
        c.* = sc.sub;
        c.a = a;
        c.memo = memo;
        c.call_memo = call_memo;
        c.gen = gen;
        c.parent = parent;
        c.err_msg = a.dupe(u8, sc.sub.err_msg) catch "evaluation failed";
        _ = sc.arena.reset(.{ .retain_with_limit = 1 << 20 });
    }
};

/// Releases thread-local quantifier scratch arenas before a worker thread exits.
pub fn deinitThreadScratch() void {
    for (&Scratch.pool) |*slot| {
        if (slot.*) |*ar| {
            ar.deinit();
            slot.* = null;
        }
    }
}

const CallMemo = struct { d: *ast.Def, env: Env = null, args: [max_memo_args]Value, v: Value };
const max_memo_args = 4;
/// calls kept per state: past this, a quantifier over a big set is calling
/// the operator with ever new arguments, and keeping them costs more than it saves
const max_call_memo = 4096;

/// An argument cheap enough to hash and compare on every call: a scalar or a
/// short tuple of scalars.
fn smallArg(v: Value) bool {
    return switch (v) {
        .boolean, .int, .str, .model => true,
        .seq => |xs| xs.len <= 4 and for (xs) |x| {
            if (x != .boolean and x != .int and x != .str and x != .model) break false;
        } else true,
        else => false,
    };
}

pub const Ctx = struct {
    p: *const Program,
    a: std.mem.Allocator, // scratch: reset by the caller between states
    cur: []const Value = &.{},
    next: []?Value,
    init_mode: bool = false,
    primed: bool = false,
    at: ?Value = null,
    /// Assigned variables in order, for backtracking (each variable is
    /// assigned at most once on a branch, so nvars entries suffice).
    trail: []u32 = &.{},
    trail_len: usize = 0,
    /// same[i]: next[i] was assigned by UNCHANGED, so it is cur[i] and its
    /// hash can be reused.
    same: []bool = &.{},
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    /// TLCGet("level"): the BFS level of the state being expanded (initial states: 1)
    level: u32 = 0,
    /// coverage: label of the action being enumerated (see `actLabel`), 0 = none yet
    cov_on: bool = false,
    cov_label: u32 = 0,
    cov_branch: bool = false,
    /// the name of the step is settled (see passesName)
    cov_fixed: bool = false,
    cov_root: ?*ast.Def = null,
    /// coverage: the arguments the labelled action operator was called with
    cov_args: []const Value = &.{},
    /// the last error was a primed variable read before it was assigned
    unassigned: bool = false,
    /// reads of the next state (and of @): a LET value that read none is kept
    next_reads: u32 = 0,
    /// evaluating ahead of the search (folding, constant definitions): a set
    /// past precompute_max elements is left to be built (or only tested for
    /// membership, as SUBSET usually is) when the search needs it
    precompute: bool = false,
    precompute_limit: usize = precompute_max,
    /// definitions without parameters already evaluated in this state (a Ctx
    /// belongs to one state); only those that read nothing of the next state
    memo: std.AutoHashMapUnmanaged(*ast.Def, Value) = .empty,
    /// scratch scopes entered (see Scratch): frames are stamped with it
    gen: u32 = 0,
    /// gen_allocs[g]: the memory of generation g < gen (where a value kept in
    /// one of its frames must be copied)
    gen_allocs: [Scratch.max_depth]std.mem.Allocator = undefined,
    /// the Ctx this scratch scope was entered from: its memo is read too
    parent: ?*const Ctx = null,
    /// the same for calls Op(a, b) with small arguments, by a hash of the call
    call_memo: std.AutoHashMapUnmanaged(u64, CallMemo) = .empty,
    /// non-null inside the right operand of `A \cdot B` when `A` left some
    /// variables unassigned in the intermediate state `t`
    cur_unset: ?[]const bool = null,

    /// ENABLED A in the current state: A has a step from it (a variable A
    /// leaves unassigned may take any value).
    fn enabled(c: *Ctx, n: *const Node, e: *Node, env: Env) Error!bool {
        if (c.init_mode or c.primed or c.cur.len == 0) return c.fail(n, "ENABLED where there is no current state", .{});
        const nv = c.p.var_names.len;
        var sub = Ctx{ .p = c.p, .a = c.a, .cur = c.cur, .level = c.level, .next = try c.a.alloc(?Value, nv), .gen = c.gen, .gen_allocs = c.gen_allocs, .parent = c };
        @memset(sub.next, null);
        sub.trail = try c.a.alloc(u32, nv + 1);
        sub.same = try c.a.alloc(bool, nv);
        @memset(sub.same, false);
        const Stop = struct {
            fn emit(_: *anyopaque, _: *Ctx) anyerror!void {
                return error.ActionEnabled;
            }
        };
        sub.act(e, env, null, .{ .ctx = undefined, .emit = Stop.emit }) catch |err| switch (err) {
            error.ActionEnabled => return true,
            error.EvalFailed => {
                c.err_msg = sub.err_msg;
                c.err_line = sub.err_line;
                return error.EvalFailed;
            },
            error.OutOfMemory => return error.OutOfMemory,
            else => return c.fail(n, "ENABLED: {s}", .{@errorName(err)}),
        };
        return false;
    }

    pub fn fail(c: *Ctx, n: *const Node, comptime fmt: []const u8, args: anytype) Error {
        c.err_msg = std.fmt.allocPrint(c.a, fmt, args) catch "evaluation failed";
        c.err_line = n.line;
        return error.EvalFailed;
    }

    pub fn push(c: *Ctx, env: Env, b: Binding) !Env {
        const f = try c.a.create(Frame);
        f.* = .{ .b = b, .next = env, .gen = c.gen };
        return f;
    }

    // ------------------------------------------------------------ expressions

    pub fn evalBool(c: *Ctx, n: *Node, env: Env) Error!bool {
        const v = try c.eval(n, env);
        if (v != .boolean) return c.fail(n, "expected a Boolean", .{});
        return v.boolean;
    }

    pub fn evalInt(c: *Ctx, n: *Node, env: Env) Error!i64 {
        const v = try c.eval(n, env);
        if (v != .int) return c.fail(n, "expected an integer", .{});
        return v.int;
    }

    pub fn evalSet(c: *Ctx, n: *Node, env: Env) Error![]const Value {
        const v = try c.eval(n, env);
        if (v != .set) return c.fail(n, "expected a set", .{});
        return v.set;
    }

    fn readVar(c: *Ctx, n: *Node, i: u32) Error!Value {
        if (c.init_mode or c.primed) {
            if (i >= c.next.len) return c.fail(n, "primed variable '{s}' cannot be evaluated in a state invariant (use PROPERTY [][...]_vars or always_step:)", .{c.p.var_names[i]});
            c.next_reads +%= 1;
            return c.next[i] orelse {
                c.unassigned = true;
                return c.fail(n, "variable '{s}' read before it is assigned", .{c.p.var_names[i]});
            };
        }
        // no state: an ASSUME, or a definition evaluated before the search
        if (i >= c.cur.len) return c.fail(n, "variable '{s}' read where there is no state (in an ASSUME?)", .{c.p.var_names[i]});
        if (c.cur_unset) |u| if (u[i]) return c.fail(n, "variable '{s}' not assigned by left operand of \\cdot", .{c.p.var_names[i]});
        return c.cur[i];
    }

    /// A constant definition too big to compute ahead of the search: computed
    /// once, when first needed, and kept for the rest of the run.
    fn lazyConst(c: *Ctx, d: *ast.Def) Error!Value {
        if (@atomicLoad(?*anyopaque, &d.cached, .acquire)) |ptr| return @as(*const Value, @ptrCast(@alignCast(ptr))).*;
        // in scratch memory: only the value is kept
        var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer scratch.deinit();
        // (in c's generation: scratch scopes it enters go deeper than c's)
        var sc = Ctx{ .p = c.p, .a = scratch.allocator(), .next = &.{}, .precompute = c.precompute, .precompute_limit = c.precompute_limit, .gen = c.gen, .gen_allocs = c.gen_allocs };
        const v = sc.eval(d.body, null) catch |e| {
            if (e == error.EvalFailed) {
                c.err_msg = try c.a.dupe(u8, sc.err_msg);
                c.err_line = sc.err_line;
            }
            return e;
        };
        const rt = @constCast(&c.p.rt);
        rt.lazy_lock.lock();
        defer rt.lazy_lock.unlock();
        if (d.cached) |ptr| return @as(*const Value, @ptrCast(@alignCast(ptr))).*;
        const a = rt.lazy_arena.allocator();
        const slot = a.create(Value) catch return error.OutOfMemory;
        slot.* = V.copyTo(a, v) catch return error.OutOfMemory;
        @atomicStore(?*anyopaque, &d.cached, @ptrCast(slot), .release);
        return slot.*;
    }

    /// Op(args) for a top-level Op: kept for this state when every argument
    /// is small and the call read nothing of the next state.
    fn callMemo(c: *Ctx, n: *Node, d: *ast.Def, args: []*Node, env: Env) Error!Value {
        if (c.primed or @atomicLoad(?*anyopaque, &d.cached, .acquire) != null or args.len == 0 or args.len > max_memo_args or args.len != d.params.len or d.higherOrder())
            return c.callOp(n, d, null, args, env);
        for (args) |arg| switch (arg.data) {
            .lambda => return c.callOp(n, d, null, args, env),
            .ident => |x| if (x.ref == .local and lookup(env, x.ref.local).b == .expr) return c.callOp(n, d, null, args, env),
            else => {},
        };
        var vals: [max_memo_args]Value = undefined;
        var small = true;
        var h: u64 = @intFromPtr(d);
        for (args, 0..) |arg, i| {
            vals[i] = try c.eval(arg, env);
            if (small and smallArg(vals[i])) h = V.hash(h, vals[i]) else small = false;
        }
        if (small) if (c.call_memo.get(h)) |m| if (m.d == d and for (0..args.len) |i| {
            if (!V.eql(m.args[i], vals[i])) break false;
        } else true) return m.v;
        var e: Env = null;
        for (0..args.len) |i| e = try c.push(e, .{ .val = vals[i] });
        const before = c.next_reads;
        const v = if (d.fn_binds) |bs| try c.buildFunc(bs, d.body, e) else try c.eval(d.body, e);
        if (small and c.next_reads == before and c.call_memo.count() < max_call_memo) try c.call_memo.put(c.a, h, .{ .d = d, .args = vals, .v = v });
        return v;
    }

    fn callOp(c: *Ctx, n: *Node, d: *ast.Def, closure_env: Env, args: []*Node, env: Env) Error!Value {
        if (d.deferred) return c.lazyConst(d);
        if (@atomicLoad(?*anyopaque, &d.cached, .acquire)) |ptr| return @as(*const Value, @ptrCast(@alignCast(ptr))).*;
        if (args.len != d.params.len) return c.fail(n, "'{s}' takes {d} arguments", .{ d.name, d.params.len });
        var e = closure_env;
        for (args, 0..) |arg, i| e = try c.push(e, try c.argBinding(n, d, i, arg, env, false));
        if (d.fn_binds != null) return c.buildFunc(d.fn_binds.?, d.body, e);
        return c.eval(d.body, e);
    }

    /// What parameter i of d is bound to for argument arg: its value, the
    /// operator it names (P(_) parameters), or (lazy) arg itself.
    fn argBinding(c: *Ctx, n: *const Node, d: *const ast.Def, i: usize, arg: *Node, env: Env, lazy: bool) Error!Binding {
        if (d.opParam(i)) return c.opBinding(n, arg, env);
        if (arg.data == .ident and arg.data.ident.ref == .local) {
            const f = lookup(env, arg.data.ident.ref.local);
            if (f.b == .expr) return f.b; // passed on, still by name
            if (lazy and f.b == .op and f.b.op.def.no_action != .yes) return .{ .expr = .{ .n = arg, .env = env } };
        }
        if (lazy and (hasPrime(arg) or (c.init_mode and readsState(arg)))) return .{ .expr = .{ .n = arg, .env = env } };
        if (arg.data == .lambda) return c.opBinding(n, arg, env);
        return .{ .val = try c.eval(arg, env) };
    }

    /// The operator an argument names: a definition, an operator parameter,
    /// or a LAMBDA.
    pub fn opBinding(c: *Ctx, n: *const Node, arg: *Node, env: Env) Error!Binding {
        switch (arg.data) {
            .lambda => |d| return .{ .op = .{ .def = d, .env = env } },
            .ident => |x| switch (x.ref) {
                .op => |d| return .{ .op = .{ .def = d, .env = null } },
                .local => |i| {
                    const f = lookup(env, i);
                    if (f.b == .op) return f.b;
                },
                else => {},
            },
            else => {},
        }
        return c.fail(n, "expected an operator (a name or a LAMBDA) as argument", .{});
    }

    /// Op(vals) for an operator binding.
    pub fn applyOp(c: *Ctx, n: *const Node, b: Binding, vals: []const Value) Error!Value {
        const o = b.op;
        if (o.def.params.len != vals.len) return c.fail(n, "'{s}' takes {d} arguments", .{ o.def.name, o.def.params.len });
        var e = o.env;
        for (vals) |v| e = try c.push(e, .{ .val = v });
        return c.eval(o.def.body, e);
    }

    pub fn eval(c: *Ctx, n: *Node, env: Env) Error!Value {
        if (n.kval) |kp| return @as(*const Value, @ptrCast(@alignCast(kp))).*;
        switch (n.data) {
            .num => |x| return .{ .int = x },
            .str => |s| return .{ .str = s.id },
            .boolean => |b| return .{ .boolean = b },
            .boolean_set => return .{ .set = &bool_set },
            .at => {
                c.next_reads +%= 1;
                return c.at orelse c.fail(n, "@ outside EXCEPT", .{});
            },
            .ident => |x| switch (x.ref) {
                .variable => |i| return c.readVar(n, i),
                .constant => |i| return c.p.consts[i],
                .op => |d| {
                    if (@atomicLoad(?*anyopaque, &d.cached, .acquire) != null or d.params.len != 0 or c.primed) return c.callOp(n, d, null, &.{}, env);
                    if (c.memo.get(d)) |v| return v;
                    var up = c.parent;
                    while (up) |pc| : (up = pc.parent) if (pc.memo.get(d)) |v| return v;
                    const before = c.next_reads;
                    const v = try c.callOp(n, d, null, &.{}, env);
                    if (c.next_reads == before) try c.memo.put(c.a, d, v);
                    return v;
                },
                .local => |i| {
                    const f = lookup(env, i);
                    return switch (f.b) {
                        .val => |v| v,
                        .op => |o| blk: {
                            // a LET definition is one value per instance of the LET
                            // (its value in the current state: primed, it is evaluated anew)
                            if (c.primed) break :blk try c.callOp(n, o.def, o.env, &.{}, env);
                            if (f.memo) |v| break :blk v;
                            const before = c.next_reads;
                            const v = try c.callOp(n, o.def, o.env, &.{}, env);
                            // kept unless it read the next state (or @), which
                            // changes as an action is enumerated
                            if (c.next_reads == before and o.def.params.len == 0 and o.def.fn_binds == null) {
                                // a frame of an enclosing scratch scope keeps a copy in its own memory
                                if (f.gen == c.gen) {
                                    f.memo = v;
                                } else if (f.gen < c.gen) {
                                    f.memo = try V.copyTo(c.gen_allocs[f.gen], v);
                                }
                            }
                            break :blk v;
                        },
                        .expr => |t| c.eval(t.n, t.env),
                    };
                },
                .builtin => |b| return if (b == .unbounded)
                    c.fail(n, "TLC cannot handle an unbounded quantifier (\\A x : P); bound it: \\A x \\in S : P", .{})
                else
                    c.fail(n, "'{s}' is not a finite value", .{x.name}),
                .unresolved => unreachable,
            },
            .app => |x| switch (x.ref) {
                .op => |d| return c.callMemo(n, d, x.args, env),
                .local => |i| {
                    const f = lookup(env, i);
                    if (f.b != .op) return c.fail(n, "'{s}' is not an operator", .{x.name});
                    return c.callOp(n, f.b.op.def, f.b.op.env, x.args, env);
                },
                .builtin => |b| return c.builtin(n, b, x.args, env),
                else => return c.fail(n, "'{s}' is not an operator", .{x.name}),
            },
            .prime => |e| {
                if (c.init_mode) return c.fail(n, "prime in an initial predicate", .{});
                const saved = c.primed;
                c.primed = true;
                defer c.primed = saved;
                return c.eval(e, env);
            },
            .unop => |x| return c.unop(n, x.op, x.e, env),
            .binop => |x| return c.binop(n, x.op, x.l, x.r, env),
            .conj => |xs| {
                for (xs) |e| if (!try c.evalBool(e, env)) return .{ .boolean = false };
                return .{ .boolean = true };
            },
            .disj => |xs| {
                for (xs) |e| if (try c.evalBool(e, env)) return .{ .boolean = true };
                return .{ .boolean = false };
            },
            .if_ => |x| return c.eval(if (try c.evalBool(x.c, env)) x.t else x.e, env),
            .case_ => |x| {
                for (x.arms) |arm| if (try c.evalBool(arm.cond, env)) return c.eval(arm.val, env);
                if (x.other) |o| return c.eval(o, env);
                return c.fail(n, "no CASE arm applies", .{});
            },
            .let => |x| return c.eval(x.body, try c.letEnv(x.defs, env)),
            .exists, .forall => {
                const is_e = n.data == .exists;
                const x = if (is_e) n.data.exists else n.data.forall;
                if (x.binds.len == 1 and x.binds[0].names.len == 1) {
                    const s = try c.evalSet(x.binds[0].set, env);
                    if (s.len >= Scratch.min_len and Scratch.ok(c)) {
                        var sc: Scratch = undefined;
                        sc.begin(c);
                        defer sc.end(c);
                        const sub = &sc.sub;
                        for (s) |v| {
                            const b = try sub.evalBool(x.body, try sub.push(env, .{ .val = v }));
                            if (is_e and b) return .{ .boolean = true };
                            if (!is_e and !b) return .{ .boolean = false };
                            sc.tick();
                        }
                        return .{ .boolean = !is_e };
                    }
                    for (s) |v| {
                        const b = try c.evalBool(x.body, try c.push(env, .{ .val = v }));
                        if (is_e and b) return .{ .boolean = true };
                        if (!is_e and !b) return .{ .boolean = false };
                    }
                    return .{ .boolean = !is_e };
                }
                var it = try BindIter.init(c, x.binds, env);
                while (try it.next()) |e2| {
                    const b = try c.evalBool(x.body, e2);
                    if (is_e and b) return .{ .boolean = true };
                    if (!is_e and !b) return .{ .boolean = false };
                }
                return .{ .boolean = !is_e };
            },
            .choose => |x| {
                if (x.body.data == .boolean and x.body.data.boolean) {
                    const s = try c.evalSet(x.set, env);
                    if (s.len > 0) return s[0];
                }
                for (try c.evalSet(x.set, env)) |v| {
                    if (try c.evalBool(x.body, try c.push(env, .{ .val = v }))) return v;
                }
                return c.fail(n, "CHOOSE found no value", .{});
            },
            .set_enum => |xs| {
                const items = try c.a.alloc(Value, xs.len);
                for (xs, items) |e, *v| v.* = try c.eval(e, env);
                return .{ .set = V.normalize(items) };
            },
            .set_filter => |x| {
                const s = try c.evalSet(x.set, env);
                const out = try c.a.alloc(Value, s.len);
                var k: usize = 0;
                if (s.len >= Scratch.min_len and Scratch.ok(c)) {
                    var sc: Scratch = undefined;
                    sc.begin(c);
                    defer sc.end(c);
                    const sub = &sc.sub;
                    for (s) |v| {
                        if (try sub.evalBool(x.pred, try sub.push(env, .{ .val = v }))) {
                            out[k] = v;
                            k += 1;
                        }
                        sc.tick();
                    }
                    return .{ .set = out[0..k] };
                }
                for (s) |v| if (try c.evalBool(x.pred, try c.push(env, .{ .val = v }))) {
                    out[k] = v;
                    k += 1;
                };
                return .{ .set = out[0..k] };
            },
            .set_map => |x| {
                var out: std.ArrayList(Value) = .empty;
                var it = try BindIter.init(c, x.binds, env);
                while (try it.next()) |e2| try out.append(c.a, try c.eval(x.e, e2));
                return .{ .set = V.normalize(out.items) };
            },
            .product => |xs| {
                const sets = try c.a.alloc([]const Value, xs.len);
                var total: usize = 1;
                var empty = false;
                for (xs, sets) |e, *st| {
                    st.* = try c.evalSet(e, env);
                    if (st.len == 0) empty = true else total = total *| st.len;
                }
                if (empty) return Value.empty_set;
                if (c.precompute and total > c.precompute_limit) return c.fail(n, not_precomputed ++ ": cartesian product of {d} elements", .{total});
                if (total > 10_000_000) return c.fail(n, "cartesian product too large", .{});
                const out = try c.a.alloc(Value, total);
                const idx = try c.a.alloc(usize, xs.len);
                @memset(idx, 0);
                for (out) |*o| {
                    const tup = try c.a.alloc(Value, xs.len);
                    for (tup, sets, idx) |*tv, st, k| tv.* = st[k];
                    o.* = .{ .seq = tup };
                    var j = xs.len;
                    while (j > 0) {
                        j -= 1;
                        idx[j] += 1;
                        if (idx[j] < sets[j].len) break;
                        idx[j] = 0;
                    }
                }
                return .{ .set = V.normalize(out) };
            },
            .tuple => |xs| {
                const items = try c.a.alloc(Value, xs.len);
                for (xs, items) |e, *v| v.* = try c.eval(e, env);
                return .{ .seq = items };
            },
            .record => |fs| {
                const vs = try c.a.alloc(Value, fs.len);
                for (fs, vs) |f, *v| v.* = try c.eval(f.e, env);
                const id: u32 = @intCast(n.cache);
                if (id != 0) {
                    const f = try c.a.create(V.Func);
                    f.* = .{ .keys = V.shapes.get(id).keys, .vals = vs, .shape = id };
                    return .{ .func = f };
                }
                const ks = try c.a.alloc(Value, fs.len);
                for (fs, ks) |f, *k| k.* = .{ .str = f.id };
                return c.makeFunc(ks, vs);
            },
            .record_set => |fs| {
                // all records with field i drawn from set i
                const sets = try c.a.alloc([]const Value, fs.len);
                for (fs, sets) |f, *s| s.* = try c.evalSet(f.e, env);
                var out: std.ArrayList(Value) = .empty;
                const idx = try c.a.alloc(usize, fs.len);
                @memset(idx, 0);
                for (sets) |s| if (s.len == 0) return Value.empty_set;
                if (c.precompute) {
                    var total: usize = 1;
                    for (sets) |s| total *|= s.len;
                    if (total > @max(c.precompute_limit, 1 << 20)) return c.fail(n, not_precomputed ++ ": {d} records", .{total});
                }
                const id: u32 = @intCast(n.cache);
                while (true) {
                    const vs = try c.a.alloc(Value, fs.len);
                    for (vs, 0..) |*v, i| v.* = sets[i][idx[i]];
                    if (id != 0) {
                        const f = try c.a.create(V.Func);
                        f.* = .{ .keys = V.shapes.get(id).keys, .vals = vs, .shape = id };
                        try out.append(c.a, .{ .func = f });
                    } else {
                        const ks = try c.a.alloc(Value, fs.len);
                        for (fs, ks) |f, *k| k.* = .{ .str = f.id };
                        try out.append(c.a, try c.makeFunc(ks, vs));
                    }
                    var j: usize = 0;
                    while (j < fs.len) : (j += 1) {
                        idx[j] += 1;
                        if (idx[j] < sets[j].len) break;
                        idx[j] = 0;
                    }
                    if (j == fs.len) break;
                }
                return .{ .set = V.normalize(out.items) };
            },
            .func => |x| return c.buildFunc(x.binds, x.body, env),
            .func_set => |x| {
                const dom = try c.evalSet(x.dom, env);
                const rng = try c.evalSet(x.rng, env);
                var total: usize = 1;
                for (dom) |_| {
                    total = std.math.mul(usize, total, rng.len) catch return c.fail(n, "function set too large", .{});
                    if (c.precompute and total > c.precompute_limit) return c.fail(n, not_precomputed ++ ": {d}+ functions", .{total});
                    if (total > 1_000_000) return c.fail(n, "function set too large to enumerate", .{});
                }
                if (rng.len == 0 and dom.len > 0) return Value.empty_set;
                var out = try std.ArrayList(Value).initCapacity(c.a, total);
                const idx = try c.a.alloc(usize, dom.len);
                @memset(idx, 0);
                const did = V.shapes.intern(dom);
                const dkeys = if (did != 0) V.shapes.get(did).keys else dom;
                const as_seq = isOneToN(dom); // [1..n -> R]: sequences
                while (true) {
                    const vs = try c.a.alloc(Value, dom.len);
                    for (vs, idx) |*v, k| v.* = rng[k];
                    if (as_seq) {
                        try out.append(c.a, .{ .seq = vs });
                    } else {
                        const f = try c.a.create(V.Func);
                        f.* = .{ .keys = dkeys, .vals = vs, .shape = did };
                        try out.append(c.a, .{ .func = f });
                    }
                    // the last argument varies fastest: the functions come
                    // out in order (sorted keys, then values), no sort needed
                    var j = dom.len;
                    while (j > 0) {
                        j -= 1;
                        idx[j] += 1;
                        if (idx[j] < rng.len) break;
                        idx[j] = 0;
                    } else break;
                }
                return .{ .set = V.normalize(out.items) };
            },
            .apply => |x| {
                // f[x] on a recursive function definition: evaluate the body
                // at x directly instead of building the whole function.
                if (x.f.data == .ident) {
                    const fd: ?struct { d: *ast.Def, env: Env } = switch (x.f.data.ident.ref) {
                        .op => |d| if (d.fn_binds != null) .{ .d = d, .env = null } else null,
                        .local => |i| blk: {
                            const f = lookup(env, i);
                            break :blk if (f.b == .op and f.b.op.def.fn_binds != null) .{ .d = f.b.op.def, .env = f.b.op.env } else null;
                        },
                        else => null,
                    };
                    if (fd) |r| {
                        const bs = r.d.fn_binds.?;
                        const nnames = countNames(bs);
                        var e = r.env;
                        if (nnames == 1) {
                            const a = if (x.args.len == 1) try c.eval(x.args[0], env) else try c.argKey(x.args, env);
                            if (!try c.isIn(a, bs[0].set, r.env)) return c.fail(n, "argument outside the function's domain", .{});
                            // f[a] kept for this state: a recursive definition
                            // such as f[n] == .. f[n-1] .. f[n-1] .. would
                            // otherwise take exponential time
                            if (c.primed or !smallArg(a)) return c.eval(r.d.body, try c.push(e, .{ .val = a }));
                            const h = V.hash(@intFromPtr(r.d) +% @intFromPtr(r.env), a);
                            if (c.call_memo.get(h)) |m| if (m.d == r.d and m.env == r.env and V.eql(m.args[0], a)) return m.v;
                            const before = c.next_reads;
                            const v = try c.eval(r.d.body, try c.push(e, .{ .val = a }));
                            if (c.next_reads == before and c.call_memo.count() < max_call_memo) {
                                var args: [max_memo_args]Value = undefined;
                                args[0] = a;
                                try c.call_memo.put(c.a, h, .{ .d = r.d, .env = r.env, .args = args, .v = v });
                            }
                            return v;
                        } else {
                            var vals: []const Value = undefined;
                            if (x.args.len == nnames) {
                                const vs = try c.a.alloc(Value, x.args.len);
                                for (x.args, vs) |arg, *v| v.* = try c.eval(arg, env);
                                vals = vs;
                            } else if (x.args.len == 1) {
                                const tv = try c.eval(x.args[0], env);
                                const seq = try c.seqOf(n, tv);
                                if (seq.len != nnames) return c.fail(n, "argument outside the function's domain", .{});
                                vals = seq;
                            } else return c.fail(n, "argument outside the function's domain", .{});
                            var idx: usize = 0;
                            for (bs) |b| for (b.names) |_| {
                                if (!try c.isIn(vals[idx], b.set, r.env)) return c.fail(n, "argument outside the function's domain", .{});
                                e = try c.push(e, .{ .val = vals[idx] });
                                idx += 1;
                            };
                        }
                        return c.eval(r.d.body, e);
                    }
                }
                const f = try c.eval(x.f, env);
                const key = try c.argKey(x.args, env);
                return c.applyValue(n, f, key);
            },
            .dot => |x| {
                const r = try c.eval(x.e, env);
                if (r != .func) return c.fail(n, "field .{s} of a non-record", .{x.field});
                const f = r.func;
                if (f.shape != 0) {
                    const ic = @atomicLoad(u64, &n.cache, .monotonic);
                    if (ic >> 32 == f.shape) return f.vals[@as(u32, @truncate(ic))];
                    const i = V.fieldIndex(f, .{ .str = x.id }) orelse return c.fail(n, "record has no field {s}", .{x.field});
                    @atomicStore(u64, &n.cache, (@as(u64, f.shape) << 32) | i, .monotonic);
                    return f.vals[i];
                }
                return V.apply(f, .{ .str = x.id }) orelse c.fail(n, "record has no field {s}", .{x.field});
            },
            .except => |x| {
                var f = try c.eval(x.f, env);
                for (x.updates) |u| f = try c.update(n, f, u.path, u.val, env);
                return f;
            },
            // [A]_v is A \/ v' = v, <<A>>_v is A /\ v' # v: actions
            .action_sq => |x| {
                if (try c.evalBool(x.a, env)) return .{ .boolean = true };
                return .{ .boolean = try c.subUnchanged(x.sub, env) };
            },
            .action_angle => |x| {
                if (!try c.evalBool(x.a, env)) return .{ .boolean = false };
                return .{ .boolean = !try c.subUnchanged(x.sub, env) };
            },
            .fairness => return c.fail(n, "temporal formula in an expression", .{}),
            .lambda => return c.fail(n, "a LAMBDA is not a value (it can only be an operator argument)", .{}),
        }
    }

    fn countNames(bs: []ast.Bind) usize {
        var k: usize = 0;
        for (bs) |b| k += b.names.len;
        return k;
    }

    fn argKey(c: *Ctx, args: []*Node, env: Env) Error!Value {
        if (args.len == 1) return c.eval(args[0], env);
        const items = try c.a.alloc(Value, args.len);
        for (args, items) |e, *v| v.* = try c.eval(e, env);
        return .{ .seq = items };
    }

    fn applyValue(c: *Ctx, n: *Node, f: Value, key: Value) Error!Value {
        switch (f) {
            .func => |fp| return V.apply(fp, key) orelse c.fail(n, "argument outside the function's domain", .{}),
            .seq => |xs| {
                if (key != .int or key.int < 1 or key.int > xs.len) return c.fail(n, "sequence index out of range", .{});
                return xs[@intCast(key.int - 1)];
            },
            else => return c.fail(n, "applying a non-function", .{}),
        }
    }

    fn makeFunc(c: *Ctx, ks: []Value, vs: []Value) Error!Value {
        // sort keys, carrying values along
        var i: usize = 1;
        while (i < ks.len) : (i += 1) {
            var j = i;
            while (j > 0 and V.cmp(ks[j - 1], ks[j]) == .gt) : (j -= 1) {
                std.mem.swap(Value, &ks[j - 1], &ks[j]);
                std.mem.swap(Value, &vs[j - 1], &vs[j]);
            }
        }
        // a function on 1..n (or on {}) is a sequence: one representation, so
        // that [i \in 1..2 |-> x] = <<x, x>>
        if (isOneToN(ks)) return .{ .seq = vs };
        const f = try c.a.create(V.Func);
        f.* = .{ .keys = ks, .vals = vs };
        V.shaped(f);
        return .{ .func = f };
    }

    /// Sorted keys that are 1..n (n >= 0).
    pub fn isOneToN(ks: []const Value) bool {
        for (ks, 0..) |k, i| if (k != .int or k.int != @as(i64, @intCast(i + 1))) return false;
        return true;
    }

    fn buildFunc(c: *Ctx, bs: []ast.Bind, body: *Node, env: Env) Error!Value {
        var ks: std.ArrayList(Value) = .empty;
        var vs: std.ArrayList(Value) = .empty;
        const multi = countNames(bs) > 1;
        var it = try BindIter.init(c, bs, env);
        while (try it.next()) |e2| {
            try ks.append(c.a, if (multi) .{ .seq = try c.a.dupe(Value, it.cur) } else it.cur[0]);
            try vs.append(c.a, try c.eval(body, e2));
        }
        return c.makeFunc(ks.items, vs.items);
    }

    fn update(c: *Ctx, n: *Node, f: Value, path: []ast.PathElem, val: *Node, env: Env) Error!Value {
        if (path.len == 0) {
            const saved = c.at;
            c.at = f;
            defer c.at = saved;
            return c.eval(val, env);
        }
        const key: Value = switch (path[0]) {
            .index => |args| try c.argKey(args, env),
            .field => |fl| .{ .str = fl.id },
        };
        switch (f) {
            .func => |fp| {
                const i = V.indexOf(fp.keys, key) orelse return f; // outside the domain: unchanged
                const vs = try c.a.dupe(Value, fp.vals);
                vs[i] = try c.update(n, fp.vals[i], path[1..], val, env);
                const g = try c.a.create(V.Func);
                g.* = .{ .keys = fp.keys, .vals = vs, .shape = fp.shape };
                return .{ .func = g };
            },
            .seq => |xs| {
                if (key != .int or key.int < 1 or key.int > xs.len) return f;
                const ys = try c.a.dupe(Value, xs);
                const i: usize = @intCast(key.int - 1);
                ys[i] = try c.update(n, xs[i], path[1..], val, env);
                return .{ .seq = ys };
            },
            else => return c.fail(n, "EXCEPT on a non-function", .{}),
        }
    }

    pub fn letEnv(c: *Ctx, defs: []*ast.Def, env: Env) Error!Env {
        var e = env;
        for (defs) |d| {
            const f = try c.a.create(Frame);
            f.* = .{ .b = .{ .op = .{ .def = d, .env = null } }, .next = e, .gen = c.gen };
            f.b.op.env = f; // the definition sees itself
            e = f;
        }
        return e;
    }

    fn unop(c: *Ctx, n: *Node, op: ast.Unop, e: *Node, env: Env) Error!Value {
        switch (op) {
            .lnot => return .{ .boolean = !try c.evalBool(e, env) },
            .neg => {
                const v = try c.evalInt(e, env);
                const r = @subWithOverflow(@as(i64, 0), v);
                if (r[1] != 0) return c.fail(n, "integer overflow in unary -", .{});
                return .{ .int = r[0] };
            },
            .domain => {
                const f = try c.eval(e, env);
                return switch (f) {
                    .func => |fp| .{ .set = fp.keys },
                    .seq => |xs| blk: {
                        const ks = try c.a.alloc(Value, xs.len);
                        for (ks, 0..) |*k, i| k.* = .{ .int = @intCast(i + 1) };
                        break :blk .{ .set = ks };
                    },
                    else => c.fail(n, "DOMAIN of a non-function", .{}),
                };
            },
            .subset => {
                const s = try c.evalSet(e, env);
                if (s.len > 20) return c.fail(n, "SUBSET of a set with {d} elements", .{s.len});
                if (c.precompute and (@as(usize, 1) << @intCast(s.len)) > c.precompute_limit) return c.fail(n, not_precomputed ++ ": SUBSET of {d} elements", .{s.len});
                const total = @as(usize, 1) << @intCast(s.len);
                const out = try c.a.alloc(Value, total);
                for (out, 0..) |*o, mask| {
                    const xs = try c.a.alloc(Value, @popCount(mask));
                    var k: usize = 0;
                    for (s, 0..) |v, i| if ((mask >> @intCast(i)) & 1 != 0) {
                        xs[k] = v;
                        k += 1;
                    };
                    o.* = .{ .set = xs };
                }
                return .{ .set = V.normalize(out) };
            },
            .union_ => {
                const outer = try c.evalSet(e, env);
                var total: usize = 0;
                for (outer) |s| {
                    if (s != .set) return c.fail(n, "UNION of a non-set", .{});
                    total += s.set.len;
                }
                if (total == 0) return Value.empty_set;
                const all = try c.a.alloc(Value, total);
                var k: usize = 0;
                for (outer) |s| {
                    @memcpy(all[k .. k + s.set.len], s.set);
                    k += s.set.len;
                }
                return .{ .set = V.normalize(all) };
            },
            .unchanged => {
                const before = try c.eval(e, env);
                const saved = c.primed;
                c.primed = true;
                defer c.primed = saved;
                return .{ .boolean = V.eql(before, try c.eval(e, env)) };
            },
            .enabled => return .{ .boolean = try c.enabled(n, e, env) },
            .box, .diamond => return c.fail(n, "temporal operator in an expression", .{}),
        }
    }

    fn binop(c: *Ctx, n: *Node, op: ast.Binop, l: *Node, r: *Node, env: Env) Error!Value {
        switch (op) {
            .implies => return .{ .boolean = !try c.evalBool(l, env) or try c.evalBool(r, env) },
            .equiv => return .{ .boolean = try c.evalBool(l, env) == try c.evalBool(r, env) },
            .eq => return .{ .boolean = V.eql(try c.eval(l, env), try c.eval(r, env)) },
            .neq => return .{ .boolean = !V.eql(try c.eval(l, env), try c.eval(r, env)) },
            .lt => return .{ .boolean = try c.evalInt(l, env) < try c.evalInt(r, env) },
            .gt => return .{ .boolean = try c.evalInt(l, env) > try c.evalInt(r, env) },
            .le => return .{ .boolean = try c.evalInt(l, env) <= try c.evalInt(r, env) },
            .ge => return .{ .boolean = try c.evalInt(l, env) >= try c.evalInt(r, env) },
            .in => return .{ .boolean = try c.isIn(try c.eval(l, env), r, env) },
            .notin => return .{ .boolean = !try c.isIn(try c.eval(l, env), r, env) },
            .cup => return .{ .set = try V.setUnion(c.a, try c.evalSet(l, env), try c.evalSet(r, env)) },
            .cap => return .{ .set = try V.setInter(c.a, try c.evalSet(l, env), try c.evalSet(r, env)) },
            .setminus => return .{ .set = try V.setMinus(c.a, try c.evalSet(l, env), try c.evalSet(r, env)) },
            .subseteq => {
                const x = try c.evalSet(l, env);
                for (x) |v| if (!try c.isIn(v, r, env)) return .{ .boolean = false };
                return .{ .boolean = true };
            },
            .dotdot => {
                const lo = try c.evalInt(l, env);
                const hi = try c.evalInt(r, env);
                if (hi < lo) return Value.empty_set;
                const span: i128 = @as(i128, hi) - @as(i128, lo);
                if (span > 10_000_000) return c.fail(n, "range too large", .{});
                const xs = try c.a.alloc(Value, @intCast(span + 1));
                for (xs, 0..) |*x, i| x.* = .{ .int = @intCast(@as(i128, lo) + @as(i128, i)) };
                return .{ .set = xs };
            },
            .plus => {
                const lv = try c.evalInt(l, env);
                const rv = try c.evalInt(r, env);
                const res = @addWithOverflow(lv, rv);
                if (res[1] != 0) return c.fail(n, "integer overflow in +", .{});
                return .{ .int = res[0] };
            },
            .minus => {
                const lv = try c.evalInt(l, env);
                const rv = try c.evalInt(r, env);
                const res = @subWithOverflow(lv, rv);
                if (res[1] != 0) return c.fail(n, "integer overflow in -", .{});
                return .{ .int = res[0] };
            },
            .times => {
                const lv = try c.evalInt(l, env);
                const rv = try c.evalInt(r, env);
                const res = @mulWithOverflow(lv, rv);
                if (res[1] != 0) return c.fail(n, "integer overflow in *", .{});
                return .{ .int = res[0] };
            },
            .div => {
                const lv = try c.evalInt(l, env);
                const d = try c.evalInt(r, env);
                if (d == 0) return c.fail(n, "division by zero", .{});
                if (lv == std.math.minInt(i64) and d == -1) return c.fail(n, "integer overflow in \\div", .{});
                return .{ .int = @divFloor(lv, d) };
            },
            .mod => {
                const lv = try c.evalInt(l, env);
                const d = try c.evalInt(r, env);
                if (d <= 0) return c.fail(n, "% by a non-positive number", .{});
                return .{ .int = @mod(lv, d) };
            },
            .pow => {
                const b = try c.evalInt(l, env);
                const e = try c.evalInt(r, env);
                if (e < 0) return c.fail(n, "negative exponent", .{});
                return .{ .int = std.math.powi(i64, b, e) catch return c.fail(n, "integer overflow in ^", .{}) };
            },
            .leadsto => return c.fail(n, "~> in an expression", .{}),
            .fn_single => {
                const ks = try c.a.alloc(Value, 1);
                const vs = try c.a.alloc(Value, 1);
                ks[0] = try c.eval(l, env);
                vs[0] = try c.eval(r, env);
                return c.makeFunc(ks, vs);
            },
            .fn_merge => {
                const f = try c.eval(l, env);
                const g = try c.eval(r, env);
                const fkeys = switch (f) {
                    .func, .seq => try c.keysOf(f),
                    else => return c.fail(n, "@@ applied to a non-function", .{}),
                };
                var ks: std.ArrayList(Value) = .empty;
                var vs: std.ArrayList(Value) = .empty;
                inline for (.{ f, g }, 0..) |side, which| {
                    switch (side) {
                        .func => |fp| for (fp.keys, fp.vals) |k, v| {
                            if (which == 0 or V.indexOf(fkeys, k) == null) {
                                try ks.append(c.a, k);
                                try vs.append(c.a, v);
                            }
                        },
                        .seq => |xs| for (xs, 0..) |v, i| {
                            const k: Value = .{ .int = @intCast(i + 1) };
                            if (which == 0 or V.indexOf(fkeys, k) == null) {
                                try ks.append(c.a, k);
                                try vs.append(c.a, v);
                            }
                        },
                        else => return c.fail(n, "@@ applied to a non-function", .{}),
                    }
                }
                return c.makeFunc(ks.items, vs.items);
            },
        }
    }

    /// The domain of a function or sequence value, sorted.
    fn keysOf(c: *Ctx, f: Value) Error![]const Value {
        switch (f) {
            .func => |fp| return fp.keys,
            .seq => |xs| {
                const ks = try c.a.alloc(Value, xs.len);
                for (ks, 0..) |*k, i| k.* = .{ .int = @intCast(i + 1) };
                return ks;
            },
            else => return &.{},
        }
    }

    /// x \in S without building S when S is infinite or a big product.
    pub fn isIn(c: *Ctx, x: Value, s: *Node, env: Env) Error!bool {
        if (s.kval) |kp| {
            const sv = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            if (sv == .set) return V.member(sv.set, x);
        }
        switch (s.data) {
            .ident => |id| switch (id.ref) {
                .builtin => |b| switch (b) {
                    .nat => return x == .int and x.int >= 0,
                    .int => return x == .int,
                    .string_set => return x == .str,
                    else => {},
                },
                // x \in D for a definition D == {y \in SUBSET S : P}: tested
                // against D's body, as TLC does, not built
                .op => |d| if (d.fn_binds == null and d.params.len == 0 and @atomicLoad(?*anyopaque, &d.cached, .acquire) == null) return c.isIn(x, d.body, null),
                else => {},
            },
            .let => |l| return c.isIn(x, l.body, try c.letEnv(l.defs, env)),
            .app => |ap| if (ap.ref == .op and ap.ref.op.fn_binds == null and ap.ref.op.params.len == ap.args.len and !ap.ref.op.higherOrder()) {
                const d = ap.ref.op;
                var e: Env = null;
                for (ap.args) |arg| e = try c.push(e, .{ .val = try c.eval(arg, env) });
                return c.isIn(x, d.body, e);
            } else if (ap.ref == .builtin and ap.ref.builtin == .seq_set) {
                const xs: []const Value = switch (x) {
                    .seq => |xs| xs,
                    .func => |f| fnAsSeq(f) orelse return false,
                    else => return false,
                };
                for (xs) |e| if (!try c.isIn(e, ap.args[0], env)) return false;
                return true;
            },
            // {v \in Nat : P}: tested, not built
            .set_filter => |sf| return try c.isIn(x, sf.set, env) and try c.evalBool(sf.pred, try c.push(env, .{ .val = x })),
            .boolean_set => return x == .boolean,
            .product => |xs| {
                if (x != .seq or x.seq.len != xs.len) return false;
                for (x.seq, xs) |v, e| if (!try c.isIn(v, e, env)) return false;
                return true;
            },
            .func_set => |fs| {
                const dom = try c.evalSet(fs.dom, env);
                switch (x) {
                    .func => |f| {
                        if (!V.eql(.{ .set = f.keys }, .{ .set = dom })) return false;
                        for (f.vals) |v| if (!try c.isIn(v, fs.rng, env)) return false;
                        return true;
                    },
                    .seq => |xs| {
                        if (xs.len != dom.len) return false;
                        for (dom, 0..) |d, i| if (d != .int or d.int != i + 1) return false;
                        for (xs) |v| if (!try c.isIn(v, fs.rng, env)) return false;
                        return true;
                    },
                    else => return false,
                }
            },
            .record_set => |fs| {
                if (x != .func or x.func.keys.len != fs.len) return false;
                for (fs) |f| {
                    const v = V.apply(x.func, .{ .str = f.id }) orelse return false;
                    if (!try c.isIn(v, f.e, env)) return false;
                }
                return true;
            },
            .unop => |u| if (u.op == .subset) {
                if (x != .set) return c.fail(s, "Attempted to check if the non-set value {s} is in a SUBSET", .{try c.render(x, null)});
                for (x.set) |v| if (!try c.isIn(v, u.e, env)) return false;
                return true;
            },
            .binop => |b| switch (b.op) {
                .dotdot => {
                    if (x != .int) return false;
                    return x.int >= try c.evalInt(b.l, env) and x.int <= try c.evalInt(b.r, env);
                },
                .cup => return try c.isIn(x, b.l, env) or try c.isIn(x, b.r, env),
                .cap => return try c.isIn(x, b.l, env) and try c.isIn(x, b.r, env),
                // Nat \ {0}: the left side may be infinite, the right one is only tested
                .setminus => return try c.isIn(x, b.l, env) and !try c.isIn(x, b.r, env),
                else => {},
            },
            else => {},
        }
        return V.member(try c.evalSet(s, env), x);
    }

    fn isFiniteExpr(c: *Ctx, n: *Node, arg: *Node, env: Env) Error!bool {
        if (arg.data == .ident) switch (arg.data.ident.ref) {
            .builtin => |b| switch (b) {
                .nat, .int, .string_set => return false,
                else => {},
            },
            .op => |d| if (d.fn_binds == null and d.params.len == 0 and @atomicLoad(?*anyopaque, &d.cached, .acquire) == null) return c.isFiniteExpr(n, d.body, null),
            else => {},
        };
        if (arg.data == .app and arg.data.app.ref == .builtin and arg.data.app.ref.builtin == .seq_set) {
            if (arg.data.app.args.len != 1) return c.fail(n, "Seq takes 1 argument", .{});
            // Seq(S) is finite iff S = {}
            const inner = c.evalSet(arg.data.app.args[0], env) catch |e| switch (e) {
                error.EvalFailed => return false,
                else => return e,
            };
            return inner.len == 0;
        }
        if (arg.data == .unop and arg.data.unop.op == .subset) return c.isFiniteExpr(n, arg.data.unop.e, env);
        _ = try c.evalSet(arg, env);
        return true;
    }

    fn builtin(c: *Ctx, n: *Node, b: ast.Builtin, args: []*Node, env: Env) Error!Value {
        const want: ?usize = switch (b) {
            .cardinality, .is_finite_set, .len, .head, .tail, .print_t, .to_string, .tlc_get, .random_element, .permutations, .seq_set => 1,
            .append, .concat, .cdot, .print, .assert, .tlc_set, .select_seq, .sort_seq => 2,
            .subseq => 3,
            .nat, .int, .string_set, .unbounded, .none_of, .tlz_recoverable, .tlz_within_leadsto, .tlz_within_eventually => null,
        };
        if (want) |w| if (args.len != w) return c.fail(n, "built-in '{s}' takes {d} argument(s), got {d}", .{ @tagName(b), w, args.len });
        switch (b) {
            .cardinality => return .{ .int = @intCast((try c.evalSet(args[0], env)).len) },
            .is_finite_set => return .{ .boolean = try c.isFiniteExpr(n, args[0], env) },
            .len => {
                const s = try c.eval(args[0], env);
                return switch (s) {
                    .seq => |xs| .{ .int = @intCast(xs.len) },
                    .func => |f| if (fnAsSeq(f)) |xs| .{ .int = @intCast(xs.len) } else c.fail(n, "Len of a non-sequence", .{}),
                    else => c.fail(n, "Len of a non-sequence", .{}),
                };
            },
            .append => {
                const s = try c.seqOf(n, try c.eval(args[0], env));
                const xs = try c.a.alloc(Value, s.len + 1);
                @memcpy(xs[0..s.len], s);
                xs[s.len] = try c.eval(args[1], env);
                return .{ .seq = xs };
            },
            // TLC does not evaluate an unbounded CHOOSE either; a cfg gives such a
            // definition a model value instead (Faded = Faded)
            .unbounded => return c.fail(n, "an unbounded quantifier is not an operator", .{}),
            .cdot => return .{ .boolean = try c.evalCdot(n, args[0], args[1], env) },
            .none_of => return c.fail(n, "TLC attempted to evaluate an unbounded CHOOSE.\nMake sure that the expression is of form CHOOSE x \\in S: P(x), or give the definition a model value in the cfg (NAME = NAME).", .{}),
            .tlz_recoverable, .tlz_within_leadsto, .tlz_within_eventually => return c.fail(n, "temporal property operator '{s}' can only appear in a PROPERTY", .{@tagName(b)}),
            .concat => {
                const sv = try c.eval(args[0], env);
                const tv = try c.eval(args[1], env);
                if (sv == .str and tv == .str) {
                    // "ab" \o "c": strings are sequences of characters
                    const p: *Program = @constCast(c.p);
                    p.rt.intern_lock.lock();
                    defer p.rt.intern_lock.unlock();
                    const txt = try std.mem.concat(c.a, u8, &.{ p.intern.names.items[sv.str], p.intern.names.items[tv.str] });
                    if (p.intern.map.get(txt)) |id| return .{ .str = id };
                    return .{ .str = try p.intern.id(p.a, try p.a.dupe(u8, txt)) };
                }
                const s = try c.seqOf(n, sv);
                const t = try c.seqOf(n, tv);
                return .{ .seq = try std.mem.concat(c.a, Value, &.{ s, t }) };
            },
            .head => {
                const s = try c.seqOf(n, try c.eval(args[0], env));
                if (s.len == 0) return c.fail(n, "Head of <<>>", .{});
                return s[0];
            },
            .tail => {
                const s = try c.seqOf(n, try c.eval(args[0], env));
                if (s.len == 0) return c.fail(n, "Tail of <<>>", .{});
                return .{ .seq = s[1..] };
            },
            .subseq => {
                const s = try c.seqOf(n, try c.eval(args[0], env));
                const lo = try c.evalInt(args[1], env);
                const hi = try c.evalInt(args[2], env);
                if (hi < lo) return .{ .seq = &.{} };
                if (lo < 1 or hi > s.len) return c.fail(n, "SubSeq out of range", .{});
                return .{ .seq = s[@intCast(lo - 1)..@intCast(hi)] };
            },
            .nat, .int, .string_set, .seq_set => return c.fail(n, "infinite set used as a value", .{}),
            .print => {
                c.next_reads +%= 1; // a side effect: never memoized
                const out = try c.eval(args[0], env);
                const v = try c.eval(args[1], env);
                const s = try c.render(out, null);
                const t = try c.render(v, null);
                std.debug.print("{s}  {s}\n", .{ s, t });
                return v;
            },
            .print_t => {
                c.next_reads +%= 1;
                const s = try c.render(try c.eval(args[0], env), null);
                std.debug.print("{s}\n", .{s});
                return .{ .boolean = true };
            },
            .assert => {
                if (try c.evalBool(args[0], env)) return .{ .boolean = true };
                const m = try c.eval(args[1], env);
                const s = try c.render(m, true);
                return c.fail(n, "The first argument of Assert evaluated to FALSE; the second argument was: {s}", .{s});
            },
            .to_string => {
                const v = try c.eval(args[0], env);
                if (v == .str) return v;
                const s = try c.render(v, null);
                const p: *Program = @constCast(c.p);
                p.rt.intern_lock.lock();
                defer p.rt.intern_lock.unlock();
                if (p.intern.map.get(s)) |id| return .{ .str = id };
                return .{ .str = try p.intern.id(p.a, try p.a.dupe(u8, s)) };
            },
            .tlc_get => {
                const v = try c.eval(args[0], env);
                if (v == .int) {
                    // a register TLCSet(i, v) wrote
                    c.next_reads +%= 1;
                    const rt = @constCast(&c.p.rt);
                    rt.regs_lock.lock();
                    defer rt.regs_lock.unlock();
                    if (v.int >= 0 and v.int < rt.regs.len) if (rt.regs[@intCast(v.int)]) |r| return r;
                    return c.fail(n, "TLCGet({d}): no value was set with TLCSet({d}, ...)", .{ v.int, v.int });
                }
                if (v == .str) {
                    const rt = @constCast(&c.p.rt);
                    rt.intern_lock.lock();
                    defer rt.intern_lock.unlock();
                    const name = c.p.intern.names.items[v.str];
                    if (std.mem.eql(u8, name, "level")) return .{ .int = c.level };
                    if (std.mem.eql(u8, name, "-Dtlc2.tool.impl.Tool.cdot")) {
                        const p: *Program = @constCast(c.p);
                        return .{ .str = try p.intern.id(p.a, "true") };
                    }
                    if (std.mem.eql(u8, name, "config")) {
                        // the fields specs test: mode and worker
                        const p: *Program = @constCast(c.p);
                        const ks = try c.a.alloc(Value, 2);
                        const vs = try c.a.alloc(Value, 2);
                        ks[0] = .{ .str = try p.intern.id(p.a, "mode") };
                        vs[0] = .{ .str = try p.intern.id(p.a, if (c.p.simulate) "simulate" else "bfs") };
                        ks[1] = .{ .str = try p.intern.id(p.a, "worker") };
                        vs[1] = .{ .int = c.p.workers };
                        return c.makeFunc(ks, vs);
                    }
                }
                return c.fail(n, "TLCGet: only \"level\", \"config\" and registers (TLCGet(i)) are supported", .{});
            },
            .random_element => {
                // TLC picks at random on every evaluation; here from a generator
                // seeded by -seed (fixed by default, so a run repeats)
                c.next_reads +%= 1; // side effect: never memoized per state
                const s = try c.evalSet(args[0], env);
                if (s.len == 0) return c.fail(n, "RandomElement of the empty set", .{});
                const rt = @constCast(&c.p.rt);
                rt.regs_lock.lock();
                defer rt.regs_lock.unlock();
                if (!rt.random_set) {
                    rt.random_gen = std.Random.DefaultPrng.init(c.p.seed);
                    rt.random_set = true;
                }
                return s[rt.random_gen.random().uintLessThan(usize, s.len)];
            },
            .tlc_set => {
                c.next_reads +%= 1;
                const i = try c.evalInt(args[0], env);
                const v = try c.eval(args[1], env);
                const rt = @constCast(&c.p.rt);
                if (i < 0 or i >= rt.regs.len) return c.fail(n, "TLCSet({d}, ...): tlz has registers 0 to {d}", .{ i, rt.regs.len - 1 });
                rt.regs_lock.lock();
                defer rt.regs_lock.unlock();
                rt.regs[@intCast(i)] = try V.copyTo(rt.regs_arena.allocator(), v);
                return .{ .boolean = true };
            },
            .permutations => {
                const s = try c.evalSet(args[0], env);
                if (s.len > 9) return c.fail(n, "Permutations of a set with {d} elements", .{s.len});
                var total: usize = 1;
                for (2..s.len + 1) |i| total *= i;
                const out = try c.a.alloc(Value, total);
                const idx = try c.a.alloc(usize, s.len);
                for (idx, 0..) |*x, i| x.* = i;
                for (out) |*o| {
                    const ks = try c.a.dupe(Value, s);
                    const vs = try c.a.alloc(Value, s.len);
                    for (vs, idx) |*v, i| v.* = s[i];
                    o.* = try c.makeFunc(ks, vs);
                    // next lexicographic permutation of idx
                    if (s.len < 2) continue;
                    var i = s.len - 1;
                    while (i > 0 and idx[i - 1] >= idx[i]) i -= 1;
                    if (i == 0) continue;
                    var j = s.len - 1;
                    while (idx[j] <= idx[i - 1]) j -= 1;
                    std.mem.swap(usize, &idx[i - 1], &idx[j]);
                    std.mem.reverse(usize, idx[i..]);
                }
                return .{ .set = V.normalize(out) };
            },
            .select_seq => {
                const s = try c.seqOf(n, try c.eval(args[0], env));
                const op = try c.opBinding(n, args[1], env);
                var out: std.ArrayList(Value) = .empty;
                for (s) |v| {
                    const keep = try c.applyOp(n, op, &.{v});
                    if (keep != .boolean) return c.fail(n, "SelectSeq: the test must give a Boolean", .{});
                    if (keep.boolean) try out.append(c.a, v);
                }
                return .{ .seq = out.items };
            },
            .sort_seq => {
                const s = try c.seqOf(n, try c.eval(args[0], env));
                const op = try c.opBinding(n, args[1], env);
                // stable insertion sort; Op(a, b) = a may precede b
                const xs = try c.a.dupe(Value, s);
                var i: usize = 1;
                while (i < xs.len) : (i += 1) {
                    var j = i;
                    while (j > 0) : (j -= 1) {
                        const before = try c.applyOp(n, op, &.{ xs[j - 1], xs[j] }); // xs[j-1] precedes xs[j]?
                        if (before != .boolean) return c.fail(n, "SortSeq: the operator must give a Boolean", .{});
                        if (before.boolean) break;
                        const rev = try c.applyOp(n, op, &.{ xs[j], xs[j - 1] });
                        if (rev != .boolean) return c.fail(n, "SortSeq: the operator must give a Boolean", .{});
                        if (!rev.boolean) break; // equal under strict <: preserve order
                        std.mem.swap(Value, &xs[j - 1], &xs[j]);
                    }
                }
                return .{ .seq = xs };
            },
        }
    }

    /// v as text for Print/ToString/Assert (strings raw when `raw`).
    fn render(c: *Ctx, v: Value, raw: ?bool) Error![]const u8 {
        const rt = @constCast(&c.p.rt);
        rt.intern_lock.lock();
        defer rt.intern_lock.unlock();
        if (raw == true and v == .str) return c.p.intern.names.items[v.str];
        var w: std.Io.Writer.Allocating = .init(c.a);
        V.format(v, c.p.intern.names.items, &w.writer) catch return error.OutOfMemory;
        return w.written();
    }

    /// A function on 1..n is a sequence (TLA+ does not tell them apart).
    fn fnAsSeq(f: *const V.Func) ?[]const Value {
        for (f.keys, 0..) |k, i| if (k != .int or k.int != @as(i64, @intCast(i + 1))) return null;
        return f.vals;
    }

    fn seqOf(c: *Ctx, n: *Node, v: Value) Error![]const Value {
        return switch (v) {
            .seq => |xs| xs,
            .func => |f| fnAsSeq(f) orelse c.fail(n, "expected a sequence", .{}),
            else => c.fail(n, "expected a sequence", .{}),
        };
    }

    // -------------------------------------------------------------- actions

    pub const Sink = struct {
        ctx: *anyopaque,
        emit: *const fn (*anyopaque, *Ctx) anyerror!void,
    };

    const Cont = struct { n: *Node, env: Env, next: ?*const Cont, deferred_at: usize = std.math.maxInt(usize) };

    inline fn assign(c: *Ctx, i: u32, v: Value, same: bool) void {
        c.next[i] = v;
        c.same[i] = same;
        c.trail[c.trail_len] = i;
        c.trail_len += 1;
    }

    inline fn undoTo(c: *Ctx, mark: usize) void {
        while (c.trail_len > mark) {
            c.trail_len -= 1;
            c.next[c.trail[c.trail_len]] = null;
        }
    }

    fn cont(c: *Ctx, rest: ?*const Cont, sink: Sink) anyerror!void {
        if (rest) |r| return c.actWithDefer(r.n, r.env, r.next, r.deferred_at, sink);
        return sink.emit(sink.ctx, c);
    }

    fn deferNode(c: *Ctx, n: *Node, env: Env, rest: *const Cont, mark: usize) Error!*const Cont {
        const tail = try c.a.create(Cont);
        tail.* = .{ .n = n, .env = env, .next = null, .deferred_at = mark };
        var head: ?*Cont = null;
        var prev: ?*Cont = null;
        var cur: ?*const Cont = rest;
        while (cur) |r| : (cur = r.next) {
            const copy = try c.a.create(Cont);
            copy.* = .{ .n = r.n, .env = r.env, .next = null, .deferred_at = r.deferred_at };
            if (prev) |pr| pr.next = copy else head = copy;
            prev = copy;
        }
        prev.?.next = tail;
        return head.?;
    }

    inline fn canDefer(c: *Ctx, err: anyerror, rest: ?*const Cont, deferred_at: usize) bool {
        return err == error.EvalFailed and c.unassigned and rest != null and c.trail_len != deferred_at;
    }

    fn runDeferred(c: *Ctx, n: *Node, env: Env, rest: *const Cont, sink: Sink) anyerror!void {
        c.unassigned = false;
        c.err_msg = "";
        return c.cont(try c.deferNode(n, env, rest, c.trail_len), sink);
    }

    /// The variable an action assigns with `x' = ...` (or `x = ...` in Init).
    fn assignTarget(c: *Ctx, l: *Node, env: Env) ?u32 {
        if (l.data == .ident and l.data.ident.ref == .local) {
            // a parameter bound to x' (call by name)
            const f = lookup(env, l.data.ident.ref.local);
            return if (f.b == .expr) c.assignTarget(f.b.expr.n, f.b.expr.env) else null;
        }
        const id = switch (l.data) {
            .prime => |e| if (c.init_mode) return null else e,
            .ident => if (c.init_mode) l else return null,
            else => return null,
        };
        if (id.data != .ident) return null;
        return switch (id.data.ident.ref) {
            .variable => |i| if (c.next[i] == null) i else null,
            else => null,
        };
    }

    /// v' = v (every variable of v assigned).
    pub fn subUnchanged(c: *Ctx, sub: *Node, env: Env) Error!bool {
        const before = try c.eval(sub, env);
        const saved = c.primed;
        c.primed = true;
        defer c.primed = saved;
        return V.eql(before, try c.eval(sub, env));
    }

    /// The node UNCHANGED v.
    fn unchangedNode(c: *Ctx, line: u32, sub: *Node) Error!*Node {
        const u = try c.a.create(Node);
        u.* = .{ .line = line, .data = .{ .unop = .{ .op = .unchanged, .e = sub } } };
        return u;
    }

    /// Tests the guards of h (see Hoist) on the binding e2 of an \E, in order
    /// and as act would: all of them (from = none_read, the first binding), or
    /// those reading bound variable `from` or a later one (where this binding
    /// first differs from the one before). The level of the first that fails,
    /// null if none does; a guard act would not treat as one (an assignment
    /// through a parameter) ends the test.
    fn hoistedFail(c: *Ctx, h: *const Hoist, e2: Env, from: i32) anyerror!?i32 {
        var env = e2;
        if (h.call) |call| {
            const d, const args: []*Node = switch (call.data) {
                .ident => |x| .{ x.ref.op, &.{} },
                .app => |x| .{ x.ref.op, x.args },
                else => unreachable,
            };
            var e: Env = null;
            for (args, 0..) |arg, ai| e = try c.push(e, try c.argBinding(call, d, ai, arg, e2, true));
            env = e;
        }
        for (h.guards, h.levels) |g, l| {
            if (!testableGuard(g, env, c.init_mode)) return null;
            if (l >= from and !try c.evalBool(g, env)) return l;
        }
        return null;
    }

    /// The \E over several names, with h: FALSE when the binding it.next gave
    /// is to be skipped (it.skip done), or the whole \E has no step (it.done).
    fn hoistedBinding(c: *Ctx, h: *const Hoist, it: *BindIter, e2: Env, first: bool) anyerror!bool {
        const from: i32 = if (first) none_read else @intCast(it.changed);
        if (!first and from > h.max_level) return true;
        const l = try c.hoistedFail(h, e2, from) orelse return true;
        if (l == none_read) it.done = true else it.skip(@intCast(l));
        return false;
    }

    /// Evaluates `(A \cdot B)(cur, next)` as a Boolean predicate (e.g. in
    /// `[][A \cdot B]_v` or ACTION_CONSTRAINT): TRUE iff some intermediate
    /// state `t` satisfies `A(cur, t)` and `B(t, next)`.
    fn evalCdot(c: *Ctx, n: *const Node, a_node: *Node, b_node: *Node, env: Env) Error!bool {
        if (c.init_mode or c.primed or c.cur.len == 0) return c.fail(n, "\\cdot outside an action", .{});
        const nv = c.p.var_names.len;
        const next_a = try c.a.alloc(?Value, nv);
        @memset(next_a, null);
        const trail_a = try c.a.alloc(u32, nv + 1);
        const same_a = try c.a.alloc(bool, nv);
        @memset(same_a, false);
        var sub_a = Ctx{
            .p = c.p,
            .a = c.a,
            .cur = c.cur,
            .cur_unset = c.cur_unset,
            .level = c.level,
            .next = next_a,
            .same = same_a,
            .trail = trail_a,
            .gen = c.gen,
            .gen_allocs = c.gen_allocs,
            .parent = c,
        };
        const TestCtx = struct {
            outer: *Ctx,
            b_node: *Node,
            env: Env,
            fn emit(ptr: *anyopaque, sa: *Ctx) anyerror!void {
                const tc: *@This() = @ptrCast(@alignCast(ptr));
                const o = tc.outer;
                const nvars = o.p.var_names.len;
                const t_cur = try o.a.alloc(Value, nvars);
                var any_unset = false;
                for (sa.next, 0..) |mv, i| {
                    if (mv) |v| t_cur[i] = v else any_unset = true;
                }
                var t_unset: ?[]const bool = null;
                if (any_unset) {
                    const u = try o.a.alloc(bool, nvars);
                    for (sa.next, u) |mv, *dst| dst.* = mv == null;
                    t_unset = u;
                }
                var sub_b = Ctx{
                    .p = o.p,
                    .a = o.a,
                    .cur = t_cur,
                    .cur_unset = t_unset,
                    .level = o.level,
                    .next = o.next,
                    .gen = o.gen,
                    .gen_allocs = o.gen_allocs,
                    .parent = null,
                };
                const ok = sub_b.evalBool(tc.b_node, tc.env) catch |err| {
                    if (err == error.EvalFailed) {
                        o.err_msg = sub_b.err_msg;
                        o.err_line = sub_b.err_line;
                        o.unassigned = sub_b.unassigned;
                    }
                    return err;
                };
                if (ok) return error.CdotMatched;
            }
        };
        var tc = TestCtx{ .outer = c, .b_node = b_node, .env = env };
        sub_a.act(a_node, env, null, .{ .ctx = &tc, .emit = TestCtx.emit }) catch |err| switch (err) {
            error.CdotMatched => return true,
            error.EvalFailed => {
                if (c.err_msg.len == 0) {
                    c.err_msg = sub_a.err_msg;
                    c.err_line = sub_a.err_line;
                    c.unassigned = sub_a.unassigned;
                }
                return error.EvalFailed;
            },
            error.OutOfMemory => return error.OutOfMemory,
            else => return c.fail(n, "\\cdot: {s}", .{@errorName(err)}),
        };
        return false;
    }

    /// Action enumeration for `A \cdot B`: chains intermediate states `t`
    /// where `A(cur, t)` and `B(t, next)` hold, then continues with `rest`
    /// under the original `cur`.
    fn actCdot(c: *Ctx, n: *Node, a_node: *Node, b_node: *Node, env: Env, rest: ?*const Cont, sink: Sink) anyerror!void {
        if (c.init_mode or c.cur.len == 0) return c.fail(n, "\\cdot outside an action", .{});
        const nv = c.p.var_names.len;
        const next_a = try c.a.alloc(?Value, nv);
        @memset(next_a, null);
        const trail_a = try c.a.alloc(u32, nv + 1);
        const same_a = try c.a.alloc(bool, nv);
        @memset(same_a, false);
        var sub_a = Ctx{
            .p = c.p,
            .a = c.a,
            .cur = c.cur,
            .cur_unset = c.cur_unset,
            .level = c.level,
            .next = next_a,
            .same = same_a,
            .trail = trail_a,
            .gen = c.gen,
            .gen_allocs = c.gen_allocs,
            .parent = c,
        };
        const ChainCtx = struct {
            outer: *Ctx,
            b_node: *Node,
            env: Env,
            rest: ?*const Cont,
            sink: Sink,

            fn emitA(ptr: *anyopaque, sa: *Ctx) anyerror!void {
                const Self = @This();
                const ch: *Self = @ptrCast(@alignCast(ptr));
                const o = ch.outer;
                const nvars = o.p.var_names.len;
                const t_cur = try o.a.alloc(Value, nvars);
                var any_unset = false;
                for (sa.next, 0..) |mv, i| {
                    if (mv) |v| t_cur[i] = v else any_unset = true;
                }
                var t_unset: ?[]const bool = null;
                if (any_unset) {
                    const u = try o.a.alloc(bool, nvars);
                    for (sa.next, u) |mv, *dst| dst.* = mv == null;
                    t_unset = u;
                }
                const b_same = try o.a.alloc(bool, nvars);
                @memset(b_same, false);
                const outer_mark = o.trail_len;
                var sub_b = Ctx{
                    .p = o.p,
                    .a = o.a,
                    .cur = t_cur,
                    .cur_unset = t_unset,
                    .level = o.level,
                    .next = o.next,
                    .same = b_same,
                    .trail = o.trail,
                    .trail_len = outer_mark,
                    .gen = o.gen,
                    .gen_allocs = o.gen_allocs,
                    .parent = null,
                };
                const BWrap = struct {
                    ch: *const Self,
                    mark: usize,
                    fn emitB(bptr: *anyopaque, sb: *Ctx) anyerror!void {
                        const bw: *@This() = @ptrCast(@alignCast(bptr));
                        const outer = bw.ch.outer;
                        const saved_len = outer.trail_len;
                        outer.trail_len = sb.trail_len;
                        for (outer.trail[bw.mark..sb.trail_len]) |vi| outer.same[vi] = false;
                        defer outer.trail_len = saved_len;
                        try outer.cont(bw.ch.rest, bw.ch.sink);
                    }
                };
                var bw = BWrap{ .ch = ch, .mark = outer_mark };
                sub_b.act(ch.b_node, ch.env, null, .{ .ctx = &bw, .emit = BWrap.emitB }) catch |err| {
                    if (err == error.EvalFailed) {
                        o.err_msg = sub_b.err_msg;
                        o.err_line = sub_b.err_line;
                        o.unassigned = sub_b.unassigned;
                    }
                    o.undoTo(outer_mark);
                    return err;
                };
                o.undoTo(outer_mark);
            }
        };
        var ch = ChainCtx{ .outer = c, .b_node = b_node, .env = env, .rest = rest, .sink = sink };
        sub_a.act(a_node, env, null, .{ .ctx = &ch, .emit = ChainCtx.emitA }) catch |err| {
            if (err == error.EvalFailed and c.err_msg.len == 0) {
                c.err_msg = sub_a.err_msg;
                c.err_line = sub_a.err_line;
                c.unassigned = sub_a.unassigned;
            }
            return err;
        };
    }

    pub fn act(c: *Ctx, n: *Node, env: Env, rest: ?*const Cont, sink: Sink) anyerror!void {
        return c.actWithDefer(n, env, rest, std.math.maxInt(usize), sink);
    }

    /// Directly invokes a named top-level action operator `d` with pre-bound `args`,
    /// avoiding full `Next` enumeration ($O(1)$ per step for `conform` and `mbt`).
    pub fn actDirect(c: *Ctx, d: *ast.Def, args: []const Value, sink: Sink) anyerror!void {
        if (args.len != d.params.len) return c.fail(d.body, "'{s}' takes {d} arguments", .{ d.name, d.params.len });
        var e: Env = null;
        for (args) |v| e = try c.push(e, .{ .val = v });
        const saved_label = c.cov_label;
        const saved_args = c.cov_args;
        const saved_fixed = c.cov_fixed;
        c.cov_label = defLabel(d);
        c.cov_args = args;
        c.cov_fixed = true;
        defer {
            c.cov_label = saved_label;
            c.cov_args = saved_args;
            c.cov_fixed = saved_fixed;
        }
        return c.actWithDefer(d.body, e, null, std.math.maxInt(usize), sink);
    }

    fn actWithDefer(c: *Ctx, n: *Node, env: Env, rest: ?*const Cont, deferred_at: usize, sink: Sink) anyerror!void {
        if (c.cov_on and !c.cov_fixed and !passesName(n)) {
            // an inline branch of Next itself has no operator: its line
            const saved = c.cov_label;
            if (saved == 0 and c.cov_branch) c.cov_label = lineLabel(n.line);
            c.cov_fixed = true;
            defer {
                c.cov_fixed = false;
                c.cov_label = saved;
            }
            return c.actWithDefer(n, env, rest, deferred_at, sink);
        }
        switch (n.data) {
            .conj => |xs| {
                // Leading plain guards are checked before any continuation is
                // built: most actions are disabled by their first conjunct.
                var first: usize = 0;
                while (first + 1 < xs.len and plainGuard(xs[first], env, c.init_mode)) : (first += 1) {
                    c.unassigned = false;
                    const ok = c.evalBool(xs[first], env) catch |e| {
                        if (e == error.EvalFailed and c.unassigned) {
                            c.unassigned = false;
                            c.err_msg = "";
                            break;
                        }
                        return e;
                    };
                    if (!ok) return;
                }
                var r = rest;
                var i = xs.len;
                while (i > first + 1) {
                    i -= 1;
                    const k = try c.a.create(Cont);
                    k.* = .{ .n = xs[i], .env = env, .next = r };
                    r = k;
                }
                return c.actWithDefer(xs[first], env, r, deferred_at, sink);
            },
            .disj => |xs| {
                const saved = c.cov_branch;
                c.cov_branch = true;
                defer c.cov_branch = saved;
                for (xs) |x| try c.act(x, env, rest, sink);
            },
            .exists => |x| {
                const h: ?*const Hoist = if (n.aux) |ap| @ptrCast(@alignCast(ap)) else null;
                if (x.binds.len == 1 and x.binds[0].names.len == 1 and !c.cov_on) {
                    // one name: its guards read no bound variable (Hoist)
                    c.unassigned = false;
                    const elems = c.evalSet(x.binds[0].set, env) catch |e| {
                        if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                        return e;
                    };
                    for (elems, 0..) |v, vi| {
                        const e2 = try c.push(env, .{ .val = v });
                        if (vi == 0) if (h) |hh| if (try c.hoistedFail(hh, e2, none_read) != null) return;
                        try c.act(x.body, e2, rest, sink);
                    }
                    return;
                }
                const saved = c.cov_branch;
                if (c.cov_on) c.cov_branch = true;
                defer c.cov_branch = saved;
                c.unassigned = false;
                var it = BindIter.init(c, x.binds, env) catch |e| {
                    if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                    return e;
                };
                var first = true;
                while (try it.next()) |e2| {
                    defer first = false;
                    if (h) |hh| if (!try c.hoistedBinding(hh, &it, e2, first)) continue;
                    try c.act(x.body, e2, rest, sink);
                }
            },
            .if_ => |x| {
                c.unassigned = false;
                const cond = c.evalBool(x.c, env) catch |e| {
                    if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                    return e;
                };
                return c.act(if (cond) x.t else x.e, env, rest, sink);
            },
            .case_ => |x| {
                for (x.arms) |arm| {
                    c.unassigned = false;
                    const cond = c.evalBool(arm.cond, env) catch |e| {
                        if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                        return e;
                    };
                    if (cond) return c.act(arm.val, env, rest, sink);
                }
                if (x.other) |o| return c.act(o, env, rest, sink);
                return c.fail(n, "no CASE arm applies", .{});
            },
            .let => |x| return c.actWithDefer(x.body, try c.letEnv(x.defs, env), rest, deferred_at, sink),
            .ident, .app => {
                // user-defined operators are expanded in place, as TLC does
                const ref, const args: []*Node = switch (n.data) {
                    .ident => |x| .{ x.ref, &.{} },
                    .app => |x| .{ x.ref, x.args },
                    else => unreachable,
                };
                if (ref == .builtin and ref.builtin == .cdot) {
                    if (args.len != 2) return c.fail(n, "'\\cdot' takes 2 arguments", .{});
                    return c.actCdot(n, args[0], args[1], env, rest, sink);
                }
                if (n.data == .ident and ref == .local) {
                    const f = lookup(env, ref.local);
                    if (f.b == .expr) return c.actWithDefer(f.b.expr.n, f.b.expr.env, rest, deferred_at, sink);
                }
                const target: ?struct { d: *ast.Def, env: Env } = switch (ref) {
                    .op => |d| .{ .d = d, .env = null },
                    .local => |i| blk: {
                        const f = lookup(env, i);
                        break :blk if (f.b == .op) .{ .d = f.b.op.def, .env = f.b.op.env } else null;
                    },
                    else => null,
                };
                if (target) |t| if (t.d.fn_binds == null) {
                    if (args.len != t.d.params.len) return c.fail(n, "'{s}' takes {d} arguments", .{ t.d.name, t.d.params.len });
                    var e = t.env;
                    for (args, 0..) |arg, ai| {
                        c.unassigned = false;
                        const b = c.argBinding(n, t.d, ai, arg, env, true) catch |err| {
                            if (c.canDefer(err, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                            return err;
                        };
                        e = try c.push(e, b);
                    }
                    if (c.cov_on and !c.cov_fixed and t.d != c.cov_root) {
                        // the innermost operator names the action
                        const saved_label = c.cov_label;
                        c.cov_label = defLabel(t.d);
                        const saved_args = c.cov_args;
                        const av = try c.a.alloc(Value, args.len);
                        var fr = e;
                        var ai = args.len;
                        while (ai > 0) : (ai -= 1) {
                            av[ai - 1] = switch (fr.?.b) {
                                .val => |v| v,
                                .expr => |t2| c.eval(t2.n, t2.env) catch .{ .boolean = false },
                                .op => .{ .boolean = false },
                            };
                            fr = fr.?.next;
                        }
                        c.cov_args = av;
                        defer {
                            c.cov_label = saved_label;
                            c.cov_args = saved_args;
                        }
                        return c.actWithDefer(t.d.body, e, rest, deferred_at, sink);
                    }
                    return c.actWithDefer(t.d.body, e, rest, deferred_at, sink);
                };
                c.unassigned = false;
                const ok = c.evalBool(n, env) catch |e| {
                    if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                    return e;
                };
                if (ok) return c.cont(rest, sink);
            },
            .binop => |x| {
                // P => Q in an action is IF P THEN Q ELSE TRUE: Q is enumerated
                // as an action (a disjunction in it branches), as everystate does.
                if (x.op == .implies) {
                    c.unassigned = false;
                    const cond = c.evalBool(x.l, env) catch |e| {
                        if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                        return e;
                    };
                    if (!cond) return c.cont(rest, sink);
                    return c.act(x.r, env, rest, sink);
                }
                if (x.op == .eq or x.op == .in) if (c.assignTarget(x.l, env)) |i| {
                    const mark = c.trail_len;
                    if (x.op == .eq) {
                        c.unassigned = false;
                        const val = c.eval(x.r, env) catch |e| {
                            if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                            return e;
                        };
                        c.assign(i, val, false);
                        try c.cont(rest, sink);
                    } else {
                        c.unassigned = false;
                        const elems = c.evalSet(x.r, env) catch |e| {
                            if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                            return e;
                        };
                        for (elems) |v| {
                            c.assign(i, v, false);
                            try c.cont(rest, sink);
                            c.undoTo(mark);
                        }
                    }
                    c.undoTo(mark);
                    return;
                };
                c.unassigned = false;
                const ok = c.evalBool(n, env) catch |e| {
                    if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                    return e;
                };
                if (ok) return c.cont(rest, sink);
            },
            .unop => |x| {
                if (x.op == .unchanged and !c.init_mode) {
                    const vars: []const u32 = if (n.aux) |ap| @as(*const []const u32, @ptrCast(@alignCast(ap))).* else blk: {
                        var l: std.ArrayList(u32) = .empty;
                        unchangedVarsEnv(c.a, x.e, env, &l) catch |err| switch (err) {
                            // UNCHANGED e for an expression e (not variables): e' = e
                            error.EvalFailed => {
                                c.unassigned = false;
                                const ok = c.evalBool(n, env) catch |e| {
                                    if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                                    return e;
                                };
                                if (ok) return c.cont(rest, sink) else return;
                            },
                            else => |er| return er,
                        };
                        break :blk l.items;
                    };
                    const mark = c.trail_len;
                    for (vars) |i| {
                        if (c.cur_unset) |u| if (u[i]) {
                            c.undoTo(mark);
                            return c.fail(n, "variable '{s}' not assigned by left operand of \\cdot", .{c.p.var_names[i]});
                        };
                        if (c.next[i]) |v| {
                            if (!V.eql(v, c.cur[i])) {
                                c.undoTo(mark);
                                return;
                            }
                        } else c.assign(i, c.cur[i], true);
                    }
                    try c.cont(rest, sink);
                    c.undoTo(mark);
                    return;
                }
                c.unassigned = false;
                const ok = c.evalBool(n, env) catch |e| {
                    if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                    return e;
                };
                if (ok) return c.cont(rest, sink);
            },
            .action_sq => |x| {
                // [A]_v: the A steps, and the steps leaving v alone
                try c.act(x.a, env, rest, sink);
                const u = try c.a.create(Node);
                u.* = .{ .line = n.line, .data = .{ .unop = .{ .op = .unchanged, .e = x.sub } } };
                return c.act(u, env, rest, sink);
            },
            .action_angle => |x| {
                // <<A>>_v: the A steps that change v
                const k = try c.a.create(Cont);
                const g = try c.a.create(Node);
                g.* = .{ .line = n.line, .data = .{ .unop = .{ .op = .lnot, .e = try c.unchangedNode(n.line, x.sub) } } };
                k.* = .{ .n = g, .env = env, .next = rest };
                return c.act(x.a, env, k, sink);
            },
            else => {
                c.unassigned = false;
                const ok = c.evalBool(n, env) catch |e| {
                    if (c.canDefer(e, rest, deferred_at)) return c.runDeferred(n, env, rest.?, sink);
                    return e;
                };
                if (ok) return c.cont(rest, sink);
            },
        }
    }
};

// ----------------------------------------------------------------- coverage

/// Action labels: 1 + index of the operator in the module (Def.cov_id), or
/// line_bit | line for an inline disjunct. Init is `init_label`.
pub const line_bit: u32 = 0x8000_0000;
pub const init_label: u32 = 0xFFFF_FFFF;

pub fn lineLabel(line: u32) u32 {
    return line_bit | line;
}

pub fn defLabel(d: *const ast.Def) u32 {
    return if (d.cov_id != 0) d.cov_id else lineLabel(d.line);
}

/// A step is named by the innermost operator that Next reaches through \/, \E and
/// LET alone (TLC's rule): a conjunction, IF, CASE and the like settle the name,
/// and what they call does not change it. Does n pass the naming on?
pub fn passesName(n: *const Node) bool {
    return switch (n.data) {
        .disj, .exists, .let => true,
        .conj => |xs| xs.len == 1,
        .ident => |x| x.ref == .op and x.ref.op.fn_binds == null,
        .app => |x| x.ref == .op and x.ref.op.fn_binds == null,
        else => false,
    };
}

/// The Def a Next that is an operator name expands from (it is not itself an action).
pub fn coverageRoot(p: *const Program) ?*ast.Def {
    return switch (p.next.data) {
        .ident => |x| if (x.ref == .op) x.ref.op else null,
        else => null,
    };
}

pub fn labelName(p: *const Program, label: u32, a: std.mem.Allocator) []const u8 {
    if (label == init_label) return "Init";
    if (label == 0) return "Next";
    if (label & line_bit != 0) return std.fmt.allocPrint(a, "line {d}", .{ast.localLine(label & ~line_bit)}) catch "?";
    return p.m.defs[label - 1].name;
}

/// The name of a step in a trace: an inline branch of Next is a step of Next.
pub fn stepName(p: *const Program, label: u32, a: std.mem.Allocator) []const u8 {
    if (label == init_label or (label != 0 and label & line_bit == 0)) return labelName(p, label, a);
    return if (coverageRoot(p)) |d| d.name else "Next";
}

/// Every action Next is made of, by the same rule the enumeration labels them.
pub fn coverageActions(p: *const Program, a: std.mem.Allocator) ![]u32 {
    var out: std.ArrayList(u32) = .empty;
    try collectActions(p.next, 0, false, coverageRoot(p), &out, a, 0);
    return out.items;
}

fn addLabel(out: *std.ArrayList(u32), a: std.mem.Allocator, l: u32) !void {
    for (out.items) |x| if (x == l) return;
    try out.append(a, l);
}

fn collectActions(n: *const Node, label: u32, branch: bool, root: ?*ast.Def, out: *std.ArrayList(u32), a: std.mem.Allocator, depth: u32) error{OutOfMemory}!void {
    if (passesName(n) and depth <= 32) switch (n.data) {
        .conj => |xs| return collectActions(xs[0], label, branch, root, out, a, depth + 1),
        .disj => |xs| {
            for (xs) |x| try collectActions(x, label, true, root, out, a, depth + 1);
            return;
        },
        .exists => |x| return collectActions(x.body, label, true, root, out, a, depth + 1),
        .let => |x| return collectActions(x.body, label, branch, root, out, a, depth + 1),
        .ident, .app => {
            const d = if (n.data == .ident) n.data.ident.ref.op else n.data.app.ref.op;
            return collectActions(d.body, if (d == root) label else defLabel(d), branch, root, out, a, depth + 1);
        },
        else => unreachable,
    };
    try addLabel(out, a, if (label != 0) label else if (branch) lineLabel(n.line) else 0);
}

/// Static metadata for a top-level action disjunct extracted from `Next`.
/// Enables $O(1)$ direct parameterized invocation in `conform` and `mbt`
/// without enumerating the full successor space of `Next`.
pub const ActionInfo = struct {
    name: []const u8,
    def: *ast.Def,
    /// Domain AST node for each parameter of `def` (null if not statically extractable).
    param_domains: []const ?*ast.Node,
    /// True when the action appears once as a clean top-level disjunct with
    /// statically extractable, local-independent parameter domains.
    direct_ok: bool,
    /// True when declared via `.tlz` `fault` (set by caller from `CheckedSpec`).
    is_fault: bool = false,
};

fn nodeHasLocal(n: *const Node) bool {
    return switch (n.data) {
        .ident => |x| x.ref == .local,
        .app => |x| blk: {
            if (x.ref == .local) break :blk true;
            for (x.args) |a| if (nodeHasLocal(a)) break :blk true;
            break :blk false;
        },
        .prime => |x| nodeHasLocal(x),
        .unop => |x| nodeHasLocal(x.e),
        .binop => |x| nodeHasLocal(x.l) or nodeHasLocal(x.r),
        .conj, .disj, .set_enum, .tuple, .product => |xs| blk: {
            for (xs) |x| if (nodeHasLocal(x)) break :blk true;
            break :blk false;
        },
        .if_ => |x| nodeHasLocal(x.c) or nodeHasLocal(x.t) or nodeHasLocal(x.e),
        .case_ => |x| blk: {
            for (x.arms) |arm| if (nodeHasLocal(arm.cond) or nodeHasLocal(arm.val)) break :blk true;
            break :blk if (x.other) |o| nodeHasLocal(o) else false;
        },
        .record => |fs| blk: {
            for (fs) |f| if (nodeHasLocal(f.e)) break :blk true;
            break :blk false;
        },
        .record_set => |fs| blk: {
            for (fs) |f| if (nodeHasLocal(f.e)) break :blk true;
            break :blk false;
        },
        .dot => |x| nodeHasLocal(x.e),
        .apply => |x| blk: {
            if (nodeHasLocal(x.f)) break :blk true;
            for (x.args) |a| if (nodeHasLocal(a)) break :blk true;
            break :blk false;
        },
        .func_set => |x| nodeHasLocal(x.dom) or nodeHasLocal(x.rng),
        .set_filter => |x| nodeHasLocal(x.set),
        .set_map => |x| blk: {
            for (x.binds) |b| if (nodeHasLocal(b.set)) break :blk true;
            break :blk false;
        },
        .func => |x| blk: {
            for (x.binds) |b| if (nodeHasLocal(b.set)) break :blk true;
            break :blk false;
        },
        .exists, .forall => |x| blk: {
            for (x.binds) |b| if (nodeHasLocal(b.set)) break :blk true;
            break :blk nodeHasLocal(x.body);
        },
        .choose => |x| nodeHasLocal(x.set),
        .except => |x| nodeHasLocal(x.f),
        .let => |x| nodeHasLocal(x.body),
        .action_sq => |x| nodeHasLocal(x.a) or nodeHasLocal(x.sub),
        .action_angle => |x| nodeHasLocal(x.a) or nodeHasLocal(x.sub),
        .fairness => |x| nodeHasLocal(x.a) or nodeHasLocal(x.sub),
        .lambda, .num, .str, .boolean, .boolean_set, .at => false,
    };
}

/// Extracts top-level action operators and their `\E` parameter domains from `p.next`.
pub fn extractActions(p: *const Program, a: std.mem.Allocator) ![]ActionInfo {
    var out: std.ArrayList(ActionInfo) = .empty;
    var binds: std.ArrayList(*ast.Node) = .empty;
    defer binds.deinit(a);
    try extractActionsRec(p.next, coverageRoot(p), &binds, &out, a, 0);
    return out.items;
}

fn extractActionsRec(
    n: *const Node,
    root: ?*ast.Def,
    binds: *std.ArrayList(*ast.Node),
    out: *std.ArrayList(ActionInfo),
    a: std.mem.Allocator,
    depth: u32,
) error{OutOfMemory}!void {
    if (depth > 32) return;
    switch (n.data) {
        .disj => |xs| {
            for (xs) |x| try extractActionsRec(x, root, binds, out, a, depth + 1);
        },
        .exists => |x| {
            const mark = binds.items.len;
            defer binds.items.len = mark;
            for (x.binds) |b| {
                for (b.names) |_| try binds.append(a, b.set);
            }
            try extractActionsRec(x.body, root, binds, out, a, depth + 1);
        },
        .ident => |x| {
            if (x.ref != .op) return;
            const d = x.ref.op;
            if (d.fn_binds != null) return;
            if (std.mem.startsWith(u8, d.name, "__tlz_")) return;
            if (d == root) {
                try extractActionsRec(d.body, root, binds, out, a, depth + 1);
                return;
            }
            if (d.params.len != 0) return;
            // If there are unused outer existential binders, don't assume direct_ok.
            const ok = binds.items.len == 0;
            try recordActionInfo(out, a, d, &.{}, ok);
        },
        .app => |x| {
            if (x.ref != .op) return;
            const d = x.ref.op;
            if (d.fn_binds != null) return;
            if (std.mem.startsWith(u8, d.name, "__tlz_")) return;
            if (d == root) {
                try extractActionsRec(d.body, root, binds, out, a, depth + 1);
                return;
            }
            if (x.args.len != d.params.len) return;
            const doms = try a.alloc(?*ast.Node, d.params.len);
            @memset(doms, null);
            var ok = binds.items.len == d.params.len;
            var seen_mask: u64 = 0;
            for (x.args, 0..) |arg, i| {
                if (arg.data == .ident and arg.data.ident.ref == .local) {
                    const loc = arg.data.ident.ref.local;
                    if (loc < binds.items.len) {
                        const bi = binds.items.len - 1 - loc;
                        const dom = binds.items[bi];
                        if (nodeHasLocal(dom)) {
                            ok = false;
                        } else {
                            doms[i] = dom;
                        }
                        if (bi < 64) {
                            const bit = @as(u64, 1) << @intCast(bi);
                            if ((seen_mask & bit) != 0) ok = false;
                            seen_mask |= bit;
                        }
                    } else ok = false;
                } else ok = false;
            }
            try recordActionInfo(out, a, d, doms, ok);
        },
        else => {},
    }
}

fn recordActionInfo(
    out: *std.ArrayList(ActionInfo),
    a: std.mem.Allocator,
    d: *ast.Def,
    doms: []const ?*ast.Node,
    ok: bool,
) !void {
    for (out.items) |*existing| {
        if (existing.def == d or std.mem.eql(u8, existing.name, d.name)) {
            // Multiple disjuncts invoke the same action -> fall back to Next enumeration.
            existing.direct_ok = false;
            return;
        }
    }
    try out.append(a, .{
        .name = d.name,
        .def = d,
        .param_domains = doms,
        .direct_ok = ok,
    });
}

/// The variables UNCHANGED e covers: e is a variable, a tuple of them, or a
/// zero-arity definition of one of those.
pub fn unchangedVars(a: std.mem.Allocator, e: *Node, out: *std.ArrayList(u32)) Error!void {
    return unchangedVarsEnv(a, e, null, out);
}

fn unchangedVarsEnv(a: std.mem.Allocator, e: *Node, env: Env, out: *std.ArrayList(u32)) Error!void {
    switch (e.data) {
        .tuple => |xs| for (xs) |x| try unchangedVarsEnv(a, x, env, out),
        .ident => |x| switch (x.ref) {
            .variable => |i| try out.append(a, i),
            .op => |d| if (d.params.len == 0) return unchangedVarsEnv(a, d.body, null, out) else return error.EvalFailed,
            .local => |i| {
                if (env == null) return error.EvalFailed;
                const f = lookup(env, i);
                return switch (f.b) {
                    .op => |o| if (o.def.params.len == 0) unchangedVarsEnv(a, o.def.body, o.env, out) else error.EvalFailed,
                    .expr => |ex| unchangedVarsEnv(a, ex.n, ex.env, out),
                    .val => error.EvalFailed,
                };
            },
            else => return error.EvalFailed,
        },
        else => return error.EvalFailed,
    }
}

/// TRUE when act would only evaluate n as a Boolean guard: no branching, no
/// assignment, no operator expansion.
fn plainGuard(n: *const Node, env: Env, init_mode: bool) bool {
    return switch (n.data) {
        // `/\ up /\ step < Max` on one line: one conjunct made of guards
        .conj => |xs| for (xs) |x| {
            if (!plainGuard(x, env, init_mode)) break false;
        } else true,
        .disj, .exists, .if_, .case_, .let, .action_sq, .action_angle => false,
        .binop => |x| if (x.op == .eq or x.op == .in) (x.l.data != .prime and !(x.l.data == .ident and switch (x.l.data.ident.ref) {
            .variable => init_mode,
            // a parameter bound to x' by name: an assignment
            .local => |i| lookup(env, i).b == .expr,
            else => false,
        })) else x.op != .implies,
        .unop => |x| x.op != .unchanged,
        .ident => |x| x.ref != .op and x.ref != .local,
        .app => |x| x.ref != .op and x.ref != .local,
        else => true,
    };
}

/// Guards the interner while Print/ToString/TLCGet read or extend it at run time.
/// The largest SUBSET or [S -> T] built ahead of the search (Ctx.precompute).
const precompute_max = 1 << 16;

const bool_set = [_]Value{ .{ .boolean = false }, .{ .boolean = true } };

/// Enumerates every assignment of a bind list (\E x \in S, y \in T ...),
/// yielding the environment with all names pushed in order.
pub const BindIter = struct {
    c: *Ctx,
    env: Env,
    sets: [][]const Value,
    idx: []usize,
    cur: []Value,
    started: bool = false,
    done: bool = false,
    /// the first name whose value next changed (0 for the first binding)
    changed: usize = 0,

    pub fn init(c: *Ctx, bs: []ast.Bind, env: Env) Error!BindIter {
        var n: usize = 0;
        for (bs) |b| n += b.names.len;
        const sets = try c.a.alloc([]const Value, n);
        var k: usize = 0;
        for (bs) |b| {
            const s = try c.evalSet(b.set, env);
            for (b.names) |_| {
                sets[k] = s;
                k += 1;
            }
        }
        const idx = try c.a.alloc(usize, n);
        @memset(idx, 0);
        var it = BindIter{ .c = c, .env = env, .sets = sets, .idx = idx, .cur = try c.a.alloc(Value, n) };
        for (sets) |s| if (s.len == 0) {
            it.done = true;
        };
        return it;
    }

    pub fn next(it: *BindIter) Error!?Env {
        if (it.done) return null;
        if (it.started) {
            // advance the last name fastest
            var j = it.idx.len;
            while (j > 0) {
                j -= 1;
                it.idx[j] += 1;
                if (it.idx[j] < it.sets[j].len) break;
                it.idx[j] = 0;
                if (j == 0) {
                    it.done = true;
                    return null;
                }
            }
            it.changed = j;
            if (it.idx.len == 0) {
                it.done = true;
                return null;
            }
        }
        it.started = true;
        var e = it.env;
        for (it.sets, it.idx, it.cur) |s, i, *cv| {
            cv.* = s[i];
            e = try it.c.push(e, .{ .val = s[i] });
        }
        return e;
    }

    /// The next call to next moves name j on: the bindings that differ from
    /// the current one only in the names after j are skipped.
    pub fn skip(it: *BindIter, j: usize) void {
        for (it.idx[j + 1 ..], it.sets[j + 1 ..]) |*i, s| i.* = s.len - 1;
    }
};
