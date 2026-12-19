//! Temporal properties (PROPERTIES in the cfg) over the explicit state graph.
//!
//! `Compiler` turns the property definitions (and the fairness conjuncts of
//! the SPECIFICATION) into flat lists: state predicates to evaluate in every
//! state, fairness actions to enumerate from every state, and properties
//! that refer to them. \A over constant sets and conjunctions are expanded.
//! The graph search itself is in graph.zig.

const std = @import("std");
const ast = @import("ast.zig");
const V = @import("value.zig");
const G = @import("graph.zig");
const E = @import("eval.zig");
const Node = ast.Node;
const Value = V.Value;

const pa = std.heap.page_allocator;

// ------------------------------------------------------------------ the spec

/// One WF/SF conjunct (after expanding \A over constant sets).
pub const Fair = struct {
    strong: bool,
    a: *Node,
    sub: *Node,
    env: E.Env,
    /// the subscript covers every variable, so <<A>>_v holds iff the state changes
    all_vars: bool,
    /// a fairness condition of the spec; false: WF/SF inside a property, kept
    /// for its bits only (ENABLED <<A>>_v per state, <<A>>_v per edge)
    cond: bool = true,
    /// (not a condition) the atom that is <<A>>_v on an edge: ENABLED falls
    /// back to "some successor is an A step" when A cannot be enumerated
    step_atom: ?u32 = null,
};

/// An action evaluated on every edge (s, t) of the graph, for a property:
/// A, <<A>>_v (A and v changes) or [A]_v (A or v unchanged).
pub const Atom = struct { a: *Node, sub: ?*Node = null, kind: enum { plain, angle, square }, env: E.Env };

pub const Pred = struct { node: *Node, env: E.Env };

pub const Kind = G.Kind;
pub const Prop = G.Prop;

pub const ActProp = struct { a: *Node, sub: *Node, env: E.Env, all_vars: bool };

pub const Live = struct {
    fair: []const Fair = &.{},
    preds: []const Pred = &.{},
    props: []const Prop = &.{},
    acts: []const ActProp = &.{},
    /// the properties of kind .invariant ([]P over a state predicate): checked
    /// as invariants while searching, as TLC does
    invs: []const u32 = &.{},
    /// actions evaluated on every edge (bit fair.len + j of the edge mask)
    atoms: []const Atom = &.{},
    /// automata of the general properties (kind .tableau)
    auts: []const G.Aut = &.{},
    /// the graph needs a stuttering edge at every state (general properties)
    stutter: bool = false,
    /// some property needs the state graph (not only []P and [][A]_v, which are
    /// checked while searching)
    graph: bool = false,
    /// the bits of the fairness conditions of the spec
    cond_mask: u64 = ~@as(u64, 0),
};

pub const max_fair = G.max_fair;

// ------------------------------------------------------------------ compiler

pub const CompileError = error{ Unsupported, OutOfMemory };

pub const Compiler = struct {
    p: *E.Program,
    fair: std.ArrayList(Fair) = .empty,
    preds: std.ArrayList(Pred) = .empty,
    props: std.ArrayList(Prop) = .empty,
    acts: std.ArrayList(ActProp) = .empty,
    err: []const u8 = "",
    name: []const u8 = "",
    depth: u32 = 0,
    atoms: std.ArrayList(Atom) = .empty,
    auts: std.ArrayList(G.Aut) = .empty,
    /// formulas of the property being turned into an automaton (hash-consed)
    forms: std.ArrayList(Form) = .empty,

    fn fail(c: *Compiler, comptime fmt: []const u8, args: anytype) CompileError {
        c.err = std.fmt.allocPrint(c.p.a, fmt, args) catch "unsupported temporal formula";
        return error.Unsupported;
    }

    fn ctx(c: *Compiler) E.Ctx {
        return .{ .p = c.p, .a = c.p.a, .next = &.{} };
    }

    fn constSet(c: *Compiler, n: *Node, env: E.Env) CompileError![]const Value {
        if (E.readsState(n)) return c.fail("{s}: a quantifier domain in a temporal formula depends on the state (line {d})", .{ c.name, n.line });
        var cx = c.ctx();
        return cx.evalSet(n, env) catch return c.fail("{s}: cannot evaluate a quantifier domain (line {d}): {s}", .{ c.name, n.line, cx.err_msg });
    }

    /// The environment for calling a user definition with `args` (as callOp does).
    fn callEnv(c: *Compiler, d: *ast.Def, args: []*Node, env: E.Env, line: u32) CompileError!E.Env {
        if (d.fn_binds != null) return c.fail("{s}: function definition {s} in a temporal formula (line {d})", .{ c.name, d.name, line });
        if (args.len != d.params.len) return c.fail("{s}: '{s}' takes {d} arguments (line {d})", .{ c.name, d.name, d.params.len, line });
        var e: E.Env = null;
        var cx = c.ctx();
        for (args) |arg| {
            if (E.readsState(arg)) return c.fail("{s}: argument of {s} depends on the state (line {d})", .{ c.name, d.name, line });
            const v = cx.eval(arg, env) catch return c.fail("{s}: cannot evaluate an argument of {s}: {s}", .{ c.name, d.name, cx.err_msg });
            e = try cx.push(e, .{ .val = v });
        }
        return e;
    }

    fn opRef(n: *Node) ?struct { d: *ast.Def, args: []*Node } {
        return switch (n.data) {
            .ident => |x| if (x.ref == .op) .{ .d = x.ref.op, .args = &.{} } else null,
            .app => |x| if (x.ref == .op) .{ .d = x.ref.op, .args = x.args } else null,
            else => null,
        };
    }

    fn predIndex(c: *Compiler, n: *Node, env: E.Env) CompileError!u32 {
        for (c.preds.items, 0..) |q, i| if (q.node == n and q.env == env) return @intCast(i);
        try c.preds.append(c.p.a, .{ .node = n, .env = env });
        return @intCast(c.preds.items.len - 1);
    }

    fn statePred(c: *Compiler, n: *Node, env: E.Env) CompileError!u32 {
        if (!try isStatePred(c.p.a, n)) return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(c.p.a, c.p.src_files, n.line), ast.localLine(n.line) });
        return c.predIndex(n, env);
    }

    fn addProp(c: *Compiler, p: Prop) !void {
        try c.props.append(c.p.a, p);
    }

    /// Compiles one temporal formula (a property) under `env`.
    pub fn prop(c: *Compiler, n: *Node, env: E.Env) CompileError!void {
        c.depth += 1;
        defer c.depth -= 1;
        if (c.depth > 200) return c.fail("{s}: temporal definitions nest too deeply", .{c.name});
        if (try isStatePred(c.p.a, n)) {
            return c.addProp(.{ .name = c.name, .kind = .init_pred, .p = try c.predIndex(n, env) });
        }
        switch (n.data) {
            .conj => |xs| for (xs) |x| try c.prop(x, env),
            .ident, .app => {
                if (n.data == .app and n.data.app.ref == .builtin) {
                    const ap = n.data.app;
                    switch (ap.ref.builtin) {
                        .tlz_recoverable => {
                            if (ap.args.len != 1) return c.fail("{s}: TLZ_RECOVERABLE expects 1 argument", .{c.name});
                            return c.addProp(.{ .name = c.name, .kind = .recoverable, .p = try c.statePred(ap.args[0], env) });
                        },
                        .tlz_within_leadsto => {
                            if (ap.args.len != 3) return c.fail("{s}: TLZ_WITHIN_LEADSTO expects 3 arguments", .{c.name});
                            var cx = c.ctx();
                            const kv = cx.eval(ap.args[0], env) catch return c.fail("{s}: within(k) bound must be a constant integer", .{c.name});
                            if (kv != .int or kv.int < 0 or kv.int > std.math.maxInt(u32)) return c.fail("{s}: within(k) bound must be a non-negative integer", .{c.name});
                            return c.addProp(.{
                                .name = c.name,
                                .kind = .within_leadsto,
                                .p = try c.statePred(ap.args[1], env),
                                .q = try c.statePred(ap.args[2], env),
                                .bound = @intCast(kv.int),
                            });
                        },
                        .tlz_within_eventually => {
                            if (ap.args.len != 2) return c.fail("{s}: TLZ_WITHIN_EVENTUALLY expects 2 arguments", .{c.name});
                            var cx = c.ctx();
                            const kv = cx.eval(ap.args[0], env) catch return c.fail("{s}: within(k) bound must be a constant integer", .{c.name});
                            if (kv != .int or kv.int < 0 or kv.int > std.math.maxInt(u32)) return c.fail("{s}: within(k) bound must be a non-negative integer", .{c.name});
                            return c.addProp(.{
                                .name = c.name,
                                .kind = .within_eventually,
                                .q = try c.statePred(ap.args[1], env),
                                .bound = @intCast(kv.int),
                            });
                        },
                        else => {},
                    }
                }
                const r = opRef(n) orelse return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(c.p.a, c.p.src_files, n.line), ast.localLine(n.line) });
                const e2 = try c.callEnv(r.d, r.args, env, n.line);
                try c.prop(r.d.body, e2);
            },
            .forall => |q| {
                var cx = c.ctx();
                for (q.binds) |b| _ = try c.constSet(b.set, env);
                var it = E.BindIter.init(&cx, q.binds, env) catch return c.fail("{s}: cannot expand a quantifier", .{c.name});
                while (it.next() catch return c.fail("{s}: cannot expand a quantifier", .{c.name})) |e2| try c.prop(q.body, e2);
            },
            .binop => |x| if (x.op == .leadsto and try isStatePred(c.p.a, x.l) and try isStatePred(c.p.a, x.r))
                try c.addProp(.{ .name = c.name, .kind = .leadsto, .p = try c.statePred(x.l, env), .q = try c.statePred(x.r, env) })
            else
                try c.tableau(n, env),
            .unop => |u| switch (u.op) {
                .box => try c.box(n, u.e, env),
                .diamond => if (u.e.data == .unop and u.e.data.unop.op == .box and try isStatePred(c.p.a, u.e.data.unop.e))
                    try c.addProp(.{ .name = c.name, .kind = .eventually_always, .p = try c.statePred(u.e.data.unop.e, env) })
                else if (try isStatePred(c.p.a, u.e))
                    try c.addProp(.{ .name = c.name, .kind = .eventually, .q = try c.statePred(u.e, env) })
                else
                    try c.tableau(n, env),
                else => try c.tableau(n, env),
            },
            else => try c.tableau(n, env),
        }
    }

    fn box(c: *Compiler, whole: *Node, e: *Node, env: E.Env) CompileError!void {
        if (try isStatePred(c.p.a, e)) return c.addProp(.{ .name = c.name, .kind = .invariant, .p = try c.predIndex(e, env) });
        switch (e.data) {
            .action_sq => |s| {
                try c.acts.append(c.p.a, .{ .a = s.a, .sub = s.sub, .env = env, .all_vars = c.allVars(s.sub) });
                try c.addProp(.{ .name = c.name, .kind = .action_box, .act = @intCast(c.acts.items.len - 1) });
            },
            .unop => |u| if (u.op == .diamond and try isStatePred(c.p.a, u.e))
                try c.addProp(.{ .name = c.name, .kind = .inf_often, .q = try c.statePred(u.e, env) })
            else
                try c.tableau(whole, env),
            .binop => |b| if (b.op == .implies and b.r.data == .unop and b.r.data.unop.op == .diamond and try isStatePred(c.p.a, b.l) and try isStatePred(c.p.a, b.r.data.unop.e))
                try c.addProp(.{ .name = c.name, .kind = .leadsto, .p = try c.statePred(b.l, env), .q = try c.statePred(b.r.data.unop.e, env) })
            else
                try c.tableau(whole, env),
            else => try c.tableau(whole, env),
        }
    }

    fn allVars(c: *Compiler, sub: *Node) bool {
        var l: std.ArrayList(u32) = .empty;
        E.unchangedVars(c.p.a, sub, &l) catch return false;
        const nv = c.p.m.variables.len;
        const seen = c.p.a.alloc(bool, nv) catch return false;
        @memset(seen, false);
        var k: usize = 0;
        for (l.items) |i| if (!seen[i]) {
            seen[i] = true;
            k += 1;
        };
        return k == nv;
    }

    /// The WF/SF conjuncts of a SPECIFICATION body.
    pub fn fairness(c: *Compiler, n: *Node, env: E.Env) CompileError!void {
        c.depth += 1;
        defer c.depth -= 1;
        if (c.depth > 200) return c.fail("fairness definitions nest too deeply", .{});
        switch (n.data) {
            .conj => |xs| for (xs) |x| try c.fairness(x, env),
            .fairness => |f| {
                const fenv = if (E.closed(f.a, 0) and E.closed(f.sub, 0)) null else env;
                try c.fair.append(c.p.a, .{ .strong = f.strong, .a = f.a, .sub = f.sub, .env = fenv, .all_vars = c.allVars(f.sub) });
            },
            .ident, .app => {
                if (n.data == .ident and n.data.ident.ref == .local and env != null) {
                    const f = E.lookup(env, n.data.ident.ref.local);
                    if (f.b == .op) return c.fairness(f.b.op.def.body, f.b.op.env);
                }
                const r = opRef(n) orelse return;
                if (!try hasFairness(c.p.a, n)) return;
                const e2 = try c.callEnv(r.d, r.args, env, n.line);
                try c.fairness(r.d.body, e2);
            },
            .forall => |q| {
                if (!try hasFairness(c.p.a, n)) return;
                var cx = c.ctx();
                for (q.binds) |b| _ = try c.constSet(b.set, env);
                var it = E.BindIter.init(&cx, q.binds, env) catch return c.fail("cannot expand a quantifier in the fairness condition", .{});
                while (it.next() catch return c.fail("cannot expand a quantifier in the fairness condition", .{})) |e2| try c.fairness(q.body, e2);
            },
            .let => |l| {
                if (!try hasFairness(c.p.a, n)) return;
                var cx = c.ctx();
                const e2 = cx.letEnv(l.defs, env) catch return c.fail("cannot expand LET in the fairness condition", .{});
                try c.fairness(l.body, e2);
            },
            .if_ => |x| {
                if (!try hasFairness(c.p.a, n)) return;
                var cx = c.ctx();
                const cond = cx.evalBool(x.c, env) catch return c.fail("IF condition in fairness must be constant", .{});
                try c.fairness(if (cond) x.t else x.e, env);
            },
            else => {},
        }
    }

    pub fn finish(c: *Compiler) !Live {
        var invs: std.ArrayList(u32) = .empty;
        var graph = false;
        for (c.props.items, 0..) |pr, i| switch (pr.kind) {
            .invariant => try invs.append(c.p.a, @intCast(i)),
            .action_box => {},
            else => graph = true,
        };
        // atom literals name their edge bit now that the fairness entries are known
        const nfair: u32 = @intCast(c.fair.items.len);
        for (c.auts.items) |*au| {
            const mut_nodes = try c.p.a.dupe(G.ANode, au.nodes);
            for (mut_nodes) |*nd| {
                const mut_lits = try c.p.a.dupe(G.Lit, nd.lits);
                for (mut_lits) |*l| if (l.kind == .atom) {
                    l.kind = .step;
                    l.idx += nfair;
                };
                nd.lits = mut_lits;
            }
            au.nodes = mut_nodes;
        }
        var cond: u64 = 0;
        for (c.fair.items, 0..) |f, k| if (f.cond) {
            cond |= @as(u64, 1) << @intCast(k);
        };
        return .{
            .fair = c.fair.items,
            .preds = c.preds.items,
            .props = c.props.items,
            .acts = c.acts.items,
            .invs = invs.items,
            .atoms = c.atoms.items,
            .auts = c.auts.items,
            .stutter = c.auts.items.len > 0,
            .graph = graph,
            .cond_mask = cond,
        };
    }

    /// Edge-mask bits in use (fairness entries, then atoms): at most 64.
    pub fn bitsUsed(c: *const Compiler) usize {
        return c.fair.items.len + c.atoms.items.len;
    }

    // ------------------------------------------------- general properties

    /// A property no pattern above covers: the automaton of its negation (a
    /// behaviour it accepts is a counterexample), checked on the product of
    /// the state graph and the automaton (graph.zig).
    fn tableau(c: *Compiler, n: *Node, env: E.Env) CompileError!void {
        c.forms.clearRetainingCapacity();
        const root = try c.ltl(n, env, true);
        const au = try c.gpvw(root);
        try c.auts.append(c.p.a, au);
        try c.addProp(.{ .name = c.name, .kind = .tableau, .aut = @intCast(c.auts.items.len - 1) });
    }

    fn form(c: *Compiler, f: Form) CompileError!u32 {
        for (c.forms.items, 0..) |g, i| if (std.meta.eql(f, g)) return @intCast(i);
        if (c.forms.items.len >= 128) return c.fail("{s}: the temporal formula is too large (over 128 subformulas)", .{c.name});
        try c.forms.append(c.p.a, f);
        return @intCast(c.forms.items.len - 1);
    }

    fn lit(c: *Compiler, kind: G.LitKind, idx: u32, neg: bool) CompileError!u32 {
        return c.form(.{ .lit = .{ .kind = kind, .idx = idx, .neg = neg } });
    }

    fn both(c: *Compiler, a: u32, b: u32) CompileError!u32 {
        return c.form(.{ .and_ = .{ a, b } });
    }

    fn either(c: *Compiler, a: u32, b: u32) CompileError!u32 {
        return c.form(.{ .or_ = .{ a, b } });
    }

    fn always(c: *Compiler, a: u32) CompileError!u32 {
        return c.form(.{ .always = a });
    }

    fn eventually(c: *Compiler, a: u32) CompileError!u32 {
        return c.form(.{ .eventually = a });
    }

    fn atom(c: *Compiler, at: Atom, neg: bool) CompileError!u32 {
        for (c.atoms.items, 0..) |x, j| if (x.a == at.a and x.sub == at.sub and x.kind == at.kind and x.env == at.env) return c.lit(.atom, @intCast(j), neg);
        try c.atoms.append(c.p.a, at);
        return c.lit(.atom, @intCast(c.atoms.items.len - 1), neg);
    }

    fn unsupported(c: *Compiler, n: *Node) CompileError {
        return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(c.p.a, c.p.src_files, n.line), ast.localLine(n.line) });
    }

    /// n (negated when `neg`) in negation normal form.
    fn ltl(c: *Compiler, n: *Node, env: E.Env, neg: bool) CompileError!u32 {
        c.depth += 1;
        defer c.depth -= 1;
        if (c.depth > 200) return c.fail("{s}: temporal definitions nest too deeply", .{c.name});
        if (try isStatePred(c.p.a, n)) return c.lit(.pred, try c.predIndex(n, env), neg);
        switch (n.data) {
            .conj, .disj => |xs| {
                const is_and = (n.data == .conj) != neg;
                var acc = try c.ltl(xs[0], env, neg);
                for (xs[1..]) |x| {
                    const y = try c.ltl(x, env, neg);
                    acc = if (is_and) try c.both(acc, y) else try c.either(acc, y);
                }
                return acc;
            },
            .unop => |u| switch (u.op) {
                .lnot => return c.ltl(u.e, env, !neg),
                .box => {
                    if (u.e.data == .action_sq) {
                        // [][A]_v
                        const s = u.e.data.action_sq;
                        const at = try c.atom(.{ .a = s.a, .sub = s.sub, .kind = .square, .env = env }, neg);
                        return if (neg) c.eventually(at) else c.always(at);
                    }
                    const e = try c.ltl(u.e, env, neg);
                    return if (neg) c.eventually(e) else c.always(e);
                },
                .diamond => {
                    if (u.e.data == .action_angle) {
                        // <><<A>>_v
                        const s = u.e.data.action_angle;
                        const at = try c.atom(.{ .a = s.a, .sub = s.sub, .kind = .angle, .env = env }, neg);
                        return if (neg) c.always(at) else c.eventually(at);
                    }
                    const e = try c.ltl(u.e, env, neg);
                    return if (neg) c.always(e) else c.eventually(e);
                },
                else => return c.actionAtom(n, env, neg),
            },
            .binop => |b| switch (b.op) {
                .implies => {
                    // a => b is ~a \/ b
                    const l = try c.ltl(b.l, env, !neg);
                    const r = try c.ltl(b.r, env, neg);
                    return if (neg) c.both(l, r) else c.either(l, r);
                },
                .equiv => {
                    const a1 = try c.ltl(b.l, env, false);
                    const a0 = try c.ltl(b.l, env, true);
                    const b1 = try c.ltl(b.r, env, neg);
                    const b0 = try c.ltl(b.r, env, !neg);
                    return c.either(try c.both(a1, b1), try c.both(a0, b0));
                },
                .leadsto => {
                    // a ~> b is [](~a \/ <>b)
                    const na = try c.ltl(b.l, env, !neg);
                    const pb = try c.ltl(b.r, env, neg);
                    if (neg) return c.eventually(try c.both(na, try c.always(pb)));
                    return c.always(try c.either(na, try c.eventually(pb)));
                },
                else => return c.actionAtom(n, env, neg),
            },
            .if_ => |x| {
                if (!try isStatePred(c.p.a, x.c)) return c.unsupported(n);
                const ct = try c.ltl(x.c, env, false);
                const cf = try c.ltl(x.c, env, true);
                return c.either(try c.both(ct, try c.ltl(x.t, env, neg)), try c.both(cf, try c.ltl(x.e, env, neg)));
            },
            .ident, .app => {
                const r = opRef(n) orelse return c.actionAtom(n, env, neg);
                if (!try isTemporal(c.p.a, n)) return c.actionAtom(n, env, neg);
                const e2 = try c.callEnv(r.d, r.args, env, n.line);
                return c.ltl(r.d.body, e2, neg);
            },
            .forall, .exists => |q| {
                if (!try isTemporal(c.p.a, n)) return c.actionAtom(n, env, neg);
                const is_and = (n.data == .forall) != neg;
                var cx = c.ctx();
                for (q.binds) |b| _ = try c.constSet(b.set, env);
                var it = E.BindIter.init(&cx, q.binds, env) catch return c.fail("{s}: cannot expand a quantifier", .{c.name});
                var acc: ?u32 = null;
                while (it.next() catch return c.fail("{s}: cannot expand a quantifier", .{c.name})) |e2| {
                    const y = try c.ltl(q.body, e2, neg);
                    acc = if (acc) |x| (if (is_and) try c.both(x, y) else try c.either(x, y)) else y;
                }
                return acc orelse c.form(if (is_and) .tt else .ff);
            },
            .fairness => |f| {
                // WF_v(A): []<>~ENABLED <<A>>_v \/ []<><<A>>_v
                // SF_v(A): <>[]~ENABLED <<A>>_v \/ []<><<A>>_v
                const k: u32 = @intCast(c.fair.items.len);
                const step = try c.atom(.{ .a = f.a, .sub = f.sub, .kind = .angle, .env = env }, neg);
                const j = c.forms.items[step].lit.idx;
                try c.fair.append(c.p.a, .{ .strong = f.strong, .a = f.a, .sub = f.sub, .env = env, .all_vars = c.allVars(f.sub), .cond = false, .step_atom = j });
                const en = try c.lit(.en, k, !neg);
                const inf_step = if (neg) try c.eventually(try c.always(step)) else try c.always(try c.eventually(step));
                const no_en = if (f.strong)
                    (if (neg) try c.always(try c.eventually(en)) else try c.eventually(try c.always(en)))
                else
                    (if (neg) try c.eventually(try c.always(en)) else try c.always(try c.eventually(en)));
                return if (neg) c.both(inf_step, no_en) else c.either(inf_step, no_en);
            },
            .action_sq => |s| return c.atom(.{ .a = s.a, .sub = s.sub, .kind = .square, .env = env }, neg),
            .action_angle => |s| return c.atom(.{ .a = s.a, .sub = s.sub, .kind = .angle, .env = env }, neg),
            else => return c.actionAtom(n, env, neg),
        }
    }

    /// An action (no temporal operator) as a formula: it holds of the first step.
    fn actionAtom(c: *Compiler, n: *Node, env: E.Env, neg: bool) CompileError!u32 {
        if (try isTemporal(c.p.a, n)) return c.unsupported(n);
        return c.atom(.{ .a = n, .kind = .plain, .env = env }, neg);
    }

    /// The generalised Büchi automaton of a formula in negation normal form
    /// (Gerth, Peled, Vardi, Wolper: "Simple on-the-fly automatic verification
    /// of linear temporal logic", 1995).
    fn gpvw(c: *Compiler, root: u32) CompileError!G.Aut {
        const a = c.p.a;
        const Item = struct { incoming: []const u32, new: u128, old: u128, next: u128 };
        const Done = struct { incoming: std.ArrayList(u32), old: u128, next: u128 };
        const init_mark = std.math.maxInt(u32);
        var done: std.ArrayList(Done) = .empty;
        var work: std.ArrayList(Item) = .empty;
        const bit = struct {
            fn of(i: u32) u128 {
                return @as(u128, 1) << @intCast(i);
            }
        }.of;
        try work.append(a, .{ .incoming = &.{init_mark}, .new = bit(root), .old = 0, .next = 0 });
        while (work.pop()) |item0| {
            var item = item0;
            if (item.new == 0) {
                const same = for (done.items) |*d| {
                    if (d.old == item.old and d.next == item.next) break d;
                } else null;
                if (same) |d| {
                    for (item.incoming) |x| if (std.mem.indexOfScalar(u32, d.incoming.items, x) == null) try d.incoming.append(a, x);
                    continue;
                }
                var inc: std.ArrayList(u32) = .empty;
                try inc.appendSlice(a, item.incoming);
                try done.append(a, .{ .incoming = inc, .old = item.old, .next = item.next });
                if (done.items.len > 4096) return c.fail("{s}: the temporal formula's automaton is too large", .{c.name});
                const id: u32 = @intCast(done.items.len - 1);
                const one = try a.alloc(u32, 1);
                one[0] = id;
                try work.append(a, .{ .incoming = one, .new = item.next, .old = 0, .next = 0 });
                continue;
            }
            const eta: u32 = @intCast(@ctz(item.new));
            item.new &= ~bit(eta);
            if (item.old & bit(eta) != 0) {
                try work.append(a, item);
                continue;
            }
            item.old |= bit(eta);
            switch (c.forms.items[eta]) {
                .tt => try work.append(a, item),
                .ff => {},
                .lit => |l| {
                    // drop the node when the opposite literal is there
                    const opp = for (c.forms.items, 0..) |f, i| {
                        if (f == .lit and f.lit.kind == l.kind and f.lit.idx == l.idx and f.lit.neg != l.neg) break @as(?u32, @intCast(i));
                    } else null;
                    if (opp) |o| if (item.old & bit(o) != 0) continue;
                    try work.append(a, item);
                },
                .and_ => |p| {
                    item.new |= (bit(p[0]) | bit(p[1])) & ~item.old;
                    try work.append(a, item);
                },
                .or_ => |p| {
                    var x = item;
                    x.new |= bit(p[0]) & ~item.old;
                    var y = item;
                    y.new |= bit(p[1]) & ~item.old;
                    try work.append(a, x);
                    try work.append(a, y);
                },
                .always => |p| {
                    item.new |= bit(p) & ~item.old;
                    item.next |= bit(eta);
                    try work.append(a, item);
                },
                .eventually => |p| {
                    var x = item;
                    x.new |= bit(p) & ~item.old;
                    var y = item;
                    y.next |= bit(eta);
                    try work.append(a, x);
                    try work.append(a, y);
                },
            }
        }
        // acceptance: one set per <>b, the nodes where it is not pending or b holds
        var evs: std.ArrayList(u32) = .empty;
        for (c.forms.items, 0..) |f, i| if (f == .eventually) try evs.append(a, @intCast(i));
        if (evs.items.len > 64) return c.fail("{s}: the temporal formula has too many <> (over 64)", .{c.name});
        const nodes = try a.alloc(G.ANode, done.items.len);
        var inits: std.ArrayList(u32) = .empty;
        for (done.items, nodes, 0..) |d, *nd, qi| {
            var lits: std.ArrayList(G.Lit) = .empty;
            var bits = d.old;
            while (bits != 0) {
                const i: u32 = @intCast(@ctz(bits));
                bits &= bits - 1;
                if (c.forms.items[i] == .lit) try lits.append(a, c.forms.items[i].lit);
            }
            var acc: u64 = 0;
            for (evs.items, 0..) |e, j| {
                const b = c.forms.items[e].eventually;
                if (d.old & bit(e) == 0 or d.old & bit(b) != 0) acc |= @as(u64, 1) << @intCast(j);
            }
            var succ: std.ArrayList(u32) = .empty;
            for (done.items, 0..) |d2, qj| if (std.mem.indexOfScalar(u32, d2.incoming.items, @intCast(qi)) != null) try succ.append(a, @intCast(qj));
            if (std.mem.indexOfScalar(u32, d.incoming.items, init_mark) != null) try inits.append(a, @intCast(qi));
            nd.* = .{ .lits = lits.items, .succ = succ.items, .acc = acc };
        }
        return .{ .nodes = nodes, .init = inits.items, .nacc = @intCast(evs.items.len) };
    }
};

/// A formula of a general property, in negation normal form.
const Form = union(enum) {
    tt,
    ff,
    lit: G.Lit,
    and_: [2]u32,
    or_: [2]u32,
    always: u32,
    eventually: u32,
};

/// Holds a temporal operator (as opposed to a state predicate or an action).
pub fn isTemporal(a: std.mem.Allocator, n: *Node) !bool {
    return scan(a, n, .temporal);
}

// --------------------------------------------------------------- AST queries

fn children(a: std.mem.Allocator, n: *Node, out: *std.ArrayList(*Node)) !void {
    switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at, .ident => {},
        .app => |x| for (x.args) |e| try out.append(a, e),
        .prime => |e| try out.append(a, e),
        .unop => |x| try out.append(a, x.e),
        .binop => |x| {
            try out.append(a, x.l);
            try out.append(a, x.r);
        },
        .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| try out.append(a, e),
        .if_ => |x| {
            try out.append(a, x.c);
            try out.append(a, x.t);
            try out.append(a, x.e);
        },
        .case_ => |x| {
            for (x.arms) |arm| {
                try out.append(a, arm.cond);
                try out.append(a, arm.val);
            }
            if (x.other) |o| try out.append(a, o);
        },
        .let => |x| {
            for (x.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| try out.append(a, b.set);
                try out.append(a, d.body);
            }
            try out.append(a, x.body);
        },
        .exists, .forall => |x| {
            for (x.binds) |b| try out.append(a, b.set);
            try out.append(a, x.body);
        },
        .choose => |x| {
            try out.append(a, x.set);
            try out.append(a, x.body);
        },
        .set_filter => |x| {
            try out.append(a, x.set);
            try out.append(a, x.pred);
        },
        .set_map => |x| {
            for (x.binds) |b| try out.append(a, b.set);
            try out.append(a, x.e);
        },
        .func => |x| {
            for (x.binds) |b| try out.append(a, b.set);
            try out.append(a, x.body);
        },
        .record, .record_set => |fs| for (fs) |f| try out.append(a, f.e),
        .func_set => |x| {
            try out.append(a, x.dom);
            try out.append(a, x.rng);
        },
        .apply => |x| {
            try out.append(a, x.f);
            for (x.args) |e| try out.append(a, e);
        },
        .dot => |x| try out.append(a, x.e),
        .except => |x| {
            try out.append(a, x.f);
            for (x.updates) |u| {
                for (u.path) |pe| if (pe == .index) for (pe.index) |e| try out.append(a, e);
                try out.append(a, u.val);
            }
        },
        .action_sq, .action_angle => |x| {
            try out.append(a, x.a);
            try out.append(a, x.sub);
        },
        .fairness => |x| {
            try out.append(a, x.a);
            try out.append(a, x.sub);
        },
        .lambda => |d| try out.append(a, d.body),
    }
}

const Scan = enum { state_pred, fairness, temporal };

fn scan(a: std.mem.Allocator, root: *Node, what: Scan) !bool {
    var arena = std.heap.ArenaAllocator.init(pa);
    defer arena.deinit();
    const ta = arena.allocator();
    var seen: std.AutoHashMapUnmanaged(*ast.Def, void) = .empty;
    var work: std.ArrayList(*Node) = .empty;
    try work.append(ta, root);
    while (work.pop()) |n| {
        switch (n.data) {
            .prime => if (what == .state_pred) return false,
            .action_sq, .action_angle => if (what == .temporal) return true else if (what == .state_pred) return false,
            // ENABLED A is a state predicate (the interpreter evaluates it; the compiler refuses it)
            .unop => |u| if (u.op == .box or u.op == .diamond) {
                if (what != .fairness) return what == .temporal;
            } else if (u.op == .unchanged) {
                if (what == .state_pred) return false;
            } else if (u.op == .enabled) continue,
            .binop => |b| if (b.op == .leadsto and what != .fairness) return what == .temporal,
            .fairness => return what != .state_pred,
            .ident, .app => {
                if (n.data == .app and n.data.app.ref == .builtin) {
                    switch (n.data.app.ref.builtin) {
                        .tlz_recoverable, .tlz_within_leadsto, .tlz_within_eventually => {
                            if (what == .state_pred) return false;
                            if (what == .temporal) return true;
                        },
                        else => {},
                    }
                }
                const r = Compiler.opRef(n);
                if (r) |rr| if (!seen.contains(rr.d)) {
                    try seen.put(ta, rr.d, {});
                    try work.append(ta, rr.d.body);
                    if (rr.d.fn_binds) |bs| for (bs) |b| try work.append(ta, b.set);
                };
            },
            else => {},
        }
        try children(ta, n, &work);
    }
    _ = a;
    return what == .state_pred;
}

/// TRUE when n holds no temporal operator and no primed variable, so it is
/// evaluated in a single state.
pub fn isStatePred(a: std.mem.Allocator, n: *Node) !bool {
    return scan(a, n, .state_pred);
}

fn hasFairness(a: std.mem.Allocator, n: *Node) !bool {
    return scan(a, n, .fairness);
}

/// "File.tla " for a line in a module the spec extends or instantiates.
fn fileNote(a: std.mem.Allocator, files: []const ast.SrcFile, line: u32) []const u8 {
    const f = ast.fileOf(files, line) orelse return "";
    return std.fmt.allocPrint(a, "{s} ", .{f.path}) catch "";
}
