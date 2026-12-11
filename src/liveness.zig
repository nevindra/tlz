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
};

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
        if (!try isStatePred(c.p.a, n)) return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(n.line), ast.localLine(n.line) });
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
                const r = opRef(n) orelse return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(n.line), ast.localLine(n.line) });
                const e2 = try c.callEnv(r.d, r.args, env, n.line);
                try c.prop(r.d.body, e2);
            },
            .forall => |q| {
                var cx = c.ctx();
                for (q.binds) |b| _ = try c.constSet(b.set, env);
                var it = E.BindIter.init(&cx, q.binds, env) catch return c.fail("{s}: cannot expand a quantifier", .{c.name});
                while (it.next() catch return c.fail("{s}: cannot expand a quantifier", .{c.name})) |e2| try c.prop(q.body, e2);
            },
            .binop => |x| switch (x.op) {
                .leadsto => try c.addProp(.{ .name = c.name, .kind = .leadsto, .p = try c.statePred(x.l, env), .q = try c.statePred(x.r, env) }),
                else => return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(n.line), ast.localLine(n.line) }),
            },
            .unop => |u| switch (u.op) {
                .box => try c.box(n, u.e, env),
                .diamond => switch (u.e.data) {
                    .unop => |ub| if (ub.op == .box)
                        try c.addProp(.{ .name = c.name, .kind = .eventually_always, .p = try c.statePred(ub.e, env) })
                    else
                        return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(n.line), ast.localLine(n.line) }),
                    else => try c.addProp(.{ .name = c.name, .kind = .eventually, .q = try c.statePred(u.e, env) }),
                },
                else => return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(n.line), ast.localLine(n.line) }),
            },
            else => return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(n.line), ast.localLine(n.line) }),
        }
    }

    fn box(c: *Compiler, whole: *Node, e: *Node, env: E.Env) CompileError!void {
        if (try isStatePred(c.p.a, e)) return c.addProp(.{ .name = c.name, .kind = .invariant, .p = try c.predIndex(e, env) });
        switch (e.data) {
            .action_sq => |s| {
                try c.acts.append(c.p.a, .{ .a = s.a, .sub = s.sub, .env = env, .all_vars = c.allVars(s.sub) });
                try c.addProp(.{ .name = c.name, .kind = .action_box, .act = @intCast(c.acts.items.len - 1) });
            },
            .unop => |u| if (u.op == .diamond)
                try c.addProp(.{ .name = c.name, .kind = .inf_often, .q = try c.statePred(u.e, env) })
            else
                return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(whole.line), ast.localLine(whole.line) }),
            .binop => |b| if (b.op == .implies and b.r.data == .unop and b.r.data.unop.op == .diamond)
                try c.addProp(.{ .name = c.name, .kind = .leadsto, .p = try c.statePred(b.l, env), .q = try c.statePred(b.r.data.unop.e, env) })
            else
                return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(whole.line), ast.localLine(whole.line) }),
            else => return c.fail("{s}: unsupported temporal formula at {s}line {d}", .{ c.name, fileNote(whole.line), ast.localLine(whole.line) }),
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
                try c.fair.append(c.p.a, .{ .strong = f.strong, .a = f.a, .sub = f.sub, .env = env, .all_vars = c.allVars(f.sub) });
            },
            .ident, .app => {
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
            else => {},
        }
    }

    pub fn finish(c: *Compiler) Live {
        var invs: std.ArrayList(u32) = .empty;
        for (c.props.items, 0..) |pr, i| if (pr.kind == .invariant) invs.append(c.p.a, @intCast(i)) catch {};
        return .{ .fair = c.fair.items, .preds = c.preds.items, .props = c.props.items, .acts = c.acts.items, .invs = invs.items };
    }
};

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
        },        .lambda => |d| try out.append(a, d.body),
    }
}

const Scan = enum { state_pred, fairness };

fn scan(a: std.mem.Allocator, root: *Node, what: Scan) !bool {
    var arena = std.heap.ArenaAllocator.init(pa);
    defer arena.deinit();
    const ta = arena.allocator();
    var seen: std.AutoHashMapUnmanaged(*ast.Def, void) = .empty;
    var work: std.ArrayList(*Node) = .empty;
    try work.append(ta, root);
    while (work.pop()) |n| {
        switch (n.data) {
            .prime, .action_sq, .action_angle => if (what == .state_pred) return false,
            .unop => |u| if (what == .state_pred and (u.op == .box or u.op == .diamond or u.op == .enabled or u.op == .unchanged)) return false,
            .binop => |b| if (what == .state_pred and b.op == .leadsto) return false,
            .fairness => if (what == .state_pred) return false else return true,
            .ident, .app => {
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
fn fileNote(line: u32) []const u8 {
    const f = ast.fileOf(line) orelse return "";
    return std.fmt.allocPrint(std.heap.page_allocator, "{s} ", .{f.path}) catch "";
}
