//! Call by name for operator parameters that are read in another state.
//!
//! Evaluation passes operator arguments by value, which is what a parameter
//! means as long as the body only reads it in the current state. A body that
//! primes its parameter reads it in the next one:
//!
//!   Shift(v) == v # <<>> /\ v' = Tail(v)
//!   Next     == Shift(queue)
//!
//! Here v' is queue', not the value queue had. The same holds under UNCHANGED,
//! in the subscript of an action, and under the temporal operators.
//!
//! This pass runs once, after names are resolved and before any analysis. It
//! gives each such call a copy of the operator with the argument substituted
//! for the parameter, so every engine sees plain `queue' = Tail(queue)`.
//! Locals of the caller that the argument mentions become parameters of the
//! copy; a LET operator is expanded at the call instead.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const Node = ast.Node;
const Def = ast.Def;

pub const Err = error{ OutOfMemory, TooDeep };

/// A recursion that keeps passing a new argument by name never ends.
const max_depth = 64;

const Entry = union(enum) {
    value,
    param: struct { def: *Def, i: usize },
    let: *Def,
};
const Scope = std.ArrayList(Entry);

/// How a name is read: in the current state, by an operator parameter (which
/// may read it in another state), or in another state.
const How = enum(u8) { here, via_op, elsewhere };

/// Per definition, the parameters (bit i) its body reads in another state.
const Marks = struct {
    direct: u64 = 0,
    /// passed to an operator parameter: read in another state if the operator
    /// given for it does so with its own parameter
    via_op: u64 = 0,
    /// LET definitions: how they are used, and so how what they capture is
    used: How = .here,
};

fn bit(i: usize) u64 {
    return @as(u64, 1) << @intCast(@min(i, 63));
}

fn refOf(n: *const Node) ?ast.Ref {
    return switch (n.data) {
        .ident => |x| x.ref,
        .app => |x| x.ref,
        else => null,
    };
}

/// Everything below visits children with the binders of the resolver
/// (eval.Resolver): V.child(node, extra flag) and V.enter/leave for scopes.
fn visit(v: anytype, n: *Node, how: anytype) Err!void {
    switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at, .ident => {},
        .app => |x| for (x.args) |e| try v.child(e, how),
        .prime => |e| try v.child(e, how),
        .unop => |x| try v.child(x.e, how),
        .binop => |x| {
            try v.child(x.l, how);
            try v.child(x.r, how);
        },
        .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| try v.child(e, how),
        .if_ => |x| {
            try v.child(x.c, how);
            try v.child(x.t, how);
            try v.child(x.e, how);
        },
        .case_ => |x| {
            for (x.arms) |arm| {
                try v.child(arm.cond, how);
                try v.child(arm.val, how);
            }
            if (x.other) |o| try v.child(o, how);
        },
        .let => |x| {
            for (x.defs) |d| {
                try v.enter(.{ .let = d });
                try visitDef(v, d, how);
            }
            try v.child(x.body, how);
            v.leave(x.defs.len);
        },
        .exists, .forall => |x| {
            const k = try visitBinds(v, x.binds, how);
            try v.child(x.body, how);
            v.leave(k);
        },
        .choose => |x| {
            try v.child(x.set, how);
            try v.enter(.value);
            try v.child(x.body, how);
            v.leave(1);
        },
        .set_filter => |x| {
            try v.child(x.set, how);
            try v.enter(.value);
            try v.child(x.pred, how);
            v.leave(1);
        },
        .set_map => |x| {
            const k = try visitBinds(v, x.binds, how);
            try v.child(x.e, how);
            v.leave(k);
        },
        .func => |x| {
            const k = try visitBinds(v, x.binds, how);
            try v.child(x.body, how);
            v.leave(k);
        },
        .record, .record_set => |fs| for (fs) |f| try v.child(f.e, how),
        .func_set => |x| {
            try v.child(x.dom, how);
            try v.child(x.rng, how);
        },
        .apply => |x| {
            try v.child(x.f, how);
            for (x.args) |e| try v.child(e, how);
        },
        .dot => |x| try v.child(x.e, how),
        .except => |x| {
            try v.child(x.f, how);
            for (x.updates) |u| {
                for (u.path) |pe| if (pe == .index) for (pe.index) |e| try v.child(e, how);
                try v.child(u.val, how);
            }
        },
        .action_sq, .action_angle => |x| {
            try v.child(x.a, how);
            try v.child(x.sub, how);
        },
        .fairness => |x| {
            try v.child(x.a, how);
            try v.child(x.sub, how);
        },
        .lambda => |d| try visitDef(v, d, how),
    }
}

fn visitBinds(v: anytype, bs: []ast.Bind, how: anytype) Err!usize {
    for (bs) |b| try v.child(b.set, how);
    var k: usize = 0;
    for (bs) |b| for (b.names) |_| {
        try v.enter(.value);
        k += 1;
    };
    return k;
}

fn visitDef(v: anytype, d: *Def, how: anytype) Err!void {
    const inner = v.defHow(d, how);
    for (d.params, 0..) |_, i| try v.enter(.{ .param = .{ .def = d, .i = i } });
    var k = d.params.len;
    if (d.fn_binds) |bs| k += try visitBinds(v, bs, inner);
    try v.child(d.body, inner);
    v.leave(k);
}

// ----------------------------------------------------------------- analysis

const Marker = struct {
    a: std.mem.Allocator,
    marks: *std.AutoHashMapUnmanaged(*const Def, Marks),
    scope: Scope = .empty,
    changed: bool = false,

    fn at(m: *Marker, d: *const Def) Err!*Marks {
        const g = try m.marks.getOrPut(m.a, d);
        if (!g.found_existing) g.value_ptr.* = .{};
        return g.value_ptr;
    }

    fn enter(m: *Marker, e: Entry) Err!void {
        try m.scope.append(m.a, e);
    }

    fn leave(m: *Marker, k: usize) void {
        m.scope.items.len -= k;
    }

    fn defHow(m: *Marker, d: *Def, how: How) How {
        const mk = m.marks.get(d) orelse return how;
        return if (@backingInt(mk.used) > @backingInt(how)) mk.used else how;
    }

    fn entry(m: *const Marker, i: u32) Entry {
        return m.scope.items[m.scope.items.len - 1 - i];
    }

    fn mark(m: *Marker, i: u32, how: How) Err!void {
        if (how == .here) return;
        switch (m.entry(i)) {
            .value => {},
            .param => |p| {
                const mk = try m.at(p.def);
                const old = mk.*;
                if (how == .elsewhere) mk.direct |= bit(p.i) else mk.via_op |= bit(p.i);
                if (mk.direct != old.direct or mk.via_op != old.via_op) m.changed = true;
            },
            .let => |d| {
                const mk = try m.at(d);
                if (@backingInt(how) > @backingInt(mk.used)) {
                    mk.used = how;
                    d.elsewhere = how == .elsewhere;
                    m.changed = true;
                }
            },
        }
    }

    fn child(m: *Marker, n: *Node, how: How) Err!void {
        switch (n.data) {
            .ident => |x| if (x.ref == .local) try m.mark(x.ref.local, how),
            .app => |x| {
                var callee: ?*const Def = null;
                var op_param = false;
                switch (x.ref) {
                    .op => |d| callee = d,
                    .local => |i| {
                        try m.mark(i, how);
                        switch (m.entry(i)) {
                            .let => |d| callee = d,
                            else => op_param = true,
                        }
                    },
                    // read in a state between the two, or in later ones
                    .builtin => |b| switch (b) {
                        .cdot, .tlz_recoverable, .tlz_within_leadsto, .tlz_within_eventually => {
                            for (x.args) |e| try m.child(e, .elsewhere);
                            return;
                        },
                        else => {},
                    },
                    else => {},
                }
                const mk: Marks = if (callee) |d| m.marks.get(d) orelse .{} else .{};
                for (x.args, 0..) |e, i| {
                    const h: How = if (how == .elsewhere or mk.direct & bit(i) != 0)
                        .elsewhere
                    else if (op_param or mk.via_op & bit(i) != 0) .via_op else how;
                    try m.child(e, h);
                }
            },
            .prime => |e| try m.child(e, .elsewhere),
            .unop => |x| try m.child(x.e, switch (x.op) {
                .unchanged, .box, .diamond => .elsewhere,
                else => how,
            }),
            .binop => |x| {
                const h: How = if (x.op == .leadsto) .elsewhere else how;
                try m.child(x.l, h);
                try m.child(x.r, h);
            },
            .action_sq, .action_angle => |x| {
                try m.child(x.a, how);
                try m.child(x.sub, .elsewhere);
            },
            .fairness => |x| {
                try m.child(x.a, .elsewhere);
                try m.child(x.sub, .elsewhere);
            },
            else => try visit(m, n, how),
        }
    }
};

// ------------------------------------------------------------- substitution

/// Copies a tree, giving each reference to a local from outside it to `sub`.
const Cloner = struct {
    a: std.mem.Allocator,
    /// binders of the copied tree passed so far
    depth: u32 = 0,
    sub: *const Sub,

    /// What the locals outside the copied tree become (0: the nearest).
    const Sub = union(enum) {
        /// moved under `by` more binders
        shift: u32,
        /// kept[i]: the new local for old local i
        renumber: []const u32,
        /// the body of an operator with n parameters: an argument for each, or
        /// (null) a parameter of the copy; other locals move by `outer`
        call: struct { args: []const ?*Node, kept: []const u32, arg_sub: *const Sub, outer: i64 },
    };

    fn node(c: *Cloner, n: *const Node) Err!*Node {
        if (n.data == .ident and n.data.ident.ref == .local and n.data.ident.ref.local >= c.depth)
            return c.free(n);
        const out = try c.a.create(Node);
        out.* = .{ .line = n.line, .data = n.data, .paren = n.paren, .cache = n.cache };
        // a dot's cache is filled in as it runs
        if (n.data == .dot) out.cache = 0;
        switch (out.data) {
            .num, .str, .boolean, .boolean_set, .at, .ident => {},
            .app => |*x| {
                x.args = try c.nodes(x.args);
                if (x.ref == .local and x.ref.local >= c.depth) try c.freeApp(out);
            },
            .prime => |*e| e.* = try c.node(e.*),
            .unop => |*x| x.e = try c.node(x.e),
            .binop => |*x| {
                x.l = try c.node(x.l);
                x.r = try c.node(x.r);
            },
            .conj, .disj, .set_enum, .tuple, .product => |*xs| xs.* = try c.nodes(xs.*),
            .if_ => |*x| {
                x.c = try c.node(x.c);
                x.t = try c.node(x.t);
                x.e = try c.node(x.e);
            },
            .case_ => |*x| {
                const arms = try c.a.dupe(ast.Arm, x.arms);
                for (arms) |*arm| arm.* = .{ .cond = try c.node(arm.cond), .val = try c.node(arm.val) };
                x.arms = arms;
                if (x.other) |o| x.other = try c.node(o);
            },
            .let => |*x| {
                const defs = try c.a.dupe(*Def, x.defs);
                for (defs) |*d| {
                    c.depth += 1;
                    d.* = try c.def(d.*);
                }
                x.defs = defs;
                x.body = try c.node(x.body);
                c.depth -= @intCast(defs.len);
            },
            .exists, .forall => |*x| {
                const d = c.depth;
                x.binds = try c.binds(x.binds);
                x.body = try c.node(x.body);
                c.depth = d;
            },
            .choose => |*x| {
                x.set = try c.node(x.set);
                c.depth += 1;
                x.body = try c.node(x.body);
                c.depth -= 1;
            },
            .set_filter => |*x| {
                x.set = try c.node(x.set);
                c.depth += 1;
                x.pred = try c.node(x.pred);
                c.depth -= 1;
            },
            .set_map => |*x| {
                const d = c.depth;
                x.binds = try c.binds(x.binds);
                x.e = try c.node(x.e);
                c.depth = d;
            },
            .func => |*x| {
                const d = c.depth;
                x.binds = try c.binds(x.binds);
                x.body = try c.node(x.body);
                c.depth = d;
            },
            .record, .record_set => |*fs| {
                const out_fs = try c.a.dupe(ast.Field, fs.*);
                for (out_fs) |*f| f.e = try c.node(f.e);
                fs.* = out_fs;
            },
            .func_set => |*x| {
                x.dom = try c.node(x.dom);
                x.rng = try c.node(x.rng);
            },
            .apply => |*x| {
                x.f = try c.node(x.f);
                x.args = try c.nodes(x.args);
            },
            .dot => |*x| x.e = try c.node(x.e),
            .except => |*x| {
                x.f = try c.node(x.f);
                const us = try c.a.dupe(ast.Update, x.updates);
                for (us) |*u| {
                    const path = try c.a.dupe(ast.PathElem, u.path);
                    for (path) |*pe| if (pe.* == .index) {
                        pe.* = .{ .index = try c.nodes(pe.index) };
                    };
                    u.* = .{ .path = path, .val = try c.node(u.val) };
                }
                x.updates = us;
            },
            .action_sq, .action_angle => |*x| {
                x.a = try c.node(x.a);
                x.sub = try c.node(x.sub);
            },
            .fairness => |*x| {
                x.a = try c.node(x.a);
                x.sub = try c.node(x.sub);
            },
            .lambda => |*d| d.* = try c.def(d.*),
        }
        return out;
    }

    fn nodes(c: *Cloner, xs: []*Node) Err![]*Node {
        const out = try c.a.alloc(*Node, xs.len);
        for (xs, out) |x, *o| o.* = try c.node(x);
        return out;
    }

    /// Leaves c.depth inside the binders.
    fn binds(c: *Cloner, bs: []ast.Bind) Err![]ast.Bind {
        const out = try c.a.dupe(ast.Bind, bs);
        for (out) |*b| b.set = try c.node(b.set);
        for (out) |b| c.depth += @intCast(b.names.len);
        return out;
    }

    fn def(c: *Cloner, d: *const Def) Err!*Def {
        const out = try c.a.create(Def);
        out.* = d.*;
        const saved = c.depth;
        defer c.depth = saved;
        c.depth += @intCast(d.params.len);
        if (d.fn_binds) |bs| out.fn_binds = try c.binds(bs);
        out.body = try c.node(d.body);
        return out;
    }

    /// The new local for the free local i, or the argument put in its place.
    fn target(c: *Cloner, i: u32) union(enum) { local: u32, arg: *Node } {
        const f = i - c.depth;
        switch (c.sub.*) {
            .shift => |by| return .{ .local = i + by },
            .renumber => |to| return .{ .local = c.depth + to[f] },
            .call => |k| {
                if (f >= k.args.len) return .{ .local = @intCast(@as(i64, i) + k.outer) };
                const pi = k.args.len - 1 - f;
                if (k.args[pi]) |arg| return .{ .arg = arg };
                return .{ .local = c.depth + k.kept[pi] };
            },
        }
    }

    fn placeArg(c: *Cloner, arg: *Node) Err!*Node {
        // the argument as it stands at the call, then under the binders here
        var first = Cloner{ .a = c.a, .sub = c.sub.call.arg_sub };
        const moved = try first.node(arg);
        if (c.depth == 0) return moved;
        const by = Sub{ .shift = c.depth };
        var second = Cloner{ .a = c.a, .sub = &by };
        return second.node(moved);
    }

    fn free(c: *Cloner, n: *const Node) Err!*Node {
        switch (c.target(n.data.ident.ref.local)) {
            .arg => |arg| return c.placeArg(arg),
            .local => |l| {
                const out = try c.a.create(Node);
                out.* = .{ .line = n.line, .data = n.data, .paren = n.paren };
                out.data.ident.ref = .{ .local = l };
                return out;
            },
        }
    }

    /// F(x) for an operator parameter F: what was given for F, applied.
    fn freeApp(c: *Cloner, out: *Node) Err!void {
        const x = &out.data.app;
        switch (c.target(x.ref.local)) {
            .local => |l| x.ref = .{ .local = l },
            .arg => |arg0| {
                const arg = try c.placeArg(arg0);
                switch (arg.data) {
                    .ident => |id| {
                        x.name = id.name;
                        x.ref = id.ref;
                    },
                    .lambda => |d| {
                        const put = try expand(c.a, d, x.args, 0);
                        out.data = put.data;
                        out.paren = put.paren;
                        out.cache = put.cache;
                    },
                    else => {},
                }
            },
        }
    }
};

/// The body of d with its parameters replaced by args. The body stands `up`
/// binders further out than the args do.
fn expand(a: std.mem.Allocator, d: *const Def, args: []*Node, up: u32) Err!*Node {
    const by_name = try a.alloc(?*Node, args.len);
    for (args, by_name) |x, *o| o.* = x;
    const same = Cloner.Sub{ .shift = 0 };
    const sub = Cloner.Sub{ .call = .{ .args = by_name, .kept = &.{}, .arg_sub = &same, .outer = @as(i64, up) - @as(i64, @intCast(args.len)) } };
    var c = Cloner{ .a = a, .sub = &sub };
    return c.node(d.body);
}

fn sameTree(comptime T: type, x: T, y: T) bool {
    switch (@typeInfo(T)) {
        .pointer => |p| switch (p.size) {
            .one => {
                if (p.child == Node) {
                    if (std.meta.activeTag(x.data) != std.meta.activeTag(y.data)) return false;
                    return switch (x.data) {
                        inline else => |px, tag| sameTree(@TypeOf(px), px, @field(y.data, @tagName(tag))),
                    };
                }
                return x == y;
            },
            .slice => {
                if (x.len != y.len) return false;
                for (x, y) |ex, ey| if (!sameTree(p.child, ex, ey)) return false;
                return true;
            },
            else => return x == y,
        },
        .optional => |o| {
            if (x == null or y == null) return x == null and y == null;
            return sameTree(o.child, x.?, y.?);
        },
        .@"struct" => |s| {
            inline for (s.field_names, s.field_types) |f, FT| if (!sameTree(FT, @field(x, f), @field(y, f))) return false;
            return true;
        },
        .@"union" => {
            if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
            return switch (x) {
                inline else => |px, tag| sameTree(@TypeOf(px), px, @field(y, @tagName(tag))),
            };
        },
        .void => return true,
        else => return x == y,
    }
}

// ------------------------------------------------------------------ rewrite

const Copy = struct { args: []const ?*Node, def: *Def };

const Rewriter = struct {
    a: std.mem.Allocator,
    marks: *std.AutoHashMapUnmanaged(*const Def, Marks),
    scope: Scope = .empty,
    copies: std.AutoHashMapUnmanaged(*const Def, std.ArrayList(Copy)) = .empty,
    made: std.ArrayList(*Def) = .empty,
    changed: bool = false,
    /// calls being expanded inside one another
    nested: u32 = 0,

    fn enter(r: *Rewriter, e: Entry) Err!void {
        try r.scope.append(r.a, e);
    }

    fn leave(r: *Rewriter, k: usize) void {
        r.scope.items.len -= k;
    }

    fn defHow(_: *Rewriter, _: *Def, _: void) void {}

    fn marksOf(r: *const Rewriter, d: *const Def) Marks {
        return r.marks.get(d) orelse .{};
    }

    /// Finds state variables in a tree, also those a LET definition around it reads.
    const Reads = struct {
        r: *Rewriter,
        depth: u32 = 0,
        found: bool = false,

        fn enter(v: *Reads, _: Entry) Err!void {
            v.depth += 1;
        }
        fn leave(v: *Reads, k: usize) void {
            v.depth -= @intCast(k);
        }
        fn defHow(_: *Reads, _: *Def, _: void) void {}
        fn child(v: *Reads, n: *Node, _: void) Err!void {
            if (v.found) return;
            if (E.readsStateVar(n)) {
                v.found = true;
                return;
            }
            if (refOf(n)) |ref| if (ref == .local and ref.local >= v.depth) {
                const at = v.r.scope.items.len - 1 - (ref.local - v.depth);
                if (v.r.scope.items[at] == .let) {
                    const len = v.r.scope.items.len;
                    v.r.scope.items.len = at;
                    defer v.r.scope.items.len = len;
                    // a recursive definition does not look into itself again
                    const d = v.r.scope.items.ptr[at].let;
                    if (d.analysing) return;
                    d.analysing = true;
                    defer d.analysing = false;
                    var inner = Reads{ .r = v.r, .depth = @intCast(1 + d.params.len) };
                    if (d.fn_binds) |bs| _ = try visitBinds(&inner, bs, {});
                    try inner.child(d.body, {});
                    if (inner.found) v.found = true;
                }
            };
            try visit(v, n, {});
        }
    };

    fn readsState(r: *Rewriter, n: *Node) Err!bool {
        var v = Reads{ .r = r };
        try v.child(n, {});
        return v.found;
    }

    /// Whether an operator argument reads its own parameters in another state.
    fn opReadsElsewhere(r: *Rewriter, arg: *const Node) bool {
        const d: *const Def = switch (arg.data) {
            .lambda => |d| d,
            else => switch (refOf(arg) orelse return false) {
                .op => |d| d,
                .local => |i| switch (r.scope.items[r.scope.items.len - 1 - i]) {
                    .let => |d| d,
                    else => return false,
                },
                else => return false,
            },
        };
        const mk = r.marksOf(d);
        return mk.direct != 0;
    }

    fn child(r: *Rewriter, n: *Node, _: void) Err!void {
        if (n.data == .app) try r.call(n);
        try visit(r, n, {});
    }

    fn call(r: *Rewriter, n: *Node) Err!void {
        const x = n.data.app;
        const len = r.scope.items.len;
        const d: *Def, const let_at: ?usize = switch (x.ref) {
            .op => |d| .{ d, null },
            .local => |i| switch (r.scope.items[len - 1 - i]) {
                .let => |d| .{ d, len - 1 - i },
                else => return,
            },
            else => return,
        };
        if (d.params.len != x.args.len) return;
        const mk = r.marksOf(d);
        if (mk.direct | mk.via_op == 0) return;

        var ops = false;
        for (x.args, 0..) |arg, i| if (d.opParam(i) and r.opReadsElsewhere(arg)) {
            ops = true;
        };
        const by_name = try r.a.alloc(?*Node, x.args.len);
        var any = false;
        for (x.args, by_name, 0..) |arg, *o, i| {
            o.* = null;
            if (d.opParam(i)) {
                if (ops) o.* = arg;
                continue;
            }
            const elsewhere = mk.direct & bit(i) != 0 or (ops and mk.via_op & bit(i) != 0);
            if (elsewhere and try r.readsState(arg)) {
                o.* = arg;
                any = true;
            }
        }
        if (!any) return;

        r.nested += 1;
        defer r.nested -= 1;
        if (r.nested > max_depth) return error.TooDeep;

        if (let_at) |at| {
            r.changed = true;
            const put = try expand(r.a, d, x.args, @intCast(len - 1 - at));
            n.data = put.data;
            n.paren = true;
            n.cache = put.cache;
            // the expansion may itself be such a call
            if (n.data == .app) try r.call(n);
            return;
        }

        for (by_name) |*o| if (o.*) |arg| {
            o.* = try r.withoutLets(arg);
        };
        // the caller's locals the arguments mention: parameters of the copy
        var lifted: std.ArrayList(u32) = .empty;
        for (by_name) |o| if (o) |arg| {
            var fl = Free{ .a = r.a, .out = &lifted };
            try fl.child(arg, {});
        };
        for (lifted.items) |l| switch (r.scope.items[len - 1 - l]) {
            .param => |p| if (p.def.opParam(p.i)) return, // known once its own operator is copied
            else => {},
        };

        r.changed = true;
        const copy = try r.copyOf(d, by_name, lifted.items, len);
        var args: std.ArrayList(*Node) = .empty;
        for (x.args, by_name) |arg, o| if (o == null) try args.append(r.a, arg);
        for (lifted.items) |l| {
            const id = try r.a.create(Node);
            id.* = .{ .line = n.line, .data = .{ .ident = .{ .name = "local", .ref = .{ .local = l } } } };
            try args.append(r.a, id);
        }
        n.data = if (args.items.len == 0)
            .{ .ident = .{ .name = x.name, .ref = .{ .op = copy } } }
        else
            .{ .app = .{ .name = x.name, .args = args.items, .ref = .{ .op = copy } } };
    }

    /// The copy of d with by_name substituted (made once per such arguments).
    fn copyOf(r: *Rewriter, d: *Def, by_name: []const ?*Node, lifted: []const u32, len: usize) Err!*Def {
        const g = try r.copies.getOrPut(r.a, d);
        if (!g.found_existing) g.value_ptr.* = .empty;
        if (lifted.len == 0) for (g.value_ptr.items) |c| {
            if (sameTree([]const ?*Node, c.args, by_name)) return c.def;
        };

        var params: std.ArrayList([]const u8) = .empty;
        var arity: std.ArrayList(u8) = .empty;
        for (d.params, by_name, 0..) |name, o, i| if (o == null) {
            try params.append(r.a, name);
            try arity.append(r.a, if (d.arity.len > i) d.arity[i] else 0);
        };
        for (lifted, 0..) |_, i| {
            try params.append(r.a, try std.fmt.allocPrint(r.a, "arg_{d}", .{i + 1}));
            try arity.append(r.a, 0);
        }
        const np: u32 = @intCast(params.items.len);
        const kept = try r.a.alloc(u32, d.params.len);
        var k: u32 = 0;
        for (by_name, kept) |o, *to| {
            to.* = if (o == null) np - 1 - k else 0;
            if (o == null) k += 1;
        }
        const lift = try r.a.alloc(u32, len);
        @memset(lift, 0);
        for (lifted, 0..) |l, i| lift[l] = @intCast(lifted.len - 1 - i);

        const arg_sub = Cloner.Sub{ .renumber = lift };
        const sub = Cloner.Sub{ .call = .{ .args = by_name, .kept = kept, .arg_sub = &arg_sub, .outer = 0 } };
        const out = try r.a.create(Def);
        out.* = d.*;
        out.params = params.items;
        out.arity = arity.items;
        out.copy = true;
        try g.value_ptr.append(r.a, .{ .args = by_name, .def = out });
        try r.made.append(r.a, out);

        var c = Cloner{ .a = r.a, .sub = &sub };
        if (d.fn_binds) |bs| out.fn_binds = try c.binds(bs);
        out.body = try c.node(d.body);

        const outer = r.scope;
        r.scope = .empty;
        defer r.scope = outer;
        try visitDef(r, out, {});
        return out;
    }

    /// arg with the LET definitions it names from outside itself expanded.
    fn withoutLets(r: *Rewriter, arg: *Node) Err!*Node {
        const same = Cloner.Sub{ .shift = 0 };
        var c = Cloner{ .a = r.a, .sub = &same };
        const out = try c.node(arg);
        var v = Lets{ .r = r };
        try v.child(out, {});
        return out;
    }

    const Lets = struct {
        r: *Rewriter,
        depth: u32 = 0,
        nested: u32 = 0,

        fn enter(v: *Lets, _: Entry) Err!void {
            v.depth += 1;
        }
        fn leave(v: *Lets, k: usize) void {
            v.depth -= @intCast(k);
        }
        fn defHow(_: *Lets, _: *Def, _: void) void {}
        fn child(v: *Lets, n: *Node, _: void) Err!void {
            v.nested += 1;
            defer v.nested -= 1;
            // a syntax tree is never this deep: a recursive LET operator is
            if (v.nested > 2000) return error.TooDeep;
            if (refOf(n)) |ref| if (ref == .local and ref.local >= v.depth) {
                const at = v.r.scope.items.len - 1 - (ref.local - v.depth);
                switch (v.r.scope.items[at]) {
                    .let => |d| if (d.fn_binds == null) {
                        const args: []*Node = if (n.data == .app) n.data.app.args else &.{};
                        if (args.len == d.params.len) {
                            const up: u32 = @intCast(v.r.scope.items.len - 1 - at + v.depth);
                            const put = try expand(v.r.a, d, args, up);
                            n.data = put.data;
                            n.paren = true;
                            n.cache = put.cache;
                            return v.child(n, {});
                        }
                    } else {
                        // f[x \in S] == e by itself, unless it is recursive
                        const up: u32 = @intCast(v.r.scope.items.len - 1 - at + v.depth);
                        const fnode = try v.r.a.create(Node);
                        fnode.* = .{ .line = n.line, .data = .{ .func = .{ .binds = d.fn_binds.?, .body = d.body } } };
                        const as_def = Def{ .name = d.name, .params = &.{}, .body = fnode, .line = d.line };
                        const put = try expand(v.r.a, &as_def, &.{}, up);
                        n.data = put.data;
                        n.paren = true;
                        return v.child(n, {});
                    },
                    else => {},
                }
            };
            try visit(v, n, {});
        }
    };
};

/// The locals from outside a tree that it mentions, each once.
const Free = struct {
    a: std.mem.Allocator,
    out: *std.ArrayList(u32),
    depth: u32 = 0,

    fn enter(v: *Free, _: Entry) Err!void {
        v.depth += 1;
    }
    fn leave(v: *Free, k: usize) void {
        v.depth -= @intCast(k);
    }
    fn defHow(_: *Free, _: *Def, _: void) void {}
    fn child(v: *Free, n: *Node, _: void) Err!void {
        if (refOf(n)) |ref| if (ref == .local and ref.local >= v.depth) {
            const l = ref.local - v.depth;
            if (std.mem.indexOfScalar(u32, v.out.items, l) == null) try v.out.append(v.a, l);
        };
        try visit(v, n, {});
    }
};

/// Rewrites the resolved module m in place; copies are added to its definitions.
pub fn run(a: std.mem.Allocator, m: *ast.Module) Err!void {
    var marks: std.AutoHashMapUnmanaged(*const Def, Marks) = .empty;
    var r = Rewriter{ .a = a, .marks = &marks };
    // copies and expansions bring LET definitions of their own, marked and
    // rewritten in the next round
    for (0..max_depth) |_| {
        var mk = Marker{ .a = a, .marks = &marks };
        while (true) {
            mk.changed = false;
            for (m.defs) |d| try visitDef(&mk, d, .here);
            if (!mk.changed) break;
        }
        var any = false;
        var it = marks.valueIterator();
        while (it.next()) |x| if (x.direct | x.via_op != 0) {
            any = true;
        };
        if (!any) return;

        r.changed = false;
        for (m.defs) |d| try visitDef(&r, d, {});
        for (m.assumes) |as| try r.child(as.node, {});
        if (!r.changed) return;
        if (r.made.items.len == 0) continue;
        const defs = try a.alloc(*Def, m.defs.len + r.made.items.len);
        @memcpy(defs[0..m.defs.len], m.defs);
        @memcpy(defs[m.defs.len..], r.made.items);
        m.defs = defs;
        r.made.clearRetainingCapacity();
    }
    return error.TooDeep;
}
