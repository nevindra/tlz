//! Compact stack-based linear bytecode VM for pure TLA+ state predicates
//! (invariants, `TypeOK`, and quantifier-heavy guards) in interpreter mode (#87).
//!
//! Compiles pure AST predicates once before BFS into a flat `[]const Op` array
//! evaluated over stack-allocated registers with zero heap allocations. Any
//! unsupported AST construct or runtime error returns `null` so callers fall back
//! cleanly to `eval.Ctx.evalBool` with identical error reporting.

const std = @import("std");
const ast = @import("ast.zig");
const Node = ast.Node;
const V = @import("value.zig");
const Value = V.Value;
const E = @import("eval.zig");

pub const Op = union(enum) {
    load_var: u16,
    load_local: u8,
    load_const: u16,
    load_bool: bool,
    load_int: i64,
    field: u32,
    apply,
    card,
    len,
    eq,
    neq,
    lt,
    le,
    gt,
    ge,
    add,
    sub,
    mul,
    div,
    mod,
    neg,
    lnot,
    member,
    not_member,
    in_nat,
    in_int,
    in_bool,
    in_range, // pops hi, lo, x -> bool (lo <= x <= hi)
    jump: u16,
    jump_if_false_peek: u16, // peeks top bool; if false jumps (leaving false), else pops
    jump_if_true_peek: u16, // peeks top bool; if true jumps (leaving true), else pops
    jump_if_false_pop: u16, // pops top bool; if false jumps
    forall_init: struct { slot: u8, end_ip: u16 },
    forall_step: struct { slot: u8, body_ip: u16, end_ip: u16 },
    exists_init: struct { slot: u8, end_ip: u16 },
    exists_step: struct { slot: u8, body_ip: u16, end_ip: u16 },
};

pub const Code = struct {
    ops: []const Op,
    consts: []const Value,
};

const Compiler = struct {
    a: std.mem.Allocator,
    p: *const E.Program,
    ops: std.ArrayList(Op) = .empty,
    consts: std.ArrayList(Value) = .empty,
    /// Maps De Bruijn depth (pushed from outer to inner) -> local slot index.
    locals_depth: u8 = 0,
    inline_depth: u8 = 0,

    fn emit(self: *Compiler, op: Op) !usize {
        if (self.ops.items.len >= 4096) return error.Unsupported;
        const idx = self.ops.items.len;
        try self.ops.append(self.a, op);
        return idx;
    }

    fn addConst(self: *Compiler, v: Value) !u16 {
        if (self.consts.items.len >= 1024) return error.Unsupported;
        const idx: u16 = @intCast(self.consts.items.len);
        try self.consts.append(self.a, v);
        return idx;
    }

    fn compileNode(self: *Compiler, n: *const Node) error{ Unsupported, OutOfMemory }!void {
        if (n.kval) |kp| {
            const v = @as(*const Value, @ptrCast(@alignCast(kp))).*;
            switch (v) {
                .boolean => |b| _ = try self.emit(.{ .load_bool = b }),
                .int => |x| _ = try self.emit(.{ .load_int = x }),
                else => {
                    const ci = try self.addConst(v);
                    _ = try self.emit(.{ .load_const = ci });
                },
            }
            return;
        }
        switch (n.data) {
            .boolean => |b| _ = try self.emit(.{ .load_bool = b }),
            .num => |x| _ = try self.emit(.{ .load_int = x }),
            .str => |s| {
                const ci = try self.addConst(.{ .str = s.id });
                _ = try self.emit(.{ .load_const = ci });
            },
            .boolean_set => {
                const ci = try self.addConst(.{ .set = &.{ .{ .boolean = false }, .{ .boolean = true } } });
                _ = try self.emit(.{ .load_const = ci });
            },
            .ident => |x| switch (x.ref) {
                .variable => |vi| _ = try self.emit(.{ .load_var = @intCast(vi) }),
                .local => |db| {
                    if (db >= self.locals_depth) return error.Unsupported;
                    const slot: u8 = @intCast(self.locals_depth - 1 - db);
                    _ = try self.emit(.{ .load_local = slot });
                },
                .constant => |ci_idx| {
                    if (ci_idx >= self.p.consts.len) return error.Unsupported;
                    const ci = try self.addConst(self.p.consts[ci_idx]);
                    _ = try self.emit(.{ .load_const = ci });
                },
                .op => |d| {
                    if (d.params.len != 0 or d.fn_binds != null) return error.Unsupported;
                    if (d.cached) |ptr| {
                        const v = @as(*const Value, @ptrCast(@alignCast(ptr))).*;
                        const ci = try self.addConst(v);
                        _ = try self.emit(.{ .load_const = ci });
                        return;
                    }
                    if (self.inline_depth >= 8) return error.Unsupported;
                    self.inline_depth += 1;
                    defer self.inline_depth -= 1;
                    try self.compileNode(d.body);
                },
                else => return error.Unsupported,
            },
            .dot => |x| {
                try self.compileNode(x.e);
                _ = try self.emit(.{ .field = x.id });
            },
            .apply => |x| {
                if (x.args.len != 1) return error.Unsupported;
                try self.compileNode(x.f);
                try self.compileNode(x.args[0]);
                _ = try self.emit(.apply);
            },
            .app => |x| switch (x.ref) {
                .builtin => |b| switch (b) {
                    .cardinality => {
                        if (x.args.len != 1) return error.Unsupported;
                        try self.compileNode(x.args[0]);
                        _ = try self.emit(.card);
                    },
                    .len => {
                        if (x.args.len != 1) return error.Unsupported;
                        try self.compileNode(x.args[0]);
                        _ = try self.emit(.len);
                    },
                    else => return error.Unsupported,
                },
                else => return error.Unsupported,
            },
            .unop => |x| switch (x.op) {
                .lnot => {
                    try self.compileNode(x.e);
                    _ = try self.emit(.lnot);
                },
                .neg => {
                    try self.compileNode(x.e);
                    _ = try self.emit(.neg);
                },
                else => return error.Unsupported,
            },
            .binop => |x| switch (x.op) {
                .eq => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.eq);
                },
                .neq => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.neq);
                },
                .lt => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.lt);
                },
                .le => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.le);
                },
                .gt => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.gt);
                },
                .ge => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.ge);
                },
                .plus => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.add);
                },
                .minus => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.sub);
                },
                .times => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.mul);
                },
                .div => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.div);
                },
                .mod => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.mod);
                },
                .in, .notin => {
                    const neg = x.op == .notin;
                    // Fast paths for `x \in Nat`, `x \in Int`, `x \in BOOLEAN`, `x \in a..b`
                    if (x.r.data == .boolean_set) {
                        try self.compileNode(x.l);
                        _ = try self.emit(.in_bool);
                        if (neg) _ = try self.emit(.lnot);
                        return;
                    }
                    if (x.r.data == .ident and x.r.data.ident.ref == .builtin) {
                        const bi = x.r.data.ident.ref.builtin;
                        if (bi == .nat) {
                            try self.compileNode(x.l);
                            _ = try self.emit(.in_nat);
                            if (neg) _ = try self.emit(.lnot);
                            return;
                        }
                        if (bi == .int) {
                            try self.compileNode(x.l);
                            _ = try self.emit(.in_int);
                            if (neg) _ = try self.emit(.lnot);
                            return;
                        }
                    }
                    if (x.r.data == .binop and x.r.data.binop.op == .dotdot) {
                        try self.compileNode(x.l);
                        try self.compileNode(x.r.data.binop.l);
                        try self.compileNode(x.r.data.binop.r);
                        _ = try self.emit(.in_range);
                        if (neg) _ = try self.emit(.lnot);
                        return;
                    }
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(if (neg) .not_member else .member);
                },
                .implies => {
                    try self.compileNode(x.l);
                    _ = try self.emit(.lnot);
                    const j = try self.emit(.{ .jump_if_true_peek = 0 });
                    try self.compileNode(x.r);
                    self.ops.items[j] = .{ .jump_if_true_peek = @intCast(self.ops.items.len) };
                },
                .equiv => {
                    try self.compileNode(x.l);
                    try self.compileNode(x.r);
                    _ = try self.emit(.eq);
                },
                else => return error.Unsupported,
            },
            .conj => |xs| {
                if (xs.len == 0) {
                    _ = try self.emit(.{ .load_bool = true });
                    return;
                }
                var jumps: std.ArrayList(usize) = .empty;
                for (xs, 0..) |ch, i| {
                    try self.compileNode(ch);
                    if (i + 1 < xs.len) {
                        try jumps.append(self.a, try self.emit(.{ .jump_if_false_peek = 0 }));
                    }
                }
                const end_ip: u16 = @intCast(self.ops.items.len);
                for (jumps.items) |ji| self.ops.items[ji] = .{ .jump_if_false_peek = end_ip };
            },
            .disj => |xs| {
                if (xs.len == 0) {
                    _ = try self.emit(.{ .load_bool = false });
                    return;
                }
                var jumps: std.ArrayList(usize) = .empty;
                for (xs, 0..) |ch, i| {
                    try self.compileNode(ch);
                    if (i + 1 < xs.len) {
                        try jumps.append(self.a, try self.emit(.{ .jump_if_true_peek = 0 }));
                    }
                }
                const end_ip: u16 = @intCast(self.ops.items.len);
                for (jumps.items) |ji| self.ops.items[ji] = .{ .jump_if_true_peek = end_ip };
            },
            .if_ => |x| {
                try self.compileNode(x.c);
                const jf = try self.emit(.{ .jump_if_false_pop = 0 });
                try self.compileNode(x.t);
                const je = try self.emit(.{ .jump = 0 });
                self.ops.items[jf] = .{ .jump_if_false_pop = @intCast(self.ops.items.len) };
                try self.compileNode(x.e);
                self.ops.items[je] = .{ .jump = @intCast(self.ops.items.len) };
            },
            .forall, .exists => |q| {
                const is_all = n.data == .forall;
                if (q.binds.len != 1 or q.binds[0].names.len != 1 or q.binds[0].pattern != null) return error.Unsupported;
                if (self.locals_depth >= 16) return error.Unsupported;
                try self.compileNode(q.binds[0].set);
                const slot = self.locals_depth;
                self.locals_depth += 1;
                defer self.locals_depth -= 1;

                const init_ip = try self.emit(if (is_all)
                    .{ .forall_init = .{ .slot = slot, .end_ip = 0 } }
                else
                    .{ .exists_init = .{ .slot = slot, .end_ip = 0 } });
                const body_ip: u16 = @intCast(self.ops.items.len);
                try self.compileNode(q.body);
                const step_ip = try self.emit(if (is_all)
                    .{ .forall_step = .{ .slot = slot, .body_ip = body_ip, .end_ip = 0 } }
                else
                    .{ .exists_step = .{ .slot = slot, .body_ip = body_ip, .end_ip = 0 } });
                const end_ip: u16 = @intCast(self.ops.items.len);
                if (is_all) {
                    self.ops.items[init_ip] = .{ .forall_init = .{ .slot = slot, .end_ip = end_ip } };
                    self.ops.items[step_ip] = .{ .forall_step = .{ .slot = slot, .body_ip = body_ip, .end_ip = end_ip } };
                } else {
                    self.ops.items[init_ip] = .{ .exists_init = .{ .slot = slot, .end_ip = end_ip } };
                    self.ops.items[step_ip] = .{ .exists_step = .{ .slot = slot, .body_ip = body_ip, .end_ip = end_ip } };
                }
            },
            else => return error.Unsupported,
        }
    }
};

pub fn compilePred(a: std.mem.Allocator, p: *const E.Program, n: *const Node) ?Code {
    var c = Compiler{ .a = a, .p = p };
    c.compileNode(n) catch return null;
    if (c.ops.items.len == 0) return null;
    return .{ .ops = c.ops.items, .consts = c.consts.items };
}

const LoopFrame = struct {
    set: []const Value,
    idx: usize,
};

/// Evaluates compiled predicate bytecode over state `cur` with zero heap allocations.
/// Returns `null` on any runtime error/type mismatch so the caller falls back to AST eval.
pub fn evalBool(code: Code, cur: []const Value) ?bool {
    var stack: [64]Value = undefined;
    var sp: usize = 0;
    var locals: [16]Value = undefined;
    var loops: [8]LoopFrame = undefined;
    var lp: usize = 0;
    const ops = code.ops;
    const consts = code.consts;
    var ip: usize = 0;

    while (ip < ops.len) {
        switch (ops[ip]) {
            .load_var => |vi| {
                if (sp >= stack.len or vi >= cur.len) return null;
                stack[sp] = cur[vi];
                sp += 1;
                ip += 1;
            },
            .load_local => |sl| {
                if (sp >= stack.len) return null;
                stack[sp] = locals[sl];
                sp += 1;
                ip += 1;
            },
            .load_const => |ci| {
                if (sp >= stack.len) return null;
                stack[sp] = consts[ci];
                sp += 1;
                ip += 1;
            },
            .load_bool => |b| {
                if (sp >= stack.len) return null;
                stack[sp] = .{ .boolean = b };
                sp += 1;
                ip += 1;
            },
            .load_int => |n| {
                if (sp >= stack.len) return null;
                stack[sp] = .{ .int = n };
                sp += 1;
                ip += 1;
            },
            .field => |fid| {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .func) return null;
                const idx = V.fieldIndex(v.func, .{ .str = fid }) orelse return null;
                stack[sp - 1] = v.func.vals[idx];
                ip += 1;
            },
            .apply => {
                if (sp < 2) return null;
                const k = stack[sp - 1];
                const f = stack[sp - 2];
                sp -= 1;
                switch (f) {
                    .func => |fnv| stack[sp - 1] = V.apply(fnv, k) orelse return null,
                    .seq => |xs| {
                        if (k != .int or k.int < 1 or k.int > @as(i64, @intCast(xs.len))) return null;
                        stack[sp - 1] = xs[@intCast(k.int - 1)];
                    },
                    else => return null,
                }
                ip += 1;
            },
            .card => {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .set) return null;
                stack[sp - 1] = .{ .int = @intCast(v.set.len) };
                ip += 1;
            },
            .len => {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .seq) return null;
                stack[sp - 1] = .{ .int = @intCast(v.seq.len) };
                ip += 1;
            },
            .eq => {
                if (sp < 2) return null;
                const r = stack[sp - 1];
                const l = stack[sp - 2];
                sp -= 1;
                stack[sp - 1] = .{ .boolean = V.eql(l, r) };
                ip += 1;
            },
            .neq => {
                if (sp < 2) return null;
                const r = stack[sp - 1];
                const l = stack[sp - 2];
                sp -= 1;
                stack[sp - 1] = .{ .boolean = !V.eql(l, r) };
                ip += 1;
            },
            .lt, .le, .gt, .ge => {
                if (sp < 2) return null;
                const r = stack[sp - 1];
                const l = stack[sp - 2];
                if (l != .int or r != .int) return null;
                sp -= 1;
                stack[sp - 1] = .{ .boolean = switch (ops[ip]) {
                    .lt => l.int < r.int,
                    .le => l.int <= r.int,
                    .gt => l.int > r.int,
                    .ge => l.int >= r.int,
                    else => unreachable,
                } };
                ip += 1;
            },
            .add, .sub, .mul, .div, .mod => {
                if (sp < 2) return null;
                const r = stack[sp - 1];
                const l = stack[sp - 2];
                if (l != .int or r != .int) return null;
                sp -= 1;
                const res: i64 = switch (ops[ip]) {
                    .add => std.math.add(i64, l.int, r.int) catch return null,
                    .sub => std.math.sub(i64, l.int, r.int) catch return null,
                    .mul => std.math.mul(i64, l.int, r.int) catch return null,
                    .div => blk: {
                        if (r.int <= 0) return null;
                        break :blk @divFloor(l.int, r.int);
                    },
                    .mod => blk: {
                        if (r.int <= 0) return null;
                        break :blk @mod(l.int, r.int);
                    },
                    else => unreachable,
                };
                stack[sp - 1] = .{ .int = res };
                ip += 1;
            },
            .neg => {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .int) return null;
                stack[sp - 1] = .{ .int = std.math.negate(v.int) catch return null };
                ip += 1;
            },
            .lnot => {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .boolean) return null;
                stack[sp - 1] = .{ .boolean = !v.boolean };
                ip += 1;
            },
            .member, .not_member => {
                if (sp < 2) return null;
                const s = stack[sp - 1];
                const x = stack[sp - 2];
                if (s != .set) return null;
                sp -= 1;
                const m = V.member(s.set, x);
                stack[sp - 1] = .{ .boolean = if (ops[ip] == .member) m else !m };
                ip += 1;
            },
            .in_nat => {
                if (sp == 0) return null;
                const x = stack[sp - 1];
                stack[sp - 1] = .{ .boolean = x == .int and x.int >= 0 };
                ip += 1;
            },
            .in_int => {
                if (sp == 0) return null;
                const x = stack[sp - 1];
                stack[sp - 1] = .{ .boolean = x == .int };
                ip += 1;
            },
            .in_bool => {
                if (sp == 0) return null;
                const x = stack[sp - 1];
                stack[sp - 1] = .{ .boolean = x == .boolean };
                ip += 1;
            },
            .in_range => {
                if (sp < 3) return null;
                const hi = stack[sp - 1];
                const lo = stack[sp - 2];
                const x = stack[sp - 3];
                if (lo != .int or hi != .int) return null;
                sp -= 2;
                stack[sp - 1] = .{ .boolean = x == .int and x.int >= lo.int and x.int <= hi.int };
                ip += 1;
            },
            .jump => |target| {
                ip = target;
            },
            .jump_if_false_peek => |target| {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .boolean) return null;
                if (!v.boolean) {
                    ip = target;
                } else {
                    sp -= 1;
                    ip += 1;
                }
            },
            .jump_if_true_peek => |target| {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .boolean) return null;
                if (v.boolean) {
                    ip = target;
                } else {
                    sp -= 1;
                    ip += 1;
                }
            },
            .jump_if_false_pop => |target| {
                if (sp == 0) return null;
                const v = stack[sp - 1];
                if (v != .boolean) return null;
                sp -= 1;
                ip = if (!v.boolean) target else ip + 1;
            },
            .forall_init => |x| {
                if (sp == 0 or lp >= loops.len) return null;
                const sv = stack[sp - 1];
                if (sv != .set) return null;
                sp -= 1;
                if (sv.set.len == 0) {
                    stack[sp] = .{ .boolean = true };
                    sp += 1;
                    ip = x.end_ip;
                } else {
                    loops[lp] = .{ .set = sv.set, .idx = 0 };
                    lp += 1;
                    locals[x.slot] = sv.set[0];
                    ip += 1;
                }
            },
            .forall_step => |x| {
                if (sp == 0 or lp == 0) return null;
                const bv = stack[sp - 1];
                if (bv != .boolean) return null;
                sp -= 1;
                if (!bv.boolean) {
                    lp -= 1;
                    stack[sp] = .{ .boolean = false };
                    sp += 1;
                    ip = x.end_ip;
                } else {
                    loops[lp - 1].idx += 1;
                    const lf = loops[lp - 1];
                    if (lf.idx >= lf.set.len) {
                        lp -= 1;
                        stack[sp] = .{ .boolean = true };
                        sp += 1;
                        ip = x.end_ip;
                    } else {
                        locals[x.slot] = lf.set[lf.idx];
                        ip = x.body_ip;
                    }
                }
            },
            .exists_init => |x| {
                if (sp == 0 or lp >= loops.len) return null;
                const sv = stack[sp - 1];
                if (sv != .set) return null;
                sp -= 1;
                if (sv.set.len == 0) {
                    stack[sp] = .{ .boolean = false };
                    sp += 1;
                    ip = x.end_ip;
                } else {
                    loops[lp] = .{ .set = sv.set, .idx = 0 };
                    lp += 1;
                    locals[x.slot] = sv.set[0];
                    ip += 1;
                }
            },
            .exists_step => |x| {
                if (sp == 0 or lp == 0) return null;
                const bv = stack[sp - 1];
                if (bv != .boolean) return null;
                sp -= 1;
                if (bv.boolean) {
                    lp -= 1;
                    stack[sp] = .{ .boolean = true };
                    sp += 1;
                    ip = x.end_ip;
                } else {
                    loops[lp - 1].idx += 1;
                    const lf = loops[lp - 1];
                    if (lf.idx >= lf.set.len) {
                        lp -= 1;
                        stack[sp] = .{ .boolean = false };
                        sp += 1;
                        ip = x.end_ip;
                    } else {
                        locals[x.slot] = lf.set[lf.idx];
                        ip = x.body_ip;
                    }
                }
            },
        }
    }
    if (sp != 1 or stack[0] != .boolean) return null;
    return stack[0].boolean;
}
