//! Sound static state-space reduction analyses:
//! 1. Dead-variable canonicalization (#72, `-auto-canonicalize`):
//!    Proves mode-guarded deadness `(m = c) => dead(v)` so stale values in `v`
//!    are collapsed to a canonical hash sentinel (provably bisimilar automatic VIEW).
//! 2. Partial Order Reduction (#54, `-por`):
//!    Computes conservative per-action read/write sets, a sound static
//!    independence relation for Sleep-Set BFS, and static C1/C2 eligibility
//!    for singleton Ample-Set reduction.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const Node = ast.Node;

/// A provably sound dead-variable canonicalization rule: whenever state variable
/// `guard_var` equals constant scalar `guard_val`, state variable `var_idx` is
/// never read before overwrite by `Next`, `INVARIANT`, `CONSTRAINT`, or
/// `ACTION_CONSTRAINT`, so its value is canonicalized before fingerprinting.
pub const DeadRule = struct {
    var_idx: u32,
    guard_var: u32,
    guard_val: V.Value,
    guard_text: []const u8,
};

/// Deterministic non-zero hash sentinel for a canonicalized dead variable.
/// Shared identically by interpreter (`check.zig`) and compiled (`compile.zig`).
pub inline fn deadSentinel(var_idx: usize) u64 {
    return V.mix(0xdead_c0de_7a1a_0001, @as(u64, @intCast(var_idx)) +% 1);
}

/// Static Partial Order Reduction plan extracted from top-level `Next` disjuncts.
pub const PorPlan = struct {
    actions: []*Node,
    /// `indep[i]` has bit `j` set iff action `i` and action `j` (`j != i`) are
    /// statically independent (disjoint writes and non-interfering read/write sets).
    indep: []const u64,
    /// Bit `i` is set iff action `i` satisfies static Peled C1 (independent of all
    /// other actions) and static C2 (invisible to all active invariants & constraints).
    ample_ok: u64,
    read_masks: []const u64,
    write_masks: []const u64,
    /// Number of unordered statically independent action pairs.
    indep_pairs: usize,
};

const CondRel = enum { implies_true, contradicts, unknown };

const GuardCand = struct {
    var_idx: u32,
    val: V.Value,
};

const ActionBranchStatus = struct {
    v_read: bool = false,
    v_assigned: enum { none, overwritten, unchanged, conflict } = .none,
    m_status: enum { none, unchanged, set_to_c, modified } = .none,
};

// ============================================================================
// #72: Sound Dead-Variable Canonicalization
// ============================================================================

/// Statically discovers provably sound dead-variable canonicalization rules.
/// Conservative: returns `&.{}` whenever temporal properties, user `VIEW`,
/// `ENABLED`, or fewer than 2 variables are present.
pub fn analyzeDeadVars(
    a: std.mem.Allocator,
    p: *const E.Program,
    prop_nodes: []const *Node,
) error{OutOfMemory}![]const DeadRule {
    if (prop_nodes.len > 0 or p.view != null or p.m.variables.len < 2) return &.{};

    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();
    const sa = scratch.allocator();

    // Conservatively disable if any expression uses ENABLED.
    if (try hasEnabledOrUnsafe(sa, p.next)) return &.{};
    for (p.invariants) |n| if (try hasEnabledOrUnsafe(sa, n)) return &.{};
    for (p.constraints) |n| if (try hasEnabledOrUnsafe(sa, n)) return &.{};
    for (p.action_constraints) |n| if (try hasEnabledOrUnsafe(sa, n)) return &.{};

    // 1. Collect candidate scalar mode guards (m = c) from Next, Init, Invariants, Constraints.
    var cands: std.ArrayList(GuardCand) = .empty;
    try collectGuardCands(sa, p, p.next, &cands);
    try collectGuardCands(sa, p, p.init, &cands);
    for (p.invariants) |n| try collectGuardCands(sa, p, n, &cands);
    for (p.constraints) |n| try collectGuardCands(sa, p, n, &cands);
    if (cands.items.len == 0) return &.{};

    // 2. Flatten Next into top-level action branches once.
    var next_branches: std.ArrayList([]const *const Node) = .empty;
    if (!try flattenActionBranches(sa, p, p.next, &next_branches, 0)) return &.{};
    if (next_branches.items.len == 0) return &.{};

    // 3. Test every (cand, v) pair against the soundness theorem.
    var raw: std.ArrayList(DeadRule) = .empty;
    const nvars = p.m.variables.len;
    for (cands.items) |cand| {
        // Never use a symmetric model value as a mode guard (canonicalization
        // could permute model values in that orbit).
        if (!p.sym.isEmpty() and cand.val == .model and isSymModel(p, cand.val.model)) continue;

        for (0..nvars) |vi| {
            const v: u32 = @intCast(vi);
            if (v == cand.var_idx) continue;

            // Condition 2: Invariants, Constraints, Action Constraints must not read v when m = c.
            var inv_reads = false;
            for (p.invariants) |n| {
                if (try exprReadsVarUnder(sa, p, n, v, cand.var_idx, cand.val)) {
                    inv_reads = true;
                    break;
                }
            }
            if (inv_reads) continue;
            for (p.constraints) |n| {
                if (try exprReadsVarUnder(sa, p, n, v, cand.var_idx, cand.val)) {
                    inv_reads = true;
                    break;
                }
            }
            if (inv_reads) continue;
            for (p.action_constraints) |n| {
                if (try exprReadsVarUnder(sa, p, n, v, cand.var_idx, cand.val)) {
                    inv_reads = true;
                    break;
                }
            }
            if (inv_reads) continue;

            // Condition 3: Every Next branch must preserve deadness of v under m = c.
            var all_safe = true;
            for (next_branches.items) |branch| {
                if (!try branchSafeUnder(sa, p, branch, v, cand.var_idx, cand.val)) {
                    all_safe = false;
                    break;
                }
            }
            if (!all_safe) continue;

            const gtext = try formatGuardText(a, p, cand.var_idx, cand.val);
            const val_copy = try V.copyTo(a, cand.val);
            try raw.append(a, .{
                .var_idx = v,
                .guard_var = cand.var_idx,
                .guard_val = val_copy,
                .guard_text = gtext,
            });
        }
    }
    if (raw.items.len == 0) return &.{};

    // 4. Prevent circularity: greedily select guard variables (preferring
    //    variables that are never themselves dead targets, then by highest
    //    number of distinct variables canonicalized) so primary mode guards
    //    like `phase = "IDLE"` are never suppressed by secondary guards on
    //    variables that are themselves dead under `phase = "IDLE"`.
    var is_target = try sa.alloc(bool, nvars);
    @memset(is_target, false);
    for (raw.items) |r| is_target[r.var_idx] = true;

    var is_guard = try sa.alloc(bool, nvars);
    @memset(is_guard, false);
    var is_dead = try sa.alloc(bool, nvars);
    @memset(is_dead, false);
    var guard_done = try sa.alloc(bool, nvars);
    @memset(guard_done, false);

    var out: std.ArrayList(DeadRule) = .empty;
    while (true) {
        var best_g: ?u32 = null;
        var best_pure = false;
        var best_cov: usize = 0;
        for (0..nvars) |gi| {
            if (guard_done[gi] or is_dead[gi]) continue;
            var cov: usize = 0;
            for (0..nvars) |vi| {
                if (is_guard[vi]) continue;
                for (raw.items) |r| {
                    if (r.guard_var == gi and r.var_idx == vi) {
                        cov += 1;
                        break;
                    }
                }
            }
            if (cov == 0) continue;
            const pure = !is_target[gi];
            const better = best_g == null or
                (pure and !best_pure) or
                (pure == best_pure and cov > best_cov);
            if (better) {
                best_g = @intCast(gi);
                best_pure = pure;
                best_cov = cov;
            }
        }
        const g = best_g orelse break;
        guard_done[g] = true;
        is_guard[g] = true;
        for (raw.items) |r| {
            if (r.guard_var != g or is_guard[r.var_idx]) continue;
            is_dead[r.var_idx] = true;
            try out.append(a, r);
        }
    }
    return out.toOwnedSlice(a);
}

fn isSymModel(p: *const E.Program, model_id: u32) bool {
    for (p.sym.orbits) |orb| {
        for (orb) |m| if (m == model_id) return true;
    }
    for (p.sym.maps) |mp| {
        if (model_id < mp.len and mp[model_id] != model_id) return true;
    }
    return false;
}

fn formatGuardText(a: std.mem.Allocator, p: *const E.Program, gv: u32, val: V.Value) ![]const u8 {
    var buf: std.ArrayList(u8) = .empty;
    try buf.appendSlice(a, p.var_names[gv]);
    try buf.appendSlice(a, " = ");
    switch (val) {
        .boolean => |b| try buf.appendSlice(a, if (b) "TRUE" else "FALSE"),
        .int => |x| try buf.print(a, "{d}", .{x}),
        .str => |id| {
            try buf.append(a, '"');
            try buf.appendSlice(a, p.intern.names.items[id]);
            try buf.append(a, '"');
        },
        .model => |id| try buf.appendSlice(a, p.intern.names.items[id]),
        else => try buf.appendSlice(a, "?"),
    }
    return buf.toOwnedSlice(a);
}

fn hasEnabledOrUnsafe(sa: std.mem.Allocator, root: *const Node) error{OutOfMemory}!bool {
    var visited: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    return hasEnabledRec(sa, root, &visited);
}

fn hasEnabledRec(sa: std.mem.Allocator, n: *const Node, visited: *std.AutoHashMapUnmanaged(*const ast.Def, void)) error{OutOfMemory}!bool {
    switch (n.data) {
        .unop => |u| {
            if (u.op == .enabled) return true;
            return hasEnabledRec(sa, u.e, visited);
        },
        .prime => |e| return hasEnabledRec(sa, e, visited),
        .binop => |b| return (try hasEnabledRec(sa, b.l, visited)) or try hasEnabledRec(sa, b.r, visited),
        .conj, .disj, .set_enum, .product, .tuple => |xs| {
            for (xs) |x| if (try hasEnabledRec(sa, x, visited)) return true;
            return false;
        },
        .if_ => |x| return (try hasEnabledRec(sa, x.c, visited)) or (try hasEnabledRec(sa, x.t, visited)) or try hasEnabledRec(sa, x.e, visited),
        .case_ => |x| {
            for (x.arms) |arm| {
                if (try hasEnabledRec(sa, arm.cond, visited)) return true;
                if (try hasEnabledRec(sa, arm.val, visited)) return true;
            }
            return if (x.other) |o| hasEnabledRec(sa, o, visited) else false;
        },
        .let => |l| {
            for (l.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| if (try hasEnabledRec(sa, b.set, visited)) return true;
                if (try hasEnabledRec(sa, d.body, visited)) return true;
            }
            return hasEnabledRec(sa, l.body, visited);
        },
        .exists, .forall => |q| {
            for (q.binds) |b| if (try hasEnabledRec(sa, b.set, visited)) return true;
            return hasEnabledRec(sa, q.body, visited);
        },
        .choose => |ch| return (try hasEnabledRec(sa, ch.set, visited)) or try hasEnabledRec(sa, ch.body, visited),
        .set_filter => |x| return (try hasEnabledRec(sa, x.set, visited)) or try hasEnabledRec(sa, x.pred, visited),
        .set_map => |x| {
            for (x.binds) |b| if (try hasEnabledRec(sa, b.set, visited)) return true;
            return hasEnabledRec(sa, x.e, visited);
        },
        .record, .record_set => |fs| {
            for (fs) |f| if (try hasEnabledRec(sa, f.e, visited)) return true;
            return false;
        },
        .func => |f| {
            for (f.binds) |b| if (try hasEnabledRec(sa, b.set, visited)) return true;
            return hasEnabledRec(sa, f.body, visited);
        },
        .func_set => |f| return (try hasEnabledRec(sa, f.dom, visited)) or try hasEnabledRec(sa, f.rng, visited),
        .apply => |ap| {
            if (try hasEnabledRec(sa, ap.f, visited)) return true;
            for (ap.args) |arg| if (try hasEnabledRec(sa, arg, visited)) return true;
            return false;
        },
        .dot => |d| return hasEnabledRec(sa, d.e, visited),
        .except => |ex| {
            if (try hasEnabledRec(sa, ex.f, visited)) return true;
            for (ex.updates) |u| {
                for (u.path) |pe| switch (pe) {
                    .index => |ixs| for (ixs) |ix| if (try hasEnabledRec(sa, ix, visited)) return true,
                    .field => {},
                };
                if (try hasEnabledRec(sa, u.val, visited)) return true;
            }
            return false;
        },
        .ident => |id| switch (id.ref) {
            .op => |d| {
                if (visited.contains(d)) return false;
                try visited.put(sa, d, {});
                if (d.fn_binds) |bs| for (bs) |b| if (try hasEnabledRec(sa, b.set, visited)) return true;
                return hasEnabledRec(sa, d.body, visited);
            },
            .builtin => |b| return b == .cdot,
            else => return false,
        },
        .app => |ap| {
            if (ap.ref == .builtin and ap.ref.builtin == .cdot) return true;
            if (ap.ref == .op) {
                const d = ap.ref.op;
                if (!visited.contains(d)) {
                    try visited.put(sa, d, {});
                    if (d.fn_binds) |bs| for (bs) |b| if (try hasEnabledRec(sa, b.set, visited)) return true;
                    if (try hasEnabledRec(sa, d.body, visited)) return true;
                }
            }
            for (ap.args) |arg| if (try hasEnabledRec(sa, arg, visited)) return true;
            return false;
        },
        .lambda => |d| return hasEnabledRec(sa, d.body, visited),
        .action_sq, .action_angle => |as| return (try hasEnabledRec(sa, as.a, visited)) or try hasEnabledRec(sa, as.sub, visited),
        .fairness => |f| return (try hasEnabledRec(sa, f.a, visited)) or try hasEnabledRec(sa, f.sub, visited),
        else => return false,
    }
}

fn isScalarValue(v: V.Value) bool {
    return switch (v) {
        .boolean, .int, .str, .model => true,
        else => false,
    };
}

fn constScalar(p: *const E.Program, n: *const Node) ?V.Value {
    if (n.kval) |kv| {
        const v = @as(*const V.Value, @ptrCast(@alignCast(kv))).*;
        if (isScalarValue(v)) return v;
    }
    return switch (n.data) {
        .boolean => |b| .{ .boolean = b },
        .num => |x| .{ .int = x },
        .str => |s| .{ .str = s.id },
        .unop => |u| if (u.op == .neg) blk: {
            const inner = constScalar(p, u.e) orelse break :blk null;
            break :blk if (inner == .int) .{ .int = -inner.int } else null;
        } else if (u.op == .lnot) blk: {
            const inner = constScalar(p, u.e) orelse break :blk null;
            break :blk if (inner == .boolean) .{ .boolean = !inner.boolean } else null;
        } else null,
        .ident => |id| switch (id.ref) {
            .constant => |ci| blk: {
                const v = p.consts[ci];
                break :blk if (isScalarValue(v)) v else null;
            },
            .op => |d| blk: {
                if (d.cached) |cv| {
                    const v = @as(*const V.Value, @ptrCast(@alignCast(cv))).*;
                    if (isScalarValue(v)) break :blk v;
                }
                if (d.params.len == 0 and d.fn_binds == null) break :blk constScalar(p, d.body);
                break :blk null;
            },
            else => null,
        },
        else => null,
    };
}

fn varOf(n: *const Node) ?u32 {
    return switch (n.data) {
        .ident => |id| switch (id.ref) {
            .variable => |vi| vi,
            else => null,
        },
        else => null,
    };
}

fn primedVarOf(n: *const Node) ?u32 {
    return switch (n.data) {
        .prime => |e| varOf(e),
        else => null,
    };
}

fn addGuardCand(sa: std.mem.Allocator, list: *std.ArrayList(GuardCand), vi: u32, val: V.Value) !void {
    for (list.items) |existing| {
        if (existing.var_idx == vi and V.eql(existing.val, val)) return;
    }
    try list.append(sa, .{ .var_idx = vi, .val = val });
}

fn collectGuardCands(sa: std.mem.Allocator, p: *const E.Program, root: *const Node, out: *std.ArrayList(GuardCand)) error{OutOfMemory}!void {
    var visited: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    try collectGuardCandsRec(sa, p, root, out, &visited);
}

fn collectGuardCandsRec(
    sa: std.mem.Allocator,
    p: *const E.Program,
    n: *const Node,
    out: *std.ArrayList(GuardCand),
    visited: *std.AutoHashMapUnmanaged(*const ast.Def, void),
) error{OutOfMemory}!void {
    switch (n.data) {
        .binop => |b| {
            switch (b.op) {
                .eq, .neq => {
                    if (varOf(b.l)) |vi| {
                        if (constScalar(p, b.r)) |val| try addGuardCand(sa, out, vi, val);
                    } else if (varOf(b.r)) |vi| {
                        if (constScalar(p, b.l)) |val| try addGuardCand(sa, out, vi, val);
                    }
                },
                .gt, .ge => {
                    if (varOf(b.l)) |vi| {
                        if (constScalar(p, b.r)) |val| {
                            if (val == .int and (val.int == 0 or val.int == 1)) try addGuardCand(sa, out, vi, .{ .int = 0 });
                        }
                    }
                },
                .lt, .le => {
                    if (varOf(b.r)) |vi| {
                        if (constScalar(p, b.l)) |val| {
                            if (val == .int and (val.int == 0 or val.int == 1)) try addGuardCand(sa, out, vi, .{ .int = 0 });
                        }
                    }
                },
                .implies => {
                    if (varOf(b.l)) |vi| {
                        try addGuardCand(sa, out, vi, .{ .boolean = false });
                        try addGuardCand(sa, out, vi, .{ .boolean = true });
                    }
                },
                else => {},
            }
            try collectGuardCandsRec(sa, p, b.l, out, visited);
            try collectGuardCandsRec(sa, p, b.r, out, visited);
        },
        .unop => |u| {
            if (u.op == .lnot) {
                if (varOf(u.e)) |vi| {
                    try addGuardCand(sa, out, vi, .{ .boolean = false });
                    try addGuardCand(sa, out, vi, .{ .boolean = true });
                }
            }
            try collectGuardCandsRec(sa, p, u.e, out, visited);
        },
        .conj, .disj => |xs| {
            for (xs) |x| {
                if (varOf(x)) |vi| {
                    try addGuardCand(sa, out, vi, .{ .boolean = false });
                    try addGuardCand(sa, out, vi, .{ .boolean = true });
                }
                try collectGuardCandsRec(sa, p, x, out, visited);
            }
        },
        .if_ => |x| {
            if (varOf(x.c)) |vi| {
                try addGuardCand(sa, out, vi, .{ .boolean = false });
                try addGuardCand(sa, out, vi, .{ .boolean = true });
            }
            try collectGuardCandsRec(sa, p, x.c, out, visited);
            try collectGuardCandsRec(sa, p, x.t, out, visited);
            try collectGuardCandsRec(sa, p, x.e, out, visited);
        },
        .case_ => |x| {
            for (x.arms) |arm| {
                try collectGuardCandsRec(sa, p, arm.cond, out, visited);
                try collectGuardCandsRec(sa, p, arm.val, out, visited);
            }
            if (x.other) |o| try collectGuardCandsRec(sa, p, o, out, visited);
        },
        .exists, .forall => |q| try collectGuardCandsRec(sa, p, q.body, out, visited),
        .let => |l| try collectGuardCandsRec(sa, p, l.body, out, visited),
        .ident => |id| if (id.ref == .op) {
            const d = id.ref.op;
            if (d.params.len == 0 and d.fn_binds == null and !visited.contains(d)) {
                try visited.put(sa, d, {});
                try collectGuardCandsRec(sa, p, d.body, out, visited);
            }
        },
        else => {},
    }
}

fn constSetContains(p: *const E.Program, set_node: *const Node, val: V.Value) ?bool {
    if (set_node.kval) |kv| {
        const sv = @as(*const V.Value, @ptrCast(@alignCast(kv))).*;
        if (sv == .set) {
            for (sv.set) |elem| if (V.eql(elem, val)) return true;
            return false;
        }
    }
    switch (set_node.data) {
        .set_enum => |xs| {
            var all_const = true;
            for (xs) |x| {
                if (constScalar(p, x)) |ev| {
                    if (V.eql(ev, val)) return true;
                } else {
                    all_const = false;
                }
            }
            return if (all_const) false else null;
        },
        .binop => |b| if (b.op == .dotdot) {
            if (val != .int) return false;
            const lo = constScalar(p, b.l) orelse return null;
            const hi = constScalar(p, b.r) orelse return null;
            if (lo != .int or hi != .int) return null;
            return val.int >= lo.int and val.int <= hi.int;
        } else return null,
        .boolean_set => return val == .boolean,
        .ident => |id| switch (id.ref) {
            .constant => |ci| {
                const sv = p.consts[ci];
                if (sv != .set) return null;
                for (sv.set) |elem| if (V.eql(elem, val)) return true;
                return false;
            },
            .op => |d| {
                if (d.cached) |cv| {
                    const sv = @as(*const V.Value, @ptrCast(@alignCast(cv))).*;
                    if (sv == .set) {
                        for (sv.set) |elem| if (V.eql(elem, val)) return true;
                        return false;
                    }
                }
                if (d.params.len == 0 and d.fn_binds == null) return constSetContains(p, d.body, val);
                return null;
            },
            else => return null,
        },
        else => return null,
    }
}

/// Evaluates the logical relationship between boolean expression `n` and `state[m] == c`.
fn condRel(p: *const E.Program, n: *const Node, m: u32, c: V.Value, depth: u8) CondRel {
    if (depth > 16) return .unknown;
    switch (n.data) {
        .boolean => |b| return if (b) .implies_true else .contradicts,
        .ident => |id| switch (id.ref) {
            .variable => |vi| if (vi == m and c == .boolean) {
                return if (c.boolean) .implies_true else .contradicts;
            } else return .unknown,
            .op => |d| if (d.params.len == 0 and d.fn_binds == null) {
                return condRel(p, d.body, m, c, depth + 1);
            } else return .unknown,
            else => return .unknown,
        },
        .unop => |u| if (u.op == .lnot) {
            return switch (condRel(p, u.e, m, c, depth + 1)) {
                .implies_true => .contradicts,
                .contradicts => .implies_true,
                .unknown => .unknown,
            };
        } else return .unknown,
        .binop => |b| switch (b.op) {
            .eq, .neq => {
                const want_eq = b.op == .eq;
                if (varOf(b.l)) |vi| {
                    if (vi == m) if (constScalar(p, b.r)) |k| {
                        const eq = V.eql(c, k);
                        return if (eq == want_eq) .implies_true else .contradicts;
                    };
                } else if (varOf(b.r)) |vi| {
                    if (vi == m) if (constScalar(p, b.l)) |k| {
                        const eq = V.eql(c, k);
                        return if (eq == want_eq) .implies_true else .contradicts;
                    };
                }
                return .unknown;
            },
            .lt, .le, .gt, .ge => {
                if (c != .int) return .unknown;
                if (varOf(b.l)) |vi| {
                    if (vi == m) if (constScalar(p, b.r)) |k| if (k == .int) {
                        const holds = switch (b.op) {
                            .lt => c.int < k.int,
                            .le => c.int <= k.int,
                            .gt => c.int > k.int,
                            .ge => c.int >= k.int,
                            else => unreachable,
                        };
                        return if (holds) .implies_true else .contradicts;
                    };
                } else if (varOf(b.r)) |vi| {
                    if (vi == m) if (constScalar(p, b.l)) |k| if (k == .int) {
                        const holds = switch (b.op) {
                            .lt => k.int < c.int,
                            .le => k.int <= c.int,
                            .gt => k.int > c.int,
                            .ge => k.int >= c.int,
                            else => unreachable,
                        };
                        return if (holds) .implies_true else .contradicts;
                    };
                }
                return .unknown;
            },
            .in, .notin => {
                if (varOf(b.l)) |vi| {
                    if (vi == m) if (constSetContains(p, b.r, c)) |member| {
                        const holds = if (b.op == .in) member else !member;
                        return if (holds) .implies_true else .contradicts;
                    };
                }
                return .unknown;
            },
            else => return .unknown,
        },
        .conj => |xs| {
            var all_true = true;
            for (xs) |x| {
                const r = condRel(p, x, m, c, depth + 1);
                if (r == .contradicts) return .contradicts;
                if (r != .implies_true) all_true = false;
            }
            return if (all_true and xs.len > 0) .implies_true else .unknown;
        },
        .disj => |xs| {
            var all_false = true;
            for (xs) |x| {
                const r = condRel(p, x, m, c, depth + 1);
                if (r == .implies_true) return .implies_true;
                if (r != .contradicts) all_false = false;
            }
            return if (all_false and xs.len > 0) .contradicts else .unknown;
        },
        else => return .unknown,
    }
}

/// Conservative check: returns `true` if `n` may read variable `v` when `state[m] == c`.
fn exprReadsVarUnder(
    sa: std.mem.Allocator,
    p: *const E.Program,
    n: *const Node,
    v: u32,
    m: u32,
    c: V.Value,
) error{OutOfMemory}!bool {
    var active: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    return exprReadsRec(sa, p, n, v, m, c, &active);
}

fn exprReadsRec(
    sa: std.mem.Allocator,
    p: *const E.Program,
    n: *const Node,
    v: u32,
    m: u32,
    c: V.Value,
    active: *std.AutoHashMapUnmanaged(*const ast.Def, void),
) error{OutOfMemory}!bool {
    return switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at => return false,
        .ident => |id| switch (id.ref) {
            .variable => |vi| return vi == v,
            .op => |d| {
                if (d.higherOrder() or active.contains(d)) return true;
                try active.put(sa, d, {});
                defer _ = active.remove(d);
                if (d.fn_binds) |bs| for (bs) |b| if (try exprReadsRec(sa, p, b.set, v, m, c, active)) return true;
                return exprReadsRec(sa, p, d.body, v, m, c, active);
            },
            else => return false,
        },
        .app => |ap| {
            for (ap.args) |arg| if (try exprReadsRec(sa, p, arg, v, m, c, active)) return true;
            return switch (ap.ref) {
                .op => |d| blk: {
                    if (d.higherOrder() or active.contains(d)) break :blk true;
                    try active.put(sa, d, {});
                    defer _ = active.remove(d);
                    if (d.fn_binds) |bs| for (bs) |b| if (try exprReadsRec(sa, p, b.set, v, m, c, active)) break :blk true;
                    break :blk try exprReadsRec(sa, p, d.body, v, m, c, active);
                },
                .builtin => false,
                else => true,
            };
        },
        .conj => |xs| {
            for (xs) |x| {
                if (try exprReadsRec(sa, p, x, v, m, c, active)) return true;
                // Left-to-right short-circuit: once a conjunct contradicts m = c, later conjuncts never run.
                if (condRel(p, x, m, c, 0) == .contradicts) return false;
            }
            return false;
        },
        .disj => |xs| {
            for (xs) |x| {
                if (try exprReadsRec(sa, p, x, v, m, c, active)) return true;
                if (condRel(p, x, m, c, 0) == .implies_true) return false;
            }
            return false;
        },
        .binop => |b| {
            if (b.op == .implies) {
                if (try exprReadsRec(sa, p, b.l, v, m, c, active)) return true;
                if (condRel(p, b.l, m, c, 0) == .contradicts) return false;
                return exprReadsRec(sa, p, b.r, v, m, c, active);
            }
            if (try exprReadsRec(sa, p, b.l, v, m, c, active)) return true;
            return exprReadsRec(sa, p, b.r, v, m, c, active);
        },
        .if_ => |x| {
            if (try exprReadsRec(sa, p, x.c, v, m, c, active)) return true;
            return switch (condRel(p, x.c, m, c, 0)) {
                .implies_true => exprReadsRec(sa, p, x.t, v, m, c, active),
                .contradicts => exprReadsRec(sa, p, x.e, v, m, c, active),
                .unknown => (try exprReadsRec(sa, p, x.t, v, m, c, active)) or try exprReadsRec(sa, p, x.e, v, m, c, active),
            };
        },
        .case_ => |x| {
            for (x.arms) |arm| {
                if (try exprReadsRec(sa, p, arm.cond, v, m, c, active)) return true;
                switch (condRel(p, arm.cond, m, c, 0)) {
                    .contradicts => continue,
                    .implies_true => return exprReadsRec(sa, p, arm.val, v, m, c, active),
                    .unknown => if (try exprReadsRec(sa, p, arm.val, v, m, c, active)) return true,
                }
            }
            return if (x.other) |o| exprReadsRec(sa, p, o, v, m, c, active) else false;
        },
        .unop => |u| if (u.op == .enabled) true else try exprReadsRec(sa, p, u.e, v, m, c, active),
        .prime => true, // conservative inside state predicates / action constraints
        .let => |l| {
            for (l.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| if (try exprReadsRec(sa, p, b.set, v, m, c, active)) return true;
                if (try exprReadsRec(sa, p, d.body, v, m, c, active)) return true;
            }
            return exprReadsRec(sa, p, l.body, v, m, c, active);
        },
        .exists, .forall => |q| {
            for (q.binds) |b| if (try exprReadsRec(sa, p, b.set, v, m, c, active)) return true;
            return exprReadsRec(sa, p, q.body, v, m, c, active);
        },
        .choose => |ch| return (try exprReadsRec(sa, p, ch.set, v, m, c, active)) or try exprReadsRec(sa, p, ch.body, v, m, c, active),
        .set_enum, .product, .tuple => |xs| {
            for (xs) |x| if (try exprReadsRec(sa, p, x, v, m, c, active)) return true;
            return false;
        },
        .set_filter => |x| return (try exprReadsRec(sa, p, x.set, v, m, c, active)) or try exprReadsRec(sa, p, x.pred, v, m, c, active),
        .set_map => |x| {
            for (x.binds) |b| if (try exprReadsRec(sa, p, b.set, v, m, c, active)) return true;
            return exprReadsRec(sa, p, x.e, v, m, c, active);
        },
        .record, .record_set => |fs| {
            for (fs) |f| if (try exprReadsRec(sa, p, f.e, v, m, c, active)) return true;
            return false;
        },
        .func => |f| {
            for (f.binds) |b| if (try exprReadsRec(sa, p, b.set, v, m, c, active)) return true;
            return exprReadsRec(sa, p, f.body, v, m, c, active);
        },
        .func_set => |f| return (try exprReadsRec(sa, p, f.dom, v, m, c, active)) or try exprReadsRec(sa, p, f.rng, v, m, c, active),
        .apply => |ap| {
            if (try exprReadsRec(sa, p, ap.f, v, m, c, active)) return true;
            for (ap.args) |arg| if (try exprReadsRec(sa, p, arg, v, m, c, active)) return true;
            return false;
        },
        .dot => |d| return exprReadsRec(sa, p, d.e, v, m, c, active),
        .except => |ex| {
            if (try exprReadsRec(sa, p, ex.f, v, m, c, active)) return true;
            for (ex.updates) |u| {
                for (u.path) |pe| switch (pe) {
                    .index => |ixs| for (ixs) |ix| if (try exprReadsRec(sa, p, ix, v, m, c, active)) return true,
                    .field => {},
                };
                if (try exprReadsRec(sa, p, u.val, v, m, c, active)) return true;
            }
            return false;
        },
        else => true,
    };
}

/// Checks whether an expression reads unprimed variable `v` anywhere (ignoring primed `v'`).
fn exprReadsUnprimed(
    sa: std.mem.Allocator,
    n: *const Node,
    v: u32,
    active: *std.AutoHashMapUnmanaged(*const ast.Def, void),
) error{OutOfMemory}!bool {
    switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at => return false,
        .prime => return false, // primed reads v', not unprimed v
        .ident => |id| switch (id.ref) {
            .variable => |vi| return vi == v,
            .op => |d| {
                if (d.higherOrder() or active.contains(d)) return true;
                try active.put(sa, d, {});
                defer _ = active.remove(d);
                if (d.fn_binds) |bs| for (bs) |b| if (try exprReadsUnprimed(sa, b.set, v, active)) return true;
                return exprReadsUnprimed(sa, d.body, v, active);
            },
            else => return false,
        },
        .app => |ap| {
            for (ap.args) |arg| if (try exprReadsUnprimed(sa, arg, v, active)) return true;
            return switch (ap.ref) {
                .op => |d| blk: {
                    if (d.higherOrder() or active.contains(d)) break :blk true;
                    try active.put(sa, d, {});
                    defer _ = active.remove(d);
                    if (d.fn_binds) |bs| for (bs) |b| if (try exprReadsUnprimed(sa, b.set, v, active)) break :blk true;
                    break :blk try exprReadsUnprimed(sa, d.body, v, active);
                },
                .builtin => false,
                else => true,
            };
        },
        .unop => |u| return if (u.op == .enabled or u.op == .unchanged) true else try exprReadsUnprimed(sa, u.e, v, active),
        .binop => |b| return (try exprReadsUnprimed(sa, b.l, v, active)) or try exprReadsUnprimed(sa, b.r, v, active),
        .conj, .disj, .set_enum, .product, .tuple => |xs| {
            for (xs) |x| if (try exprReadsUnprimed(sa, x, v, active)) return true;
            return false;
        },
        .if_ => |x| return (try exprReadsUnprimed(sa, x.c, v, active)) or (try exprReadsUnprimed(sa, x.t, v, active)) or try exprReadsUnprimed(sa, x.e, v, active),
        .case_ => |x| {
            for (x.arms) |arm| {
                if (try exprReadsUnprimed(sa, arm.cond, v, active)) return true;
                if (try exprReadsUnprimed(sa, arm.val, v, active)) return true;
            }
            return if (x.other) |o| exprReadsUnprimed(sa, o, v, active) else false;
        },
        .let => |l| {
            for (l.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| if (try exprReadsUnprimed(sa, b.set, v, active)) return true;
                if (try exprReadsUnprimed(sa, d.body, v, active)) return true;
            }
            return exprReadsUnprimed(sa, l.body, v, active);
        },
        .exists, .forall => |q| {
            for (q.binds) |b| if (try exprReadsUnprimed(sa, b.set, v, active)) return true;
            return exprReadsUnprimed(sa, q.body, v, active);
        },
        .choose => |ch| return (try exprReadsUnprimed(sa, ch.set, v, active)) or try exprReadsUnprimed(sa, ch.body, v, active),
        .set_filter => |x| return (try exprReadsUnprimed(sa, x.set, v, active)) or try exprReadsUnprimed(sa, x.pred, v, active),
        .set_map => |x| {
            for (x.binds) |b| if (try exprReadsUnprimed(sa, b.set, v, active)) return true;
            return exprReadsUnprimed(sa, x.e, v, active);
        },
        .record, .record_set => |fs| {
            for (fs) |f| if (try exprReadsUnprimed(sa, f.e, v, active)) return true;
            return false;
        },
        .func => |f| {
            for (f.binds) |b| if (try exprReadsUnprimed(sa, b.set, v, active)) return true;
            return exprReadsUnprimed(sa, f.body, v, active);
        },
        .func_set => |f| return (try exprReadsUnprimed(sa, f.dom, v, active)) or try exprReadsUnprimed(sa, f.rng, v, active),
        .apply => |ap| {
            if (try exprReadsUnprimed(sa, ap.f, v, active)) return true;
            for (ap.args) |arg| if (try exprReadsUnprimed(sa, arg, v, active)) return true;
            return false;
        },
        .dot => |d| return exprReadsUnprimed(sa, d.e, v, active),
        .except => |ex| {
            if (try exprReadsUnprimed(sa, ex.f, v, active)) return true;
            for (ex.updates) |u| {
                for (u.path) |pe| switch (pe) {
                    .index => |ixs| for (ixs) |ix| if (try exprReadsUnprimed(sa, ix, v, active)) return true,
                    .field => {},
                };
                if (try exprReadsUnprimed(sa, u.val, v, active)) return true;
            }
            return false;
        },
        else => return true,
    }
}

/// Collects variable indices covered by an `UNCHANGED e` expression.
/// Returns `false` if `e` is not a pure tuple/variable/zero-arity-op of variables.
fn unchangedVars(sa: std.mem.Allocator, e: *const Node, out: *std.ArrayList(u32), depth: u8) error{OutOfMemory}!bool {
    if (depth > 16) return false;
    switch (e.data) {
        .ident => |id| switch (id.ref) {
            .variable => |vi| {
                try out.append(sa, vi);
                return true;
            },
            .op => |d| if (d.params.len == 0 and d.fn_binds == null) {
                return unchangedVars(sa, d.body, out, depth + 1);
            } else return false,
            else => return false,
        },
        .tuple => |xs| {
            for (xs) |x| if (!try unchangedVars(sa, x, out, depth + 1)) return false;
            return true;
        },
        else => return false,
    }
}

/// Flattens an action AST into a list of flat conjunction branches (each branch
/// is a slice of atomic conjuncts). Returns `false` if the action contains
/// constructs that cannot be conservatively flattened (e.g., recursive ops,
/// higher-order calls, or too many branches).
fn flattenActionBranches(
    sa: std.mem.Allocator,
    p: *const E.Program,
    root: *const Node,
    out: *std.ArrayList([]const *const Node),
    depth: u8,
) error{OutOfMemory}!bool {
    var prefix: std.ArrayList(*const Node) = .empty;
    var active: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    return flattenRec(sa, p, root, &prefix, out, &active, depth);
}

const max_flat_branches: usize = 256;

fn flattenRec(
    sa: std.mem.Allocator,
    p: *const E.Program,
    n: *const Node,
    prefix: *std.ArrayList(*const Node),
    out: *std.ArrayList([]const *const Node),
    active: *std.AutoHashMapUnmanaged(*const ast.Def, void),
    depth: u8,
) error{OutOfMemory}!bool {
    if (depth > 24 or out.items.len >= max_flat_branches) return false;
    switch (n.data) {
        .disj => |xs| {
            for (xs) |x| {
                const save = prefix.items.len;
                if (!try flattenRec(sa, p, x, prefix, out, active, depth + 1)) return false;
                prefix.items.len = save;
            }
            return true;
        },
        .conj => |xs| {
            return flattenConjSlice(sa, p, xs, 0, prefix, out, active, depth + 1);
        },
        .ident => |id| if (id.ref == .op) {
            const d = id.ref.op;
            if (d.params.len > 0 or d.fn_binds != null or active.contains(d)) return false;
            try active.put(sa, d, {});
            defer _ = active.remove(d);
            return flattenRec(sa, p, d.body, prefix, out, active, depth + 1);
        } else {
            try prefix.append(sa, n);
            try out.append(sa, try sa.dupe(*const Node, prefix.items));
            return true;
        },
        .exists => |q| {
            // Keep quantifier domain expressions as pseudo-conjuncts so reads of v in sets are caught!
            for (q.binds) |b| try prefix.append(sa, b.set);
            return flattenRec(sa, p, q.body, prefix, out, active, depth + 1);
        },
        .if_ => |x| {
            const save = prefix.items.len;
            // Branch 1: cond /\ then
            try prefix.append(sa, x.c);
            if (!try flattenRec(sa, p, x.t, prefix, out, active, depth + 1)) return false;
            prefix.items.len = save;
            // Branch 2: ~cond /\ else
            const neg_c = try sa.create(Node);
            neg_c.* = .{ .line = x.c.line, .data = .{ .unop = .{ .op = .lnot, .e = x.c } } };
            try prefix.append(sa, neg_c);
            if (!try flattenRec(sa, p, x.e, prefix, out, active, depth + 1)) return false;
            prefix.items.len = save;
            return true;
        },
        .app => |ap| {
            // Parameterized operator calls: only safe as leaf if no actions inside, or reject conservatively.
            if (ap.ref == .op and ap.ref.op.no_action == .yes) {
                try prefix.append(sa, n);
                try out.append(sa, try sa.dupe(*const Node, prefix.items));
                return true;
            }
            return false;
        },
        else => {
            try prefix.append(sa, n);
            try out.append(sa, try sa.dupe(*const Node, prefix.items));
            return true;
        },
    }
}

fn flattenConjSlice(
    sa: std.mem.Allocator,
    p: *const E.Program,
    xs: []const *const Node,
    idx: usize,
    prefix: *std.ArrayList(*const Node),
    out: *std.ArrayList([]const *const Node),
    active: *std.AutoHashMapUnmanaged(*const ast.Def, void),
    depth: u8,
) error{OutOfMemory}!bool {
    if (out.items.len >= max_flat_branches) return false;
    if (idx == xs.len) {
        try out.append(sa, try sa.dupe(*const Node, prefix.items));
        return true;
    }
    const cur = xs[idx];
    switch (cur.data) {
        .conj => |inner| {
            // Splice nested conjunction
            var combined: std.ArrayList(*const Node) = .empty;
            try combined.appendSlice(sa, inner);
            try combined.appendSlice(sa, xs[idx + 1 ..]);
            return flattenConjSlice(sa, p, combined.items, 0, prefix, out, active, depth + 1);
        },
        .disj => |branches| {
            for (branches) |br| {
                const save = prefix.items.len;
                var sub_out: std.ArrayList([]const *const Node) = .empty;
                if (!try flattenRec(sa, p, br, prefix, &sub_out, active, depth + 1)) return false;
                for (sub_out.items) |sub_b| {
                    var next_pref: std.ArrayList(*const Node) = .empty;
                    try next_pref.appendSlice(sa, sub_b);
                    if (!try flattenConjSlice(sa, p, xs, idx + 1, &next_pref, out, active, depth + 1)) return false;
                }
                prefix.items.len = save;
            }
            return true;
        },
        .ident => |id| if (id.ref == .op) {
            const d = id.ref.op;
            if (d.params.len > 0 or d.fn_binds != null or active.contains(d)) return false;
            if (d.no_action == .yes) {
                try prefix.append(sa, cur);
                return flattenConjSlice(sa, p, xs, idx + 1, prefix, out, active, depth);
            }
            try active.put(sa, d, {});
            defer _ = active.remove(d);
            const save = prefix.items.len;
            var sub_out: std.ArrayList([]const *const Node) = .empty;
            if (!try flattenRec(sa, p, d.body, prefix, &sub_out, active, depth + 1)) return false;
            for (sub_out.items) |sub_b| {
                var next_pref: std.ArrayList(*const Node) = .empty;
                try next_pref.appendSlice(sa, sub_b);
                if (!try flattenConjSlice(sa, p, xs, idx + 1, &next_pref, out, active, depth + 1)) return false;
            }
            prefix.items.len = save;
            return true;
        } else {
            try prefix.append(sa, cur);
            return flattenConjSlice(sa, p, xs, idx + 1, prefix, out, active, depth);
        },
        .exists => |q| {
            for (q.binds) |b| try prefix.append(sa, b.set);
            var combined: std.ArrayList(*const Node) = .empty;
            try combined.append(sa, q.body);
            try combined.appendSlice(sa, xs[idx + 1 ..]);
            return flattenConjSlice(sa, p, combined.items, 0, prefix, out, active, depth + 1);
        },
        .if_ => |x| {
            // Only split IF if it contains primed assignments; pure expression IFs stay as atomic guards.
            if (!nodeHasPrime(cur)) {
                try prefix.append(sa, cur);
                return flattenConjSlice(sa, p, xs, idx + 1, prefix, out, active, depth);
            }
            const save = prefix.items.len;
            try prefix.append(sa, x.c);
            var sub1: std.ArrayList([]const *const Node) = .empty;
            if (!try flattenRec(sa, p, x.t, prefix, &sub1, active, depth + 1)) return false;
            for (sub1.items) |sub_b| {
                var next_pref: std.ArrayList(*const Node) = .empty;
                try next_pref.appendSlice(sa, sub_b);
                if (!try flattenConjSlice(sa, p, xs, idx + 1, &next_pref, out, active, depth + 1)) return false;
            }
            prefix.items.len = save;
            const neg_c = try sa.create(Node);
            neg_c.* = .{ .line = x.c.line, .data = .{ .unop = .{ .op = .lnot, .e = x.c } } };
            try prefix.append(sa, neg_c);
            var sub2: std.ArrayList([]const *const Node) = .empty;
            if (!try flattenRec(sa, p, x.e, prefix, &sub2, active, depth + 1)) return false;
            for (sub2.items) |sub_b| {
                var next_pref: std.ArrayList(*const Node) = .empty;
                try next_pref.appendSlice(sa, sub_b);
                if (!try flattenConjSlice(sa, p, xs, idx + 1, &next_pref, out, active, depth + 1)) return false;
            }
            prefix.items.len = save;
            return true;
        },
        .app => |ap| {
            if (ap.ref == .op and ap.ref.op.no_action == .yes) {
                try prefix.append(sa, cur);
                return flattenConjSlice(sa, p, xs, idx + 1, prefix, out, active, depth);
            }
            return false;
        },
        else => {
            try prefix.append(sa, cur);
            return flattenConjSlice(sa, p, xs, idx + 1, prefix, out, active, depth);
        },
    }
}

fn nodeHasPrime(n: *const Node) bool {
    return switch (n.data) {
        .prime => true,
        .unop => |u| u.op == .unchanged or nodeHasPrime(u.e),
        .binop => |b| nodeHasPrime(b.l) or nodeHasPrime(b.r),
        .conj, .disj => |xs| for (xs) |x| {
            if (nodeHasPrime(x)) break true;
        } else false,
        .if_ => |x| nodeHasPrime(x.c) or nodeHasPrime(x.t) or nodeHasPrime(x.e),
        .exists => |q| nodeHasPrime(q.body),
        else => false,
    };
}

/// Checks Condition 3 on a single flattened conjunction branch of `Next`.
fn branchSafeUnder(
    sa: std.mem.Allocator,
    p: *const E.Program,
    branch: []const *const Node,
    v: u32,
    m: u32,
    c: V.Value,
) error{OutOfMemory}!bool {
    var st = ActionBranchStatus{};
    var active: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;

    for (branch) |conj| {
        // 1. UNCHANGED <<...>>
        if (conj.data == .unop and conj.data.unop.op == .unchanged) {
            var uvars: std.ArrayList(u32) = .empty;
            if (!try unchangedVars(sa, conj.data.unop.e, &uvars, 0)) return false;
            for (uvars.items) |uv| {
                if (uv == v) {
                    st.v_assigned = if (st.v_assigned == .none or st.v_assigned == .unchanged) .unchanged else .conflict;
                }
                if (uv == m) {
                    st.m_status = if (st.m_status == .none or st.m_status == .unchanged) .unchanged else .modified;
                }
            }
            continue;
        }

        // 2. Primed assignment: x' = rhs  or  x' \in set
        if (conj.data == .binop and (conj.data.binop.op == .eq or conj.data.binop.op == .in)) {
            const b = conj.data.binop;
            if (primedVarOf(b.l)) |pv| {
                const is_self_eq = (b.op == .eq and varOf(b.r) != null and varOf(b.r).? == pv);
                if (pv == v) {
                    if (is_self_eq) {
                        st.v_assigned = if (st.v_assigned == .none or st.v_assigned == .unchanged) .unchanged else .conflict;
                    } else {
                        if (try exprReadsUnprimed(sa, b.r, v, &active)) st.v_read = true;
                        st.v_assigned = if (st.v_assigned == .none) .overwritten else .conflict;
                    }
                    continue;
                }
                if (pv == m) {
                    if (try exprReadsUnprimed(sa, b.r, v, &active)) st.v_read = true;
                    if (is_self_eq) {
                        st.m_status = if (st.m_status == .none or st.m_status == .unchanged) .unchanged else .modified;
                    } else if (b.op == .eq) {
                        if (constScalar(p, b.r)) |rv| {
                            if (V.eql(rv, c)) {
                                st.m_status = if (st.m_status == .none or st.m_status == .set_to_c) .set_to_c else .modified;
                            } else {
                                st.m_status = .modified;
                            }
                        } else {
                            st.m_status = .modified;
                        }
                    } else {
                        st.m_status = .modified;
                    }
                    continue;
                }
                // Assignment to another variable: check if RHS reads unprimed v.
                if (try exprReadsUnprimed(sa, b.r, v, &active)) st.v_read = true;
                continue;
            }
        }

        // 3. Regular guard or expression conjunct.
        const conj_reads_v = try exprReadsUnprimed(sa, conj, v, &active);
        if (!st.v_read and !conj_reads_v and condRel(p, conj, m, c, 0) == .contradicts) {
            // Case 3a: Branch is disabled under m = c before any read of v!
            return true;
        }
        if (conj_reads_v) st.v_read = true;
        // Conservatively treat any unexpected primed reference to v or m as unsafe.
        if (nodeHasPrime(conj)) return false;
    }

    if (st.v_read) return false;
    if (st.v_assigned == .overwritten) return true;
    if (st.v_assigned == .unchanged and (st.m_status == .unchanged or st.m_status == .set_to_c)) return true;
    return false;
}

// ============================================================================
// #54: Sound Partial Order Reduction (-por)
// ============================================================================

/// Statically decomposes `Next` into top-level action disjuncts and computes a
/// conservative independence matrix + Peled C1/C2 ample-set eligibility mask.
/// Returns `null` when `-por` does not apply or no independent action pairs exist.
pub fn analyzePor(
    a: std.mem.Allocator,
    p: *const E.Program,
    prop_nodes: []const *Node,
) error{OutOfMemory}!?PorPlan {
    // Conservatively disable under temporal properties, VIEW, SYMMETRY,
    // dead-var canonicalization, ACTION_CONSTRAINT, or >64 variables.
    if (prop_nodes.len > 0) return null;
    if (p.view != null or !p.sym.isEmpty() or p.action_constraints.len > 0) return null;
    if (p.m.variables.len == 0 or p.m.variables.len > 64) return null;

    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();
    const sa = scratch.allocator();

    // Extract top-level action disjuncts (unwrapping disj and zero-arity operators).
    var acts: std.ArrayList(*Node) = .empty;
    var active_ops: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    try collectTopActions(sa, p.next, &acts, &active_ops);
    if (acts.items.len < 2 or acts.items.len > 64) return null;

    const m = acts.items.len;
    const all_vars: u64 = if (p.m.variables.len == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(p.m.variables.len)) - 1;

    // Variables read by any active INVARIANT or CONSTRAINT.
    var inv_vars: u64 = 0;
    for (p.invariants) |n| inv_vars |= try conservativeReadMask(sa, n, all_vars);
    var con_vars: u64 = 0;
    for (p.constraints) |n| con_vars |= try conservativeReadMask(sa, n, all_vars);
    inv_vars |= con_vars;

    const rmasks = try a.alloc(u64, m);
    const wmasks = try a.alloc(u64, m);
    for (acts.items, 0..) |act_node, i| {
        const rw = try analyzeActionRW(sa, p, act_node, all_vars);
        var rm = rw.read;
        const wm = rw.write;
        // If an action writes any variable observed by a CONSTRAINT, couple it
        // with all constraint variables so enabledness changes stay dependent.
        if ((wm & con_vars) != 0) rm |= con_vars;
        rmasks[i] = rm;
        wmasks[i] = wm;
    }

    const indep = try a.alloc(u64, m);
    @memset(indep, 0);
    var indep_pairs: usize = 0;
    for (0..m) |i| {
        for (i + 1..m) |j| {
            const disjoint_ij = (wmasks[i] & (rmasks[j] | wmasks[j])) == 0;
            const disjoint_ji = (wmasks[j] & (rmasks[i] | wmasks[i])) == 0;
            if (disjoint_ij and disjoint_ji) {
                indep[i] |= @as(u64, 1) << @intCast(j);
                indep[j] |= @as(u64, 1) << @intCast(i);
                indep_pairs += 1;
            }
        }
    }
    if (indep_pairs == 0) {
        a.free(rmasks);
        a.free(wmasks);
        a.free(indep);
        return null;
    }

    const all_acts: u64 = if (m == 64) ~@as(u64, 0) else (@as(u64, 1) << @intCast(m)) - 1;
    var ample_ok: u64 = 0;
    for (0..m) |i| {
        const bit: u64 = @as(u64, 1) << @intCast(i);
        const others = all_acts ^ bit;
        // Static C1: independent of every other action j != i
        // Static C2: invisible to every active invariant & constraint
        if ((indep[i] & others) == others and (wmasks[i] & inv_vars) == 0) {
            ample_ok |= bit;
        }
    }

    const actions_out = try a.dupe(*Node, acts.items);
    return PorPlan{
        .actions = actions_out,
        .indep = indep,
        .ample_ok = ample_ok,
        .read_masks = rmasks,
        .write_masks = wmasks,
        .indep_pairs = indep_pairs,
    };
}

fn collectTopActions(
    sa: std.mem.Allocator,
    n: *Node,
    out: *std.ArrayList(*Node),
    active: *std.AutoHashMapUnmanaged(*const ast.Def, void),
) error{OutOfMemory}!void {
    switch (n.data) {
        .disj => |xs| {
            for (xs) |x| try collectTopActions(sa, x, out, active);
        },
        .ident => |id| if (id.ref == .op) {
            const d = id.ref.op;
            if (d.params.len == 0 and d.fn_binds == null and !active.contains(d)) {
                try active.put(sa, d, {});
                defer _ = active.remove(d);
                try collectTopActions(sa, d.body, out, active);
                return;
            }
            try out.append(sa, n);
        } else {
            try out.append(sa, n);
        },
        else => try out.append(sa, n),
    }
}

const RW = struct { read: u64, write: u64 };

fn analyzeActionRW(sa: std.mem.Allocator, p: *const E.Program, act_node: *const Node, all_vars: u64) error{OutOfMemory}!RW {
    if (try hasEnabledOrUnsafe(sa, act_node)) return .{ .read = all_vars, .write = all_vars };
    var branches: std.ArrayList([]const *const Node) = .empty;
    if (!try flattenActionBranches(sa, p, act_node, &branches, 0) or branches.items.len == 0) {
        return .{ .read = all_vars, .write = all_vars };
    }

    var total_read: u64 = 0;
    var guaranteed_unchanged: u64 = all_vars;

    for (branches.items) |branch| {
        var br_read: u64 = 0;
        var br_unchanged: u64 = 0;
        var br_written: u64 = 0;

        for (branch) |conj| {
            if (conj.data == .unop and conj.data.unop.op == .unchanged) {
                var uvars: std.ArrayList(u32) = .empty;
                if (!try unchangedVars(sa, conj.data.unop.e, &uvars, 0)) {
                    return .{ .read = all_vars, .write = all_vars };
                }
                for (uvars.items) |uv| {
                    br_unchanged |= @as(u64, 1) << @intCast(uv);
                }
                continue;
            }
            if (conj.data == .binop and (conj.data.binop.op == .eq or conj.data.binop.op == .in)) {
                const b = conj.data.binop;
                if (primedVarOf(b.l)) |pv| {
                    const bit: u64 = @as(u64, 1) << @intCast(pv);
                    if (b.op == .eq and varOf(b.r) != null and varOf(b.r).? == pv) {
                        br_unchanged |= bit;
                    } else {
                        br_written |= bit;
                        br_read |= try conservativeUnprimedReadMask(sa, b.r, all_vars);
                    }
                    continue;
                }
            }
            if (nodeHasPrime(conj)) {
                // Non-standard primed relation: conservatively mark all vars read & written.
                return .{ .read = all_vars, .write = all_vars };
            }
            br_read |= try conservativeUnprimedReadMask(sa, conj, all_vars);
        }

        // A variable is guaranteed unchanged on this branch iff explicitly unchanged and never written.
        const clean_unchanged = br_unchanged & ~br_written;
        guaranteed_unchanged &= clean_unchanged;
        total_read |= br_read;
    }

    return .{
        .read = total_read,
        .write = all_vars & ~guaranteed_unchanged,
    };
}

fn conservativeReadMask(sa: std.mem.Allocator, n: *const Node, all_vars: u64) error{OutOfMemory}!u64 {
    var active: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    return readMaskRec(sa, n, all_vars, &active, false);
}

fn conservativeUnprimedReadMask(sa: std.mem.Allocator, n: *const Node, all_vars: u64) error{OutOfMemory}!u64 {
    var active: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    return readMaskRec(sa, n, all_vars, &active, true);
}

fn readMaskRec(
    sa: std.mem.Allocator,
    n: *const Node,
    all_vars: u64,
    active: *std.AutoHashMapUnmanaged(*const ast.Def, void),
    ignore_prime: bool,
) error{OutOfMemory}!u64 {
    switch (n.data) {
        .num, .str, .boolean, .boolean_set, .at => return 0,
        .prime => |e| return if (ignore_prime) 0 else readMaskRec(sa, e, all_vars, active, false),
        .ident => |id| switch (id.ref) {
            .variable => |vi| return @as(u64, 1) << @intCast(@min(vi, 63)),
            .op => |d| {
                if (d.higherOrder() or active.contains(d)) return all_vars;
                try active.put(sa, d, {});
                defer _ = active.remove(d);
                var m: u64 = 0;
                if (d.fn_binds) |bs| for (bs) |b| {
                    m |= try readMaskRec(sa, b.set, all_vars, active, ignore_prime);
                };
                return m | try readMaskRec(sa, d.body, all_vars, active, ignore_prime);
            },
            else => return 0,
        },
        .app => |ap| {
            var m: u64 = 0;
            for (ap.args) |arg| m |= try readMaskRec(sa, arg, all_vars, active, ignore_prime);
            switch (ap.ref) {
                .op => |d| {
                    if (d.higherOrder() or active.contains(d)) return all_vars;
                    try active.put(sa, d, {});
                    defer _ = active.remove(d);
                    if (d.fn_binds) |bs| for (bs) |b| {
                        m |= try readMaskRec(sa, b.set, all_vars, active, ignore_prime);
                    };
                    m |= try readMaskRec(sa, d.body, all_vars, active, ignore_prime);
                },
                .builtin => |b| if (b == .random_element or b == .tlc_set or b == .tlc_get or b == .cdot) return all_vars,
                else => return all_vars,
            }
            return m;
        },
        .unop => |u| if (u.op == .enabled) return all_vars else return readMaskRec(sa, u.e, all_vars, active, ignore_prime),
        .binop => |b| return (try readMaskRec(sa, b.l, all_vars, active, ignore_prime)) | try readMaskRec(sa, b.r, all_vars, active, ignore_prime),
        .conj, .disj, .set_enum, .product, .tuple => |xs| {
            var m: u64 = 0;
            for (xs) |x| m |= try readMaskRec(sa, x, all_vars, active, ignore_prime);
            return m;
        },
        .if_ => |x| return (try readMaskRec(sa, x.c, all_vars, active, ignore_prime)) |
            (try readMaskRec(sa, x.t, all_vars, active, ignore_prime)) |
            try readMaskRec(sa, x.e, all_vars, active, ignore_prime),
        .case_ => |x| {
            var m: u64 = 0;
            for (x.arms) |arm| {
                m |= try readMaskRec(sa, arm.cond, all_vars, active, ignore_prime);
                m |= try readMaskRec(sa, arm.val, all_vars, active, ignore_prime);
            }
            if (x.other) |o| m |= try readMaskRec(sa, o, all_vars, active, ignore_prime);
            return m;
        },
        .let => |l| {
            var m: u64 = 0;
            for (l.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| {
                    m |= try readMaskRec(sa, b.set, all_vars, active, ignore_prime);
                };
                m |= try readMaskRec(sa, d.body, all_vars, active, ignore_prime);
            }
            return m | try readMaskRec(sa, l.body, all_vars, active, ignore_prime);
        },
        .exists, .forall => |q| {
            var m: u64 = 0;
            for (q.binds) |b| m |= try readMaskRec(sa, b.set, all_vars, active, ignore_prime);
            return m | try readMaskRec(sa, q.body, all_vars, active, ignore_prime);
        },
        .choose => |ch| return (try readMaskRec(sa, ch.set, all_vars, active, ignore_prime)) | try readMaskRec(sa, ch.body, all_vars, active, ignore_prime),
        .set_filter => |x| return (try readMaskRec(sa, x.set, all_vars, active, ignore_prime)) | try readMaskRec(sa, x.pred, all_vars, active, ignore_prime),
        .set_map => |x| {
            var m: u64 = 0;
            for (x.binds) |b| m |= try readMaskRec(sa, b.set, all_vars, active, ignore_prime);
            return m | try readMaskRec(sa, x.e, all_vars, active, ignore_prime);
        },
        .record, .record_set => |fs| {
            var m: u64 = 0;
            for (fs) |f| m |= try readMaskRec(sa, f.e, all_vars, active, ignore_prime);
            return m;
        },
        .func => |f| {
            var m: u64 = 0;
            for (f.binds) |b| m |= try readMaskRec(sa, b.set, all_vars, active, ignore_prime);
            return m | try readMaskRec(sa, f.body, all_vars, active, ignore_prime);
        },
        .func_set => |f| return (try readMaskRec(sa, f.dom, all_vars, active, ignore_prime)) | try readMaskRec(sa, f.rng, all_vars, active, ignore_prime),
        .apply => |ap| {
            var m = try readMaskRec(sa, ap.f, all_vars, active, ignore_prime);
            for (ap.args) |arg| m |= try readMaskRec(sa, arg, all_vars, active, ignore_prime);
            return m;
        },
        .dot => |d| return readMaskRec(sa, d.e, all_vars, active, ignore_prime),
        .except => |ex| {
            var m = try readMaskRec(sa, ex.f, all_vars, active, ignore_prime);
            for (ex.updates) |u| {
                for (u.path) |pe| switch (pe) {
                    .index => |ixs| for (ixs) |ix| {
                        m |= try readMaskRec(sa, ix, all_vars, active, ignore_prime);
                    },
                    .field => {},
                };
                m |= try readMaskRec(sa, u.val, all_vars, active, ignore_prime);
            }
            return m;
        },
        else => return all_vars,
    }
}
