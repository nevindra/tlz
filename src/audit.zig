//! Spec & law auditing (`tlz audit`, witness reachability, dead-action coverage,
//! single-binary parameterized `--mutate`, and deterministic `tlz explain`).

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const check = @import("check.zig");
const compile = @import("compile.zig");
const cache = @import("cache.zig");
const format = @import("format.zig");
const prep = @import("prep.zig");
const rt = @import("rt.zig");
const P = @import("tlz_parse.zig");
const T = @import("tlz_type.zig");
const L = @import("tlz_lower.zig");
const lock = @import("lock.zig");

pub const WitnessStatus = enum {
    reachable,
    unreachable_,
    inconclusive,
};

pub const WitnessReport = struct {
    name: []const u8,
    status: WitnessStatus,
    steps: usize = 0,
    trace: ?[]const []const V.Value = null,
    trace_labels: ?[]const u32 = null,
};

pub const DeadActionReport = struct {
    name: []const u8,
    generated: u64,
    distinct: u64,
};

pub const MutantBucket = enum {
    killed,
    survived,
    eval_error,
    bound_hit,

    pub fn text(b: MutantBucket) []const u8 {
        return switch (b) {
            .killed => "killed",
            .survived => "survived",
            .eval_error => "eval-error",
            .bound_hit => "bound-hit",
        };
    }
};

pub const MutantSpec = struct {
    id: u32,
    action: []const u8,
    kind: []const u8,
    desc: []const u8,
    line: u32,
    node: *ast.Node,
};

pub const EscapedTrace = struct {
    /// Shortest state path from an initial state to the first state reachable
    /// in the mutant that was NOT reachable in the baseline spec.
    trace: []const []const V.Value,
    /// Action label for each step (index 0 is 0 for initial state).
    trace_labels: []const u32,
    /// Human-readable action names matching `trace_labels` ("" for initial state).
    actions: []const []const u8,
};

pub const RedundantGuardReport = struct {
    action: []const u8,
    expr: []const u8,
    line: u32,
    label: []const u8,
    profile: ?[]const u8 = null,
    total_evals: u64 = 0,
    false_count: u64 = 0,
    independent_blocks: u64 = 0,
};

pub const MutantResult = struct {
    spec: MutantSpec,
    bucket: MutantBucket,
    law: []const u8 = "",
    message: []const u8 = "",
    distinct: u64 = 0,
    escaped_trace: ?EscapedTrace = null,
};

pub const AuditOpts = struct {
    mutate: bool = false,
    max_mutants: usize = 32,
    mutant_max_states: u64 = 100_000,
    mutant_timeout_s: f64 = 5.0,
    include_escaped_trace: bool = true,
    escaped_trace_max_states: u64 = 50_000,
    max_states: ?u64 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    workers: usize = 1,
    interp_only: bool = false,
    json: bool = false,
};

// ------------------------------------------------------------------- Witness Reachability

pub fn checkWitnesses(
    a: std.mem.Allocator,
    io: std.Io,
    pr: *prep.Prep,
    surface: ?*const L.SurfaceMap,
    max_states: ?u64,
    deadline_ns: ?i96,
    max_mem_bytes: ?u64,
) ![]WitnessReport {
    const sm = surface orelse return &.{};
    if (sm.witness_names.len == 0) return &.{};

    const out = try a.alloc(WitnessReport, sm.witness_names.len);
    const saved_invs = pr.p.invariants;
    const saved_names = pr.p.invariant_names;
    defer {
        pr.p.invariants = saved_invs;
        pr.p.invariant_names = saved_names;
    }

    for (sm.witness_names, 0..) |wn, i| {
        const def_name = try std.fmt.allocPrint(a, "Witness_{s}", .{wn});
        const def = pr.p.m.findDef(def_name) orelse {
            out[i] = .{ .name = wn, .status = .inconclusive };
            continue;
        };
        const id_node = try a.create(ast.Node);
        id_node.* = .{ .line = def.line, .data = .{ .ident = .{ .name = def_name, .ref = .{ .op = def } } } };
        const neg = try a.create(ast.Node);
        neg.* = .{ .line = def.line, .data = .{ .unop = .{ .op = .lnot, .e = id_node } } };

        var one_inv = [_]*ast.Node{neg};
        var one_name = [_][]const u8{def_name};
        pr.p.invariants = &one_inv;
        pr.p.invariant_names = &one_name;

        const res = try check.run(&pr.p, .{
            .threads = 1,
            .check_deadlock = false,
            .io = io,
            .max_states = max_states,
            .deadline_ns = deadline_ns,
            .max_mem_bytes = max_mem_bytes,
        });
        out[i] = switch (res.outcome) {
            .invariant => .{
                .name = wn,
                .status = .reachable,
                .steps = if (res.trace) |tr| tr.len else 1,
                .trace = res.trace,
                .trace_labels = res.trace_labels,
            },
            .ok => .{ .name = wn, .status = .unreachable_ },
            else => .{ .name = wn, .status = .inconclusive },
        };
    }
    return out;
}

// ------------------------------------------------------------------- Dead-Action Coverage

pub const DeadActionsResult = struct {
    rows: []DeadActionReport,
    dead: [][]const u8,
};

pub fn deadActionsFromCoverage(
    a: std.mem.Allocator,
    pr: *const prep.Prep,
    surface: ?*const L.SurfaceMap,
    cov: []const check.CovRow,
) !DeadActionsResult {
    const CovCount = struct { gen: u64, dist: u64 };
    var counts: std.StringHashMapUnmanaged(CovCount) = .empty;
    for (cov) |row| {
        const nm = E.labelName(&pr.p, row.label, a);
        const gop = try counts.getOrPut(a, nm);
        if (!gop.found_existing) gop.value_ptr.* = .{ .gen = 0, .dist = 0 };
        gop.value_ptr.gen += row.generated;
        gop.value_ptr.dist += row.distinct;
    }

    var expected: std.ArrayList([]const u8) = .empty;
    if (surface) |sm| {
        for (sm.action_names) |an| try expected.append(a, an);
        for (sm.fault_names) |fnm| try expected.append(a, fnm);
    } else {
        // For `.tla` specs, collect top-level Next disjunct operator names
        collectNextActionNames(a, pr.p.next, &expected, 0);
    }

    var rows: std.ArrayList(DeadActionReport) = .empty;
    var dead: std.ArrayList([]const u8) = .empty;
    for (expected.items) |nm| {
        const c = counts.get(nm) orelse CovCount{ .gen = 0, .dist = 0 };
        try rows.append(a, .{ .name = nm, .generated = c.gen, .distinct = c.dist });
        if (c.gen == 0) try dead.append(a, nm);
    }
    return .{ .rows = rows.items, .dead = dead.items };
}

pub fn checkDeadActions(
    a: std.mem.Allocator,
    io: std.Io,
    pr: *prep.Prep,
    surface: ?*const L.SurfaceMap,
    max_states: ?u64,
    deadline_ns: ?i96,
    max_mem_bytes: ?u64,
) !DeadActionsResult {
    const res = try check.run(&pr.p, .{
        .threads = 1,
        .check_deadlock = false,
        .io = io,
        .coverage = true,
        .max_states = max_states,
        .deadline_ns = deadline_ns,
        .max_mem_bytes = max_mem_bytes,
    });
    return deadActionsFromCoverage(a, pr, surface, res.cov);
}

fn collectNextActionNames(a: std.mem.Allocator, n: *const ast.Node, out: *std.ArrayList([]const u8), depth: u32) void {
    if (depth > 8) return;
    switch (n.data) {
        .disj => |xs| for (xs) |x| collectNextActionNames(a, x, out, depth + 1),
        .ident => |id| if (id.ref == .op) {
            if (depth == 0 and id.ref.op.params.len == 0) {
                collectNextActionNames(a, id.ref.op.body, out, depth + 1);
            } else {
                out.append(a, id.name) catch {};
            }
        },
        .app => |ap| if (ap.ref == .op) out.append(a, ap.name) catch {},
        .exists => |q| collectNextActionNames(a, q.body, out, depth + 1),
        else => {},
    }
}

// ------------------------------------------------------------------- AST Mutation Generator

fn hasPrimeDepth(n: *const ast.Node, depth: u32) bool {
    if (depth > 12) return false;
    return switch (n.data) {
        .prime => true,
        .ident => |id| std.mem.startsWith(u8, id.name, "__tlz_") or
            (id.ref == .op and id.ref.op.params.len == 0 and hasPrimeDepth(id.ref.op.body, depth + 1)),
        .app => |ap| std.mem.startsWith(u8, ap.name, "__tlz_"),
        .unop => |u| u.op == .unchanged or hasPrimeDepth(u.e, depth + 1),
        .binop => |b| hasPrimeDepth(b.l, depth + 1) or hasPrimeDepth(b.r, depth + 1),
        .conj, .disj, .set_enum, .product, .tuple => |xs| for (xs) |x| {
            if (hasPrimeDepth(x, depth + 1)) break true;
        } else false,
        .if_ => |x| hasPrimeDepth(x.c, depth + 1) or hasPrimeDepth(x.t, depth + 1) or hasPrimeDepth(x.e, depth + 1),
        .let => |l| hasPrimeDepth(l.body, depth + 1),
        .exists, .forall => |q| hasPrimeDepth(q.body, depth + 1),
        else => false,
    };
}

fn hasPrime(n: *const ast.Node) bool {
    return hasPrimeDepth(n, 0);
}

/// Detects `.tlz` lowered `k in tbl` -> `((k \in DOMAIN tbl) /\ tbl[k].__present)`.
/// Returns the target table expression node if matched.
fn matchTablePresence(n: *const ast.Node) ?struct { key: *const ast.Node, tbl: *const ast.Node } {
    if (n.data != .conj) return null;
    const xs = n.data.conj;
    if (xs.len != 2) return null;
    if (xs[0].data != .binop or xs[0].data.binop.op != .in) return null;
    if (xs[0].data.binop.r.data != .unop or xs[0].data.binop.r.data.unop.op != .domain) return null;
    if (xs[1].data != .dot or !std.mem.eql(u8, xs[1].data.dot.field, "__present")) return null;
    return .{ .key = xs[0].data.binop.l, .tbl = xs[0].data.binop.r.data.unop.e };
}

fn isInternalFieldAccess(n: *const ast.Node) bool {
    return switch (n.data) {
        .dot => |d| std.mem.eql(u8, d.field, "__present") or std.mem.eql(u8, d.field, "__some"),
        .ident => |id| std.mem.startsWith(u8, id.name, "__tlz_"),
        else => false,
    };
}

fn usesTableVal(n: *const ast.Node, tbl_name: []const u8, depth: u32) bool {
    if (depth > 16) return false;
    return switch (n.data) {
        .dot => |d| blk: {
            if (std.mem.eql(u8, d.field, "__val") and d.e.data == .apply and d.e.data.apply.f.data == .ident and std.mem.eql(u8, d.e.data.apply.f.data.ident.name, tbl_name)) {
                break :blk true;
            }
            break :blk usesTableVal(d.e, tbl_name, depth + 1);
        },
        .prime => |e| usesTableVal(e, tbl_name, depth + 1),
        .unop => |u| usesTableVal(u.e, tbl_name, depth + 1),
        .binop => |b| usesTableVal(b.l, tbl_name, depth + 1) or usesTableVal(b.r, tbl_name, depth + 1),
        .conj, .disj, .set_enum, .product, .tuple => |xs| for (xs) |x| {
            if (usesTableVal(x, tbl_name, depth + 1)) break true;
        } else false,
        .if_ => |x| usesTableVal(x.c, tbl_name, depth + 1) or usesTableVal(x.t, tbl_name, depth + 1) or usesTableVal(x.e, tbl_name, depth + 1),
        .let => |l| blk: {
            for (l.defs) |d| if (usesTableVal(d.body, tbl_name, depth + 1)) break :blk true;
            break :blk usesTableVal(l.body, tbl_name, depth + 1);
        },
        .exists, .forall => |q| usesTableVal(q.body, tbl_name, depth + 1),
        .apply => |ap| blk: {
            if (usesTableVal(ap.f, tbl_name, depth + 1)) break :blk true;
            for (ap.args) |ag| if (usesTableVal(ag, tbl_name, depth + 1)) break :blk true;
            break :blk false;
        },
        .except => |ex| blk: {
            if (usesTableVal(ex.f, tbl_name, depth + 1)) break :blk true;
            for (ex.updates) |u| if (usesTableVal(u.val, tbl_name, depth + 1)) break :blk true;
            break :blk false;
        },
        else => false,
    };
}

/// Concise surface-friendly pretty-printer for mutated AST expressions.
fn fmtNodeShort(a: std.mem.Allocator, out: *std.ArrayList(u8), n: *const ast.Node, depth: u32) error{OutOfMemory}!void {
    if (out.items.len > 72) return;
    if (depth > 8) {
        try out.appendSlice(a, "...");
        return;
    }
    if (matchTablePresence(n)) |tp| {
        try fmtNodeShort(a, out, tp.key, depth + 1);
        try out.appendSlice(a, " in ");
        try fmtNodeShort(a, out, tp.tbl, depth + 1);
        return;
    }
    switch (n.data) {
        .num => |v| try out.print(a, "{d}", .{v}),
        .str => |s| try out.print(a, ":{s}", .{s.text}),
        .boolean => |b| try out.appendSlice(a, if (b) "true" else "false"),
        .ident => |id| try out.appendSlice(a, id.name),
        .dot => |d| {
            if (std.mem.eql(u8, d.field, "__val")) {
                try fmtNodeShort(a, out, d.e, depth + 1);
            } else {
                try fmtNodeShort(a, out, d.e, depth + 1);
                try out.print(a, ".{s}", .{d.field});
            }
        },
        .apply => |ap| {
            try fmtNodeShort(a, out, ap.f, depth + 1);
            try out.append(a, '[');
            for (ap.args, 0..) |ag, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtNodeShort(a, out, ag, depth + 1);
            }
            try out.append(a, ']');
        },
        .unop => |u| {
            if (u.op == .lnot) {
                if (matchTablePresence(u.e)) |tp| {
                    try fmtNodeShort(a, out, tp.key, depth + 1);
                    try out.appendSlice(a, " not in ");
                    try fmtNodeShort(a, out, tp.tbl, depth + 1);
                    return;
                }
                try out.appendSlice(a, "not ");
                try fmtNodeShort(a, out, u.e, depth + 1);
            } else if (u.op == .neg) {
                try out.append(a, '-');
                try fmtNodeShort(a, out, u.e, depth + 1);
            } else if (u.op == .domain) {
                try fmtNodeShort(a, out, u.e, depth + 1);
                try out.appendSlice(a, ".keys");
            } else {
                try fmtNodeShort(a, out, u.e, depth + 1);
            }
        },
        .binop => |b| {
            try fmtNodeShort(a, out, b.l, depth + 1);
            const sym = switch (b.op) {
                .eq => " == ",
                .neq => " != ",
                .lt => " < ",
                .le => " <= ",
                .gt => " > ",
                .ge => " >= ",
                .plus => " + ",
                .minus => " - ",
                .times => " * ",
                .div => " // ",
                .mod => " % ",
                .in => " in ",
                .notin => " not in ",
                .implies => " implies ",
                .cup => " | ",
                .cap => " & ",
                .setminus => " - ",
                else => " op ",
            };
            try out.appendSlice(a, sym);
            try fmtNodeShort(a, out, b.r, depth + 1);
        },
        .conj => |xs| {
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, " and ");
                try fmtNodeShort(a, out, x, depth + 1);
            }
        },
        .disj => |xs| {
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, " or ");
                try fmtNodeShort(a, out, x, depth + 1);
            }
        },
        .set_enum => |xs| {
            try out.append(a, '{');
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtNodeShort(a, out, x, depth + 1);
            }
            try out.append(a, '}');
        },
        .app => |ap| {
            try out.appendSlice(a, ap.name);
            try out.append(a, '(');
            for (ap.args, 0..) |ag, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtNodeShort(a, out, ag, depth + 1);
            }
            try out.append(a, ')');
        },
        else => try out.appendSlice(a, "<expr>"),
    }
}

fn shortExprStr(a: std.mem.Allocator, n: *const ast.Node) error{OutOfMemory}![]const u8 {
    var buf: std.ArrayList(u8) = .empty;
    try fmtNodeShort(a, &buf, n, 0);
    if (buf.items.len > 72) {
        buf.shrinkRetainingCapacity(69);
        try buf.appendSlice(a, "...");
    }
    return buf.items;
}

fn flipBinop(op: ast.Binop) ?struct { new_op: ast.Binop, desc: []const u8 } {
    return switch (op) {
        .lt => .{ .new_op = .le, .desc = "flip `<` to `<=`" },
        .le => .{ .new_op = .lt, .desc = "flip `<=` to `<`" },
        .gt => .{ .new_op = .ge, .desc = "flip `>` to `>=`" },
        .ge => .{ .new_op = .gt, .desc = "flip `>=` to `>`" },
        .plus => .{ .new_op = .minus, .desc = "flip `+` to `-`" },
        .minus => .{ .new_op = .plus, .desc = "flip `-` to `+`" },
        else => null,
    };
}

const Site = struct {
    target: *const ast.Node,
    replacement: *ast.Node,
    action: []const u8,
    kind: []const u8,
    desc: []const u8,
    line: u32,
};

fn evalConstBool(pr: *const prep.Prep, n: *const ast.Node, depth: u32) ?bool {
    if (depth > 8) return null;
    return switch (n.data) {
        .boolean => |b| b,
        .ident => |id| switch (id.ref) {
            .constant => |ci| if (ci < pr.p.consts.len and pr.p.consts[ci] == .boolean) pr.p.consts[ci].boolean else null,
            .op => |def| if (def.params.len == 0) evalConstBool(pr, def.body, depth + 1) else null,
            else => null,
        },
        .unop => |u| if (u.op == .lnot)
            if (evalConstBool(pr, u.e, depth + 1)) |b| !b else null
        else
            null,
        .conj => |xs| blk: {
            var all_true = true;
            for (xs) |x| {
                const v = evalConstBool(pr, x, depth + 1);
                if (v == false) break :blk false;
                if (v != true) all_true = false;
            }
            break :blk if (all_true) true else null;
        },
        .disj => |xs| blk: {
            var all_false = true;
            for (xs) |x| {
                const v = evalConstBool(pr, x, depth + 1);
                if (v == true) break :blk true;
                if (v != false) all_false = false;
            }
            break :blk if (all_false) false else null;
        },
        else => null,
    };
}

fn collectMutantSites(
    a: std.mem.Allocator,
    pr: *const prep.Prep,
    branch_root: *const ast.Node,
    n: *const ast.Node,
    action_name: []const u8,
    out: *std.ArrayList(Site),
    limit: usize,
    depth: u32,
) !void {
    if (out.items.len >= limit or depth > 16) return;
    if (isInternalFieldAccess(n)) return;
    switch (n.data) {
        .conj => |xs| {
            // Never split or recurse into lowered `k in tbl` (`(k \in DOMAIN tbl) /\ tbl[k].__present`).
            if (matchTablePresence(n) != null) return;
            for (xs) |x| {
                if (out.items.len >= limit) return;
                if (isInternalFieldAccess(x)) continue;
                // Skip flattened `k \in DOMAIN tbl` half of lowered `k in tbl` when `tbl[...].__val` is used.
                if (x.data == .binop and x.data.binop.op == .in and x.data.binop.r.data == .unop and x.data.binop.r.data.unop.op == .domain) {
                    const tbl_e = x.data.binop.r.data.unop.e;
                    if (tbl_e.data == .ident and usesTableVal(branch_root, tbl_e.data.ident.name, 0)) continue;
                }
                // Handle lowered `k in tbl` presence guard as a single surface unit; skip if
                // the enclosing branch unconditionally dereferences `tbl[...].__val` (which would
                // only produce a spurious `record has no field __val` eval-error).
                if (matchTablePresence(x)) |tp| {
                    const derefs_val = tp.tbl.data == .ident and usesTableVal(branch_root, tp.tbl.data.ident.name, 0);
                    if (!derefs_val and evalConstBool(pr, x, 0) == null) {
                        const tr = try a.create(ast.Node);
                        tr.* = .{ .line = x.line, .data = .{ .boolean = true } };
                        const expr_s = try shortExprStr(a, x);
                        try out.append(a, .{
                            .target = x,
                            .replacement = tr,
                            .action = action_name,
                            .kind = "drop-guard",
                            .desc = try std.fmt.allocPrint(a, "drop guard: {s}", .{expr_s}),
                            .line = x.line,
                        });
                    }
                    continue;
                }
                // Pure guard conjunct (no primes / UNCHANGED, not a static constant) -> drop guard (replace with TRUE)
                if (!hasPrime(x) and x.data != .boolean and evalConstBool(pr, x, 0) == null) {
                    const tr = try a.create(ast.Node);
                    tr.* = .{ .line = x.line, .data = .{ .boolean = true } };
                    const expr_s = try shortExprStr(a, x);
                    try out.append(a, .{
                        .target = x,
                        .replacement = tr,
                        .action = action_name,
                        .kind = "drop-guard",
                        .desc = try std.fmt.allocPrint(a, "drop guard: {s}", .{expr_s}),
                        .line = x.line,
                    });
                }
                // Don't recurse inside `~(k in tbl)` internal presence wrapper
                if (x.data == .unop and x.data.unop.op == .lnot and matchTablePresence(x.data.unop.e) != null) continue;
                try collectMutantSites(a, pr, branch_root, x, action_name, out, limit, depth + 1);
            }
        },
        .disj => |xs| for (xs) |x| try collectMutantSites(a, pr, branch_root, x, action_name, out, limit, depth + 1),
        .exists => |q| try collectMutantSites(a, pr, branch_root, q.body, action_name, out, limit, depth + 1),
        .let => |l| {
            for (l.defs) |d| try collectMutantSites(a, pr, branch_root, d.body, action_name, out, limit, depth + 1);
            try collectMutantSites(a, pr, branch_root, l.body, action_name, out, limit, depth + 1);
        },
        .if_ => |x| {
            // Skip unreachable constant-folded branches (e.g. `if FeatureFlag then ... else ...`
            // when FeatureFlag is FALSE in the active check profile) so dead code doesn't produce
            // spurious surviving mutants.
            if (evalConstBool(pr, x.c, 0)) |cb| {
                if (cb) {
                    try collectMutantSites(a, pr, branch_root, x.t, action_name, out, limit, depth + 1);
                } else {
                    try collectMutantSites(a, pr, branch_root, x.e, action_name, out, limit, depth + 1);
                }
                return;
            }
            try collectMutantSites(a, pr, branch_root, x.c, action_name, out, limit, depth + 1);
            try collectMutantSites(a, pr, branch_root, x.t, action_name, out, limit, depth + 1);
            try collectMutantSites(a, pr, branch_root, x.e, action_name, out, limit, depth + 1);
        },
        .binop => |b| {
            if (flipBinop(b.op)) |fl| {
                if (out.items.len < limit) {
                    const repl = try a.create(ast.Node);
                    repl.* = .{ .line = n.line, .data = .{ .binop = .{ .op = fl.new_op, .l = b.l, .r = b.r } } };
                    const expr_s = try shortExprStr(a, n);
                    try out.append(a, .{
                        .target = n,
                        .replacement = repl,
                        .action = action_name,
                        .kind = "flip-op",
                        .desc = try std.fmt.allocPrint(a, "{s} in `{s}`", .{ fl.desc, expr_s }),
                        .line = n.line,
                    });
                }
            }
            try collectMutantSites(a, pr, branch_root, b.l, action_name, out, limit, depth + 1);
            try collectMutantSites(a, pr, branch_root, b.r, action_name, out, limit, depth + 1);
        },
        else => {},
    }
}

fn cloneWithSub(a: std.mem.Allocator, n: *const ast.Node, target: *const ast.Node, repl: *ast.Node) error{OutOfMemory}!*ast.Node {
    if (n == target) return repl;
    const out = try a.create(ast.Node);
    out.* = n.*;
    out.kval = null;
    switch (n.data) {
        .prime => |e| out.data = .{ .prime = try cloneWithSub(a, e, target, repl) },
        .unop => |u| out.data = .{ .unop = .{ .op = u.op, .e = try cloneWithSub(a, u.e, target, repl) } },
        .binop => |b| out.data = .{ .binop = .{
            .op = b.op,
            .l = try cloneWithSub(a, b.l, target, repl),
            .r = try cloneWithSub(a, b.r, target, repl),
        } },
        .conj => |xs| {
            const nx = try a.alloc(*ast.Node, xs.len);
            for (xs, nx) |x, *o| o.* = try cloneWithSub(a, x, target, repl);
            out.data = .{ .conj = nx };
        },
        .disj => |xs| {
            const nx = try a.alloc(*ast.Node, xs.len);
            for (xs, nx) |x, *o| o.* = try cloneWithSub(a, x, target, repl);
            out.data = .{ .disj = nx };
        },
        .if_ => |x| out.data = .{ .if_ = .{
            .c = try cloneWithSub(a, x.c, target, repl),
            .t = try cloneWithSub(a, x.t, target, repl),
            .e = try cloneWithSub(a, x.e, target, repl),
        } },
        .let => |l| {
            const nds = try a.alloc(*ast.Def, l.defs.len);
            for (l.defs, nds) |d, *od| {
                const cd = try a.create(ast.Def);
                cd.* = d.*;
                cd.body = try cloneWithSub(a, d.body, target, repl);
                od.* = cd;
            }
            out.data = .{ .let = .{ .defs = nds, .body = try cloneWithSub(a, l.body, target, repl) } };
        },
        .exists => |q| out.data = .{ .exists = .{ .binds = q.binds, .body = try cloneWithSub(a, q.body, target, repl) } },
        .forall => |q| out.data = .{ .forall = .{ .binds = q.binds, .body = try cloneWithSub(a, q.body, target, repl) } },
        .except => |ex| {
            const nus = try a.alloc(ast.Update, ex.updates.len);
            for (ex.updates, nus) |u, *ou| {
                ou.* = .{ .path = u.path, .val = try cloneWithSub(a, u.val, target, repl) };
            }
            out.data = .{ .except = .{ .f = try cloneWithSub(a, ex.f, target, repl), .updates = nus } };
        },
        else => {},
    }
    return out;
}

/// Builds an inlined Next AST (expanding top-level action ops so mutants can
/// replace sub-nodes cleanly without mutating the original Module defs).
fn expandNextTop(a: std.mem.Allocator, n: *const ast.Node, depth: u32) error{OutOfMemory}!*ast.Node {
    if (depth > 4) return @constCast(n);
    switch (n.data) {
        .disj => |xs| {
            const nx = try a.alloc(*ast.Node, xs.len);
            for (xs, nx) |x, *o| o.* = try expandNextTop(a, x, depth + 1);
            const r = try a.create(ast.Node);
            r.* = .{ .line = n.line, .data = .{ .disj = nx } };
            return r;
        },
        .ident => |id| {
            if (id.ref == .op and id.ref.op.params.len == 0) {
                if (depth == 0) return expandNextTop(a, id.ref.op.body, depth + 1);
                return id.ref.op.body;
            }
            return @constCast(n);
        },
        .exists => |q| {
            const r = try a.create(ast.Node);
            r.* = .{ .line = n.line, .data = .{ .exists = .{
                .binds = q.binds,
                .body = try expandNextTop(a, q.body, depth + 1),
            } } };
            return r;
        },
        .app => |ap| {
            if (ap.ref == .op and ap.ref.op.params.len == ap.args.len and ap.ref.op.fn_binds == null) {
                // Only expand if every arg is a local ident with the same name as param (standard `.tlz` lowering!)
                var same_names = true;
                for (ap.args, ap.ref.op.params) |arg, pm| {
                    if (arg.data != .ident or !std.mem.eql(u8, arg.data.ident.name, pm)) {
                        same_names = false;
                        break;
                    }
                }
                if (same_names) return ap.ref.op.body;
            }
            return @constCast(n);
        },
        else => return @constCast(n),
    }
}

fn generateMutants(a: std.mem.Allocator, pr: *prep.Prep, max_mutants: usize) ![]MutantSpec {
    const expanded = try expandNextTop(a, pr.p.next, 0);
    var sites: std.ArrayList(Site) = .empty;
    if (expanded.data == .disj) {
        const orig_disj = if (pr.p.next.data == .ident and pr.p.next.data.ident.ref == .op and pr.p.next.data.ident.ref.op.body.data == .disj)
            pr.p.next.data.ident.ref.op.body.data.disj
        else if (pr.p.next.data == .disj)
            pr.p.next.data.disj
        else
            expanded.data.disj;
        for (expanded.data.disj, 0..) |branch, bi| {
            const aname = if (bi < orig_disj.len) branchName(orig_disj[bi]) else "Next";
            if (std.mem.startsWith(u8, aname, "__tlz_")) continue;
            try collectMutantSites(a, pr, branch, branch, aname, &sites, max_mutants, 0);
        }
    } else {
        const orig_root = if (pr.p.next.data == .ident and pr.p.next.data.ident.ref == .op)
            pr.p.next.data.ident.ref.op.body
        else
            pr.p.next;
        const aname = branchName(orig_root);
        if (!std.mem.startsWith(u8, aname, "__tlz_")) {
            try collectMutantSites(a, pr, expanded, expanded, aname, &sites, max_mutants, 0);
        }
    }

    var out = try a.alloc(MutantSpec, sites.items.len);
    for (sites.items, 0..) |st, i| {
        const cloned = try cloneWithSub(a, expanded, st.target, st.replacement);
        const mapped_line = if (pr.surface) |*sm| (sm.actionLine(st.action) orelse st.line) else st.line;
        out[i] = .{
            .id = @intCast(i + 1),
            .action = st.action,
            .kind = st.kind,
            .desc = st.desc,
            .line = mapped_line,
            .node = cloned,
        };
    }
    return out;
}

fn branchName(n: *const ast.Node) []const u8 {
    return switch (n.data) {
        .ident => |id| id.name,
        .app => |ap| ap.name,
        .exists => |q| branchName(q.body),
        else => "Next",
    };
}

/// Runs single-binary parameterized mutation auditing (falling back cleanly to
/// interpreter when `-interp` is passed or `zig` is unavailable).
pub fn runMutate(
    a: std.mem.Allocator,
    io: std.Io,
    environ_map: *const std.process.Environ.Map,
    pr: *prep.Prep,
    opts: AuditOpts,
) !struct { results: []MutantResult, path: []const u8 } {
    const mutants = try generateMutants(a, pr, opts.max_mutants);
    if (mutants.len == 0) return .{ .results = &.{}, .path = "none" };

    // Determine if the spec has business laws besides TypeOK
    var has_non_typeok = false;
    for (pr.p.invariant_names) |inm| if (!std.mem.eql(u8, inm, "TypeOK")) {
        has_non_typeok = true;
        break;
    };

    // Disable dead-var & POR during mutation runs (RFC-0001 v4 Section 5.2)
    const saved_dead = pr.p.dead_rules;
    const saved_por = pr.p.por;
    pr.p.dead_rules = &.{};
    pr.p.por = null;
    defer {
        pr.p.dead_rules = saved_dead;
        pr.p.por = saved_por;
    }

    // Try single-binary compiled mutation sweep first!
    if (!opts.interp_only and cache.zigInPath(a, io, environ_map)) {
        if (try runMutateCompiled(a, io, environ_map, pr, mutants, opts, has_non_typeok)) |cres| {
            if (opts.include_escaped_trace) try attachEscapedTraces(a, io, pr, cres, opts);
            return .{ .results = cres, .path = "compiled-single-bin" };
        }
    }

    // Interpreter fallback
    const results = try a.alloc(MutantResult, mutants.len);
    const saved_next = pr.p.next;
    defer pr.p.next = saved_next;

    for (mutants, 0..) |m, i| {
        pr.p.next = m.node;
        const m_deadline = std.Io.Timestamp.now(io, .awake).nanoseconds + @as(i96, @intFromFloat(opts.mutant_timeout_s * 1e9));
        const res = try check.run(&pr.p, .{
            .threads = 1,
            .check_deadlock = pr.check_deadlock,
            .io = io,
            .live = if (pr.prop_nodes.len > 0) &pr.live else null,
            .max_states = opts.mutant_max_states,
            .deadline_ns = m_deadline,
            .max_mem_bytes = opts.max_mem_bytes,
        });
        var bucket: MutantBucket = switch (res.outcome) {
            .invariant, .property, .deadlock => .killed,
            .ok => .survived,
            .eval_error => .eval_error,
            .bound, .budget => .bound_hit,
        };
        const law = if (res.outcome == .invariant or res.outcome == .property)
            res.bad_invariant
        else if (res.outcome == .deadlock)
            "<deadlock>"
        else
            "";
        if (bucket == .killed and has_non_typeok and std.mem.eql(u8, law, "TypeOK")) {
            bucket = .eval_error;
        }
        results[i] = .{
            .spec = m,
            .bucket = bucket,
            .law = law,
            .message = res.err_msg,
            .distinct = res.distinct,
        };
    }
    pr.p.next = saved_next;
    if (opts.include_escaped_trace) try attachEscapedTraces(a, io, pr, results, opts);
    return .{ .results = results, .path = "interp" };
}

fn runMutateCompiled(
    a: std.mem.Allocator,
    io: std.Io,
    environ_map: *const std.process.Environ.Map,
    pr: *prep.Prep,
    mutants: []const MutantSpec,
    opts: AuditOpts,
    has_non_typeok: bool,
) !?[]MutantResult {
    const mnodes = try a.alloc(*ast.Node, mutants.len);
    for (mutants, mnodes) |m, *o| o.* = m.node;

    var c = compile.Compiler.create(a, &pr.p) catch return null;
    if (pr.prop_nodes.len > 0) c.live = &pr.live;
    c.mutants = mnodes;
    const code = compile.emit(&c, pr.check_deadlock, pr.spath, pr.cpath) catch return null;
    const blob = compile.constsBlob(&c, pr.check_deadlock) catch return null;

    const cache_dir = try cache.cacheDir(a, io, environ_map);
    const mcpu = cache.targetMcpu(environ_map);
    const hh = cache.cacheKeyFor(code, mcpu);
    const dir = try std.fmt.allocPrint(a, "{s}/mut_{s}", .{ cache_dir, &hh });
    const bin = try std.fmt.allocPrint(a, "{s}/spec", .{dir});
    const consts_path = try std.fmt.allocPrint(a, "{s}/consts.bin", .{dir});
    const global_cache = try std.fmt.allocPrint(a, "{s}/zig-global", .{cache_dir});
    const mcpu_flag = try std.fmt.allocPrint(a, "-mcpu={s}", .{mcpu});
    const cwd = std.Io.Dir.cwd();
    try cwd.createDirPath(io, dir);
    cwd.createDirPath(io, global_cache) catch {};
    try cwd.writeFile(io, .{ .sub_path = consts_path, .data = blob });

    if (!cache.exists(io, bin)) {
        const spec_zig = try std.fmt.allocPrint(a, "{s}/spec.zig", .{dir});
        const rt_zig = try std.fmt.allocPrint(a, "{s}/rt.zig", .{dir});
        const graph_zig = try std.fmt.allocPrint(a, "{s}/graph.zig", .{dir});
        try cwd.writeFile(io, .{ .sub_path = spec_zig, .data = code });
        try cwd.writeFile(io, .{ .sub_path = rt_zig, .data = @embedFile("rt.zig") });
        try cwd.writeFile(io, .{ .sub_path = graph_zig, .data = @embedFile("graph.zig") });

        const emit_flag = try std.fmt.allocPrint(a, "-femit-bin={s}", .{bin});
        const bres = std.process.run(a, io, .{
            .argv = &.{ "zig", "build-exe", "-OReleaseFast", "-fstrip", mcpu_flag, "--global-cache-dir", global_cache, spec_zig, emit_flag },
        }) catch return null;
        if (bres.term != .exited or bres.term.exited != 0) return null;
    }

    const ms_str = try std.fmt.allocPrint(a, "{d}", .{opts.mutant_max_states});
    const to_str = try std.fmt.allocPrint(a, "{d:.2}", .{opts.mutant_timeout_s});
    const w_str = try std.fmt.allocPrint(a, "{d}", .{@max(opts.workers, 1)});
    var m_argv: std.ArrayList([]const u8) = .empty;
    try m_argv.appendSlice(a, &.{ bin, "-consts", consts_path, "-mutant-sweep", "-maxstates", ms_str, "-timeout", to_str, "-workers", w_str });
    if (opts.max_mem_bytes) |mm| try m_argv.appendSlice(a, &.{ "-maxmem", try std.fmt.allocPrint(a, "{d}", .{mm}) });
    const rres = std.process.run(a, io, .{
        .argv = m_argv.items,
    }) catch return null;
    if (rres.term != .exited or rres.term.exited != 0) return null;

    const results = try a.alloc(MutantResult, mutants.len);
    for (mutants, 0..) |m, i| {
        results[i] = .{ .spec = m, .bucket = .eval_error, .message = "missing mutant output" };
    }
    var lines = std.mem.splitScalar(u8, rres.stdout, '\n');
    while (lines.next()) |line| {
        const trimmed = std.mem.trim(u8, line, " \r\t");
        if (trimmed.len == 0 or trimmed[0] != '{') continue;
        const parsed = std.json.parseFromSlice(std.json.Value, a, trimmed, .{}) catch continue;
        if (parsed.value != .object) continue;
        const obj = parsed.value.object;
        const mid_v = obj.get("mutant") orelse continue;
        if (mid_v != .integer or mid_v.integer < 1 or mid_v.integer > @as(i64, @intCast(mutants.len))) continue;
        const idx: usize = @intCast(mid_v.integer - 1);
        const out_s = if (obj.get("outcome")) |ov| (if (ov == .string) ov.string else "eval-error") else "eval-error";
        var bucket: MutantBucket = if (std.mem.eql(u8, out_s, "killed"))
            .killed
        else if (std.mem.eql(u8, out_s, "survived"))
            .survived
        else if (std.mem.eql(u8, out_s, "bound-hit"))
            .bound_hit
        else
            .eval_error;
        const law = if (obj.get("law")) |lv| (if (lv == .string) lv.string else "") else "";
        const msg = if (obj.get("message")) |mv| (if (mv == .string) mv.string else "") else "";
        const dist: u64 = if (obj.get("distinct")) |dv| (if (dv == .integer and dv.integer >= 0) @intCast(dv.integer) else 0) else 0;
        if (bucket == .killed and has_non_typeok and std.mem.eql(u8, law, "TypeOK")) {
            bucket = .eval_error;
        }
        results[idx] = .{
            .spec = mutants[idx],
            .bucket = bucket,
            .law = law,
            .message = msg,
            .distinct = dist,
        };
    }
    return results;
}

// ------------------------------------------------------------------- Deterministic `tlz explain`

pub fn runExplain(
    a: std.mem.Allocator,
    io: std.Io,
    cs: *const T.CheckedSpec,
    pr: *prep.Prep,
    surface: *const L.SurfaceMap,
    lock_st: lock.VerifyStatus,
    json: bool,
) !u8 {
    const witnesses = try checkWitnesses(a, io, pr, surface, 50_000, null, null);

    // Build deterministic Mermaid diagram of actions & faults
    var mmd: std.ArrayList(u8) = .empty;
    try mmd.appendSlice(a, "flowchart TD\n  Init([Init])\n");
    for (cs.actions) |act| {
        if (act.is_fault) {
            try mmd.print(a, "  Init --> {s}{{\"{s} (fault)\"}}\n", .{ act.name, act.name });
        } else {
            try mmd.print(a, "  Init --> {s}[\"{s}\"]\n", .{ act.name, act.name });
        }
    }

    var outbuf: [16 * 1024]u8 = undefined;
    var outw = std.Io.File.stdout().writerStreaming(io, &outbuf);
    const w = &outw.interface;

    if (json) {
        try w.writeAll("{\"status\":\"ok\",\"spec\":");
        try rt.jsonStr(w, cs.name);
        if (cs.follows) |fl| {
            try w.writeAll(",\"follows\":");
            try rt.jsonStr(w, fl);
        }
        if (surface.profile_name) |pn| {
            try w.writeAll(",\"profile\":");
            try rt.jsonStr(w, pn);
        }
        try w.print(",\"locked\":{},\"lockOk\":{},\"variables\":[", .{ lock_st.locked, lock_st.ok });
        for (cs.vars, 0..) |v, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, v.name);
            try w.print(",\"kind\":\"{s}\",\"table\":{}}}", .{ @tagName(v.kind), v.is_table });
        }
        try w.writeAll("],\"laws\":[");
        for (cs.laws, 0..) |lw, i| {
            if (i > 0) try w.writeByte(',');
            var eb: std.ArrayList(u8) = .empty;
            try P.fmtExpr(a, &eb, lw.body);
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, lw.name);
            try w.print(",\"alwaysStep\":{},\"expr\":", .{lw.always_step});
            try rt.jsonStr(w, eb.items);
            try w.writeByte('}');
        }
        try w.writeAll("],\"witnesses\":[");
        for (witnesses, 0..) |wt, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, wt.name);
            try w.print(",\"status\":\"{s}\",\"steps\":{d}}}", .{
                switch (wt.status) {
                    .reachable => "reachable",
                    .unreachable_ => "unreachable",
                    .inconclusive => "inconclusive",
                },
                wt.steps,
            });
        }
        try w.writeAll("],\"mermaid\":");
        try rt.jsonStr(w, mmd.items);
        try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        try w.flush();
        return 0;
    }

    try w.print("Spec: {s}", .{cs.name});
    if (cs.follows) |fl| try w.print(" (follows {s})", .{fl});
    if (surface.profile_name) |pn| try w.print(" [profile: {s}]", .{pn});
    try w.print("\nLock: {s}\n\n", .{if (!lock_st.locked) "unlocked" else if (lock_st.ok) "LOCKED (verified)" else "TAMPERED!"});

    try w.writeAll("State variables:\n");
    for (cs.vars) |v| {
        var tb: std.ArrayList(u8) = .empty;
        try P.fmtType(a, &tb, v.ty);
        try w.print("  [{s}] {s} : {s}\n", .{ @tagName(v.kind), v.name, tb.items });
    }
    try w.writeAll("\nLaws:\n");
    for (cs.laws) |lw| {
        var eb: std.ArrayList(u8) = .empty;
        try P.fmtExpr(a, &eb, lw.body);
        try w.print("  - {s}{s}: {s}\n", .{ lw.name, if (lw.always_step) " (step)" else "", eb.items });
    }
    if (witnesses.len > 0) {
        try w.writeAll("\nWitnesses:\n");
        for (witnesses) |wt| {
            try w.print("  - {s}: {s}", .{
                wt.name,
                switch (wt.status) {
                    .reachable => "REACHABLE",
                    .unreachable_ => "UNREACHABLE (vacuous!)",
                    .inconclusive => "INCONCLUSIVE",
                },
            });
            if (wt.status == .reachable) try w.print(" ({d} state(s))", .{wt.steps});
            try w.writeByte('\n');
        }
    }
    try w.print("\nMermaid:\n```mermaid\n{s}```\n", .{mmd.items});
    try w.flush();
    return 0;
}

// ------------------------------------------------------------------- `tlz audit` runner

pub fn runAudit(
    a: std.mem.Allocator,
    io: std.Io,
    environ_map: *const std.process.Environ.Map,
    pr: *prep.Prep,
    surface: ?*const L.SurfaceMap,
    opts: AuditOpts,
) !u8 {
    const witnesses = try checkWitnesses(a, io, pr, surface, opts.max_states, opts.deadline_ns, opts.max_mem_bytes);
    const cov = try checkDeadActions(a, io, pr, surface, opts.max_states, opts.deadline_ns, opts.max_mem_bytes);

    var mut_results: []MutantResult = &.{};
    var mut_path: []const u8 = "skipped";
    if (opts.mutate) {
        const mr = try runMutate(a, io, environ_map, pr, opts);
        mut_results = mr.results;
        mut_path = mr.path;
    }

    var unreachable_w: usize = 0;
    for (witnesses) |wt| if (wt.status == .unreachable_) {
        unreachable_w += 1;
    };
    var killed: usize = 0;
    var survived: usize = 0;
    var eval_err: usize = 0;
    var bound_hit: usize = 0;
    for (mut_results) |mr| switch (mr.bucket) {
        .killed => killed += 1,
        .survived => survived += 1,
        .eval_error => eval_err += 1,
        .bound_hit => bound_hit += 1,
    };

    const failed = unreachable_w > 0 or cov.dead.len > 0 or survived > 0;
    const exit_code: u8 = if (failed) 15 else 0;

    var outbuf: [16 * 1024]u8 = undefined;
    var outw = std.Io.File.stdout().writerStreaming(io, &outbuf);
    const w = &outw.interface;

    if (opts.json) {
        try w.print("{{\"status\":\"{s}\",\"deadActions\":[", .{if (failed) "audit-failed" else "ok"});
        for (cov.dead, 0..) |dn, i| {
            if (i > 0) try w.writeByte(',');
            try rt.jsonStr(w, dn);
        }
        try w.writeAll("],\"witnesses\":[");
        for (witnesses, 0..) |wt, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, wt.name);
            try w.print(",\"status\":\"{s}\",\"steps\":{d}}}", .{
                switch (wt.status) {
                    .reachable => "reachable",
                    .unreachable_ => "unreachable",
                    .inconclusive => "inconclusive",
                },
                wt.steps,
            });
        }
        try w.writeAll("]");
        if (opts.mutate) {
            const denom = killed + survived;
            const score: f64 = if (denom > 0) @as(f64, @floatFromInt(killed)) * 100.0 / @as(f64, @floatFromInt(denom)) else 100.0;
            try w.print(",\"mutation\":{{\"path\":\"{s}\",\"total\":{d},\"killed\":{d},\"survived\":{d},\"evalError\":{d},\"boundHit\":{d},\"score\":{d:.1},\"mutants\":[", .{
                mut_path, mut_results.len, killed, survived, eval_err, bound_hit, score,
            });
            for (mut_results, 0..) |mr, i| {
                if (i > 0) try w.writeByte(',');
                try w.print("{{\"id\":{d},\"action\":", .{mr.spec.id});
                try rt.jsonStr(w, mr.spec.action);
                try w.writeAll(",\"kind\":");
                try rt.jsonStr(w, mr.spec.kind);
                try w.writeAll(",\"desc\":");
                try rt.jsonStr(w, mr.spec.desc);
                try w.print(",\"line\":{d},\"outcome\":\"{s}\"", .{ mr.spec.line, mr.bucket.text() });
                if (mr.law.len > 0) {
                    try w.writeAll(",\"law\":");
                    try rt.jsonStr(w, mr.law);
                }
                if (mr.message.len > 0) {
                    try w.writeAll(",\"message\":");
                    try rt.jsonStr(w, mr.message);
                }
                if (mr.escaped_trace) |et| {
                    try w.writeAll(",\"escapedTrace\":[");
                    for (et.trace, 0..) |st, si| {
                        if (si > 0) try w.writeByte(',');
                        try w.writeAll("{\"action\":");
                        if (si == 0 or et.actions[si].len == 0) {
                            try w.writeAll("null");
                        } else {
                            try rt.jsonStr(w, et.actions[si]);
                        }
                        var sb: std.Io.Writer.Allocating = .init(a);
                        for (st, 0..) |sv, vi| {
                            if (vi > 0) try sb.writer.writeAll(", ");
                            try sb.writer.print("{s} = ", .{pr.p.var_names[vi]});
                            try V.format(sv, pr.p.intern.names.items, &sb.writer);
                        }
                        try w.writeAll(",\"stateText\":");
                        try rt.jsonStr(w, sb.written());
                        try w.writeByte('}');
                    }
                    try w.writeByte(']');
                }
                try w.print(",\"distinct\":{d}}}", .{mr.distinct});
            }
            try w.writeAll("]}");
        }
        try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        try w.flush();
        return exit_code;
    }

    try w.print("Audit result: {s}\n", .{if (failed) "FAILED" else "OK"});
    if (cov.dead.len == 0) {
        try w.print("  Actions: {d}/{d} active\n", .{ cov.rows.len, cov.rows.len });
    } else {
        try w.print("  Dead actions ({d}):", .{cov.dead.len});
        for (cov.dead) |dn| try w.print(" {s}", .{dn});
        try w.writeByte('\n');
    }
    if (witnesses.len > 0) {
        try w.print("  Witnesses: {d}/{d} reachable\n", .{ witnesses.len - unreachable_w, witnesses.len });
        for (witnesses) |wt| if (wt.status == .unreachable_) {
            try w.print("    UNREACHABLE: {s}\n", .{wt.name});
        };
    }
    if (opts.mutate) {
        const denom = killed + survived;
        const score: f64 = if (denom > 0) @as(f64, @floatFromInt(killed)) * 100.0 / @as(f64, @floatFromInt(denom)) else 100.0;
        try w.print("  Mutation ({s}): {d}/{d} killed ({d:.1}%) [survived={d}, eval-error={d}, bound-hit={d}]\n", .{
            mut_path, killed, denom, score, survived, eval_err, bound_hit,
        });
        for (mut_results) |mr| if (mr.bucket == .survived) {
            try w.print("    SURVIVED #{d} ({s} line {d}): {s}\n", .{ mr.spec.id, mr.spec.action, mr.spec.line, mr.spec.desc });
            if (mr.escaped_trace) |et| {
                try w.print("      escaped trace ({d} state(s)):", .{et.trace.len});
                for (et.actions, 0..) |anm, ai| {
                    if (ai == 0) {
                        try w.writeAll(" <init>");
                    } else {
                        try w.print(" -> {s}", .{if (anm.len > 0) anm else "<step>"});
                    }
                }
                try w.writeByte('\n');
            }
        };
    }
    try w.flush();
    return exit_code;
}

// ------------------------------------------------------------------- Bounded BFS Helper (Escaped Traces & Redundant Guards)

const audit_fp_seed: u64 = 0x5eed_7a1a;
const audit_var_seed: u64 = 0x7a1a_5eed;

fn auditStateFp(vals: []const V.Value) u64 {
    var fp: u64 = audit_fp_seed;
    for (vals) |v| {
        fp = V.mix(fp, V.hash(audit_var_seed, v));
    }
    return check.normFp(fp);
}

const BfsEntry = struct {
    vals: []const V.Value,
    parent: ?usize,
    label: u32,
};

const BfsResult = struct {
    entries: []BfsEntry,
    fps: std.AutoHashMapUnmanaged(u64, void),
    complete: bool,
    escaped_idx: ?usize = null,
};

const BfsSink = struct {
    a: std.mem.Allocator,
    entries: *std.ArrayList(BfsEntry),
    fps: *std.AutoHashMapUnmanaged(u64, void),
    parent: ?usize,
    max_states: u64,
    compare_against: ?*const std.AutoHashMapUnmanaged(u64, void),
    escaped_idx: ?usize = null,
    capped: bool = false,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const self: *BfsSink = @ptrCast(@alignCast(ctx));
        if (self.escaped_idx != null or self.capped) return;
        const nv = c.next.len;
        const vals = try c.a.alloc(V.Value, nv);
        for (c.next, vals) |onv, *dv| dv.* = onv orelse return error.EvalFailed;

        // Respect CONSTRAINT / ACTION_CONSTRAINT so out-of-model states are never stored or reported as escaped.
        if (!c.init_mode) for (c.p.action_constraints) |an| {
            var ic = E.Ctx{ .p = c.p, .a = c.a, .cur = c.cur, .next = c.next, .level = c.level };
            if (!try ic.evalBool(an, null)) return;
        };
        for (c.p.constraints) |cn| {
            var ic = E.Ctx{ .p = c.p, .a = c.a, .cur = vals, .next = &.{}, .level = c.level };
            if (!try ic.evalBool(cn, null)) return;
        }

        const fp = auditStateFp(vals);
        if (self.fps.contains(fp)) return;
        if (self.entries.items.len >= self.max_states) {
            self.capped = true;
            return;
        }

        const kept = try self.a.alloc(V.Value, nv);
        for (vals, kept) |sv, *dv| dv.* = try V.copyTo(self.a, sv);

        const idx = self.entries.items.len;
        try self.entries.append(self.a, .{
            .vals = kept,
            .parent = self.parent,
            .label = if (c.init_mode) 0 else c.cov_label,
        });
        try self.fps.put(self.a, fp, {});

        if (self.compare_against) |base_fps| {
            if (!base_fps.contains(fp)) {
                self.escaped_idx = idx;
            }
        }
    }
};

fn runBoundedBfs(
    a: std.mem.Allocator,
    io: std.Io,
    p: *const E.Program,
    next_node: *ast.Node,
    max_states: u64,
    deadline_ns: ?i96,
    max_mem_bytes: ?u64,
    compare_against: ?*const std.AutoHashMapUnmanaged(u64, void),
) !BfsResult {
    var entries: std.ArrayList(BfsEntry) = .empty;
    var fps: std.AutoHashMapUnmanaged(u64, void) = .empty;
    const nv = p.m.variables.len;
    const root = E.coverageRoot(p);
    var scratch_arena = std.heap.ArenaAllocator.init(a);
    defer scratch_arena.deinit();

    const trail = try a.alloc(u32, nv + 1);
    const same = try a.alloc(bool, nv);

    var sink = BfsSink{
        .a = a,
        .entries = &entries,
        .fps = &fps,
        .parent = null,
        .max_states = max_states,
        .compare_against = compare_against,
    };

    // Initial states
    {
        _ = scratch_arena.reset(.retain_capacity);
        const sa = scratch_arena.allocator();
        const next_vals = try sa.alloc(?V.Value, nv);
        @memset(next_vals, null);
        var c = E.Ctx{ .p = p, .a = sa, .next = next_vals, .init_mode = true, .trail = trail, .same = same, .level = 1 };
        c.act(p.init, null, null, .{ .ctx = &sink, .emit = BfsSink.emit }) catch {};
    }

    var q: usize = 0;
    while (q < entries.items.len and sink.escaped_idx == null and !sink.capped) : (q += 1) {
        if (q & 63 == 0) {
            if (deadline_ns) |dl| {
                if (std.Io.Timestamp.now(io, .awake).nanoseconds >= dl) {
                    sink.capped = true;
                    break;
                }
            }
            if (max_mem_bytes) |mm| {
                if (rt.currentRssBytes() > mm) {
                    sink.capped = true;
                    break;
                }
            }
        }
        _ = scratch_arena.reset(.retain_capacity);
        const sa = scratch_arena.allocator();
        const next_vals = try sa.alloc(?V.Value, nv);
        @memset(next_vals, null);
        sink.parent = q;
        var c = E.Ctx{
            .p = p,
            .a = sa,
            .cur = entries.items[q].vals,
            .next = next_vals,
            .trail = trail,
            .same = same,
            .cov_on = true,
            .cov_root = root,
            .level = 2,
        };
        c.act(next_node, null, null, .{ .ctx = &sink, .emit = BfsSink.emit }) catch {};
    }

    return .{
        .entries = entries.items,
        .fps = fps,
        .complete = !sink.capped,
        .escaped_idx = sink.escaped_idx,
    };
}

fn reconstructEscapedTrace(
    a: std.mem.Allocator,
    p: *const E.Program,
    entries: []const BfsEntry,
    end_idx: usize,
) !EscapedTrace {
    var rev: std.ArrayList(usize) = .empty;
    var cur: ?usize = end_idx;
    while (cur) |idx| {
        try rev.append(a, idx);
        cur = entries[idx].parent;
    }
    const len = rev.items.len;
    const tr = try a.alloc([]const V.Value, len);
    const labs = try a.alloc(u32, len);
    const acts = try a.alloc([]const u8, len);
    for (0..len) |i| {
        const idx = rev.items[len - 1 - i];
        tr[i] = entries[idx].vals;
        labs[i] = if (i == 0) 0 else entries[idx].label;
        acts[i] = if (i == 0) "" else E.labelName(p, labs[i], a);
    }
    return .{ .trace = tr, .trace_labels = labs, .actions = acts };
}

/// For each surviving mutant, finds the shortest state path reachable in the
/// mutant that was NOT reachable in the baseline spec (capped by
/// `opts.escaped_trace_max_states`). Skips cleanly if baseline hits the cap.
fn attachEscapedTraces(
    a: std.mem.Allocator,
    io: std.Io,
    pr: *prep.Prep,
    results: []MutantResult,
    opts: AuditOpts,
) !void {
    var any_survived = false;
    for (results) |mr| if (mr.bucket == .survived) {
        any_survived = true;
        break;
    };
    if (!any_survived) return;

    const budget = @max(opts.escaped_trace_max_states, 1);
    const base_deadline = std.Io.Timestamp.now(io, .awake).nanoseconds + @as(i96, @intFromFloat(opts.mutant_timeout_s * 1e9));
    var base = try runBoundedBfs(a, io, &pr.p, pr.p.next, budget, base_deadline, opts.max_mem_bytes, null);
    defer base.fps.deinit(a);
    if (!base.complete) return;

    for (results) |*mr| {
        if (mr.bucket != .survived) continue;
        const m_deadline = std.Io.Timestamp.now(io, .awake).nanoseconds + @as(i96, @intFromFloat(opts.mutant_timeout_s * 1e9));
        var mb = try runBoundedBfs(a, io, &pr.p, mr.spec.node, budget, m_deadline, opts.max_mem_bytes, &base.fps);
        defer mb.fps.deinit(a);
        if (mb.escaped_idx) |eidx| {
            mr.escaped_trace = try reconstructEscapedTrace(a, &pr.p, mb.entries, eidx);
        }
    }
}

// ------------------------------------------------------------------- Dynamic BFS `redundant-guard` Pass

const GuardSite = struct {
    action: []const u8,
    node: *ast.Node,
    line: u32,
    total_evals: u64 = 0,
    false_count: u64 = 0,
    independent_blocks: u64 = 0,
};

const GuardNode = struct {
    action: []const u8,
    kind: Kind,

    const Kind = union(enum) {
        exists: struct {
            binds: []const ast.Bind,
            body: *GuardNode,
        },
        let_: struct {
            defs: []*ast.Def,
            body: *GuardNode,
        },
        group: struct {
            sites: []*GuardSite,
            tail: ?*GuardNode = null,
        },
    };
};

fn buildTablePresenceNode(a: std.mem.Allocator, a_node: *ast.Node, b_node: *ast.Node) !*ast.Node {
    const xs = try a.alloc(*ast.Node, 2);
    xs[0] = a_node;
    xs[1] = b_node;
    const conj = try a.create(ast.Node);
    conj.* = .{ .line = a_node.line, .data = .{ .conj = xs } };
    return conj;
}

fn isDomainInNode(n: *const ast.Node) bool {
    return n.data == .binop and n.data.binop.op == .in and
        n.data.binop.r.data == .unop and n.data.binop.r.data.unop.op == .domain;
}

fn isPresentDotNode(n: *const ast.Node) bool {
    return n.data == .dot and std.mem.eql(u8, n.data.dot.field, "__present");
}

fn buildGuardTree(
    a: std.mem.Allocator,
    pr: *const prep.Prep,
    action_name: []const u8,
    n: *ast.Node,
    all_sites: *std.ArrayList(*GuardSite),
    depth: u32,
) error{OutOfMemory}!?*GuardNode {
    if (depth > 16) return null;
    switch (n.data) {
        .exists => |q| {
            const sub = (try buildGuardTree(a, pr, action_name, q.body, all_sites, depth + 1)) orelse return null;
            const gn = try a.create(GuardNode);
            gn.* = .{ .action = action_name, .kind = .{ .exists = .{ .binds = q.binds, .body = sub } } };
            return gn;
        },
        .let => |l| {
            const sub = (try buildGuardTree(a, pr, action_name, l.body, all_sites, depth + 1)) orelse return null;
            const gn = try a.create(GuardNode);
            gn.* = .{ .action = action_name, .kind = .{ .let_ = .{ .defs = l.defs, .body = sub } } };
            return gn;
        },
        .ident => |id| {
            if (id.ref == .op and id.ref.op.params.len == 0) {
                return buildGuardTree(a, pr, action_name, id.ref.op.body, all_sites, depth + 1);
            }
            return null;
        },
        .conj => |xs| {
            if (matchTablePresence(n) != null) {
                const st = try a.create(GuardSite);
                st.* = .{ .action = action_name, .node = n, .line = n.line };
                try all_sites.append(a, st);
                const sites = try a.alloc(*GuardSite, 1);
                sites[0] = st;
                const gn = try a.create(GuardNode);
                gn.* = .{ .action = action_name, .kind = .{ .group = .{ .sites = sites, .tail = null } } };
                return gn;
            }
            var sites: std.ArrayList(*GuardSite) = .empty;
            var tail: ?*GuardNode = null;
            var i: usize = 0;
            while (i < xs.len) : (i += 1) {
                const x = xs[i];
                // Stop collecting guards at a trailing LET (e.g. `with orders[id] as o:`) so
                // inner guards are only evaluated once all outer preconditions hold!
                if (x.data == .let) {
                    if (tail == null) {
                        tail = try buildGuardTree(a, pr, action_name, x, all_sites, depth + 1);
                    }
                    continue;
                }
                // Combine flattened `k \in DOMAIN tbl` + `tbl[k].__present` into one atomic guard site.
                if (isDomainInNode(x) and i + 1 < xs.len and isPresentDotNode(xs[i + 1])) {
                    const combined = try buildTablePresenceNode(a, x, xs[i + 1]);
                    i += 1;
                    if (evalConstBool(pr, combined, 0) != null) continue;
                    const st = try a.create(GuardSite);
                    st.* = .{ .action = action_name, .node = combined, .line = x.line };
                    try all_sites.append(a, st);
                    try sites.append(a, st);
                    continue;
                }
                if (isInternalFieldAccess(x)) continue;
                if (hasPrime(x) or x.data == .boolean) continue;
                if (evalConstBool(pr, x, 0) != null) continue;
                // Skip non-boolean action branches (if/disj/exists) from the guard group.
                if (x.data == .if_ or x.data == .disj or x.data == .exists) continue;
                const st = try a.create(GuardSite);
                st.* = .{ .action = action_name, .node = x, .line = x.line };
                try all_sites.append(a, st);
                try sites.append(a, st);
            }
            if (sites.items.len == 0) return tail;
            const gn = try a.create(GuardNode);
            gn.* = .{ .action = action_name, .kind = .{ .group = .{ .sites = sites.items, .tail = tail } } };
            return gn;
        },
        else => {
            if (isInternalFieldAccess(n) or hasPrime(n) or n.data == .boolean) return null;
            if (evalConstBool(pr, n, 0) != null) return null;
            const st = try a.create(GuardSite);
            st.* = .{ .action = action_name, .node = n, .line = n.line };
            try all_sites.append(a, st);
            const sites = try a.alloc(*GuardSite, 1);
            sites[0] = st;
            const gn = try a.create(GuardNode);
            gn.* = .{ .action = action_name, .kind = .{ .group = .{ .sites = sites, .tail = null } } };
            return gn;
        },
    }
}

fn evalGuardBinds(
    c: *E.Ctx,
    binds: []const ast.Bind,
    bi: usize,
    env: E.Env,
    body: *GuardNode,
) anyerror!void {
    if (bi >= binds.len) {
        return evalGuardNode(c, body, env);
    }
    const b = binds[bi];
    const elems = c.evalSet(b.set, env) catch return;
    if (b.names.len == 1) {
        for (elems) |el| {
            var fr = E.Frame{ .b = .{ .val = el }, .next = env };
            try evalGuardBinds(c, binds, bi + 1, &fr, body);
        }
    } else if (b.names.len > 1) {
        // Multi-name bind `a, b \in S`: iterate cartesian product
        try evalGuardMultiBind(c, elems, b.names.len, binds, bi + 1, env, body);
    } else {
        try evalGuardBinds(c, binds, bi + 1, env, body);
    }
}

fn evalGuardMultiBind(
    c: *E.Ctx,
    elems: []const V.Value,
    remaining: usize,
    binds: []const ast.Bind,
    next_bi: usize,
    env: E.Env,
    body: *GuardNode,
) anyerror!void {
    if (remaining == 0) {
        return evalGuardBinds(c, binds, next_bi, env, body);
    }
    for (elems) |el| {
        var fr = E.Frame{ .b = .{ .val = el }, .next = env };
        try evalGuardMultiBind(c, elems, remaining - 1, binds, next_bi, &fr, body);
    }
}

fn evalGuardNode(c: *E.Ctx, gn: *GuardNode, env: E.Env) anyerror!void {
    switch (gn.kind) {
        .exists => |ex| try evalGuardBinds(c, ex.binds, 0, env, ex.body),
        .let_ => |l| {
            const sub_env = c.letEnv(l.defs, env) catch return;
            try evalGuardNode(c, l.body, sub_env);
        },
        .group => |gr| {
            var false_cnt: usize = 0;
            var err_cnt: usize = 0;
            var last_false: ?*GuardSite = null;
            for (gr.sites) |st| {
                const ok = c.evalBool(st.node, env) catch {
                    err_cnt += 1;
                    continue;
                };
                st.total_evals += 1;
                if (!ok) {
                    st.false_count += 1;
                    false_cnt += 1;
                    last_false = st;
                }
            }
            if (false_cnt == 0 and err_cnt == 0) {
                if (gr.tail) |tail| try evalGuardNode(c, tail, env);
            } else if (false_cnt == 1 and err_cnt == 0) {
                last_false.?.independent_blocks += 1;
            }
        },
    }
}

/// Runs a bounded BFS over reachable states and tracks, for every action's
/// guard conjuncts, whether each conjunct ever *independently* blocked a
/// transition (was `false` while all sibling guard conjuncts were `true`).
/// Reports any conjunct that never independently blocked under the active profile.
pub fn findRedundantGuards(
    a: std.mem.Allocator,
    io: std.Io,
    pr: *prep.Prep,
    surface: ?*const L.SurfaceMap,
    opts: AuditOpts,
) ![]RedundantGuardReport {
    const expanded = try expandNextTop(a, pr.p.next, 0);
    const orig_disj: []const *ast.Node = if (pr.p.next.data == .ident and pr.p.next.data.ident.ref == .op and pr.p.next.data.ident.ref.op.body.data == .disj)
        pr.p.next.data.ident.ref.op.body.data.disj
    else if (pr.p.next.data == .disj)
        pr.p.next.data.disj
    else
        &.{};

    var trees: std.ArrayList(*GuardNode) = .empty;
    var all_sites: std.ArrayList(*GuardSite) = .empty;

    if (expanded.data == .disj) {
        for (expanded.data.disj, 0..) |branch, bi| {
            const aname = if (bi < orig_disj.len) branchName(orig_disj[bi]) else branchName(branch);
            if (std.mem.startsWith(u8, aname, "__tlz_")) continue;
            if (try buildGuardTree(a, pr, aname, branch, &all_sites, 0)) |gn| {
                try trees.append(a, gn);
            }
        }
    } else {
        const orig_root = if (pr.p.next.data == .ident and pr.p.next.data.ident.ref == .op)
            pr.p.next.data.ident.ref.op.body
        else
            pr.p.next;
        const aname = branchName(orig_root);
        if (!std.mem.startsWith(u8, aname, "__tlz_")) {
            if (try buildGuardTree(a, pr, aname, expanded, &all_sites, 0)) |gn| {
                try trees.append(a, gn);
            }
        }
    }

    if (all_sites.items.len == 0) return &.{};

    const max_states = opts.max_states orelse 50_000;
    var bfs = try runBoundedBfs(a, io, &pr.p, pr.p.next, max_states, opts.deadline_ns, opts.max_mem_bytes, null);
    defer bfs.fps.deinit(a);

    var eval_arena = std.heap.ArenaAllocator.init(a);
    defer eval_arena.deinit();
    for (bfs.entries) |entry| {
        _ = eval_arena.reset(.retain_capacity);
        var c = E.Ctx{
            .p = &pr.p,
            .a = eval_arena.allocator(),
            .cur = entry.vals,
            .next = &.{},
            .level = 2,
        };
        for (trees.items) |gn| {
            try evalGuardNode(&c, gn, null);
        }
    }

    const prof_opt: ?[]const u8 = if (surface) |sm| sm.profile_name else null;
    const prof_label = prof_opt orelse "default";

    var out: std.ArrayList(RedundantGuardReport) = .empty;
    for (all_sites.items) |st| {
        if (st.independent_blocks > 0) continue;
        const expr_s = try shortExprStr(a, st.node);
        const mapped_line = if (surface) |sm| (sm.actionLine(st.action) orelse st.line) else st.line;
        try out.append(a, .{
            .action = st.action,
            .expr = expr_s,
            .line = mapped_line,
            .profile = prof_opt,
            .label = try std.fmt.allocPrint(a, "never independently blocked under profile '{s}'", .{prof_label}),
            .total_evals = st.total_evals,
            .false_count = st.false_count,
            .independent_blocks = st.independent_blocks,
        });
    }
    return out.items;
}

test "findRedundantGuards detects static and dynamic redundant guard conjuncts" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;

    const src =
        \\spec RedGuard:
        \\  const Max = 4
        \\  state:
        \\    x : 0..Max = 0
        \\  on inc:
        \\    when x >= 0 and x <= 3 and x < 2
        \\    x += 1
        \\  law bounded: x <= Max
        \\  check small: Max = 4
        \\
    ;
    var pd = P.Diag{};
    const sf = try P.parse(a, src, &pd);
    var td = T.Diag{};
    const cs = try T.check(a, &sf, "RedGuard.tlz", null, null, &td);
    var ld = L.Diag{};
    const low = try L.lower(a, &cs, "small", &ld);

    var pr: prep.Prep = undefined;
    const rep = format.Rep{ .a = a, .io = io, .json = false };
    const code = try prep.prepareBuffers(a, io, .{ .workers = 1, .no_deadlock = true }, rep, "RedGuard.tlz", "<mem>.cfg", low.tla_src, low.cfg_src, &pr);
    try std.testing.expectEqual(@as(u8, 0), code);
    pr.surface = low.surface;
    defer pr.deinit();

    const reports = try findRedundantGuards(a, io, &pr, &low.surface, .{});
    // `x >= 0` and `x <= 3` never independently block; `x < 2` DOES block at x == 2!
    try std.testing.expectEqual(@as(usize, 2), reports.len);
    var saw_ge0 = false;
    var saw_le3 = false;
    var saw_lt2 = false;
    for (reports) |r| {
        try std.testing.expectEqualStrings("inc", r.action);
        try std.testing.expectEqualStrings("never independently blocked under profile 'small'", r.label);
        if (std.mem.indexOf(u8, r.expr, ">= 0") != null) saw_ge0 = true;
        if (std.mem.indexOf(u8, r.expr, "<= 3") != null) saw_le3 = true;
        if (std.mem.indexOf(u8, r.expr, "< 2") != null) saw_lt2 = true;
    }
    try std.testing.expect(saw_ge0);
    try std.testing.expect(saw_le3);
    try std.testing.expect(!saw_lt2);
}

test "runMutate attaches minimal escaped trace to surviving mutants" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;

    const src =
        \\spec EscTrace:
        \\  state:
        \\    x : 0..5 = 0
        \\  on inc:
        \\    when x < 2
        \\    x += 1
        \\  law weak_bound: x <= 5
        \\
    ;
    var pd = P.Diag{};
    const sf = try P.parse(a, src, &pd);
    var td = T.Diag{};
    const cs = try T.check(a, &sf, "EscTrace.tlz", null, null, &td);
    var ld = L.Diag{};
    const low = try L.lower(a, &cs, null, &ld);

    var pr: prep.Prep = undefined;
    const rep = format.Rep{ .a = a, .io = io, .json = false };
    const code = try prep.prepareBuffers(a, io, .{ .workers = 1, .no_deadlock = true }, rep, "EscTrace.tlz", "<mem>.cfg", low.tla_src, low.cfg_src, &pr);
    try std.testing.expectEqual(@as(u8, 0), code);
    pr.surface = low.surface;
    defer pr.deinit();

    var env_map = std.process.Environ.Map.init(a);
    const mr = try runMutate(a, io, &env_map, &pr, .{
        .mutate = true,
        .interp_only = true,
        .include_escaped_trace = true,
    });

    var found_escaped = false;
    for (mr.results) |res| {
        if (res.bucket == .survived and res.escaped_trace != null) {
            const et = res.escaped_trace.?;
            try std.testing.expect(et.trace.len >= 2);
            try std.testing.expectEqual(et.trace.len, et.actions.len);
            // Shortest escaped state for `drop guard: x < 2` is x = 3 (after 3 inc steps: 0->1->2->3).
            const last_val = et.trace[et.trace.len - 1][0];
            if (last_val == .int and last_val.int == 3) {
                found_escaped = true;
            }
        }
    }
    try std.testing.expect(found_escaped);
}
