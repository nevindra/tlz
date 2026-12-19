//! Single-pass PR-ready Markdown review summary (`tlz check --summary-md [FILE|-]`).
//!
//! Renders a concise 2-minute human review report from an already-completed
//! check/audit run with ZERO second BFS pass. Always leads with an explicit
//! bounded-scope warning banner listing active profile constants.

const std = @import("std");
const P = @import("tlz_parse.zig");
const T = @import("tlz_type.zig");

pub const LockState = enum {
    locked,
    unlocked,
    tampered,

    pub fn badge(s: LockState) []const u8 {
        return switch (s) {
            .locked => "LOCKED ✅",
            .unlocked => "UNLOCKED ⚠️",
            .tampered => "TAMPERED ❌",
        };
    }
};

pub const ScopeConst = struct {
    name: []const u8,
    value: []const u8,
};

pub const LawRow = struct {
    name: []const u8,
    kind: []const u8 = "safety",
    passed: bool = true,
    note: ?[]const u8 = null,
};

pub const WitnessStatus = enum {
    reachable,
    unreachable_,
    inconclusive,
};

pub const WitnessRow = struct {
    name: []const u8,
    status: WitnessStatus,
    steps: usize = 0,
};

pub const ActionRow = struct {
    name: []const u8,
    is_fault: bool = false,
    generated: u64 = 0,
    distinct: u64 = 0,
};

pub const Summary = struct {
    spec_name: []const u8,
    follows: ?[]const u8 = null,
    profile_name: ?[]const u8 = null,
    scope_consts: []const ScopeConst = &.{},
    lock_state: LockState = .unlocked,
    lock_path: ?[]const u8 = null,
    lock_reason: ?[]const u8 = null,
    verdict: []const u8 = "ok",
    incomplete_reason: ?[]const u8 = null,
    deadlock_check: bool = true,
    generated: u64 = 0,
    distinct: u64 = 0,
    depth: u64 = 0,
    elapsed_s: f64 = 0,
    engine: []const u8 = "vm",
    laws: []const LawRow = &.{},
    witnesses: []const WitnessRow = &.{},
    actions: []const ActionRow = &.{},
    /// Actions with `0 < generated <= low_coverage_threshold` are flagged as low coverage.
    low_coverage_threshold: u64 = 2,
};

/// Extracts active profile constants (and actor-set counts) from a type-checked
/// `.tlz` spec so the bounded-scope banner lists exact finite bounds.
pub fn collectProfileConsts(a: std.mem.Allocator, cs: *const T.CheckedSpec, profile_name: ?[]const u8) ![]ScopeConst {
    var out: std.ArrayList(ScopeConst) = .empty;
    var overrides: std.StringHashMapUnmanaged(*const P.Expr) = .empty;

    if (profile_name) |pn| {
        for (cs.checks) |ck| {
            if (std.mem.eql(u8, ck.name, pn)) {
                for (ck.assigns) |asg| try overrides.put(a, asg.name, asg.val);
                break;
            }
        }
    } else if (cs.checks.len > 0) {
        for (cs.checks[0].assigns) |asg| try overrides.put(a, asg.name, asg.val);
    }

    for (cs.consts) |c| {
        const expr = overrides.get(c.name) orelse c.val orelse continue;
        var eb: std.ArrayList(u8) = .empty;
        try P.fmtExpr(a, &eb, expr);
        const val = if (expr.data == .set_lit)
            try std.fmt.allocPrint(a, "{s} ({d})", .{ eb.items, expr.data.set_lit.len })
        else
            eb.items;
        try out.append(a, .{ .name = c.name, .value = val });
    }
    for (cs.symmetrics) |sym| {
        if (overrides.get(sym.name)) |expr| {
            var eb: std.ArrayList(u8) = .empty;
            try P.fmtExpr(a, &eb, expr);
            const val = if (expr.data == .set_lit)
                try std.fmt.allocPrint(a, "{s} ({d} actors, symmetric)", .{ eb.items, expr.data.set_lit.len })
            else
                eb.items;
            try out.append(a, .{ .name = sym.name, .value = val });
        }
    }
    return out.items;
}

/// Renders a crisp Markdown cell value escaping pipe characters and newlines.
fn writeMdCell(w: *std.Io.Writer, s: []const u8) !void {
    for (s) |ch| switch (ch) {
        '|' => try w.writeAll("\\|"),
        '\n', '\r' => try w.writeByte(' '),
        else => try w.writeByte(ch),
    };
}

/// Sanitizes a Mermaid node ID to ASCII identifier characters.
fn writeMermaidId(w: *std.Io.Writer, name: []const u8) !void {
    if (name.len == 0) {
        try w.writeAll("node_");
        return;
    }
    for (name) |ch| {
        if (std.ascii.isAlphanumeric(ch) or ch == '_') {
            try w.writeByte(ch);
        } else {
            try w.writeByte('_');
        }
    }
}

/// Writes the single-pass PR-ready Markdown summary to `w`.
pub fn render(a: std.mem.Allocator, w: *std.Io.Writer, s: Summary) !void {
    _ = a;

    // 1. Explicit Bounded-Scope Warning Banner (always at the top!)
    try w.writeAll("> [!WARNING]\n");
    try w.writeAll("> **Finite bounded check — unbounded values/overflow outside these bounds are not proven.**\n");
    if (s.profile_name) |pn| {
        try w.print("> Profile: `{s}`", .{pn});
        if (s.scope_consts.len > 0) try w.writeAll(" · ");
    } else if (s.scope_consts.len > 0) {
        try w.writeAll("> Active bounds: ");
    }
    for (s.scope_consts, 0..) |sc, i| {
        if (i > 0) try w.writeAll(", ");
        try w.print("`{s} = {s}`", .{ sc.name, sc.value });
    }
    if (s.profile_name != null or s.scope_consts.len > 0) try w.writeByte('\n');
    if (s.incomplete_reason) |r| {
        try w.print("> **Incomplete exploration:** stopped early (`{s}`). Results are NOT a full proof even inside these bounds.\n", .{r});
    }
    if (!s.deadlock_check) {
        try w.writeAll("> **Deadlock checking was disabled** for this run.\n");
    }
    try w.writeByte('\n');

    // 2. Title & Lock Integrity Status
    try w.print("# `tlz` Verification Summary: `{s}`", .{s.spec_name});
    if (s.follows) |fl| try w.print(" (follows `{s}`)", .{fl});
    try w.writeAll("\n\n");

    try w.print("- **Lock Integrity:** {s}", .{s.lock_state.badge()});
    if (s.lock_path) |lp| try w.print(" (`{s}`)", .{lp});
    if (s.lock_reason) |lr| try w.print(" — {s}", .{lr});
    try w.writeByte('\n');

    try w.print("- **Verdict:** `{s}` · **Engine:** `{s}` · **States:** {d} distinct / {d} generated · **Depth:** {d} · **Elapsed:** {d:.3}s\n\n", .{
        s.verdict, s.engine, s.distinct, s.generated, s.depth, s.elapsed_s,
    });

    // 3. Laws Table
    var laws_passed: usize = 0;
    for (s.laws) |lw| if (lw.passed) {
        laws_passed += 1;
    };
    try w.print("## Laws ({d}/{d} passed)\n\n", .{ laws_passed, s.laws.len });
    if (s.laws.len == 0) {
        try w.writeAll("_No laws declared._\n\n");
    } else {
        try w.writeAll("| Law | Kind | Status | Note |\n");
        try w.writeAll("| --- | --- | --- | --- |\n");
        for (s.laws) |lw| {
            try w.writeAll("| `");
            try writeMdCell(w, lw.name);
            try w.writeAll("` | ");
            try writeMdCell(w, lw.kind);
            try w.print(" | {s} | ", .{if (lw.passed) "PASS ✅" else "FAIL ❌"});
            if (lw.note) |nt| try writeMdCell(w, nt) else try w.writeByte('-');
            try w.writeAll(" |\n");
        }
        try w.writeByte('\n');
    }

    // 4. Witnesses Table
    if (s.witnesses.len > 0) {
        var reached: usize = 0;
        for (s.witnesses) |wt| if (wt.status == .reachable) {
            reached += 1;
        };
        try w.print("## Witnesses ({d}/{d} reachable)\n\n", .{ reached, s.witnesses.len });
        try w.writeAll("| Witness | Status | Shortest Path |\n");
        try w.writeAll("| --- | --- | --- |\n");
        for (s.witnesses) |wt| {
            try w.writeAll("| `");
            try writeMdCell(w, wt.name);
            try w.print("` | {s} | ", .{switch (wt.status) {
                .reachable => "REACHABLE ✅",
                .unreachable_ => "UNREACHABLE ❌",
                .inconclusive => "INCONCLUSIVE ⚠️",
            }});
            if (wt.status == .reachable) {
                try w.print("{d} step(s)", .{wt.steps});
            } else {
                try w.writeByte('-');
            }
            try w.writeAll(" |\n");
        }
        try w.writeByte('\n');
    }

    // 5. Action Coverage / Dead Actions / Low-Coverage Warnings
    if (s.actions.len > 0) {
        var dead_count: usize = 0;
        var low_count: usize = 0;
        for (s.actions) |act| {
            if (act.generated == 0) {
                dead_count += 1;
            } else if (act.generated <= s.low_coverage_threshold) {
                low_count += 1;
            }
        }
        try w.print("## Action Coverage ({d}/{d} active", .{ s.actions.len - dead_count, s.actions.len });
        if (dead_count > 0) try w.print(", {d} dead", .{dead_count});
        if (low_count > 0) try w.print(", {d} low-coverage", .{low_count});
        try w.writeAll(")\n\n");

        if (dead_count > 0) {
            try w.writeAll("> [!CAUTION]\n> **Dead actions (0 transitions generated):** ");
            var first = true;
            for (s.actions) |act| if (act.generated == 0) {
                if (!first) try w.writeAll(", ");
                first = false;
                try w.print("`{s}`", .{act.name});
            };
            try w.writeAll("\n\n");
        }
        if (low_count > 0) {
            try w.print("> [!NOTE]\n> **Low-coverage actions (<= {d} generated):** ", .{s.low_coverage_threshold});
            var first = true;
            for (s.actions) |act| if (act.generated > 0 and act.generated <= s.low_coverage_threshold) {
                if (!first) try w.writeAll(", ");
                first = false;
                try w.print("`{s}` ({d})", .{ act.name, act.generated });
            };
            try w.writeAll("\n\n");
        }

        try w.writeAll("| Action | Kind | Generated | Distinct | Status |\n");
        try w.writeAll("| --- | --- | ---: | ---: | --- |\n");
        for (s.actions) |act| {
            const st = if (act.generated == 0)
                "DEAD ❌"
            else if (act.generated <= s.low_coverage_threshold)
                "LOW ⚠️"
            else
                "ACTIVE ✅";
            try w.writeAll("| `");
            try writeMdCell(w, act.name);
            try w.print("` | {s} | {d} | {d} | {s} |\n", .{
                if (act.is_fault) "fault" else "action",
                act.generated,
                act.distinct,
                st,
            });
        }
        try w.writeByte('\n');

        // 6. Mermaid Action Graph
        try w.writeAll("## Action Graph\n\n```mermaid\nflowchart TD\n  Init([Init])\n");
        for (s.actions) |act| {
            try w.writeAll("  Init --> ");
            try writeMermaidId(w, act.name);
            if (act.generated == 0) {
                try w.print("{{\"{s} (dead)\"}}\n", .{act.name});
            } else if (act.is_fault) {
                try w.print("{{\"{s} (fault: {d})\"}}\n", .{ act.name, act.generated });
            } else {
                try w.print("[\"{s} ({d})\"]\n", .{ act.name, act.generated });
            }
        }
        try w.writeAll("```\n");
    }
}

/// Allocates and returns the rendered Markdown summary string.
pub fn renderAlloc(a: std.mem.Allocator, s: Summary) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    errdefer out.deinit();
    try render(a, &out.writer, s);
    return out.written();
}

// ------------------------------------------------------------------- Unit tests

test "render summary markdown includes bounded scope banner, lock, tables, and mermaid" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const md = try renderAlloc(a, .{
        .spec_name = "Escrow",
        .follows = "EscrowLaws",
        .profile_name = "small",
        .scope_consts = &.{
            .{ .name = "InitCash", .value = "20" },
            .{ .name = "MaxOrd", .value = "2" },
            .{ .name = "Buyer", .value = "{:b1, :b2} (2 actors, symmetric)" },
        },
        .lock_state = .locked,
        .lock_path = "specs/.tlz.lock",
        .verdict = "ok",
        .generated = 2113,
        .distinct = 1089,
        .depth = 7,
        .elapsed_s = 0.006,
        .engine = "vm",
        .laws = &.{
            .{ .name = "money_conservation", .kind = "safety", .passed = true },
            .{ .name = "no_over_refund", .kind = "safety", .passed = true },
        },
        .witnesses = &.{
            .{ .name = "can_settle", .status = .reachable, .steps = 4 },
        },
        .actions = &.{
            .{ .name = "pay", .generated = 100, .distinct = 80 },
            .{ .name = "refund", .generated = 2, .distinct = 2 },
            .{ .name = "timeout", .is_fault = true, .generated = 0, .distinct = 0 },
        },
    });

    try std.testing.expect(std.mem.indexOf(u8, md, "> [!WARNING]") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "Finite bounded check") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "`InitCash = 20`") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "LOCKED ✅") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "Laws (2/2 passed)") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "Witnesses (1/1 reachable)") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "4 step(s)") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "DEAD ❌") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "LOW ⚠️") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "```mermaid") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "timeout (dead)") != null);
}

test "render incomplete and tampered banners" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const md = try renderAlloc(a, .{
        .spec_name = "Draft",
        .lock_state = .tampered,
        .lock_reason = "law 'no_oversell' modified",
        .verdict = "incomplete",
        .incomplete_reason = "maxstates",
        .deadlock_check = false,
    });
    try std.testing.expect(std.mem.indexOf(u8, md, "TAMPERED ❌") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "NOT a full proof") != null);
    try std.testing.expect(std.mem.indexOf(u8, md, "Deadlock checking was disabled") != null);
}
