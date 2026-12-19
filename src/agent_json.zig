//! CLI-first `-json=agent` Schema-3 formatter & causal trace slicer
//! (RFC-0002 Section 4 & Phase 2).
//!
//! Optimized for coding-agent token efficiency and 1-turn actionable verdicts:
//! - Boolean/counted `GateChecklist` (deliberately NO scalar `progressScore` float).
//! - Causal COI-sliced initial state + delta-only transitions (`diff: {var: [before, after]}`).
//! - Sub-expression `evalBreakdown` on failing invariants.
//! - Contextual 2–3 line `.tlz` `grammarHint` + optional `suggestedPatch`.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const conform = @import("conform.zig");
const rt = @import("rt.zig");

pub const agent_schema: u32 = 3;

pub const LockState = enum {
    ok,
    tampered,
    unlocked,

    pub fn text(s: LockState) []const u8 {
        return switch (s) {
            .ok => "ok",
            .tampered => "tampered",
            .unlocked => "unlocked",
        };
    }
};

/// Crisp boolean/counted CI gate checklist (no scalar `progressScore` float).
pub const GateChecklist = struct {
    lock: LockState = .unlocked,
    laws_passed: usize = 0,
    laws_total: usize = 0,
    witnesses_reached: usize = 0,
    witnesses_total: usize = 0,
    dead_actions: usize = 0,
    surviving_mutants: usize = 0,
    redundant_guards: usize = 0,

    pub fn allPassed(g: GateChecklist) bool {
        return g.lock != .tampered and
            g.laws_passed == g.laws_total and
            g.witnesses_reached == g.witnesses_total and
            g.dead_actions == 0 and
            g.surviving_mutants == 0;
    }

    pub fn writeJson(g: GateChecklist, w: *std.Io.Writer) !void {
        try w.print("{{\"lock\":\"{s}\",\"laws\":\"{d}/{d}\",\"witnesses\":\"{d}/{d}\",\"dead_actions\":{d},\"surviving_mutants\":{d},\"redundant_guards\":{d}}}", .{
            g.lock.text(),
            g.laws_passed,
            g.laws_total,
            g.witnesses_reached,
            g.witnesses_total,
            g.dead_actions,
            g.surviving_mutants,
            g.redundant_guards,
        });
    }
};

/// One normalized state step for causal trace slicing.
pub const Step = struct {
    action: ?[]const u8 = null,
    state: []const V.Value,
};

/// Converts raw `check.Result` trace slices and label IDs into `[]Step`.
pub fn fromCheckTrace(
    a: std.mem.Allocator,
    p: *const E.Program,
    tr: []const []const V.Value,
    labels: ?[]const u32,
) ![]Step {
    const out = try a.alloc(Step, tr.len);
    for (tr, 0..) |st, i| {
        const act: ?[]const u8 = if (i == 0)
            null
        else if (labels) |ls|
            (if (i < ls.len) E.stepName(p, ls[i], a) else "<step>")
        else
            "<step>";
        out[i] = .{ .action = act, .state = st };
    }
    return out;
}

// ------------------------------------------------------------------- Table-aware JSON value helper

fn writeTableJson(names: []const []const u8, w: *std.Io.Writer, v: V.Value) !void {
    if (v != .func and v != .seq) return conform.writeValueJson(names, w, v);
    try w.writeByte('{');
    var first = true;
    if (v == .seq) {
        for (v.seq, 1..) |fv, idx| {
            if (fv != .func) continue;
            var present = false;
            var payload: ?V.Value = null;
            for (fv.func.keys, fv.func.vals) |sk, sv| {
                if (sk == .str and sk.str < names.len) {
                    if (std.mem.eql(u8, names[sk.str], "__present") and sv == .boolean) present = sv.boolean;
                    if (std.mem.eql(u8, names[sk.str], "__val")) payload = sv;
                }
            }
            if (!present) continue;
            if (!first) try w.writeByte(',');
            first = false;
            try w.print("\"{d}\":", .{idx});
            try conform.writeValueJson(names, w, payload orelse fv);
        }
        try w.writeByte('}');
        return;
    }
    for (v.func.keys, v.func.vals) |fk, fv| {
        if (fv != .func) continue;
        var present = false;
        var payload: ?V.Value = null;
        for (fv.func.keys, fv.func.vals) |sk, sv| {
            if (sk == .str and sk.str < names.len) {
                if (std.mem.eql(u8, names[sk.str], "__present") and sv == .boolean) present = sv.boolean;
                if (std.mem.eql(u8, names[sk.str], "__val")) payload = sv;
            }
        }
        if (!present) continue;
        if (!first) try w.writeByte(',');
        first = false;
        switch (fk) {
            .int => |x| try w.print("\"{d}\":", .{x}),
            .str => |id| {
                try rt.jsonStr(w, names[id]);
                try w.writeByte(':');
            },
            .model => |id| {
                try rt.jsonStr(w, names[id]);
                try w.writeByte(':');
            },
            else => try w.writeAll("\"?\":"),
        }
        try conform.writeValueJson(names, w, payload orelse fv);
    }
    try w.writeByte('}');
}

fn writeVarValJson(p: *const E.Program, w: *std.Io.Writer, var_idx: usize, v: V.Value) !void {
    if (var_idx < p.table_vars.len and p.table_vars[var_idx]) {
        try writeTableJson(p.intern.names.items, w, v);
    } else {
        try conform.writeValueJson(p.intern.names.items, w, v);
    }
}

// ------------------------------------------------------------------- Causal COI Slicing

fn markNodeVars(
    n: *const ast.Node,
    used: []bool,
    seen_defs: *std.AutoHashMapUnmanaged(*const ast.Def, void),
    a: std.mem.Allocator,
    depth: u32,
) void {
    if (depth > 32) return;
    switch (n.data) {
        .ident => |id| switch (id.ref) {
            .variable => |vi| if (vi < used.len) {
                used[vi] = true;
            },
            .op => |def| {
                if (!seen_defs.contains(def)) {
                    seen_defs.put(a, def, {}) catch return;
                    markNodeVars(def.body, used, seen_defs, a, depth + 1);
                }
            },
            else => {},
        },
        .app => |ap| {
            for (ap.args) |arg| markNodeVars(arg, used, seen_defs, a, depth + 1);
            if (ap.ref == .op) {
                if (!seen_defs.contains(ap.ref.op)) {
                    seen_defs.put(a, ap.ref.op, {}) catch return;
                    markNodeVars(ap.ref.op.body, used, seen_defs, a, depth + 1);
                }
            }
        },
        .prime => |e| markNodeVars(e, used, seen_defs, a, depth + 1),
        .unop => |u| markNodeVars(u.e, used, seen_defs, a, depth + 1),
        .binop => |b| {
            markNodeVars(b.l, used, seen_defs, a, depth + 1);
            markNodeVars(b.r, used, seen_defs, a, depth + 1);
        },
        .conj, .disj, .set_enum, .product, .tuple => |xs| {
            for (xs) |x| markNodeVars(x, used, seen_defs, a, depth + 1);
        },
        .if_ => |x| {
            markNodeVars(x.c, used, seen_defs, a, depth + 1);
            markNodeVars(x.t, used, seen_defs, a, depth + 1);
            markNodeVars(x.e, used, seen_defs, a, depth + 1);
        },
        .case_ => |cs| {
            for (cs.arms) |arm| {
                markNodeVars(arm.cond, used, seen_defs, a, depth + 1);
                markNodeVars(arm.val, used, seen_defs, a, depth + 1);
            }
            if (cs.other) |o| markNodeVars(o, used, seen_defs, a, depth + 1);
        },
        .let => |l| {
            for (l.defs) |d| markNodeVars(d.body, used, seen_defs, a, depth + 1);
            markNodeVars(l.body, used, seen_defs, a, depth + 1);
        },
        .exists, .forall => |q| {
            for (q.binds) |b| markNodeVars(b.set, used, seen_defs, a, depth + 1);
            markNodeVars(q.body, used, seen_defs, a, depth + 1);
        },
        .choose => |ch| {
            markNodeVars(ch.set, used, seen_defs, a, depth + 1);
            markNodeVars(ch.body, used, seen_defs, a, depth + 1);
        },
        .set_filter => |sf| {
            markNodeVars(sf.set, used, seen_defs, a, depth + 1);
            markNodeVars(sf.pred, used, seen_defs, a, depth + 1);
        },
        .set_map => |sm| {
            markNodeVars(sm.e, used, seen_defs, a, depth + 1);
            for (sm.binds) |b| markNodeVars(b.set, used, seen_defs, a, depth + 1);
        },
        .record, .record_set => |fs| {
            for (fs) |f| markNodeVars(f.e, used, seen_defs, a, depth + 1);
        },
        .func => |fn_| {
            for (fn_.binds) |b| markNodeVars(b.set, used, seen_defs, a, depth + 1);
            markNodeVars(fn_.body, used, seen_defs, a, depth + 1);
        },
        .func_set => |fs| {
            markNodeVars(fs.dom, used, seen_defs, a, depth + 1);
            markNodeVars(fs.rng, used, seen_defs, a, depth + 1);
        },
        .apply => |ap| {
            markNodeVars(ap.f, used, seen_defs, a, depth + 1);
            for (ap.args) |arg| markNodeVars(arg, used, seen_defs, a, depth + 1);
        },
        .dot => |d| markNodeVars(d.e, used, seen_defs, a, depth + 1),
        .except => |ex| {
            markNodeVars(ex.f, used, seen_defs, a, depth + 1);
            for (ex.updates) |u| {
                for (u.path) |pe| switch (pe) {
                    .index => |ixs| for (ixs) |ix| markNodeVars(ix, used, seen_defs, a, depth + 1),
                    .field => {},
                };
                markNodeVars(u.val, used, seen_defs, a, depth + 1);
            }
        },
        .action_sq, .action_angle => |as| {
            markNodeVars(as.a, used, seen_defs, a, depth + 1);
            markNodeVars(as.sub, used, seen_defs, a, depth + 1);
        },
        .fairness => |fr| {
            markNodeVars(fr.sub, used, seen_defs, a, depth + 1);
            markNodeVars(fr.a, used, seen_defs, a, depth + 1);
        },
        .lambda => |d| markNodeVars(d.body, used, seen_defs, a, depth + 1),
        .num, .str, .boolean, .boolean_set, .at => {},
    }
}

/// Computes the boolean mask of state variables relevant to `inv` (cone of
/// influence) or modified along `steps`. Falls back to all variables if none
/// were marked (e.g., 1-state deadlock without an invariant AST).
pub fn collectRelevantVars(
    a: std.mem.Allocator,
    p: *const E.Program,
    inv: ?*const ast.Node,
    steps: []const Step,
) ![]bool {
    const nvars = p.m.variables.len;
    const used = try a.alloc(bool, nvars);
    @memset(used, false);

    if (inv) |node| {
        var seen_defs: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
        markNodeVars(node, used, &seen_defs, a, 0);
    }

    if (steps.len >= 2) {
        for (1..steps.len) |i| {
            const prev = steps[i - 1].state;
            const cur = steps[i].state;
            const limit = @min(nvars, @min(prev.len, cur.len));
            for (0..limit) |vi| {
                if (!V.eql(prev[vi], cur[vi])) used[vi] = true;
            }
        }
    }

    var any_used = false;
    for (used) |u| if (u) {
        any_used = true;
        break;
    };
    if (!any_used) @memset(used, true);
    return used;
}

/// Emits a compact causal-sliced trace array:
/// - step 0: `{"step":0,"action":null,"state":{<relevant vars only>}}`
/// - step i: `{"step":i,"action":"...","diff":{"var":[before,after],...}}`
/// Omits `stateText` and unchanged variables.
pub fn writeCausalTrace(
    a: std.mem.Allocator,
    w: *std.Io.Writer,
    p: *const E.Program,
    steps: []const Step,
    inv: ?*const ast.Node,
) !void {
    const relevant = try collectRelevantVars(a, p, inv, steps);
    try w.writeByte('[');
    for (steps, 0..) |st, i| {
        if (i > 0) try w.writeByte(',');
        try w.print("{{\"step\":{d},\"action\":", .{i});
        if (i == 0 or st.action == null) {
            try w.writeAll("null,\"state\":{");
            var first = true;
            const limit = @min(p.m.variables.len, st.state.len);
            for (0..limit) |vi| {
                if (!relevant[vi]) continue;
                if (!first) try w.writeByte(',');
                first = false;
                try rt.jsonStr(w, p.m.variables[vi]);
                try w.writeByte(':');
                try writeVarValJson(p, w, vi, st.state[vi]);
            }
            try w.writeAll("}}");
        } else {
            try rt.jsonStr(w, st.action.?);
            try w.writeAll(",\"diff\":{");
            const prev = steps[i - 1].state;
            const limit = @min(p.m.variables.len, @min(prev.len, st.state.len));
            var first = true;
            for (0..limit) |vi| {
                if (!V.eql(prev[vi], st.state[vi])) {
                    if (!first) try w.writeByte(',');
                    first = false;
                    try rt.jsonStr(w, p.m.variables[vi]);
                    try w.writeByte(':');
                    try w.writeByte('[');
                    try writeVarValJson(p, w, vi, prev[vi]);
                    try w.writeByte(',');
                    try writeVarValJson(p, w, vi, st.state[vi]);
                    try w.writeByte(']');
                }
            }
            try w.writeAll("}}");
        }
    }
    try w.writeByte(']');
}

// ------------------------------------------------------------------- Sub-expression Eval Breakdown

pub const BreakdownEntry = struct {
    expr: []const u8,
    value: V.Value,
};

fn fmtAstShort(a: std.mem.Allocator, out: *std.ArrayList(u8), n: *const ast.Node, depth: u32) error{OutOfMemory}!void {
    if (out.items.len > 64) return;
    if (depth > 6) {
        try out.appendSlice(a, "...");
        return;
    }
    switch (n.data) {
        .num => |v| try out.print(a, "{d}", .{v}),
        .boolean => |b| try out.appendSlice(a, if (b) "true" else "false"),
        .str => |s| try out.print(a, "\"{s}\"", .{s.text}),
        .ident => |id| try out.appendSlice(a, id.name),
        .prime => |e| {
            try fmtAstShort(a, out, e, depth + 1);
            try out.append(a, '\'');
        },
        .dot => |d| {
            try fmtAstShort(a, out, d.e, depth + 1);
            try out.print(a, ".{s}", .{d.field});
        },
        .apply => |ap| {
            try fmtAstShort(a, out, ap.f, depth + 1);
            try out.append(a, '[');
            for (ap.args, 0..) |ag, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtAstShort(a, out, ag, depth + 1);
            }
            try out.append(a, ']');
        },
        .app => |ap| {
            try out.appendSlice(a, ap.name);
            try out.append(a, '(');
            for (ap.args, 0..) |ag, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtAstShort(a, out, ag, depth + 1);
            }
            try out.append(a, ')');
        },
        .unop => |u| {
            const prefix = switch (u.op) {
                .lnot => "not ",
                .neg => "-",
                .domain => "DOMAIN ",
                .subset => "SUBSET ",
                .union_ => "UNION ",
                else => "",
            };
            try out.appendSlice(a, prefix);
            try fmtAstShort(a, out, u.e, depth + 1);
        },
        .binop => |b| {
            try fmtAstShort(a, out, b.l, depth + 1);
            const sym = switch (b.op) {
                .eq => " = ",
                .neq => " != ",
                .lt => " < ",
                .le => " <= ",
                .gt => " > ",
                .ge => " >= ",
                .plus => " + ",
                .minus => " - ",
                .times => " * ",
                .div => " / ",
                .mod => " % ",
                .in => " in ",
                .notin => " not in ",
                .subseteq => " subseteq ",
                .implies => " => ",
                .equiv => " <=> ",
                .cup => " \\cup ",
                .cap => " \\cap ",
                .setminus => " \\ ",
                .dotdot => "..",
                else => " op ",
            };
            try out.appendSlice(a, sym);
            try fmtAstShort(a, out, b.r, depth + 1);
        },
        .conj => |xs| {
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, " /\\ ");
                try fmtAstShort(a, out, x, depth + 1);
            }
        },
        .disj => |xs| {
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, " \\/ ");
                try fmtAstShort(a, out, x, depth + 1);
            }
        },
        .set_enum => |xs| {
            try out.append(a, '{');
            for (xs, 0..) |x, i| {
                if (i > 0) try out.appendSlice(a, ", ");
                try fmtAstShort(a, out, x, depth + 1);
            }
            try out.append(a, '}');
        },
        .forall => try out.appendSlice(a, "\\A ..."),
        .exists => try out.appendSlice(a, "\\E ..."),
        else => try out.appendSlice(a, "<expr>"),
    }
}

fn nodeLabel(a: std.mem.Allocator, n: *const ast.Node) ![]const u8 {
    var buf: std.ArrayList(u8) = .empty;
    try fmtAstShort(a, &buf, n, 0);
    return buf.items;
}

fn addUniqueEntry(
    a: std.mem.Allocator,
    out: *std.ArrayList(BreakdownEntry),
    seen: *std.StringHashMapUnmanaged(void),
    expr: []const u8,
    val: V.Value,
) !void {
    if (expr.len == 0 or seen.contains(expr)) return;
    try seen.put(a, expr, {});
    try out.append(a, .{ .expr = expr, .value = val });
}

fn evalSubExprs(
    a: std.mem.Allocator,
    p: *const E.Program,
    state: []const V.Value,
    n: *ast.Node,
    out: *std.ArrayList(BreakdownEntry),
    seen: *std.StringHashMapUnmanaged(void),
    depth: u32,
) error{OutOfMemory}!void {
    if (depth > 4 or out.items.len >= 16) return;

    // Dereference zero-arity top-level operator (e.g. `NoOversell == sold <= InitStock`)
    if (n.data == .ident and n.data.ident.ref == .op and n.data.ident.ref.op.params.len == 0) {
        return evalSubExprs(a, p, state, n.data.ident.ref.op.body, out, seen, depth + 1);
    }

    var ctx = E.Ctx{ .p = p, .a = a, .cur = state, .next = &.{}, .level = 1 };
    const lbl = try nodeLabel(a, n);
    if (ctx.eval(n, null)) |val| {
        try addUniqueEntry(a, out, seen, lbl, val);
    } else |_| {}

    switch (n.data) {
        .conj, .disj => |xs| {
            for (xs) |x| try evalSubExprs(a, p, state, x, out, seen, depth + 1);
        },
        .unop => |u| {
            if (u.op == .lnot) try evalSubExprs(a, p, state, u.e, out, seen, depth + 1);
        },
        .binop => |b| switch (b.op) {
            .eq, .neq, .lt, .le, .gt, .ge, .in, .notin, .subseteq, .implies, .equiv => {
                var lc = E.Ctx{ .p = p, .a = a, .cur = state, .next = &.{}, .level = 1 };
                if (lc.eval(b.l, null)) |lv| {
                    try addUniqueEntry(a, out, seen, try nodeLabel(a, b.l), lv);
                } else |_| {}
                var rc = E.Ctx{ .p = p, .a = a, .cur = state, .next = &.{}, .level = 1 };
                if (rc.eval(b.r, null)) |rv| {
                    try addUniqueEntry(a, out, seen, try nodeLabel(a, b.r), rv);
                } else |_| {}
                if (b.op == .implies or b.op == .equiv) {
                    try evalSubExprs(a, p, state, b.l, out, seen, depth + 1);
                    try evalSubExprs(a, p, state, b.r, out, seen, depth + 1);
                }
            },
            else => {},
        },
        else => {},
    }
}

/// Evaluates top-level conjuncts/disjuncts/comparisons of `inv` in `state` and
/// returns concise sub-expression values (e.g., `sold <= InitStock: false, sold: 3, InitStock: 2`).
pub fn evalBreakdown(
    a: std.mem.Allocator,
    p: *const E.Program,
    state: []const V.Value,
    inv: *const ast.Node,
) ![]BreakdownEntry {
    var out: std.ArrayList(BreakdownEntry) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    try evalSubExprs(a, p, state, @constCast(inv), &out, &seen, 0);
    return out.items;
}

/// Writes `[]BreakdownEntry` as a JSON object `{"expr": value, ...}`.
pub fn writeEvalBreakdown(
    w: *std.Io.Writer,
    p: *const E.Program,
    entries: []const BreakdownEntry,
) !void {
    try w.writeByte('{');
    for (entries, 0..) |ent, i| {
        if (i > 0) try w.writeByte(',');
        try rt.jsonStr(w, ent.expr);
        try w.writeByte(':');
        try conform.writeValueJson(p.intern.names.items, w, ent.value);
    }
    try w.writeByte('}');
}

// ------------------------------------------------------------------- Contextual grammarHint Lookup

pub const GrammarHint = struct {
    category: []const u8,
    hint: []const u8,
    suggested_patch: ?[]const u8 = null,
};

fn containsAsciiLower(haystack: []const u8, needle: []const u8) bool {
    if (needle.len == 0) return true;
    if (needle.len > haystack.len) return false;
    var i: usize = 0;
    while (i + needle.len <= haystack.len) : (i += 1) {
        var matched = true;
        for (0..needle.len) |j| {
            if (std.ascii.toLower(haystack[i + j]) != std.ascii.toLower(needle[j])) {
                matched = false;
                break;
            }
        }
        if (matched) return true;
    }
    return false;
}

/// Returns a crisp 2–3 line `.tlz` grammar snippet and optional `suggestedPatch`
/// for common parse/type error categories or diagnostic messages.
pub fn lookupGrammarHint(msg_or_cat: []const u8) ?GrammarHint {
    if (std.mem.eql(u8, msg_or_cat, "if-else") or
        containsAsciiLower(msg_or_cat, "expected 'then'") or
        containsAsciiLower(msg_or_cat, "expected 'else'") or
        containsAsciiLower(msg_or_cat, "missing else"))
    {
        return .{
            .category = "if-else",
            .hint = "Expression: `if cond then expr_a else expr_b` (always requires `else`).\nStatement:\n  if cond:\n    x = 1\n  else:\n    x = 2",
            .suggested_patch = "add matching `then ... else ...` (expression) or indented `if cond:` block (statement)",
        };
    }
    if (std.mem.eql(u8, msg_or_cat, "when-after-mutate") or
        containsAsciiLower(msg_or_cat, "when after") or
        containsAsciiLower(msg_or_cat, "guard after"))
    {
        return .{
            .category = "when-after-mutate",
            .hint = "Place all `when` guards before any state assignment:\n  on pay(id in Id):\n    when id in orders\n    orders[id].paid = true",
            .suggested_patch = "move `when ...` lines above the first assignment in this action",
        };
    }
    if (std.mem.eql(u8, msg_or_cat, "on-param") or
        containsAsciiLower(msg_or_cat, "expected 'in'") or
        containsAsciiLower(msg_or_cat, "action parameter"))
    {
        return .{
            .category = "on-param",
            .hint = "Action parameters bind to finite domains with `in`, not `:`:\n  on buy(b in Buyer, qty in 1..2):\n    when stock >= qty",
            .suggested_patch = "replace `param: Type` with `param in Domain` inside `on name(...)`",
        };
    }
    if (std.mem.eql(u8, msg_or_cat, "map-iter") or
        containsAsciiLower(msg_or_cat, "iterate map") or
        containsAsciiLower(msg_or_cat, "map.keys") or
        containsAsciiLower(msg_or_cat, "for k, v"))
    {
        return .{
            .category = "map-iter",
            .hint = "Iterate maps via `.keys`, `.values`, or `for k, v in m:`:\n  all b in wallet.keys: wallet[b] >= 0\n  sum(wallet.values) == InitTotal",
            .suggested_patch = "use `m.keys`, `m.values`, or `for k, v in m:`",
        };
    }
    if (std.mem.eql(u8, msg_or_cat, "table-syntax") or
        containsAsciiLower(msg_or_cat, "table") or
        containsAsciiLower(msg_or_cat, "{=>}"))
    {
        return .{
            .category = "table-syntax",
            .hint = "Initialize empty `Table[K, V]` with `{=>}` (not `{}`):\n  orders : Table[OrderId, Order] = {=>}\n  when id in orders  # membership check; use `delete(orders, id)` to remove",
            .suggested_patch = "replace `{}` with `{=>}` for empty Table/Map initializers",
        };
    }
    if (std.mem.eql(u8, msg_or_cat, "option-syntax") or
        containsAsciiLower(msg_or_cat, ":none") or
        containsAsciiLower(msg_or_cat, "option") or
        containsAsciiLower(msg_or_cat, "some("))
    {
        return .{
            .category = "option-syntax",
            .hint = "Use `None` (no colon) and `Some(val)` for `Option[T]`:\n  holder : Option[Buyer] = None\n  holder = Some(b)",
            .suggested_patch = "replace `:none` with `None` and wrap values in `Some(val)`",
        };
    }
    if (std.mem.eql(u8, msg_or_cat, "unbounded-state") or
        containsAsciiLower(msg_or_cat, "unbounded int") or
        containsAsciiLower(msg_or_cat, "unbounded nat") or
        containsAsciiLower(msg_or_cat, "explicit finite bounds"))
    {
        return .{
            .category = "unbounded-state",
            .hint = "State variables require explicit finite ranges:\n  const MaxCash = 100\n  balance : 0..MaxCash = 0",
            .suggested_patch = "replace `Int`/`Nat` with a parametric range `0..MaxBound`",
        };
    }
    return null;
}

// ------------------------------------------------------------------- Schema-3 Verdict JSON Writer

pub const LintItem = struct {
    severity: []const u8 = "warning",
    code: []const u8,
    file: ?[]const u8 = null,
    line: u32 = 0,
    col: u32 = 0,
    message: []const u8,
    suggested_patch: ?[]const u8 = null,
    grammar_hint: ?[]const u8 = null,
};

pub const FailedLaw = struct {
    name: []const u8,
    kind: []const u8 = "invariant",
    steps: []const Step = &.{},
    inv_node: ?*const ast.Node = null,
};

pub const DeadActionItem = struct {
    name: []const u8,
    why_not: ?[]const u8 = null,
};

pub const WitnessItem = struct {
    name: []const u8,
    reachable: bool,
    steps: usize = 0,
    why_not: ?[]const u8 = null,
};

pub const MutantItem = struct {
    id: u32,
    action: []const u8,
    line: u32 = 0,
    desc: []const u8,
    steps: []const Step = &.{},
};

pub const RedundantGuard = struct {
    action: []const u8,
    guard: []const u8,
    line: u32 = 0,
    profile: ?[]const u8 = null,
};

pub const Verdict = struct {
    status: []const u8,
    spec: ?[]const u8 = null,
    profile: ?[]const u8 = null,
    gate: GateChecklist = .{},
    engine: []const u8 = "vm",
    distinct: u64 = 0,
    generated: u64 = 0,
    depth: u64 = 0,
    elapsed_s: f64 = 0,
    lints: []const LintItem = &.{},
    failed_laws: []const FailedLaw = &.{},
    dead_actions: []const DeadActionItem = &.{},
    witnesses: []const WitnessItem = &.{},
    surviving_mutants: []const MutantItem = &.{},
    redundant_guards: []const RedundantGuard = &.{},
    grammar_hint: ?GrammarHint = null,
    error_message: ?[]const u8 = null,
};

/// Writes a compact, single-line Schema-3 Agent Verdict JSON object to `w`.
pub fn writeVerdictJson(
    a: std.mem.Allocator,
    w: *std.Io.Writer,
    p: ?*const E.Program,
    v: Verdict,
) !void {
    try w.writeAll("{\"status\":");
    try rt.jsonStr(w, v.status);
    if (v.spec) |sp| {
        try w.writeAll(",\"spec\":");
        try rt.jsonStr(w, sp);
    }
    if (v.profile) |pr| {
        try w.writeAll(",\"profile\":");
        try rt.jsonStr(w, pr);
    }
    try w.writeAll(",\"gate\":");
    try v.gate.writeJson(w);
    try w.print(",\"engine\":\"{s}\",\"distinct\":{d},\"generated\":{d},\"depth\":{d},\"elapsed\":{d:.3}", .{
        v.engine, v.distinct, v.generated, v.depth, v.elapsed_s,
    });

    if (v.error_message) |em| {
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, em);
    }

    if (v.grammar_hint) |gh| {
        try w.writeAll(",\"grammarHint\":{");
        try w.writeAll("\"category\":");
        try rt.jsonStr(w, gh.category);
        try w.writeAll(",\"hint\":");
        try rt.jsonStr(w, gh.hint);
        if (gh.suggested_patch) |sp| {
            try w.writeAll(",\"suggestedPatch\":");
            try rt.jsonStr(w, sp);
        }
        try w.writeByte('}');
    }

    if (v.lints.len > 0) {
        try w.writeAll(",\"lints\":[");
        for (v.lints, 0..) |li, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"severity\":");
            try rt.jsonStr(w, li.severity);
            try w.writeAll(",\"code\":");
            try rt.jsonStr(w, li.code);
            if (li.file) |f| {
                try w.writeAll(",\"file\":");
                try rt.jsonStr(w, f);
            }
            if (li.line > 0) try w.print(",\"line\":{d}", .{li.line});
            if (li.col > 0) try w.print(",\"col\":{d}", .{li.col});
            try w.writeAll(",\"message\":");
            try rt.jsonStr(w, li.message);
            if (li.suggested_patch) |sp| {
                try w.writeAll(",\"suggestedPatch\":");
                try rt.jsonStr(w, sp);
            }
            if (li.grammar_hint) |gh| {
                try w.writeAll(",\"grammarHint\":");
                try rt.jsonStr(w, gh);
            }
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }

    if (v.failed_laws.len > 0) {
        try w.writeAll(",\"failedLaws\":[");
        for (v.failed_laws, 0..) |fl, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, fl.name);
            try w.writeAll(",\"kind\":");
            try rt.jsonStr(w, fl.kind);
            if (p) |prog| {
                if (fl.steps.len > 0) {
                    try w.writeAll(",\"trace\":");
                    try writeCausalTrace(a, w, prog, fl.steps, fl.inv_node);
                }
                if (fl.inv_node != null and fl.steps.len > 0) {
                    const last = fl.steps[fl.steps.len - 1].state;
                    const bd = try evalBreakdown(a, prog, last, fl.inv_node.?);
                    if (bd.len > 0) {
                        try w.writeAll(",\"evalBreakdown\":");
                        try writeEvalBreakdown(w, prog, bd);
                    }
                }
            }
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }

    if (v.dead_actions.len > 0) {
        try w.writeAll(",\"deadActions\":[");
        for (v.dead_actions, 0..) |da, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, da.name);
            if (da.why_not) |wn| {
                try w.writeAll(",\"whyNot\":");
                try rt.jsonStr(w, wn);
            }
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }

    if (v.witnesses.len > 0) {
        try w.writeAll(",\"witnesses\":[");
        for (v.witnesses, 0..) |wt, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, wt.name);
            try w.print(",\"reachable\":{},\"steps\":{d}", .{ wt.reachable, wt.steps });
            if (wt.why_not) |wn| {
                try w.writeAll(",\"whyNot\":");
                try rt.jsonStr(w, wn);
            }
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }

    if (v.surviving_mutants.len > 0) {
        try w.writeAll(",\"survivingMutants\":[");
        for (v.surviving_mutants, 0..) |sm, i| {
            if (i > 0) try w.writeByte(',');
            try w.print("{{\"id\":{d},\"action\":", .{sm.id});
            try rt.jsonStr(w, sm.action);
            if (sm.line > 0) try w.print(",\"line\":{d}", .{sm.line});
            try w.writeAll(",\"desc\":");
            try rt.jsonStr(w, sm.desc);
            if (p) |prog| {
                if (sm.steps.len > 0) {
                    try w.writeAll(",\"escapedTrace\":");
                    try writeCausalTrace(a, w, prog, sm.steps, null);
                }
            }
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }

    if (v.redundant_guards.len > 0) {
        try w.writeAll(",\"redundantGuards\":[");
        for (v.redundant_guards, 0..) |rg, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"action\":");
            try rt.jsonStr(w, rg.action);
            try w.writeAll(",\"guard\":");
            try rt.jsonStr(w, rg.guard);
            if (rg.line > 0) try w.print(",\"line\":{d}", .{rg.line});
            if (rg.profile) |pr| {
                try w.writeAll(",\"profile\":");
                try rt.jsonStr(w, pr);
            }
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }

    try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, agent_schema });
}

// ------------------------------------------------------------------- Unit tests

fn makeTestProgram(a: std.mem.Allocator) !E.Program {
    const vars = try a.alloc([]const u8, 3);
    vars[0] = "sold";
    vars[1] = "stock";
    vars[2] = "noise";
    return .{
        .a = a,
        .m = .{
            .name = "Checkout",
            .extends = &.{},
            .constants = &.{},
            .variables = vars,
            .defs = &.{},
        },
        .var_names = vars,
    };
}

test "gate checklist serializes counts without progressScore" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: std.Io.Writer.Allocating = .init(a);
    const g = GateChecklist{
        .lock = .ok,
        .laws_passed = 2,
        .laws_total = 3,
        .witnesses_reached = 1,
        .witnesses_total = 1,
        .dead_actions = 0,
        .surviving_mutants = 2,
        .redundant_guards = 1,
    };
    try g.writeJson(&out.writer);
    const s = out.written();
    try std.testing.expectEqualStrings(
        "{\"lock\":\"ok\",\"laws\":\"2/3\",\"witnesses\":\"1/1\",\"dead_actions\":0,\"surviving_mutants\":2,\"redundant_guards\":1}",
        s,
    );
    try std.testing.expect(!g.allPassed());
    try std.testing.expect(std.mem.indexOf(u8, s, "progressScore") == null);
}

test "causal trace slices step 0 via COI and emits delta-only transitions without stateText" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p = try makeTestProgram(a);

    // Invariant: sold <= 2 (references only var 0: sold)
    const sold_n = try a.create(ast.Node);
    sold_n.* = .{ .line = 1, .data = .{ .ident = .{ .name = "sold", .ref = .{ .variable = 0 } } } };
    const two_n = try a.create(ast.Node);
    two_n.* = .{ .line = 1, .data = .{ .num = 2 } };
    const inv_n = try a.create(ast.Node);
    inv_n.* = .{ .line = 1, .data = .{ .binop = .{ .op = .le, .l = sold_n, .r = two_n } } };

    const s0 = [_]V.Value{ .{ .int = 0 }, .{ .int = 2 }, .{ .int = 99 } };
    const s1 = [_]V.Value{ .{ .int = 3 }, .{ .int = 2 }, .{ .int = 99 } };
    const steps = [_]Step{
        .{ .action = null, .state = &s0 },
        .{ .action = "checkout", .state = &s1 },
    };

    var out: std.Io.Writer.Allocating = .init(a);
    try writeCausalTrace(a, &out.writer, &p, &steps, inv_n);
    const json = out.written();

    try std.testing.expectEqualStrings(
        "[{\"step\":0,\"action\":null,\"state\":{\"sold\":0}},{\"step\":1,\"action\":\"checkout\",\"diff\":{\"sold\":[0,3]}}]",
        json,
    );
    try std.testing.expect(std.mem.indexOf(u8, json, "noise") == null);
    try std.testing.expect(std.mem.indexOf(u8, json, "stateText") == null);
}

test "evalBreakdown evaluates failing comparison and operands" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const p = try makeTestProgram(a);

    const sold_n = try a.create(ast.Node);
    sold_n.* = .{ .line = 1, .data = .{ .ident = .{ .name = "sold", .ref = .{ .variable = 0 } } } };
    const two_n = try a.create(ast.Node);
    two_n.* = .{ .line = 1, .data = .{ .num = 2 } };
    const inv_n = try a.create(ast.Node);
    inv_n.* = .{ .line = 1, .data = .{ .binop = .{ .op = .le, .l = sold_n, .r = two_n } } };

    const bad = [_]V.Value{ .{ .int = 3 }, .{ .int = -1 }, .{ .int = 99 } };
    const entries = try evalBreakdown(a, &p, &bad, inv_n);
    var out: std.Io.Writer.Allocating = .init(a);
    try writeEvalBreakdown(&out.writer, &p, entries);
    try std.testing.expectEqualStrings("{\"sold <= 2\":false,\"sold\":3,\"2\":2}", out.written());
}

test "lookupGrammarHint returns concise hints for all RFC categories" {
    const cats = [_][]const u8{
        "if-else",
        "when-after-mutate",
        "on-param",
        "map-iter",
        "table-syntax",
        "option-syntax",
        "unbounded-state",
    };
    for (cats) |c| {
        const gh = lookupGrammarHint(c) orelse return error.MissingGrammarHint;
        try std.testing.expectEqualStrings(c, gh.category);
        try std.testing.expect(gh.hint.len > 10);
        try std.testing.expect(gh.suggested_patch != null);
    }
    try std.testing.expect(lookupGrammarHint("completely-unknown-xyz") == null);
    try std.testing.expectEqualStrings("option-syntax", lookupGrammarHint("invalid initializer ':none' for Option variable").?.category);
    try std.testing.expectEqualStrings("unbounded-state", lookupGrammarHint("state variable 'x' uses unbounded Nat").?.category);
}

test "writeVerdictJson emits schema 3 complete verdict" {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var p = try makeTestProgram(a);

    const sold_n = try a.create(ast.Node);
    sold_n.* = .{ .line = 1, .data = .{ .ident = .{ .name = "sold", .ref = .{ .variable = 0 } } } };
    const two_n = try a.create(ast.Node);
    two_n.* = .{ .line = 1, .data = .{ .num = 2 } };
    const inv_n = try a.create(ast.Node);
    inv_n.* = .{ .line = 1, .data = .{ .binop = .{ .op = .le, .l = sold_n, .r = two_n } } };

    const s0 = [_]V.Value{ .{ .int = 0 }, .{ .int = 2 }, .{ .int = 99 } };
    const s1 = [_]V.Value{ .{ .int = 3 }, .{ .int = -1 }, .{ .int = 99 } };
    const steps = [_]Step{
        .{ .action = null, .state = &s0 },
        .{ .action = "checkout", .state = &s1 },
    };

    var out: std.Io.Writer.Allocating = .init(a);
    try writeVerdictJson(a, &out.writer, &p, .{
        .status = "failed",
        .spec = "Checkout",
        .gate = .{ .lock = .ok, .laws_passed = 0, .laws_total = 1 },
        .failed_laws = &.{.{ .name = "no_oversell", .steps = &steps, .inv_node = inv_n }},
        .dead_actions = &.{.{ .name = "cancel", .why_not = "paid == false" }},
        .grammar_hint = lookupGrammarHint("table-syntax"),
    });
    const json = out.written();
    try std.testing.expect(std.mem.indexOf(u8, json, "\"schema\":3") != null);
    try std.testing.expect(std.mem.indexOf(u8, json, "\"evalBreakdown\":{\"sold <= 2\":false,\"sold\":3,\"2\":2}") != null);
    try std.testing.expect(std.mem.indexOf(u8, json, "\"failedLaws\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, json, "\"deadActions\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, json, "\"grammarHint\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, json, "progressScore") == null);
    p.deinit();
}
