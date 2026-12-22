//! Interactive visualization & live click-to-step studio for `.tlz` / `.tla` specs:
//! - `tlz viz`: emits a single zero-dependency self-contained HTML report with
//!   Time-Travel Trace Player (counterexamples, witnesses, MBT repro diffs),
//!   Projected State/Lifecycle SVG Graph, Mutation/Coverage Heatmap, and
//!   Auto-Domain Widgets (Table, Seq, Conservation Bars, 2D Grid).
//! - `tlz studio`: serves the same interactive UI over a local Zig HTTP server
//!   with live click-to-step transitions, live law evaluation, and `--why-not`
//!   guard diagnostics on disabled actions.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const check = @import("check.zig");
const format = @import("format.zig");
const conform = @import("conform.zig");
const evalcmd = @import("evalcmd.zig");
const prep = @import("prep.zig");
const rt = @import("rt.zig");
const audit = @import("audit.zig");
const lock = @import("lock.zig");
const tlz_parse = @import("tlz_parse.zig");
const tlz_type = @import("tlz_type.zig");
const tlz_lower = @import("tlz_lower.zig");

const ui_template = @embedFile("viz_ui.html");
const data_placeholder = "/*__TLZ_VIZ_DATA__*/null";

pub const VizOpts = struct {
    out_path: ?[]const u8 = null,
    repro_path: ?[]const u8 = null,
    mutate: bool = false,
    max_mutants: usize = 24,
    max_states: ?u64 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    json: bool = false,
    spec_path: []const u8 = "",
    max_graph_nodes: usize = 64,
    max_graph_edges: usize = 200,
};

pub const StudioOpts = struct {
    port: u16 = 7420,
    repro_path: ?[]const u8 = null,
    mutate: bool = false,
    max_mutants: usize = 24,
    max_states: ?u64 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    spec_path: []const u8 = "",
    max_graph_nodes: usize = 64,
    max_graph_edges: usize = 200,
};

const Collect = struct {
    a: std.mem.Allocator,
    states: std.ArrayList([]const V.Value) = .empty,
    labels: std.ArrayList(u32) = .empty,
    params: std.ArrayList([]const V.Value) = .empty,
    limit: usize = 512,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const col: *Collect = @ptrCast(@alignCast(ctx));
        if (col.states.items.len >= col.limit) return;
        const st = try col.a.alloc(V.Value, c.next.len);
        for (c.next, st) |nv, *v| v.* = nv orelse return;
        // Deduplicate identical (action, params, state) transitions
        for (col.states.items, col.labels.items, col.params.items) |old_st, old_lb, old_pm| {
            if (old_lb != c.cov_label or old_pm.len != c.cov_args.len) continue;
            var same = true;
            for (old_pm, c.cov_args) |x, y| if (!V.eql(x, y)) {
                same = false;
                break;
            };
            if (!same) continue;
            for (old_st, st) |x, y| if (!V.eql(x, y)) {
                same = false;
                break;
            };
            if (same) return;
        }
        try col.states.append(col.a, st);
        try col.labels.append(col.a, c.cov_label);
        try col.params.append(col.a, try col.a.dupe(V.Value, c.cov_args));
    }
};

fn collectInitStates(a: std.mem.Allocator, p: *const E.Program, limit: usize) ![]const []const V.Value {
    var col = Collect{ .a = a, .limit = limit };
    const nvars = p.m.variables.len;
    const next = try a.alloc(?V.Value, nvars);
    @memset(next, null);
    const trail = try a.alloc(u32, nvars + 1);
    const same = try a.alloc(bool, nvars);
    var c = E.Ctx{ .p = p, .a = a, .next = next, .init_mode = true, .trail = trail, .same = same };
    c.act(p.init, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch {};
    return col.states.items;
}

fn collectStepTransitions(
    a: std.mem.Allocator,
    p: *const E.Program,
    st: []const V.Value,
    limit: usize,
) !Collect {
    var col = Collect{ .a = a, .limit = limit };
    const nvars = p.m.variables.len;
    const next = try a.alloc(?V.Value, nvars);
    @memset(next, null);
    const trail = try a.alloc(u32, nvars + 1);
    const same = try a.alloc(bool, nvars);
    var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = next, .trail = trail, .same = same, .cov_on = true, .cov_root = E.coverageRoot(p) };
    c.act(p.next, null, null, .{ .ctx = &col, .emit = Collect.emit }) catch {};
    return col;
}

fn stateHash(st: []const V.Value) u64 {
    var h: u64 = 0xcbf29ce484222325;
    for (st) |v| h = V.hash(h, v);
    return h;
}

fn cloneValue(a: std.mem.Allocator, v: V.Value) std.mem.Allocator.Error!V.Value {
    return switch (v) {
        .boolean, .int, .str, .model => v,
        .set => |xs| blk: {
            const out = try a.alloc(V.Value, xs.len);
            for (xs, out) |x, *o| o.* = try cloneValue(a, x);
            break :blk .{ .set = out };
        },
        .seq => |xs| blk: {
            const out = try a.alloc(V.Value, xs.len);
            for (xs, out) |x, *o| o.* = try cloneValue(a, x);
            break :blk .{ .seq = out };
        },
        .func => |f| blk: {
            const nf = try a.create(V.Func);
            const ks = try a.alloc(V.Value, f.keys.len);
            const vs = try a.alloc(V.Value, f.vals.len);
            for (f.keys, ks) |k, *o| o.* = try cloneValue(a, k);
            for (f.vals, vs) |val, *o| o.* = try cloneValue(a, val);
            nf.* = .{ .keys = ks, .vals = vs, .shape = f.shape, .val_hash = f.val_hash };
            break :blk .{ .func = nf };
        },
    };
}

fn stateEql(a: []const V.Value, b: []const V.Value) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| if (!V.eql(x, y)) return false;
    return true;
}

fn typeKindStr(cs: *const tlz_type.CheckedSpec, ty0: *tlz_parse.TypeExpr) []const u8 {
    var ty = ty0;
    var depth: u32 = 0;
    while (ty.data == .named and depth < 16) : (depth += 1) {
        if (cs.findType(ty.data.named)) |resolved| {
            ty = resolved;
        } else {
            return "enum";
        }
    }
    return switch (ty.data) {
        .table => "table",
        .map => "map",
        .seq => "seq",
        .set => "set",
        .record => "record",
        .option => "option",
        .bool_ => "bool",
        .int_, .nat_, .range => "int",
        .variant => "enum",
        .tuple => "tuple",
        .named => "enum",
    };
}

fn formatExprBuf(a: std.mem.Allocator, expr: *const tlz_parse.Expr) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    try tlz_parse.fmtExpr(a, &out, expr);
    return out.items;
}

fn writeActionArgsJson(
    a: std.mem.Allocator,
    w: *std.Io.Writer,
    p: *const E.Program,
    args: []const V.Value,
) !void {
    try w.writeByte('[');
    for (args, 0..) |av, i| {
        if (i > 0) try w.writeByte(',');
        var vb: std.Io.Writer.Allocating = .init(a);
        try V.format(av, p.intern.names.items, &vb.writer);
        try rt.jsonStr(w, vb.written());
    }
    try w.writeByte(']');
}

fn writeTraceJson(
    a: std.mem.Allocator,
    w: *std.Io.Writer,
    p: *const E.Program,
    tr: []const []const V.Value,
    labels: ?[]const u32,
) !void {
    try format.writeTrace(a, w, p, tr, labels);
}

const GraphNode = struct {
    id: u32,
    state: []const V.Value,
    fp: u64,
    is_init: bool = false,
};

const GraphEdge = struct {
    from: u32,
    to: u32,
    action: []const u8,
    args: []const V.Value,
};

fn buildBoundedGraph(
    a: std.mem.Allocator,
    p: *const E.Program,
    max_nodes: usize,
    max_edges: usize,
) !struct { nodes: []const GraphNode, edges: []const GraphEdge, truncated: bool } {
    var nodes: std.ArrayList(GraphNode) = .empty;
    var edges: std.ArrayList(GraphEdge) = .empty;
    var by_fp: std.AutoHashMapUnmanaged(u64, std.ArrayList(u32)) = .empty;
    var truncated = false;

    const inits = try collectInitStates(a, p, max_nodes);
    for (inits) |ist| {
        if (nodes.items.len >= max_nodes) {
            truncated = true;
            break;
        }
        const fp = stateHash(ist);
        var dup = false;
        if (by_fp.get(fp)) |lst| {
            for (lst.items) |nid| if (stateEql(nodes.items[nid].state, ist)) {
                dup = true;
                break;
            };
        }
        if (dup) continue;
        const id: u32 = @intCast(nodes.items.len);
        try nodes.append(a, .{ .id = id, .state = ist, .fp = fp, .is_init = true });
        const gop = try by_fp.getOrPut(a, fp);
        if (!gop.found_existing) gop.value_ptr.* = .empty;
        try gop.value_ptr.append(a, id);
    }

    var qi: usize = 0;
    while (qi < nodes.items.len) : (qi += 1) {
        if (edges.items.len >= max_edges) {
            truncated = true;
            break;
        }
        const cur = nodes.items[qi];
        const col = try collectStepTransitions(a, p, cur.state, 64);
        for (col.states.items, col.labels.items, col.params.items) |nst, lb, pm| {
            const fp = stateHash(nst);
            var target_id: ?u32 = null;
            if (by_fp.get(fp)) |lst| {
                for (lst.items) |nid| if (stateEql(nodes.items[nid].state, nst)) {
                    target_id = nid;
                    break;
                };
            }
            if (target_id == null) {
                if (nodes.items.len >= max_nodes) {
                    truncated = true;
                    continue;
                }
                const nid: u32 = @intCast(nodes.items.len);
                try nodes.append(a, .{ .id = nid, .state = nst, .fp = fp, .is_init = false });
                const gop = try by_fp.getOrPut(a, fp);
                if (!gop.found_existing) gop.value_ptr.* = .empty;
                try gop.value_ptr.append(a, nid);
                target_id = nid;
            }
            const aname = E.stepName(p, lb, a);
            // Avoid duplicate (from, to, action) edges to keep graph clean
            var edge_dup = false;
            for (edges.items) |e| {
                if (e.from == cur.id and e.to == target_id.? and std.mem.eql(u8, e.action, aname)) {
                    edge_dup = true;
                    break;
                }
            }
            if (!edge_dup and edges.items.len < max_edges) {
                try edges.append(a, .{ .from = cur.id, .to = target_id.?, .action = aname, .args = pm });
            }
        }
    }

    return .{ .nodes = nodes.items, .edges = edges.items, .truncated = truncated };
}

fn findActionDefNode(p: *const E.Program, act_name: []const u8) ?*ast.Node {
    // Prefer matching a branch inside Next (with its `\E` quantifiers) so collectFailedGuards
    // gets domain bindings, falling back to the bare action Def body.
    if (p.next.data == .ident and p.next.data.ident.ref == .op) {
        const nb = p.next.data.ident.ref.op.body;
        if (nb.data == .disj) {
            for (nb.data.disj) |br| {
                if (branchMatchesAction(br, act_name)) return br;
            }
        } else if (branchMatchesAction(nb, act_name)) {
            return nb;
        }
    }
    if (p.m.findDef(act_name)) |d| return d.body;
    return null;
}

fn branchMatchesAction(n: *const ast.Node, name: []const u8) bool {
    return switch (n.data) {
        .ident => |id| std.mem.eql(u8, id.name, name),
        .app => |ap| std.mem.eql(u8, ap.name, name),
        .exists => |q| branchMatchesAction(q.body, name),
        else => false,
    };
}

/// Evaluates all invariants (laws) on `st` and writes a JSON array `[{name, ok}]`.
fn writeStateLawsJson(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
    try w.writeByte('[');
    var first = true;
    for (p.invariants, p.invariant_names) |inv, nm| {
        if (std.mem.eql(u8, nm, "TypeOK")) continue;
        if (!first) try w.writeByte(',');
        first = false;
        var c = E.Ctx{ .p = p, .a = a, .cur = st, .next = &.{} };
        const ok = blk: {
            const v = c.eval(inv, null) catch break :blk false;
            break :blk (v == .boolean and v.boolean);
        };
        try w.writeAll("{\"name\":");
        try rt.jsonStr(w, nm);
        try w.print(",\"ok\":{s}}}", .{if (ok) "true" else "false"});
    }
    try w.writeByte(']');
}

/// Builds the full JSON payload embedded into `viz_ui.html` (and returned by `/api/bundle`).
pub fn buildBundleJson(
    a: std.mem.Allocator,
    io: std.Io,
    environ_map: *const std.process.Environ.Map,
    pr: *prep.Prep,
    mode: []const u8,
    spec_path: []const u8,
    repro_path: ?[]const u8,
    run_mutate: bool,
    max_mutants: usize,
    max_states: ?u64,
    deadline_ns: ?i96,
    max_mem_bytes: ?u64,
    max_graph_nodes: usize,
    max_graph_edges: usize,
    session_states: ?*std.ArrayList([]const V.Value),
) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    const p = &pr.p;
    const sm: ?*const tlz_lower.SurfaceMap = if (pr.surface) |*s| s else null;

    try w.writeAll("{\"mode\":");
    try rt.jsonStr(w, mode);
    try w.writeAll(",\"version\":");
    try rt.jsonStr(w, rt.version);
    try w.writeAll(",\"spec\":{");
    try w.writeAll("\"name\":");
    try rt.jsonStr(w, if (sm) |s| s.spec_name else p.m.name);
    try w.writeAll(",\"path\":");
    try rt.jsonStr(w, spec_path);
    try w.writeAll(",\"profile\":");
    if (sm != null and sm.?.profile_name != null) try rt.jsonStr(w, sm.?.profile_name.?) else try w.writeAll("null");
    try w.writeAll(",\"lawsPath\":");
    if (pr.tlz_checked != null and pr.tlz_checked.?.laws_path != null) try rt.jsonStr(w, pr.tlz_checked.?.laws_path.?) else try w.writeAll("null");
    try w.writeByte('}');

    // Lock status
    try w.writeAll(",\"lock\":");
    if (pr.tlz_checked) |cs| {
        const lst = try lock.verify(a, io, cs, false);
        const st_str = if (lst.ok and lst.locked) "ok" else if (lst.tampered_item != null) "tampered" else "missing";
        try w.writeAll("{\"status\":");
        try rt.jsonStr(w, st_str);
        try w.writeAll(",\"lockPath\":");
        try rt.jsonStr(w, lst.lock_path);
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, lst.reason orelse "");
        try w.writeByte('}');
    } else {
        try w.writeAll("{\"status\":\"none\",\"lockPath\":\"\",\"message\":\"\"}");
    }

    // Variable metadata (enables Auto-Domain Widgets!)
    try w.writeAll(",\"vars\":[");
    for (p.m.variables, 0..) |vn, vi| {
        if (vi > 0) try w.writeByte(',');
        const is_tbl = vi < p.table_vars.len and p.table_vars[vi];
        var kind_s: []const u8 = "state";
        var tkind_s: []const u8 = if (is_tbl) "table" else "other";
        if (pr.tlz_checked) |cs| {
            if (cs.findVar(vn)) |vinfo| {
                kind_s = switch (vinfo.kind) {
                    .observable => "observable",
                    .internal => "internal",
                    .state_only => "state",
                };
                tkind_s = typeKindStr(cs, vinfo.ty);
            }
        }
        try w.writeAll("{\"name\":");
        try rt.jsonStr(w, vn);
        try w.writeAll(",\"kind\":");
        try rt.jsonStr(w, kind_s);
        try w.writeAll(",\"typeKind\":");
        try rt.jsonStr(w, tkind_s);
        try w.print(",\"isTable\":{s}}}", .{if (is_tbl) "true" else "false"});
    }
    try w.writeByte(']');

    // Laws list
    try w.writeAll(",\"laws\":[");
    if (pr.tlz_checked) |cs| {
        for (cs.laws, 0..) |lw, i| {
            if (i > 0) try w.writeByte(',');
            const body_txt = formatExprBuf(a, lw.body) catch "";
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, lw.name);
            try w.print(",\"alwaysStep\":{s},\"expr\":", .{if (lw.always_step) "true" else "false"});
            try rt.jsonStr(w, body_txt);
            try w.writeByte('}');
        }
    } else {
        for (p.invariant_names, 0..) |inm, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, inm);
            try w.writeAll(",\"alwaysStep\":false,\"expr\":\"\"}");
        }
    }
    try w.writeByte(']');

    // Actions & faults list
    try w.writeAll(",\"actions\":[");
    if (pr.tlz_checked) |cs| {
        for (cs.actions, 0..) |act, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, act.name);
            try w.print(",\"isFault\":{s},\"line\":{d}}}", .{ if (act.is_fault) "true" else "false", act.line });
        }
    } else {
        const acts = try E.coverageActions(p, a);
        for (acts, 0..) |lb, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, E.stepName(p, lb, a));
            try w.writeAll(",\"isFault\":false,\"line\":0}");
        }
    }
    try w.writeByte(']');

    // Run bounded BFS check (with coverage for dead-action detection!)
    const t0 = std.Io.Timestamp.now(io, .awake);
    const res = try check.run(p, .{
        .threads = 1,
        .check_deadlock = pr.check_deadlock,
        .io = io,
        .coverage = true,
        .live = if (pr.prop_nodes.len > 0) &pr.live else null,
        .max_states = max_states orelse 250_000,
        .deadline_ns = deadline_ns,
        .max_mem_bytes = max_mem_bytes,
    });
    const elapsed = format.secsSince(io, t0);
    const dead_res = try audit.deadActionsFromCoverage(a, pr, sm, res.cov);

    const trace_slice: []const []const V.Value = res.trace orelse &.{};
    const status_s: []const u8 = switch (res.outcome) {
        .ok => "ok",
        .invariant => if (trace_slice.len <= 1) "invariant-init" else "invariant",
        .deadlock => "deadlock",
        .property => if (res.prop_kind == .action_box) "action-property" else "liveness",
        .eval_error => "error",
        .bound, .budget => "incomplete",
    };

    try w.writeAll(",\"check\":{\"status\":");
    try rt.jsonStr(w, status_s);
    try w.print(",\"distinct\":{d},\"generated\":{d},\"depth\":{d},\"elapsed\":{d:.4}", .{
        res.distinct,
        res.generated,
        res.depth,
        elapsed,
    });
    try w.writeAll(",\"violationName\":");
    if (res.bad_invariant.len > 0) try rt.jsonStr(w, res.bad_invariant) else try w.writeAll("null");
    try w.writeAll(",\"deadActions\":[");
    for (dead_res.dead, 0..) |da, i| {
        if (i > 0) try w.writeByte(',');
        try rt.jsonStr(w, da);
    }
    try w.writeAll("],\"actionHits\":{");
    for (res.cov, 0..) |row, i| {
        if (i > 0) try w.writeByte(',');
        const nm = E.stepName(p, row.label, a);
        try rt.jsonStr(w, nm);
        try w.print(":{d}", .{row.generated});
    }
    try w.writeByte('}');
    if (trace_slice.len > 0) {
        try writeTraceJson(a, w, p, trace_slice, res.trace_labels);
    } else {
        try w.writeAll(",\"trace\":[]");
    }
    try w.writeByte('}');

    // Witness traces (shortest trace to each declared witness!)
    try w.writeAll(",\"witnesses\":[");
    if (sm) |s| {
        const saved_invs = p.invariants;
        const saved_names = p.invariant_names;
        defer {
            p.invariants = saved_invs;
            p.invariant_names = saved_names;
        }
        for (s.witness_names, 0..) |wn, wi| {
            if (wi > 0) try w.writeByte(',');
            const def_name = try std.fmt.allocPrint(a, "Witness_{s}", .{wn});
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, wn);
            if (p.m.findDef(def_name)) |def| {
                const id_node = try a.create(ast.Node);
                id_node.* = .{ .line = def.line, .data = .{ .ident = .{ .name = def_name, .ref = .{ .op = def } } } };
                const neg = try a.create(ast.Node);
                neg.* = .{ .line = def.line, .data = .{ .unop = .{ .op = .lnot, .e = id_node } } };
                var one_inv = [_]*ast.Node{neg};
                var one_name = [_][]const u8{def_name};
                p.invariants = &one_inv;
                p.invariant_names = &one_name;
                const wres = try check.run(p, .{
                    .threads = 1,
                    .check_deadlock = false,
                    .io = io,
                    .max_states = max_states orelse 100_000,
                    .deadline_ns = deadline_ns,
                    .max_mem_bytes = max_mem_bytes,
                });
                const wst: []const u8 = switch (wres.outcome) {
                    .invariant => "reachable",
                    .ok => "unreachable",
                    else => "inconclusive",
                };
                const wtrace: []const []const V.Value = wres.trace orelse &.{};
                try w.writeAll(",\"status\":");
                try rt.jsonStr(w, wst);
                try w.print(",\"steps\":{d}", .{wtrace.len});
                if (wres.outcome == .invariant and wtrace.len > 0) {
                    try writeTraceJson(a, w, p, wtrace, wres.trace_labels);
                } else {
                    try w.writeAll(",\"trace\":[]");
                }
            } else {
                try w.writeAll(",\"status\":\"inconclusive\",\"steps\":0,\"trace\":[]");
            }
            try w.writeByte('}');
        }
    }
    try w.writeByte(']');

    // Bounded state graph for interactive SVG explorer
    const gr = try buildBoundedGraph(a, p, max_graph_nodes, max_graph_edges);
    try w.writeAll(",\"graph\":{\"truncated\":");
    try w.writeAll(if (gr.truncated) "true" else "false");
    try w.print(",\"totalDistinct\":{d},\"nodes\":[", .{res.distinct});
    for (gr.nodes, 0..) |nd, i| {
        if (i > 0) try w.writeByte(',');
        try w.print("{{\"id\":{d},\"isInit\":{s},\"state\":", .{ nd.id, if (nd.is_init) "true" else "false" });
        try format.writeStateJson(w, p, nd.state);
        try w.writeAll(",\"laws\":");
        try writeStateLawsJson(a, w, p, nd.state);
        try w.writeByte('}');
    }
    try w.writeAll("],\"edges\":[");
    for (gr.edges, 0..) |ed, i| {
        if (i > 0) try w.writeByte(',');
        try w.print("{{\"from\":{d},\"to\":{d},\"action\":", .{ ed.from, ed.to });
        try rt.jsonStr(w, ed.action);
        try w.writeAll(",\"args\":");
        try writeActionArgsJson(a, w, p, ed.args);
        try w.writeByte('}');
    }
    try w.writeAll("]}");

    // Register initial states for Studio interactive mode
    try w.writeAll(",\"initialStates\":[");
    const init_states = try collectInitStates(a, p, 16);
    for (init_states, 0..) |ist, idx| {
        if (idx > 0) try w.writeByte(',');
        var sid: usize = idx;
        if (session_states) |ss| {
            sid = ss.items.len;
            try ss.append(a, ist);
        }
        try w.print("{{\"stateId\":{d},\"state\":", .{sid});
        try format.writeStateJson(w, p, ist);
        try w.writeAll(",\"stateText\":");
        try format.writeStateText(a, w, p, ist);
        try w.writeAll(",\"laws\":");
        try writeStateLawsJson(a, w, p, ist);
        try w.writeByte('}');
    }
    try w.writeByte(']');

    // Optional mutation audit heatmap
    try w.writeAll(",\"mutation\":");
    if (run_mutate) {
        const mrun = try audit.runMutate(a, io, environ_map, pr, .{
            .mutate = true,
            .max_mutants = max_mutants,
            .max_states = max_states,
            .deadline_ns = deadline_ns,
            .max_mem_bytes = max_mem_bytes,
        });
        var killed: usize = 0;
        var survived: usize = 0;
        var eval_err: usize = 0;
        for (mrun.results) |mr| switch (mr.bucket) {
            .killed => killed += 1,
            .survived => survived += 1,
            .eval_error => eval_err += 1,
            .bound_hit => {},
        };
        const denom = killed + survived;
        const score: f64 = if (denom > 0) (@as(f64, @floatFromInt(killed)) * 100.0) / @as(f64, @floatFromInt(denom)) else 100.0;
        try w.writeAll("{\"path\":");
        try rt.jsonStr(w, mrun.path);
        try w.print(",\"total\":{d},\"killed\":{d},\"survived\":{d},\"evalError\":{d},\"score\":{d:.1},\"mutants\":[", .{
            mrun.results.len, killed, survived, eval_err, score,
        });
        for (mrun.results, 0..) |mr, i| {
            if (i > 0) try w.writeByte(',');
            const bstr: []const u8 = switch (mr.bucket) {
                .killed => "killed",
                .survived => "survived",
                .eval_error => "eval-error",
                .bound_hit => "bound-hit",
            };
            try w.print("{{\"id\":{d},\"action\":", .{mr.spec.id});
            try rt.jsonStr(w, mr.spec.action);
            try w.writeAll(",\"kind\":");
            try rt.jsonStr(w, mr.spec.kind);
            try w.writeAll(",\"desc\":");
            try rt.jsonStr(w, mr.spec.desc);
            try w.print(",\"line\":{d},\"outcome\":", .{mr.spec.line});
            try rt.jsonStr(w, bstr);
            try w.writeAll(",\"law\":");
            if (mr.law.len > 0) try rt.jsonStr(w, mr.law) else try w.writeAll("null");
            try w.writeByte('}');
        }
        try w.writeAll("]}");
    } else {
        try w.writeAll("null");
    }

    // Optional MBT repro file (`.tlz-repro/*.jsonl`) for side-by-side Expected vs Actual inspection
    try w.writeAll(",\"repro\":");
    if (repro_path) |rp| {
        if (std.Io.Dir.cwd().readFileAlloc(io, rp, a, .limited(8 * 1024 * 1024))) |raw| {
            try w.writeAll("{\"path\":");
            try rt.jsonStr(w, rp);
            try w.writeAll(",\"lines\":[");
            var it = std.mem.splitScalar(u8, raw, '\n');
            var first = true;
            while (it.next()) |line| {
                const tr = std.mem.trim(u8, line, " \t\r");
                if (tr.len == 0) continue;
                // Validate JSON line before embedding raw
                _ = std.json.parseFromSliceLeaky(std.json.Value, a, tr, .{}) catch continue;
                if (!first) try w.writeByte(',');
                first = false;
                try w.writeAll(tr);
            }
            try w.writeAll("]}");
        } else |_| {
            try w.writeAll("null");
        }
    } else {
        try w.writeAll("null");
    }

    try w.writeByte('}');
    return out.written();
}

/// Safely injects `json_data` into `ui_template`, escaping `</` as `<\/` so
/// embedded JSON can never prematurely close the `<script>` tag.
fn renderHtml(a: std.mem.Allocator, json_data: []const u8) ![]const u8 {
    const pos = std.mem.indexOf(u8, ui_template, data_placeholder) orelse return error.MissingPlaceholder;
    var out: std.ArrayList(u8) = .empty;
    try out.appendSlice(a, ui_template[0..pos]);
    var i: usize = 0;
    while (i < json_data.len) : (i += 1) {
        if (json_data[i] == '<' and i + 1 < json_data.len and json_data[i + 1] == '/') {
            try out.appendSlice(a, "<\\/");
            i += 1;
        } else {
            try out.append(a, json_data[i]);
        }
    }
    try out.appendSlice(a, ui_template[pos + data_placeholder.len ..]);
    return out.items;
}

/// `tlz viz`: generates a self-contained single-file interactive HTML visualization.
pub fn runViz(
    a: std.mem.Allocator,
    io: std.Io,
    environ_map: *const std.process.Environ.Map,
    pr: *prep.Prep,
    opts: VizOpts,
) !u8 {
    const bundle = try buildBundleJson(
        a,
        io,
        environ_map,
        pr,
        "report",
        opts.spec_path,
        opts.repro_path,
        opts.mutate,
        opts.max_mutants,
        opts.max_states,
        opts.deadline_ns,
        opts.max_mem_bytes,
        opts.max_graph_nodes,
        opts.max_graph_edges,
        null,
    );
    const html = try renderHtml(a, bundle);

    const out_path = opts.out_path orelse blk: {
        const nm = if (pr.surface) |s| s.spec_name else pr.p.m.name;
        break :blk try std.fmt.allocPrint(a, "{s}.viz.html", .{nm});
    };

    if (std.mem.eql(u8, out_path, "-")) {
        var obuf: [16 * 1024]u8 = undefined;
        var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
        try fw.interface.writeAll(html);
        try fw.interface.flush();
        return 0;
    }

    if (std.fs.path.dirname(out_path)) |dir| {
        if (dir.len > 0) std.Io.Dir.cwd().createDirPath(io, dir) catch {};
    }
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = out_path, .data = html });

    var obuf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
    const w = &fw.interface;
    if (opts.json) {
        try w.writeAll("{\"status\":\"ok\",\"out\":");
        try rt.jsonStr(w, out_path);
        try w.print(",\"bytes\":{d},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ html.len, rt.version, rt.schema });
    } else {
        try w.print("Wrote interactive visualization to {s} ({d} bytes)\n", .{ out_path, html.len });
    }
    try w.flush();
    return 0;
}

/// Evaluates `POST /api/step` for Studio: returns live laws, enabled transitions
/// (registering new states in `session_states`), and `--why-not` failed guards
/// for every disabled action.
fn handleStudioStep(
    req_a: std.mem.Allocator,
    session_a: std.mem.Allocator,
    pr: *const prep.Prep,
    spec_path: []const u8,
    session_states: *std.ArrayList([]const V.Value),
    body: []const u8,
) ![]const u8 {
    const p = &pr.p;
    var state_id: usize = 0;
    if (body.len > 0) {
        if (std.json.parseFromSliceLeaky(std.json.Value, req_a, body, .{})) |jv| {
            if (jv == .object) {
                if (jv.object.get("stateId")) |sidv| {
                    if (sidv == .integer and sidv.integer >= 0) state_id = @intCast(sidv.integer);
                }
            }
        } else |_| {}
    }
    if (state_id >= session_states.items.len) {
        return "{\"ok\":false,\"error\":\"invalid stateId\"}";
    }
    const st = session_states.items[state_id];

    // Collect enabled transitions from `st`
    const col = try collectStepTransitions(req_a, p, st, 256);

    var out: std.Io.Writer.Allocating = .init(req_a);
    const w = &out.writer;
    try w.print("{{\"ok\":true,\"stateId\":{d},\"state\":", .{state_id});
    try format.writeStateJson(w, p, st);
    try w.writeAll(",\"stateText\":");
    try format.writeStateText(req_a, w, p, st);
    try w.writeAll(",\"laws\":");
    try writeStateLawsJson(req_a, w, p, st);

    // Track which actions had >= 1 enabled transition
    var enabled_acts: std.StringHashMapUnmanaged(void) = .empty;
    try w.writeAll(",\"transitions\":[");
    for (col.states.items, col.labels.items, col.params.items, 0..) |nst, lb, pm, ti| {
        if (ti > 0) try w.writeByte(',');
        const aname = E.stepName(p, lb, req_a);
        try enabled_acts.put(req_a, aname, {});

        // Register or find existing stateId in `session_states`
        var next_id: ?usize = null;
        for (session_states.items, 0..) |existing, ei| {
            if (stateEql(existing, nst)) {
                next_id = ei;
                break;
            }
        }
        if (next_id == null) {
            const duped = try session_a.alloc(V.Value, nst.len);
            for (nst, duped) |v, *d| d.* = try cloneValue(session_a, v);
            next_id = session_states.items.len;
            try session_states.append(session_a, duped);
        }

        try w.print("{{\"id\":{d},\"action\":", .{ti});
        try rt.jsonStr(w, aname);
        try w.writeAll(",\"args\":");
        try writeActionArgsJson(req_a, w, p, pm);
        try w.print(",\"nextStateId\":{d},\"changed\":[", .{next_id.?});
        var ch_first = true;
        for (st, nst, p.m.variables) |ov, nv, vnm| {
            if (!V.eql(ov, nv)) {
                if (!ch_first) try w.writeByte(',');
                ch_first = false;
                try rt.jsonStr(w, vnm);
            }
        }
        try w.writeAll("],\"nextState\":");
        try format.writeStateJson(w, p, nst);
        try w.writeByte('}');
    }
    try w.writeByte(']');

    // Collect `--why-not` failed guards for every declared action that is currently disabled
    try w.writeAll(",\"disabledActions\":[");
    var first_dis = true;
    const all_acts = try E.coverageActions(p, req_a);
    for (all_acts) |lb| {
        const aname = E.stepName(p, lb, req_a);
        if (enabled_acts.contains(aname)) continue;
        if (!first_dis) try w.writeByte(',');
        first_dis = false;
        try w.writeAll("{\"action\":");
        try rt.jsonStr(w, aname);
        try w.writeAll(",\"failedGuards\":[");
        if (findActionDefNode(p, aname)) |anode| {
            var fgs: std.ArrayList(evalcmd.FailedGuard) = .empty;
            evalcmd.collectFailedGuards(req_a, p, spec_path, 0, st, anode, null, aname, 0, &fgs) catch {};
            for (fgs.items, 0..) |fg, fi| {
                if (fi > 0) try w.writeByte(',');
                try w.writeAll("{\"expr\":");
                try rt.jsonStr(w, fg.expr);
                try w.print(",\"line\":{d},\"value\":", .{fg.line});
                var vb: std.Io.Writer.Allocating = .init(req_a);
                try V.format(fg.value, p.intern.names.items, &vb.writer);
                try rt.jsonStr(w, vb.written());
                try w.writeByte('}');
            }
        }
        try w.writeAll("]}");
    }
    try w.writeAll("]}");
    return out.written();
}

/// `tlz studio`: runs a local zero-dependency Zig HTTP server serving the
/// interactive Click-to-Step Simulator, live law evaluator, and `--why-not`
/// disabled-action diagnostics.
pub fn runStudio(
    a: std.mem.Allocator,
    io: std.Io,
    environ_map: *const std.process.Environ.Map,
    pr: *prep.Prep,
    opts: StudioOpts,
) !u8 {
    var session_arena = std.heap.ArenaAllocator.init(a);
    defer session_arena.deinit();
    const session_a = session_arena.allocator();

    var session_states: std.ArrayList([]const V.Value) = .empty;
    const initial_bundle = try buildBundleJson(
        session_a,
        io,
        environ_map,
        pr,
        "studio",
        opts.spec_path,
        opts.repro_path,
        opts.mutate,
        opts.max_mutants,
        opts.max_states,
        opts.deadline_ns,
        opts.max_mem_bytes,
        opts.max_graph_nodes,
        opts.max_graph_edges,
        &session_states,
    );
    const index_html = try renderHtml(session_a, initial_bundle);

    const addr: std.Io.net.IpAddress = .{ .ip4 = std.Io.net.Ip4Address.loopback(opts.port) };
    var server = try addr.listen(io, .{ .reuse_address = true });
    defer server.deinit(io);

    var obuf: [1024]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
    try fw.interface.print("tlz studio running at http://127.0.0.1:{d}  (spec: {s}, Ctrl-C to stop)\n", .{ opts.port, opts.spec_path });
    try fw.interface.flush();

    while (true) {
        var stream = server.accept(io) catch continue;
        defer stream.close(io);

        var rbuf: [16 * 1024]u8 = undefined;
        var wbuf: [16 * 1024]u8 = undefined;
        var sr = stream.reader(io, &rbuf);
        var sw = stream.writer(io, &wbuf);
        var http_srv = std.http.Server.init(&sr.interface, &sw.interface);

        var req = http_srv.receiveHead() catch continue;
        var req_arena = std.heap.ArenaAllocator.init(a);
        defer req_arena.deinit();
        const req_a = req_arena.allocator();

        const target_copy = req_a.dupe(u8, req.head.target) catch continue;
        const method = req.head.method;

        // Read optional POST body
        var body_slice: []const u8 = "";
        if (method == .POST) {
            var bbuf: [8 * 1024]u8 = undefined;
            if (req.readerExpectContinue(&bbuf)) |br| {
                body_slice = br.allocRemaining(req_a, .limited(256 * 1024)) catch "";
            } else |_| {}
        }

        const html_hdrs = [_]std.http.Header{
            .{ .name = "content-type", .value = "text/html; charset=utf-8" },
            .{ .name = "cache-control", .value = "no-store" },
        };
        const json_hdrs = [_]std.http.Header{
            .{ .name = "content-type", .value = "application/json; charset=utf-8" },
            .{ .name = "cache-control", .value = "no-store" },
        };

        if (std.mem.eql(u8, target_copy, "/") or std.mem.startsWith(u8, target_copy, "/?")) {
            req.respond(index_html, .{ .extra_headers = &html_hdrs }) catch {};
        } else if (std.mem.eql(u8, target_copy, "/api/health")) {
            req.respond("{\"ok\":true,\"mode\":\"studio\"}", .{ .extra_headers = &json_hdrs }) catch {};
        } else if (std.mem.eql(u8, target_copy, "/api/bundle")) {
            req.respond(initial_bundle, .{ .extra_headers = &json_hdrs }) catch {};
        } else if (std.mem.eql(u8, target_copy, "/api/step") and method == .POST) {
            const resp = handleStudioStep(req_a, session_a, pr, opts.spec_path, &session_states, body_slice) catch
                "{\"ok\":false,\"error\":\"step evaluation failed\"}";
            req.respond(resp, .{ .extra_headers = &json_hdrs }) catch {};
        } else if (std.mem.eql(u8, target_copy, "/api/audit") and method == .POST) {
            const fresh_bundle = buildBundleJson(
                req_a,
                io,
                environ_map,
                pr,
                "studio",
                opts.spec_path,
                opts.repro_path,
                true,
                opts.max_mutants,
                opts.max_states,
                opts.deadline_ns,
                opts.max_mem_bytes,
                opts.max_graph_nodes,
                opts.max_graph_edges,
                null,
            ) catch "{\"ok\":false,\"error\":\"audit failed\"}";
            req.respond(fresh_bundle, .{ .extra_headers = &json_hdrs }) catch {};
        } else {
            req.respond("{\"error\":\"not found\"}", .{ .status = .not_found, .extra_headers = &json_hdrs }) catch {};
        }
    }
}
