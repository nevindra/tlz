//! `tlz testgen`: generates a compact suite of action- or branch-coverage test
//! traces from a TLA+ or `.tlz` specification and exports them as JSON Lines
//! (round-trip compatible with `tlz conform`) or Apalache ITF JSON.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const rt = @import("rt.zig");
const conform = @import("conform.zig");
const format = @import("format.zig");
const Value = V.Value;

pub const Format = enum { jsonl, itf };
pub const Target = enum { actions, branches };

pub const Options = struct {
    coverage_target: Target = .actions,
    max_traces: usize = 20,
    max_depth: u64 = 30,
    max_states: u64 = 200_000,
    seed: u64 = 1,
    fmt: Format = .jsonl,
    out_dir: ?[]const u8 = null,
    json: bool = false,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
};

const NONE: u32 = std.math.maxInt(u32);
const fp_seed: u64 = 0x5eed_7a1a;
const var_seed: u64 = 0x7a1a_5eed;

const Node = struct {
    vals: []const Value,
    parent: u32,
    label: u32,
    args: []const Value,
    depth: u32,
    changed_mask: u64,
};

const StepRec = struct {
    vals: []const Value,
    label: u32,
    args: []const Value,
    changed_mask: u64,
};

const CandidateTrace = struct {
    steps: []const StepRec,
    targets: []const u64,
};

const BranchKey = struct {
    label: u32,
    changed_mask: u64,
};

fn targetKey(target: Target, label: u32, changed_mask: u64) u64 {
    return switch (target) {
        .actions => @as(u64, label),
        .branches => (@as(u64, label) << 32) ^ (changed_mask & 0xffff_ffff) ^ (changed_mask >> 32),
    };
}

fn changedMask(prev: []const Value, cur: []const Value) u64 {
    var mask: u64 = 0;
    for (prev, cur, 0..) |a, b, idx| {
        if (!V.eql(a, b)) {
            if (idx < 64) mask |= (@as(u64, 1) << @intCast(idx));
        }
    }
    return mask;
}

fn fpOf(vals: []const Value) u64 {
    var fp: u64 = fp_seed;
    for (vals) |v| fp = V.mix(fp, V.hash(var_seed, v));
    return fp;
}

const Eng = struct {
    a: std.mem.Allocator,
    io: std.Io,
    p: *const E.Program,
    o: Options,
    nvars: usize,
    root: ?*ast.Def,
    nodes: std.ArrayList(Node) = .empty,
    seen: std.AutoHashMapUnmanaged(u64, u32) = .empty,
    buf: std.ArrayList(u8) = .empty,
    trail: []u32,
    same: []bool,
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    hit_bound: bool = false,

    /// First witness step (parent node idx + step record) that reached each target key.
    target_witness: std.AutoArrayHashMapUnmanaged(u64, struct { parent: u32, step: StepRec }) = .empty,
    /// Action labels observed during exploration.
    covered_labels: std.AutoHashMapUnmanaged(u32, void) = .empty,

    fn keep(e: *Eng, vals: []const Value) ![]const Value {
        if (vals.len == 0) return &.{};
        e.buf.clearRetainingCapacity();
        for (vals) |v| try V.serialize(&e.buf, e.a, v);
        var rd = V.Reader{ .b = e.buf.items };
        const out = try e.a.alloc(Value, vals.len);
        for (out) |*v| v.* = try rd.read(e.a);
        return out;
    }

    fn outside(e: *Eng, c: *E.Ctx, vals: []const Value, init_mode: bool) !bool {
        if (!init_mode) for (e.p.action_constraints) |n| {
            if (!try c.evalBool(n, null)) return true;
        };
        var ic = E.Ctx{ .p = e.p, .a = c.a, .cur = vals, .next = &.{}, .level = 2 };
        for (e.p.constraints) |n| {
            if (!try ic.evalBool(n, null)) return true;
        }
        return false;
    }

    fn checkBounds(e: *Eng) bool {
        if (e.o.deadline_ns) |dl| {
            if (std.Io.Timestamp.now(e.io, .awake).nanoseconds >= dl) {
                e.hit_bound = true;
                return true;
            }
        }
        if (e.o.max_mem_bytes) |lim| {
            if (rt.currentRssBytes() >= lim) {
                e.hit_bound = true;
                return true;
            }
        }
        return false;
    }

    fn recordWitness(e: *Eng, parent: u32, label: u32, args: []const Value, vals: []const Value, cmask: u64) !void {
        if (label != 0 and label != E.init_label) {
            try e.covered_labels.put(e.a, label, {});
        }
        const tk = targetKey(e.o.coverage_target, label, cmask);
        const g = try e.target_witness.getOrPut(e.a, tk);
        if (!g.found_existing) {
            g.value_ptr.* = .{
                .parent = parent,
                .step = .{
                    .vals = try e.keep(vals),
                    .label = label,
                    .args = try e.keep(args),
                    .changed_mask = cmask,
                },
            };
        }
    }
};

const BfsSink = struct {
    e: *Eng,
    parent: u32,
    depth: u32,
    init_mode: bool,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const s: *BfsSink = @ptrCast(@alignCast(ctx));
        const e = s.e;
        const vals = try c.a.alloc(Value, c.next.len);
        for (c.next, vals, 0..) |nv, *v, i| {
            v.* = nv orelse {
                c.err_msg = std.fmt.allocPrint(c.a, "successor state does not assign variable '{s}'", .{e.p.var_names[i]}) catch "";
                return error.EvalFailed;
            };
        }
        if (try e.outside(c, vals, s.init_mode)) return;
        const label: u32 = if (s.init_mode) E.init_label else c.cov_label;
        const args = c.cov_args;
        const cmask: u64 = if (s.init_mode) 0 else changedMask(e.nodes.items[s.parent].vals, vals);

        // Always record action/branch witness even if destination state was already visited.
        if (!s.init_mode) {
            try e.recordWitness(s.parent, label, args, vals, cmask);
        }

        if (e.nodes.items.len >= e.o.max_states) {
            e.hit_bound = true;
            return;
        }
        const fp = fpOf(vals);
        const g = try e.seen.getOrPut(e.a, fp);
        if (g.found_existing) return;
        const idx: u32 = @intCast(e.nodes.items.len);
        g.value_ptr.* = idx;
        try e.nodes.append(e.a, .{
            .vals = try e.keep(vals),
            .parent = s.parent,
            .label = label,
            .args = try e.keep(args),
            .depth = s.depth,
            .changed_mask = cmask,
        });
    }
};

const StepCollector = struct {
    e: *Eng,
    cur: []const Value,
    out: *std.ArrayList(StepRec),

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const s: *StepCollector = @ptrCast(@alignCast(ctx));
        const e = s.e;
        const vals = try c.a.alloc(Value, c.next.len);
        for (c.next, vals, 0..) |nv, *v, i| {
            v.* = nv orelse {
                c.err_msg = std.fmt.allocPrint(c.a, "successor state does not assign variable '{s}'", .{e.p.var_names[i]}) catch "";
                return error.EvalFailed;
            };
        }
        if (try e.outside(c, vals, false)) return;
        const cmask = changedMask(s.cur, vals);
        try s.out.append(e.a, .{
            .vals = try e.keep(vals),
            .label = c.cov_label,
            .args = try e.keep(c.cov_args),
            .changed_mask = cmask,
        });
    }
};

fn expandOne(e: *Eng, parent: ?u32, sink_ctx: *anyopaque, emit_fn: *const fn (*anyopaque, *E.Ctx) anyerror!void) !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const sa = arena.allocator();
    const next = try sa.alloc(?Value, e.nvars);
    @memset(next, null);
    var c = E.Ctx{
        .p = e.p,
        .a = sa,
        .cur = if (parent) |idx| e.nodes.items[idx].vals else &.{},
        .next = next,
        .init_mode = parent == null,
        .trail = e.trail,
        .same = e.same,
        .level = if (parent == null) 1 else 2,
        .cov_on = parent != null,
        .cov_root = e.root,
    };
    const body = if (parent == null) e.p.init else e.p.next;
    c.act(body, null, null, .{ .ctx = sink_ctx, .emit = emit_fn }) catch |er| {
        if (er == error.EvalFailed) {
            e.err_msg = e.a.dupe(u8, c.err_msg) catch "";
            e.err_line = c.err_line;
        }
        return er;
    };
}

fn expandValues(e: *Eng, cur_vals: []const Value, out: *std.ArrayList(StepRec)) !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const sa = arena.allocator();
    const next = try sa.alloc(?Value, e.nvars);
    @memset(next, null);
    var c = E.Ctx{
        .p = e.p,
        .a = sa,
        .cur = cur_vals,
        .next = next,
        .init_mode = false,
        .trail = e.trail,
        .same = e.same,
        .level = 2,
        .cov_on = true,
        .cov_root = e.root,
    };
    var col = StepCollector{ .e = e, .cur = cur_vals, .out = out };
    c.act(e.p.next, null, null, .{ .ctx = &col, .emit = StepCollector.emit }) catch |er| {
        if (er == error.EvalFailed) {
            e.err_msg = e.a.dupe(u8, c.err_msg) catch "";
            e.err_line = c.err_line;
        }
        return er;
    };
}

fn reconstructPath(e: *Eng, parent_idx: u32, last_step: StepRec) ![]StepRec {
    var rev: std.ArrayList(StepRec) = .empty;
    try rev.append(e.a, last_step);
    var cur = parent_idx;
    while (cur != NONE) {
        const nd = e.nodes.items[cur];
        try rev.append(e.a, .{
            .vals = nd.vals,
            .label = nd.label,
            .args = nd.args,
            .changed_mask = nd.changed_mask,
        });
        cur = nd.parent;
    }
    std.mem.reverse(StepRec, rev.items);
    return rev.items;
}

fn traceTargets(a: std.mem.Allocator, steps: []const StepRec, target: Target) ![]const u64 {
    var set: std.AutoArrayHashMapUnmanaged(u64, void) = .empty;
    for (steps[1..]) |st| {
        const tk = targetKey(target, st.label, st.changed_mask);
        try set.put(a, tk, {});
    }
    return try a.dupe(u64, set.keys());
}

/// Extend a trace greedily up to `max_depth` to pick up additional uncovered targets
/// along the way so fewer traces are needed overall.
fn greedyExtend(
    e: *Eng,
    base: []const StepRec,
    global_covered: *const std.AutoHashMapUnmanaged(u64, void),
    rng: std.Random,
) ![]const StepRec {
    var steps: std.ArrayList(StepRec) = .empty;
    try steps.appendSlice(e.a, base);
    var local_cov: std.AutoHashMapUnmanaged(u64, void) = .empty;
    for (base[1..]) |st| {
        try local_cov.put(e.a, targetKey(e.o.coverage_target, st.label, st.changed_mask), {});
    }

    var succs: std.ArrayList(StepRec) = .empty;
    while (steps.items.len - 1 < e.o.max_depth) {
        if (e.checkBounds()) break;
        succs.clearRetainingCapacity();
        expandValues(e, steps.items[steps.items.len - 1].vals, &succs) catch break;
        if (succs.items.len == 0) break;

        // Look for any successor hitting a target not yet covered globally or locally.
        var best_idx: ?usize = null;
        var tie_count: usize = 0;
        for (succs.items, 0..) |st, si| {
            const tk = targetKey(e.o.coverage_target, st.label, st.changed_mask);
            if (!global_covered.contains(tk) and !local_cov.contains(tk)) {
                tie_count += 1;
                if (best_idx == null or rng.uintLessThan(usize, tie_count) == 0) {
                    best_idx = si;
                }
            }
        }
        const pick = best_idx orelse break;
        const chosen = succs.items[pick];
        try steps.append(e.a, chosen);
        const tk = targetKey(e.o.coverage_target, chosen.label, chosen.changed_mask);
        try local_cov.put(e.a, tk, {});
        if (chosen.label != 0 and chosen.label != E.init_label) {
            try e.covered_labels.put(e.a, chosen.label, {});
        }
    }
    return steps.items;
}

/// Seeded random walks when BFS hit `max_states` with uncovered actions remaining.
fn runRandomWalkBooster(
    e: *Eng,
    all_static_labels: []const u32,
    candidates: *std.ArrayList(CandidateTrace),
    rng: std.Random,
) !void {
    if (e.nodes.items.len == 0) return;
    // Collect initial nodes
    var init_nodes: std.ArrayList(u32) = .empty;
    for (e.nodes.items, 0..) |nd, idx| {
        if (nd.parent == NONE) try init_nodes.append(e.a, @intCast(idx));
    }
    if (init_nodes.items.len == 0) return;

    const max_walks: usize = 64;
    var succs: std.ArrayList(StepRec) = .empty;
    for (0..max_walks) |_| {
        if (e.checkBounds()) break;
        // Stop early if all static actions are covered
        var all_done = true;
        for (all_static_labels) |lbl| {
            if (!e.covered_labels.contains(lbl)) {
                all_done = false;
                break;
            }
        }
        if (all_done) break;

        const init_idx = init_nodes.items[rng.uintLessThan(usize, init_nodes.items.len)];
        const init_nd = e.nodes.items[init_idx];
        var walk: std.ArrayList(StepRec) = .empty;
        try walk.append(e.a, .{
            .vals = init_nd.vals,
            .label = E.init_label,
            .args = &.{},
            .changed_mask = 0,
        });
        var found_new = false;
        while (walk.items.len - 1 < e.o.max_depth) {
            succs.clearRetainingCapacity();
            expandValues(e, walk.items[walk.items.len - 1].vals, &succs) catch break;
            if (succs.items.len == 0) break;
            // Prefer uncovered actions if immediately enabled
            var pick: ?usize = null;
            var novel_count: usize = 0;
            for (succs.items, 0..) |st, si| {
                const tk = targetKey(e.o.coverage_target, st.label, st.changed_mask);
                if (!e.target_witness.contains(tk)) {
                    novel_count += 1;
                    if (pick == null or rng.uintLessThan(usize, novel_count) == 0) pick = si;
                }
            }
            const chosen = succs.items[pick orelse rng.uintLessThan(usize, succs.items.len)];
            try walk.append(e.a, chosen);
            const tk = targetKey(e.o.coverage_target, chosen.label, chosen.changed_mask);
            if (!e.target_witness.contains(tk)) {
                try e.target_witness.put(e.a, tk, .{ .parent = NONE, .step = chosen });
                found_new = true;
            }
            if (chosen.label != 0 and chosen.label != E.init_label) {
                try e.covered_labels.put(e.a, chosen.label, {});
            }
        }
        if (found_new and walk.items.len > 1) {
            const tks = try traceTargets(e.a, walk.items, e.o.coverage_target);
            try candidates.append(e.a, .{ .steps = walk.items, .targets = tks });
        }
    }
}

fn writeTraceJsonl(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, steps: []const StepRec) !void {
    for (steps, 0..) |st, k| {
        if (k == 0) {
            try w.writeAll("{\"state\":");
            try format.writeStateJson(w, p, st.vals);
            try w.writeAll("}\n");
        } else {
            try w.writeAll("{\"action\":");
            try rt.jsonStr(w, E.stepName(p, st.label, a));
            try w.writeAll(",\"params\":[");
            for (st.args, 0..) |arg, ai| {
                if (ai > 0) try w.writeByte(',');
                try conform.writeValueJson(p.intern.names.items, w, arg);
            }
            try w.writeAll("],\"changed\":[");
            var cn: usize = 0;
            for (st.vals, steps[k - 1].vals, p.m.variables) |cur_v, prev_v, vname| {
                if (!V.eql(cur_v, prev_v)) {
                    if (cn > 0) try w.writeByte(',');
                    try rt.jsonStr(w, vname);
                    cn += 1;
                }
            }
            try w.writeAll("],\"state\":");
            try format.writeStateJson(w, p, st.vals);
            try w.writeAll("}\n");
        }
    }
}

fn writeTraceItfFromSteps(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, steps: []const StepRec) !void {
    const raw = try a.alloc([]const Value, steps.len);
    for (steps, raw) |st, *dst| dst.* = st.vals;
    try format.writeTraceItf(w, p, raw);
}

pub fn run(a: std.mem.Allocator, io: std.Io, p: *const E.Program, o: Options) !u8 {
    const nvars = p.m.variables.len;
    const trail = try a.alloc(u32, nvars);
    const same = try a.alloc(bool, nvars);
    var eng = Eng{
        .a = a,
        .io = io,
        .p = p,
        .o = o,
        .nvars = nvars,
        .root = E.coverageRoot(p),
        .trail = trail,
        .same = same,
    };

    const static_labels = try E.coverageActions(p, a);

    // 1. Expand initial states
    var init_sink = BfsSink{ .e = &eng, .parent = NONE, .depth = 0, .init_mode = true };
    expandOne(&eng, null, &init_sink, BfsSink.emit) catch |er| {
        const rep = format.Rep{ .a = a, .io = io, .json = o.json };
        if (er == error.EvalFailed) {
            return rep.failAt("semantic", 255, .{ .line = ast.localLine(eng.err_line) }, "{s}", .{eng.err_msg});
        }
        return er;
    };

    // 2. Bounded BFS up to max_depth and max_states
    var head: usize = 0;
    while (head < eng.nodes.items.len) : (head += 1) {
        if (eng.checkBounds()) break;
        const nd = eng.nodes.items[head];
        if (nd.depth >= o.max_depth) continue;
        var step_sink = BfsSink{ .e = &eng, .parent = @intCast(head), .depth = nd.depth + 1, .init_mode = false };
        expandOne(&eng, @intCast(head), &step_sink, BfsSink.emit) catch |er| {
            const rep = format.Rep{ .a = a, .io = io, .json = o.json };
            if (er == error.EvalFailed) {
                return rep.failAt("semantic", 255, .{ .line = ast.localLine(eng.err_line) }, "{s}", .{eng.err_msg});
            }
            return er;
        };
    }

    // 3. Build candidate traces from BFS witnesses + greedy extensions
    var prng = std.Random.DefaultPrng.init(o.seed);
    const rng = prng.random();
    var candidates: std.ArrayList(CandidateTrace) = .empty;
    var empty_cov: std.AutoHashMapUnmanaged(u64, void) = .empty;
    for (eng.target_witness.values()) |wit| {
        if (wit.parent == NONE) continue;
        const base = try reconstructPath(&eng, wit.parent, wit.step);
        const base_targets = try traceTargets(a, base, o.coverage_target);
        try candidates.append(a, .{ .steps = base, .targets = base_targets });

        // Also build an extended candidate that greedily picks up additional actions
        const ext = try greedyExtend(&eng, base, &empty_cov, rng);
        if (ext.len > base.len) {
            const ext_targets = try traceTargets(a, ext, o.coverage_target);
            try candidates.append(a, .{ .steps = ext, .targets = ext_targets });
        }
    }

    // 4. If BFS hit a bound and some static actions remain uncovered, run seeded random walks
    if (eng.hit_bound) {
        try runRandomWalkBooster(&eng, static_labels, &candidates, rng);
    }

    // 5. Greedy set cover to select a minimal suite (<= max_traces)
    var selected: std.ArrayList([]const StepRec) = .empty;
    var covered_targets: std.AutoHashMapUnmanaged(u64, void) = .empty;
    const used = try a.alloc(bool, candidates.items.len);
    @memset(used, false);

    while (selected.items.len < o.max_traces) {
        var best_i: ?usize = null;
        var best_gain: usize = 0;
        var best_len: usize = std.math.maxInt(usize);
        for (candidates.items, 0..) |cand, ci| {
            if (used[ci]) continue;
            var gain: usize = 0;
            for (cand.targets) |tk| {
                if (!covered_targets.contains(tk)) gain += 1;
            }
            if (gain == 0) continue;
            if (gain > best_gain or (gain == best_gain and cand.steps.len < best_len)) {
                best_gain = gain;
                best_len = cand.steps.len;
                best_i = ci;
            }
        }
        const pick = best_i orelse break;
        used[pick] = true;
        // Extend the selected trace once more against currently uncovered targets if possible
        const chosen = candidates.items[pick];
        try selected.append(a, chosen.steps);
        for (chosen.targets) |tk| try covered_targets.put(a, tk, {});
    }

    // If the spec has initial states but zero actions fired (e.g. stutter-only / 0 actions),
    // export a single init-state trace when max_traces > 0.
    if (selected.items.len == 0 and eng.nodes.items.len > 0 and o.max_traces > 0) {
        const one = try a.alloc(StepRec, 1);
        one[0] = .{ .vals = eng.nodes.items[0].vals, .label = E.init_label, .args = &.{}, .changed_mask = 0 };
        try selected.append(a, one);
    }

    // 6. Compute action coverage of the selected suite
    var suite_actions: std.StringHashMapUnmanaged(void) = .empty;
    for (selected.items) |tr| {
        for (tr[1..]) |st| {
            const nm = E.stepName(p, st.label, a);
            try suite_actions.put(a, nm, {});
        }
    }

    // Unique static action names
    var all_action_names: std.ArrayList([]const u8) = .empty;
    var seen_names: std.StringHashMapUnmanaged(void) = .empty;
    for (static_labels) |lbl| {
        const nm = E.stepName(p, lbl, a);
        const g = try seen_names.getOrPut(a, nm);
        if (!g.found_existing) try all_action_names.append(a, nm);
    }
    // Include any dynamically observed action labels not in static list
    var lit = suite_actions.keyIterator();
    while (lit.next()) |kp| {
        const g = try seen_names.getOrPut(a, kp.*);
        if (!g.found_existing) try all_action_names.append(a, kp.*);
    }

    var uncovered: std.ArrayList([]const u8) = .empty;
    var actions_covered: usize = 0;
    for (all_action_names.items) |nm| {
        if (suite_actions.contains(nm)) {
            actions_covered += 1;
        } else {
            try uncovered.append(a, nm);
        }
    }

    // 7. Export trace files if -out was given
    var written_files: std.ArrayList([]const u8) = .empty;
    if (o.out_dir) |dir| {
        std.Io.Dir.cwd().createDirPath(io, dir) catch |er| {
            const rep = format.Rep{ .a = a, .io = io, .json = o.json };
            return rep.fail("config", 151, "cannot create output directory '{s}': {s}", .{ dir, @errorName(er) });
        };
        const trimmed = std.mem.trimEnd(u8, dir, "/");
        const ext = switch (o.fmt) {
            .jsonl => "jsonl",
            .itf => "itf.json",
        };
        for (selected.items, 0..) |tr, ti| {
            const fpath = if (trimmed.len > 0)
                try std.fmt.allocPrint(a, "{s}/trace_{d:0>3}.{s}", .{ trimmed, ti + 1, ext })
            else
                try std.fmt.allocPrint(a, "trace_{d:0>3}.{s}", .{ ti + 1, ext });
            var aw: std.Io.Writer.Allocating = .init(a);
            defer aw.deinit();
            switch (o.fmt) {
                .jsonl => try writeTraceJsonl(a, &aw.writer, p, tr),
                .itf => try writeTraceItfFromSteps(a, &aw.writer, p, tr),
            }
            std.Io.Dir.cwd().writeFile(io, .{ .sub_path = fpath, .data = aw.written() }) catch |er| {
                const rep = format.Rep{ .a = a, .io = io, .json = o.json };
                return rep.fail("config", 151, "cannot write trace file '{s}': {s}", .{ fpath, @errorName(er) });
            };
            try written_files.append(a, fpath);
        }
    }

    // 8. Print output
    var outbuf: [8192]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &outbuf);
    const w = &fw.interface;
    if (o.json) {
        try w.print("{{\"status\":\"ok\",\"traces\":{d},\"actionsCovered\":{d},\"actionsTotal\":{d},\"uncovered\":[", .{
            selected.items.len,
            actions_covered,
            all_action_names.items.len,
        });
        for (uncovered.items, 0..) |u, ui| {
            if (ui > 0) try w.writeByte(',');
            try rt.jsonStr(w, u);
        }
        try w.writeByte(']');
        if (o.coverage_target == .branches) {
            try w.print(",\"branchesCovered\":{d},\"branchesTotal\":{d}", .{ covered_targets.count(), eng.target_witness.count() });
        }
        if (o.out_dir) |dir| {
            try w.writeAll(",\"outDir\":");
            try rt.jsonStr(w, dir);
            try w.writeAll(",\"files\":[");
            for (written_files.items, 0..) |fp, fi| {
                if (fi > 0) try w.writeByte(',');
                try rt.jsonStr(w, fp);
            }
            try w.writeByte(']');
        }
        try w.print(",\"format\":\"{s}\",\"coverageTarget\":\"{s}\",\"exploredStates\":{d}", .{
            @tagName(o.fmt),
            @tagName(o.coverage_target),
            eng.nodes.items.len,
        });
        try format.jsonTail(w);
        try w.writeAll("}\n");
    } else {
        try w.print("Generated {d} trace(s) covering {d}/{d} action(s)", .{
            selected.items.len,
            actions_covered,
            all_action_names.items.len,
        });
        if (o.coverage_target == .branches) {
            try w.print(" ({d}/{d} branch(es))", .{ covered_targets.count(), eng.target_witness.count() });
        }
        if (o.out_dir) |dir| {
            try w.print(" -> {s}", .{dir});
        }
        try w.writeByte('\n');
        if (uncovered.items.len > 0) {
            try w.writeAll("Uncovered actions:");
            for (uncovered.items) |u| try w.print(" {s}", .{u});
            try w.writeByte('\n');
        }
    }
    try w.flush();
    return 0;
}
