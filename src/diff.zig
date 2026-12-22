//! `tlz diff`: compares two versions of a TLA+ or `.tlz` specification:
//!   - Structural diff (constants, variables, invariants, static actions)
//!   - Reachability & action-coverage diff (distinct/generated/depth, newlyDead/newlyEnabled)
//!   - Optional `--check-refinement` checking that every initial state and
//!     non-stuttering step of NewSpec (projected onto OldSpec's variables) is
//!     permitted by OldSpec.

const std = @import("std");
const ast = @import("ast.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const check = @import("check.zig");
const format = @import("format.zig");
const rt = @import("rt.zig");
const Value = V.Value;

pub const Options = struct {
    old_path: []const u8,
    new_path: []const u8,
    check_refinement: bool = false,
    workers: usize = 1,
    check_deadlock_old: bool = true,
    check_deadlock_new: bool = true,
    max_states: ?u64 = null,
    max_depth: ?u64 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    json: bool = false,
};

const StrDiff = struct {
    added: []const []const u8,
    removed: []const []const u8,
};

fn diffStrings(a: std.mem.Allocator, old_list: []const []const u8, new_list: []const []const u8) !StrDiff {
    var old_set: std.StringHashMapUnmanaged(void) = .empty;
    var new_set: std.StringHashMapUnmanaged(void) = .empty;
    for (old_list) |s| try old_set.put(a, s, {});
    for (new_list) |s| try new_set.put(a, s, {});

    var added: std.ArrayList([]const u8) = .empty;
    var removed: std.ArrayList([]const u8) = .empty;
    var seen_add: std.StringHashMapUnmanaged(void) = .empty;
    var seen_rem: std.StringHashMapUnmanaged(void) = .empty;

    for (new_list) |s| {
        if (!old_set.contains(s)) {
            const g = try seen_add.getOrPut(a, s);
            if (!g.found_existing) try added.append(a, s);
        }
    }
    for (old_list) |s| {
        if (!new_set.contains(s)) {
            const g = try seen_rem.getOrPut(a, s);
            if (!g.found_existing) try removed.append(a, s);
        }
    }
    return .{ .added = added.items, .removed = removed.items };
}

fn staticActionNames(a: std.mem.Allocator, p: *const E.Program) ![]const []const u8 {
    const labels = try E.coverageActions(p, a);
    var out: std.ArrayList([]const u8) = .empty;
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    for (labels) |lbl| {
        const nm = E.stepName(p, lbl, a);
        const g = try seen.getOrPut(a, nm);
        if (!g.found_existing) try out.append(a, nm);
    }
    return out.items;
}

fn outcomeName(res: check.Result) []const u8 {
    return switch (res.outcome) {
        .ok => "ok",
        .invariant => "invariant",
        .deadlock => "deadlock",
        .property => if (res.prop_kind == .action_box) "action-property" else "liveness",
        .eval_error => "error",
        .budget, .bound => "incomplete",
    };
}

// --------------------------------------------------------- Refinement checker

const NONE: u32 = std.math.maxInt(u32);
const fp_seed: u64 = 0x5eed_7a1a;
const var_seed: u64 = 0x7a1a_5eed;

fn fpOf(vals: []const Value) u64 {
    var fp: u64 = fp_seed;
    for (vals) |v| fp = V.mix(fp, V.hash(var_seed, v));
    return fp;
}

fn statesEql(a: []const Value, b: []const Value) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| if (!V.eql(x, y)) return false;
    return true;
}

/// Remaps string and model-value intern IDs from `src_intern` into `dst_intern`,
/// preserving canonical set/function ordering required by `V.eql` and `V.hash`.
fn remapValue(a: std.mem.Allocator, v: Value, src_names: []const []const u8, dst_intern: *E.Interner) !Value {
    return switch (v) {
        .boolean, .int => v,
        .str => |id| .{ .str = try dst_intern.id(a, src_names[id]) },
        .model => |id| .{ .model = try dst_intern.id(a, src_names[id]) },
        .seq => |xs| blk: {
            const out = try a.alloc(Value, xs.len);
            for (xs, out) |x, *d| d.* = try remapValue(a, x, src_names, dst_intern);
            break :blk .{ .seq = out };
        },
        .set => |xs| blk: {
            const out = try a.alloc(Value, xs.len);
            for (xs, out) |x, *d| d.* = try remapValue(a, x, src_names, dst_intern);
            break :blk .{ .set = V.normalize(out) };
        },
        .func => |f| blk: {
            const Pair = struct { k: Value, v: Value };
            const pairs = try a.alloc(Pair, f.keys.len);
            for (f.keys, f.vals, pairs) |k, val, *p| {
                p.* = .{
                    .k = try remapValue(a, k, src_names, dst_intern),
                    .v = try remapValue(a, val, src_names, dst_intern),
                };
            }
            std.mem.sort(Pair, pairs, {}, struct {
                fn lt(_: void, x: Pair, y: Pair) bool {
                    return V.cmp(x.k, y.k) == .lt;
                }
            }.lt);
            const ks = try a.alloc(Value, pairs.len);
            const vs = try a.alloc(Value, pairs.len);
            for (pairs, ks, vs) |p, *dk, *dv| {
                dk.* = p.k;
                dv.* = p.v;
            }
            const fp = try a.create(V.Func);
            fp.* = .{ .keys = ks, .vals = vs };
            V.shaped(fp);
            break :blk .{ .func = fp };
        },
    };
}

const RefNode = struct {
    vals: []const Value,
    parent: u32,
    label: u32,
    depth: u32,
};

const RefStatus = enum { holds, violated, incomplete, incompatible };

const RefResult = struct {
    status: RefStatus,
    message: ?[]const u8 = null,
    trace: ?[]const []const Value = null,
    labels: ?[]const u32 = null,
    checked_states: u64 = 0,
    checked_steps: u64 = 0,
};

const StateCollector = struct {
    a: std.mem.Allocator,
    p: *const E.Program,
    init_mode: bool,
    buf: *std.ArrayList(u8),
    out: *std.ArrayList([]const Value),
    labels: ?*std.ArrayList(u32) = null,

    fn keep(s: *StateCollector, vals: []const Value) ![]const Value {
        s.buf.clearRetainingCapacity();
        for (vals) |v| try V.serialize(s.buf, s.a, v);
        var rd = V.Reader{ .b = s.buf.items };
        const res = try s.a.alloc(Value, vals.len);
        for (res) |*dst| dst.* = try rd.read(s.a);
        return res;
    }

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const s: *StateCollector = @ptrCast(@alignCast(ctx));
        const vals = try c.a.alloc(Value, c.next.len);
        for (c.next, vals, 0..) |nv, *v, i| {
            v.* = nv orelse {
                c.err_msg = std.fmt.allocPrint(c.a, "successor state does not assign variable '{s}'", .{s.p.var_names[i]}) catch "";
                return error.EvalFailed;
            };
        }
        if (!s.init_mode) for (s.p.action_constraints) |n| {
            if (!try c.evalBool(n, null)) return;
        };
        var ic = E.Ctx{ .p = s.p, .a = c.a, .cur = vals, .next = &.{}, .level = 2 };
        for (s.p.constraints) |n| {
            if (!try ic.evalBool(n, null)) return;
        }
        try s.out.append(s.a, try s.keep(vals));
        if (s.labels) |ls| try ls.append(s.a, if (s.init_mode) E.init_label else c.cov_label);
    }
};

fn evalStates(
    a: std.mem.Allocator,
    p: *const E.Program,
    cur: ?[]const Value,
    trail: []u32,
    same: []bool,
    buf: *std.ArrayList(u8),
    out: *std.ArrayList([]const Value),
    labels: ?*std.ArrayList(u32),
) !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const sa = arena.allocator();
    const next = try sa.alloc(?Value, p.m.variables.len);
    @memset(next, null);
    var c = E.Ctx{
        .p = p,
        .a = sa,
        .cur = cur orelse &.{},
        .next = next,
        .init_mode = cur == null,
        .trail = trail,
        .same = same,
        .level = if (cur == null) 1 else 2,
        .cov_on = cur != null and labels != null,
        .cov_root = if (labels != null) E.coverageRoot(p) else null,
    };
    var col = StateCollector{
        .a = a,
        .p = p,
        .init_mode = cur == null,
        .buf = buf,
        .out = out,
        .labels = labels,
    };
    const body = if (cur == null) p.init else p.next;
    try c.act(body, null, null, .{ .ctx = &col, .emit = StateCollector.emit });
}

fn checkRefinement(
    a: std.mem.Allocator,
    io: std.Io,
    old_p: *E.Program,
    new_p: *const E.Program,
    o: Options,
) !RefResult {
    // Map each OldSpec variable to its index in NewSpec.
    const old_nvars = old_p.m.variables.len;
    const var_map = try a.alloc(usize, old_nvars);
    for (old_p.m.variables, 0..) |ov, oi| {
        const ni = for (new_p.m.variables, 0..) |nv, k| {
            if (std.mem.eql(u8, ov, nv)) break k;
        } else {
            return .{
                .status = .incompatible,
                .message = try std.fmt.allocPrint(a, "old variable '{s}' does not exist in new spec", .{ov}),
            };
        };
        var_map[oi] = ni;
    }

    const old_trail = try a.alloc(u32, old_nvars);
    const old_same = try a.alloc(bool, old_nvars);
    const new_trail = try a.alloc(u32, new_p.m.variables.len);
    const new_same = try a.alloc(bool, new_p.m.variables.len);
    var old_buf: std.ArrayList(u8) = .empty;
    var new_buf: std.ArrayList(u8) = .empty;

    // 1. Collect all initial states of OldSpec.
    var old_inits: std.ArrayList([]const Value) = .empty;
    try evalStates(a, old_p, null, old_trail, old_same, &old_buf, &old_inits, null);
    var old_init_fps: std.AutoHashMapUnmanaged(u64, std.ArrayList([]const Value)) = .empty;
    for (old_inits.items) |st| {
        const fp = fpOf(st);
        const g = try old_init_fps.getOrPut(a, fp);
        if (!g.found_existing) g.value_ptr.* = .empty;
        try g.value_ptr.append(a, st);
    }

    // Cache: old state fp -> list of valid next old states (avoid recomputing OldSpec.next)
    const OldSuccCacheEntry = struct {
        src: []const Value,
        succs: []const []const Value,
    };
    var old_succ_cache: std.AutoHashMapUnmanaged(u64, std.ArrayList(OldSuccCacheEntry)) = .empty;

    // 2. BFS over NewSpec.
    var new_inits: std.ArrayList([]const Value) = .empty;
    try evalStates(a, new_p, null, new_trail, new_same, &new_buf, &new_inits, null);

    var nodes: std.ArrayList(RefNode) = .empty;
    var seen_new: std.AutoHashMapUnmanaged(u64, u32) = .empty;

    for (new_inits.items) |st| {
        // Project st -> old variables
        const proj = try a.alloc(Value, old_nvars);
        for (var_map, 0..) |ni, oi| {
            proj[oi] = try remapValue(a, st[ni], new_p.intern.names.items, &old_p.intern);
        }
        const pfp = fpOf(proj);
        var matched = false;
        if (old_init_fps.get(pfp)) |bucket| {
            for (bucket.items) |ost| {
                if (statesEql(ost, proj)) {
                    matched = true;
                    break;
                }
            }
        }
        if (!matched) {
            const tr = try a.alloc([]const Value, 1);
            tr[0] = st;
            const ls = try a.alloc(u32, 1);
            ls[0] = E.init_label;
            return .{
                .status = .violated,
                .message = "initial state of new spec is not an initial state of old spec",
                .trace = tr,
                .labels = ls,
                .checked_states = nodes.items.len,
            };
        }
        const nfp = fpOf(st);
        const g = try seen_new.getOrPut(a, nfp);
        if (!g.found_existing) {
            g.value_ptr.* = @intCast(nodes.items.len);
            try nodes.append(a, .{ .vals = st, .parent = NONE, .label = E.init_label, .depth = 0 });
        }
    }

    var steps_checked: u64 = 0;
    var head: usize = 0;
    var succ_vals: std.ArrayList([]const Value) = .empty;
    var succ_labels: std.ArrayList(u32) = .empty;

    while (head < nodes.items.len) : (head += 1) {
        if (o.deadline_ns) |dl| {
            if (std.Io.Timestamp.now(io, .awake).nanoseconds >= dl) {
                return .{ .status = .incomplete, .checked_states = nodes.items.len, .checked_steps = steps_checked };
            }
        }
        if (o.max_mem_bytes) |lim| {
            if (rt.currentRssBytes() >= lim) {
                return .{ .status = .incomplete, .checked_states = nodes.items.len, .checked_steps = steps_checked };
            }
        }
        if (o.max_states) |ms| {
            if (nodes.items.len >= ms) {
                return .{ .status = .incomplete, .checked_states = nodes.items.len, .checked_steps = steps_checked };
            }
        }
        const nd = nodes.items[head];
        if (o.max_depth) |md| {
            if (nd.depth >= md) continue;
        }

        // Project source state to OldSpec
        const proj_src = try a.alloc(Value, old_nvars);
        for (var_map, 0..) |ni, oi| {
            proj_src[oi] = try remapValue(a, nd.vals[ni], new_p.intern.names.items, &old_p.intern);
        }
        const src_fp = fpOf(proj_src);

        succ_vals.clearRetainingCapacity();
        succ_labels.clearRetainingCapacity();
        try evalStates(a, new_p, nd.vals, new_trail, new_same, &new_buf, &succ_vals, &succ_labels);

        var old_succs: ?[]const []const Value = null;

        for (succ_vals.items, succ_labels.items) |nxt, lbl| {
            steps_checked += 1;
            const proj_dst = try a.alloc(Value, old_nvars);
            for (var_map, 0..) |ni, oi| {
                proj_dst[oi] = try remapValue(a, nxt[ni], new_p.intern.names.items, &old_p.intern);
            }
            // Stuttering step on OldSpec variables is always a valid TLA+ refinement step.
            if (!statesEql(proj_src, proj_dst)) {
                if (old_succs == null) {
                    // Check cache first
                    if (old_succ_cache.get(src_fp)) |bucket| {
                        for (bucket.items) |entry| {
                            if (statesEql(entry.src, proj_src)) {
                                old_succs = entry.succs;
                                break;
                            }
                        }
                    }
                    if (old_succs == null) {
                        var tmp_old: std.ArrayList([]const Value) = .empty;
                        try evalStates(a, old_p, proj_src, old_trail, old_same, &old_buf, &tmp_old, null);
                        const slice = try a.dupe([]const Value, tmp_old.items);
                        const cg = try old_succ_cache.getOrPut(a, src_fp);
                        if (!cg.found_existing) cg.value_ptr.* = .empty;
                        try cg.value_ptr.append(a, .{ .src = proj_src, .succs = slice });
                        old_succs = slice;
                    }
                }
                var step_ok = false;
                for (old_succs.?) |os| {
                    if (statesEql(os, proj_dst)) {
                        step_ok = true;
                        break;
                    }
                }
                if (!step_ok) {
                    // Reconstruct shortest trace in NewSpec ending at this violating step.
                    var rev_tr: std.ArrayList([]const Value) = .empty;
                    var rev_lb: std.ArrayList(u32) = .empty;
                    try rev_tr.append(a, nxt);
                    try rev_lb.append(a, lbl);
                    var cur: u32 = @intCast(head);
                    while (cur != NONE) {
                        const cn = nodes.items[cur];
                        try rev_tr.append(a, cn.vals);
                        try rev_lb.append(a, cn.label);
                        cur = cn.parent;
                    }
                    std.mem.reverse([]const Value, rev_tr.items);
                    std.mem.reverse(u32, rev_lb.items);
                    return .{
                        .status = .violated,
                        .message = try std.fmt.allocPrint(a, "step '{s}' in new spec is not permitted by old spec", .{E.stepName(new_p, lbl, a)}),
                        .trace = rev_tr.items,
                        .labels = rev_lb.items,
                        .checked_states = nodes.items.len,
                        .checked_steps = steps_checked,
                    };
                }
            }

            const nfp = fpOf(nxt);
            const g = try seen_new.getOrPut(a, nfp);
            if (!g.found_existing) {
                if (o.max_states) |ms| {
                    if (nodes.items.len >= ms) {
                        return .{ .status = .incomplete, .checked_states = nodes.items.len, .checked_steps = steps_checked };
                    }
                }
                g.value_ptr.* = @intCast(nodes.items.len);
                try nodes.append(a, .{ .vals = nxt, .parent = @intCast(head), .label = lbl, .depth = nd.depth + 1 });
            }
        }
    }

    return .{
        .status = .holds,
        .checked_states = nodes.items.len,
        .checked_steps = steps_checked,
    };
}

fn writeStrArray(w: *std.Io.Writer, xs: []const []const u8) !void {
    try w.writeByte('[');
    for (xs, 0..) |s, i| {
        if (i > 0) try w.writeByte(',');
        try rt.jsonStr(w, s);
    }
    try w.writeByte(']');
}

pub fn run(a: std.mem.Allocator, io: std.Io, old_p: *E.Program, new_p: *E.Program, o: Options) !u8 {
    // 1. Structural diff
    const const_diff = try diffStrings(a, old_p.m.constants, new_p.m.constants);
    const var_diff = try diffStrings(a, old_p.m.variables, new_p.m.variables);
    const inv_diff = try diffStrings(a, old_p.invariant_names, new_p.invariant_names);
    const old_actions = try staticActionNames(a, old_p);
    const new_actions = try staticActionNames(a, new_p);
    const act_diff = try diffStrings(a, old_actions, new_actions);

    // 2. Reachability & coverage diff (bounded BFS on both)
    const old_res = try check.run(old_p, .{
        .threads = o.workers,
        .check_deadlock = o.check_deadlock_old,
        .coverage = true,
        .max_states = o.max_states,
        .max_depth = o.max_depth,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
        .io = io,
    });
    const new_res = try check.run(new_p, .{
        .threads = o.workers,
        .check_deadlock = o.check_deadlock_new,
        .coverage = true,
        .max_states = o.max_states,
        .max_depth = o.max_depth,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
        .io = io,
    });

    // Map action name -> generated count for old and new
    var old_gen: std.StringHashMapUnmanaged(u64) = .empty;
    var new_gen: std.StringHashMapUnmanaged(u64) = .empty;
    for (old_actions) |nm| try old_gen.put(a, nm, 0);
    for (new_actions) |nm| try new_gen.put(a, nm, 0);
    for (old_res.cov) |r| {
        if (r.label == E.init_label) continue;
        const nm = E.stepName(old_p, r.label, a);
        const cur = old_gen.get(nm) orelse 0;
        try old_gen.put(a, nm, cur + r.generated);
    }
    for (new_res.cov) |r| {
        if (r.label == E.init_label) continue;
        const nm = E.stepName(new_p, r.label, a);
        const cur = new_gen.get(nm) orelse 0;
        try new_gen.put(a, nm, cur + r.generated);
    }

    var newly_dead: std.ArrayList([]const u8) = .empty;
    var newly_enabled: std.ArrayList([]const u8) = .empty;
    for (new_actions) |nm| {
        const ng = new_gen.get(nm) orelse 0;
        if (old_gen.get(nm)) |og| {
            if (og > 0 and ng == 0) try newly_dead.append(a, nm);
            if (og == 0 and ng > 0) try newly_enabled.append(a, nm);
        }
    }

    // 3. Optional refinement check
    var ref_res: ?RefResult = null;
    if (o.check_refinement) {
        ref_res = try checkRefinement(a, io, old_p, new_p, o);
    }

    const overall_incomplete = old_res.outcome == .bound or new_res.outcome == .bound or
        (ref_res != null and ref_res.?.status == .incomplete);
    const ref_violated = ref_res != null and ref_res.?.status == .violated;
    const ref_incompat = ref_res != null and ref_res.?.status == .incompatible;

    const status_str: []const u8 = if (ref_violated)
        "refinement-violated"
    else if (ref_incompat)
        "setup-error"
    else if (overall_incomplete)
        "incomplete"
    else
        "ok";

    const exit_code: u8 = if (ref_violated)
        13
    else if (ref_incompat)
        150
    else if (overall_incomplete)
        98
    else
        0;

    // 4. Emit output
    var outbuf: [8192]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &outbuf);
    const w = &fw.interface;

    if (o.json) {
        try w.print("{{\"status\":\"{s}\",\"old\":", .{status_str});
        try rt.jsonStr(w, o.old_path);
        try w.writeAll(",\"new\":");
        try rt.jsonStr(w, o.new_path);
        try w.print(",\"distinct\":{{\"old\":{d},\"new\":{d}}},\"generated\":{{\"old\":{d},\"new\":{d}}},\"depth\":{{\"old\":{d},\"new\":{d}}}", .{
            old_res.distinct,
            new_res.distinct,
            old_res.generated,
            new_res.generated,
            old_res.depth,
            new_res.depth,
        });
        try w.print(",\"outcomes\":{{\"old\":\"{s}\",\"new\":\"{s}\"}}", .{
            outcomeName(old_res),
            outcomeName(new_res),
        });
        try w.writeAll(",\"constants\":{\"added\":");
        try writeStrArray(w, const_diff.added);
        try w.writeAll(",\"removed\":");
        try writeStrArray(w, const_diff.removed);
        try w.writeAll("},\"variables\":{\"added\":");
        try writeStrArray(w, var_diff.added);
        try w.writeAll(",\"removed\":");
        try writeStrArray(w, var_diff.removed);
        try w.writeAll("},\"invariants\":{\"added\":");
        try writeStrArray(w, inv_diff.added);
        try w.writeAll(",\"removed\":");
        try writeStrArray(w, inv_diff.removed);
        try w.writeAll("},\"actions\":{\"added\":");
        try writeStrArray(w, act_diff.added);
        try w.writeAll(",\"removed\":");
        try writeStrArray(w, act_diff.removed);
        try w.writeAll(",\"newlyDead\":");
        try writeStrArray(w, newly_dead.items);
        try w.writeAll(",\"newlyEnabled\":");
        try writeStrArray(w, newly_enabled.items);
        try w.writeByte('}');

        if (ref_res) |rr| {
            try w.print(",\"refinement\":\"{s}\"", .{@tagName(rr.status)});
            if (rr.message) |msg| {
                try w.writeAll(",\"message\":");
                try rt.jsonStr(w, msg);
            }
            if (rr.trace) |tr| {
                try format.writeTrace(a, w, new_p, tr, rr.labels);
            }
        }
        try format.jsonTail(w);
        try w.writeAll("}\n");
    } else {
        try w.print("Diff: {s} -> {s}\n", .{ o.old_path, o.new_path });
        try w.print("  Distinct states:  {d} -> {d}\n", .{ old_res.distinct, new_res.distinct });
        try w.print("  Generated states: {d} -> {d}\n", .{ old_res.generated, new_res.generated });
        try w.print("  Max depth:        {d} -> {d}\n", .{ old_res.depth, new_res.depth });
        try w.print("  Outcomes:         {s} -> {s}\n", .{ outcomeName(old_res), outcomeName(new_res) });
        if (const_diff.added.len > 0 or const_diff.removed.len > 0) {
            try w.writeAll("  Constants:");
            for (const_diff.added) |s| try w.print(" +{s}", .{s});
            for (const_diff.removed) |s| try w.print(" -{s}", .{s});
            try w.writeByte('\n');
        }
        if (var_diff.added.len > 0 or var_diff.removed.len > 0) {
            try w.writeAll("  Variables:");
            for (var_diff.added) |s| try w.print(" +{s}", .{s});
            for (var_diff.removed) |s| try w.print(" -{s}", .{s});
            try w.writeByte('\n');
        }
        if (inv_diff.added.len > 0 or inv_diff.removed.len > 0) {
            try w.writeAll("  Invariants:");
            for (inv_diff.added) |s| try w.print(" +{s}", .{s});
            for (inv_diff.removed) |s| try w.print(" -{s}", .{s});
            try w.writeByte('\n');
        }
        if (act_diff.added.len > 0 or act_diff.removed.len > 0 or newly_dead.items.len > 0 or newly_enabled.items.len > 0) {
            try w.writeAll("  Actions:");
            for (act_diff.added) |s| try w.print(" +{s}", .{s});
            for (act_diff.removed) |s| try w.print(" -{s}", .{s});
            for (newly_dead.items) |s| try w.print(" [newly-dead:{s}]", .{s});
            for (newly_enabled.items) |s| try w.print(" [newly-enabled:{s}]", .{s});
            try w.writeByte('\n');
        }
        if (ref_res) |rr| {
            try w.print("  Refinement:       {s}", .{@tagName(rr.status)});
            if (rr.message) |msg| try w.print(" ({s})", .{msg});
            try w.writeByte('\n');
            if (rr.trace) |tr| {
                try format.printTraceText(a, w, new_p, tr, rr.labels);
            }
        }
    }
    try w.flush();
    return exit_code;
}
