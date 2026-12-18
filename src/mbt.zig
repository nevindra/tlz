//! Active Model-Based Testing (`tlz mbt`, RFC-0001 Phase 2 / v0.7.0).
//!
//! Drives a real service (Go, Rust, TypeScript, Python, Zig, ...) through either:
//!   - `--cmd "..."`  NDJSON subprocess over `stdin`/`stdout`, or
//!   - `--http URL`   HTTP POST JSON endpoint.
//!
//! At every step, `tlz mbt` performs a live dual-check:
//!   1. Evaluates all `law`s (state invariants + `always_step` action laws) directly
//!      on the app's returned observable state (SurfaceMap-aware for `Table[K, V]`).
//!   2. Validates the transition `(prev, action, args) -> next` against the spec via
//!      $O(1)$ direct parameterized invocation (`eval.Ctx.actDirect`).
//!
//! On failure, optionally runs the causal-aware trace shrinker (`src/shrink.zig`),
//! saves a deterministic `.tlz-repro/<kind>_<seed>.jsonl` reproducer, and supports
//! `--replay FILE`, `-trace-diff`, and `-dumpTrace`.

const std = @import("std");
const V = @import("value.zig");
const E = @import("eval.zig");
const L = @import("liveness.zig");
const ast = @import("ast.zig");
const rt = @import("rt.zig");
const prep = @import("prep.zig");
const conform = @import("conform.zig");
const evalcmd = @import("evalcmd.zig");
const format = @import("format.zig");
const shrink = @import("shrink.zig");
const Value = V.Value;
const J = std.json.Value;

pub const Options = struct {
    cmd: ?[]const u8 = null,
    http_url: ?[]const u8 = null,
    runs: u64 = 100,
    depth: u64 = 50,
    seed: u64 = 1,
    do_shrink: bool = false,
    replay_path: ?[]const u8 = null,
    repro_dir: []const u8 = ".tlz-repro",
    no_repro: bool = false,
    json: bool = false,
    trace_diff: bool = false,
    dump_trace_fmt: ?[]const u8 = null,
    dump_trace_path: ?[]const u8 = null,
    deadline_ns: ?i96 = null,
    verbose: bool = false,
    spec_path: []const u8 = "",
};

const ActionCov = struct {
    name: []const u8,
    is_fault: bool,
    calls: u64 = 0,
    accepted: u64 = 0,
    rejected: u64 = 0,
};

const TraceEntry = struct {
    action: ?[]const u8 = null,
    args_json: []const u8 = "{}",
    vals: []const Value,
};

const HarnessResp = struct {
    ok: bool = false,
    rejected: bool = false,
    err_msg: []const u8 = "",
    state: ?J = null,
    raw: []const u8 = "",
};

// ----------------------------------------------------------------- transport

const Transport = union(enum) {
    cmd: CmdTransport,
    http: HttpTransport,

    const CmdTransport = struct {
        io: std.Io,
        cmd_str: []const u8,
        child: ?std.process.Child = null,
        in_buf: []u8,
        out_buf: []u8,
        reader: std.Io.File.Reader = undefined,
        writer: std.Io.File.Writer = undefined,
        active: bool = false,

        fn ensureStarted(t: *CmdTransport) !void {
            if (t.active) return;
            const argv = [_][]const u8{ "/bin/sh", "-c", t.cmd_str };
            var child = try std.process.spawn(t.io, .{
                .argv = &argv,
                .stdin = .pipe,
                .stdout = .pipe,
                .stderr = .inherit,
            });
            errdefer child.kill(t.io);
            t.reader = child.stdout.?.reader(t.io, t.in_buf);
            t.writer = child.stdin.?.writer(t.io, t.out_buf);
            t.child = child;
            t.active = true;
        }

        fn close(t: *CmdTransport) void {
            if (!t.active) return;
            if (t.child) |*ch| {
                if (ch.stdin) |f| {
                    f.close(t.io);
                    ch.stdin = null;
                }
                _ = ch.wait(t.io) catch ch.kill(t.io);
            }
            t.child = null;
            t.active = false;
        }

        fn sendRecv(t: *CmdTransport, a: std.mem.Allocator, req_line: []const u8) ![]const u8 {
            try t.ensureStarted();
            t.writer.interface.writeAll(req_line) catch {
                t.close();
                return error.HarnessClosed;
            };
            t.writer.interface.writeByte('\n') catch {
                t.close();
                return error.HarnessClosed;
            };
            t.writer.interface.flush() catch {
                t.close();
                return error.HarnessClosed;
            };
            const line = t.reader.interface.takeDelimiter('\n') catch |e| {
                t.close();
                return e;
            } orelse {
                t.close();
                return error.HarnessClosed;
            };
            return try a.dupe(u8, std.mem.trim(u8, line, " \t\r"));
        }
    };

    const HttpTransport = struct {
        io: std.Io,
        url: []const u8,
        client: std.http.Client,

        fn sendRecv(t: *HttpTransport, a: std.mem.Allocator, req_line: []const u8) ![]const u8 {
            var resp_buf: std.Io.Writer.Allocating = .init(a);
            const res = try t.client.fetch(.{
                .location = .{ .url = t.url },
                .method = .POST,
                .payload = req_line,
                .headers = .{
                    .content_type = .{ .override = "application/json" },
                },
                .response_writer = &resp_buf.writer,
            });
            if (@intFromEnum(res.status) >= 400) return error.HarnessHttpError;
            return std.mem.trim(u8, resp_buf.written(), " \t\r\n");
        }

        fn close(t: *HttpTransport) void {
            t.client.deinit();
        }
    };

    fn sendRecv(t: *Transport, a: std.mem.Allocator, req_line: []const u8) ![]const u8 {
        return switch (t.*) {
            .cmd => |*c| c.sendRecv(a, req_line),
            .http => |*h| h.sendRecv(a, req_line),
        };
    }

    fn deinit(t: *Transport) void {
        switch (t.*) {
            .cmd => |*c| c.close(),
            .http => |*h| h.close(),
        }
    }
};

fn parseHarnessResp(a: std.mem.Allocator, raw: []const u8) HarnessResp {
    if (raw.len == 0) return .{ .ok = false, .err_msg = "empty response from harness", .raw = raw };
    const parsed = std.json.parseFromSliceLeaky(J, a, raw, .{}) catch {
        return .{ .ok = false, .err_msg = "malformed JSON response from harness", .raw = raw };
    };
    if (parsed != .object) return .{ .ok = false, .err_msg = "harness response must be a JSON object", .raw = raw };
    const obj = parsed.object;
    const ok = if (obj.get("ok")) |v| (v == .bool and v.bool) else false;
    const rej = if (obj.get("rejected")) |v| (v == .bool and v.bool) else false;
    const err_msg = if (obj.get("error")) |v| (if (v == .string) v.string else "") else "";
    const st = obj.get("state");
    return .{
        .ok = ok,
        .rejected = rej,
        .err_msg = err_msg,
        .state = st,
        .raw = raw,
    };
}

// ------------------------------------------------------------------- engine

const SuccList = struct {
    a: std.mem.Allocator,
    states: std.ArrayList([]const Value) = .empty,
    labels: std.ArrayList(u32) = .empty,
    args: std.ArrayList([]const Value) = .empty,

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const self: *SuccList = @ptrCast(@alignCast(ctx));
        const vals = try self.a.alloc(Value, c.next.len);
        for (c.next, vals, 0..) |nv, *dst, i| {
            dst.* = nv orelse {
                c.err_msg = std.fmt.allocPrint(c.a, "successor state does not assign variable '{s}'", .{c.p.var_names[i]}) catch "";
                return error.EvalFailed;
            };
        }
        try self.states.append(self.a, vals);
        try self.labels.append(self.a, c.cov_label);
        try self.args.append(self.a, try self.a.dupe(Value, c.cov_args));
    }
};

const VarDiff = struct {
    variable: []const u8,
    expected_json: []const u8,
    actual_json: []const u8,
};

const DivergenceDiag = struct {
    kind: []const u8, // "state-mismatch" | "app-rejected" | "guard-violated"
    diffs: []const VarDiff = &.{},
    expected_state_json: ?[]const u8 = null,
    failed_guards_json: ?[]const u8 = null, // JSON array `[...]`
    failed_guards_text: []const []const u8 = &.{},
};

const FailureDetail = struct {
    sig: shrink.FailSig,
    msg: []const u8,
    seed: u64,
    run_idx: u64,
    step_idx: usize,
    cmds: []const shrink.StepCmd,
    trace: []const TraceEntry,
    divergence: ?DivergenceDiag = null,
    flaky: bool = false,
    shrunk: bool = false,
    original_steps: usize = 0,
    shrink_attempts: usize = 0,
    repro_file: ?[]const u8 = null,
};

const Driver = struct {
    a: std.mem.Allocator,
    io: std.Io,
    pr: *prep.Prep,
    p: *const E.Program,
    o: Options,
    transport: *Transport,
    action_infos: []E.ActionInfo,
    model_ids: std.StringHashMapUnmanaged(u32),
    init_states: []const []const Value,
    cov: []ActionCov,
    nvars: usize,
    trail: []u32,
    same: []bool,

    fn copyState(a: std.mem.Allocator, vals: []const Value) ![]const Value {
        const out = try a.alloc(Value, vals.len);
        for (vals, out) |v, *d| d.* = try V.copyTo(a, v);
        return out;
    }

    fn findActionInfo(d: *const Driver, name: []const u8) ?E.ActionInfo {
        for (d.action_infos) |ai| if (std.mem.eql(u8, ai.name, name)) return ai;
        return null;
    }

    fn covIndex(d: *const Driver, name: []const u8) ?usize {
        for (d.cov, 0..) |c, i| if (std.mem.eql(u8, c.name, name)) return i;
        return null;
    }

    fn timedOut(d: *const Driver) bool {
        if (d.o.deadline_ns) |dl| {
            return std.Io.Timestamp.now(d.io, .awake).nanoseconds >= dl;
        }
        return false;
    }

    /// Evaluates state invariants directly on `vals` (returns failing law name, or null).
    fn checkInvariants(d: *const Driver, sa: std.mem.Allocator, vals: []const Value, level: u32) !?[]const u8 {
        if (d.p.invariants.len == 0) return null;
        var ic = E.Ctx{ .p = d.p, .a = sa, .cur = vals, .next = &.{}, .level = level };
        for (d.p.invariants, d.p.invariant_names) |inv, name| {
            const ok = ic.evalBool(inv, null) catch return null;
            if (!ok) return name;
        }
        return null;
    }

    /// Evaluates `always_step` action laws directly on `(prev, next)`.
    fn checkActionProps(d: *const Driver, sa: std.mem.Allocator, prev: []const Value, next: []const Value, level: u32) !?[]const u8 {
        if (d.pr.live.acts.len == 0) return null;
        var em: []const u8 = "";
        var el: u32 = 0;
        return conform.failingActionProp(d.p, &d.pr.live, sa, prev, next, level, &em, &el, sa) catch null;
    }

    /// Overlays observable JSON returned by the app onto `base_vals` so business laws
    /// can be evaluated directly on the real app's state even when the app diverged from `model.tlz`.
    fn overlayAppState(d: *const Driver, sa: std.mem.Allocator, base_vals: []const Value, state_j: J) !?[]const Value {
        if (state_j != .object) return null;
        const out = try sa.dupe(Value, base_vals);
        var it = state_j.object.iterator();
        while (it.next()) |kv| {
            const vi = for (d.p.m.variables, 0..) |vn, idx| {
                if (std.mem.eql(u8, vn, kv.key_ptr.*)) break idx;
            } else continue;
            const is_tbl = vi < d.p.table_vars.len and d.p.table_vars[vi];
            if (try conform.jsonToValue(d.p, &d.model_ids, sa, kv.value_ptr.*, base_vals[vi], is_tbl)) |v| {
                out[vi] = v;
            } else return null;
        }
        return out;
    }

    /// Checks if every variable in `state_j` matches `vals` (SurfaceMap-aware).
    fn matchesAppState(d: *const Driver, vals: []const Value, state_j: J) bool {
        if (state_j != .object) return false;
        const names = d.p.intern.names.items;
        var it = state_j.object.iterator();
        while (it.next()) |kv| {
            const vi = for (d.p.m.variables, 0..) |vn, idx| {
                if (std.mem.eql(u8, vn, kv.key_ptr.*)) break idx;
            } else return false;
            const is_tbl = vi < d.p.table_vars.len and d.p.table_vars[vi];
            const ok = if (is_tbl) conform.jmTable(names, vals[vi], kv.value_ptr.*) else conform.jm(names, vals[vi], kv.value_ptr.*);
            if (!ok) return false;
        }
        return true;
    }

    /// Formats `{"op":"reset","seed":...}` and verifies initial state against spec + laws.
    fn doReset(d: *Driver, sa: std.mem.Allocator, seed: u64) !struct {
        ok: bool,
        model_state: []const Value = &.{},
        app_state: []const Value = &.{},
        fail_sig: shrink.FailSig = .{ .kind = .harness_error },
        fail_msg: []const u8 = "",
    } {
        const req = try std.fmt.allocPrint(sa, "{{\"op\":\"reset\",\"seed\":{d}}}", .{seed});
        const raw = d.transport.sendRecv(sa, req) catch |e| {
            return .{ .ok = false, .fail_sig = .{ .kind = .harness_error }, .fail_msg = try std.fmt.allocPrint(sa, "harness reset transport failed: {s}", .{@errorName(e)}) };
        };
        const resp = parseHarnessResp(sa, raw);
        if (!resp.ok) {
            return .{
                .ok = false,
                .fail_sig = .{ .kind = .harness_error },
                .fail_msg = if (resp.err_msg.len > 0) resp.err_msg else "harness reset returned ok=false",
            };
        }
        const stj = resp.state orelse return .{
            .ok = false,
            .fail_sig = .{ .kind = .harness_error },
            .fail_msg = "harness reset response missing \"state\" object",
        };
        if (stj != .object) return .{
            .ok = false,
            .fail_sig = .{ .kind = .harness_error },
            .fail_msg = "harness reset \"state\" must be a JSON object",
        };

        // 1. Direct law check on returned observable state.
        const app_vals = (try d.overlayAppState(sa, d.init_states[0], stj)) orelse null;
        if (app_vals) |av| {
            if (try d.checkInvariants(sa, av, 1)) |bad_law| {
                return .{
                    .ok = false,
                    .app_state = av,
                    .fail_sig = .{ .kind = .invariant, .name = bad_law },
                    .fail_msg = try std.fmt.allocPrint(sa, "initial state returned by app violates law '{s}'", .{bad_law}),
                };
            }
        }

        // 2. Match against spec initial states.
        for (d.init_states) |ist| {
            if (d.matchesAppState(ist, stj)) {
                return .{ .ok = true, .model_state = ist, .app_state = app_vals orelse ist };
            }
        }
        return .{
            .ok = false,
            .app_state = app_vals orelse d.init_states[0],
            .fail_sig = .{ .kind = .non_conforming },
            .fail_msg = "initial state returned by app does not match any initial state of the spec",
        };
    }

    /// Computes successors of a specific `(action, args)` from `cur_vals` in $O(1)$ via `actDirect`.
    fn evalStepDirect(
        d: *Driver,
        sa: std.mem.Allocator,
        cur_vals: []const Value,
        ai: E.ActionInfo,
        args: []const Value,
        level: u32,
    ) !SuccList {
        var sl = SuccList{ .a = sa };
        const next = try sa.alloc(?Value, d.nvars);
        @memset(next, null);
        var c = E.Ctx{
            .p = d.p,
            .a = sa,
            .cur = cur_vals,
            .next = next,
            .init_mode = false,
            .trail = d.trail,
            .same = d.same,
            .level = level,
            .cov_on = true,
            .cov_root = E.coverageRoot(d.p),
        };
        try c.actDirect(ai.def, args, .{ .ctx = &sl, .emit = SuccList.emit });
        return sl;
    }

    /// Formats `args` as a JSON object keyed by parameter names `{"id":1,"b":"b1"}`.
    fn formatArgsJson(d: *const Driver, a: std.mem.Allocator, def: *const ast.Def, args: []const Value) ![]const u8 {
        var aw: std.Io.Writer.Allocating = .init(a);
        const w = &aw.writer;
        try w.writeByte('{');
        for (def.params, args, 0..) |pn, v, i| {
            if (i > 0) try w.writeByte(',');
            try rt.jsonStr(w, pn);
            try w.writeByte(':');
            try conform.writeValueJson(d.p.intern.names.items, w, v);
        }
        try w.writeByte('}');
        return aw.written();
    }

    /// Samples a single value from a parameter domain AST node in $O(1)$ for ranges
    /// (`lo..hi`, even `1..1000000`) or directly from finite sets.
    fn sampleDomainValue(c: *E.Ctx, dom: *ast.Node, rnd: std.Random) !?Value {
        switch (dom.data) {
            .binop => |b| if (b.op == .dotdot) {
                const lo = try c.evalInt(b.l, null);
                const hi = try c.evalInt(b.r, null);
                if (lo > hi) return null;
                if (lo == hi) return .{ .int = lo };
                const span: u64 = @intCast(hi - lo + 1);
                // Bias 25% toward boundary values (lo, hi, lo+1, hi-1) to find off-by-one bugs fast.
                const roll = rnd.uintLessThan(u8, 100);
                if (roll < 10) return .{ .int = lo };
                if (roll < 20) return .{ .int = hi };
                if (roll < 25 and span >= 2) return .{ .int = if (rnd.boolean()) lo + 1 else hi - 1 };
                const off = rnd.uintLessThan(u64, span);
                return .{ .int = lo + @as(i64, @intCast(off)) };
            },
            .boolean_set => return .{ .boolean = rnd.boolean() },
            .ident => |id| if (id.ref == .op and id.ref.op.fn_binds == null and id.ref.op.params.len == 0 and @atomicLoad(?*anyopaque, &id.ref.op.cached, .acquire) == null) {
                return sampleDomainValue(c, id.ref.op.body, rnd);
            },
            else => {},
        }
        const elems = try c.evalSet(dom, null);
        if (elems.len == 0) return null;
        return elems[rnd.uintLessThan(usize, elems.len)];
    }

    const ChosenStep = struct {
        ai: E.ActionInfo,
        args: []const Value,
        args_json: []const u8,
        expected_succs: []const []const Value,
    };

    /// Picks an enabled `(action, args)` from `cur_vals` using coverage-guided selection
    /// (prioritizing under-covered actions and `fault`s) without materializing huge domains.
    fn pickEnabledAction(d: *Driver, sa: std.mem.Allocator, cur_vals: []const Value, rnd: std.Random, level: u32) !?ChosenStep {
        if (d.action_infos.len == 0) return null;
        // Build permutation of action indices, prioritizing actions with fewer calls (especially 0).
        const order = try sa.alloc(usize, d.action_infos.len);
        for (order, 0..) |*slot, i| slot.* = i;
        rnd.shuffle(usize, order);
        // Move zero-call actions and faults to the front with high probability.
        if (rnd.uintLessThan(u8, 100) < 75) {
            var front: usize = 0;
            for (0..order.len) |i| {
                const idx = order[i];
                if (d.cov[idx].calls == 0 or (d.action_infos[idx].is_fault and d.cov[idx].calls < 5)) {
                    std.mem.swap(usize, &order[front], &order[i]);
                    front += 1;
                }
            }
        }

        const eval_next = try sa.alloc(?Value, d.nvars);
        for (order) |ai_idx| {
            const ai = d.action_infos[ai_idx];
            if (!ai.direct_ok) continue;
            const nparams = ai.def.params.len;
            if (nparams == 0) {
                const sl = d.evalStepDirect(sa, cur_vals, ai, &.{}, level) catch continue;
                if (sl.states.items.len > 0) {
                    return .{
                        .ai = ai,
                        .args = &.{},
                        .args_json = "{}",
                        .expected_succs = sl.states.items,
                    };
                }
                continue;
            }

            // Sample up to 32 candidate argument tuples in O(1) each.
            var dom_ctx = E.Ctx{ .p = d.p, .a = sa, .cur = cur_vals, .next = eval_next, .level = level };
            const args = try sa.alloc(Value, nparams);
            var attempt: usize = 0;
            while (attempt < 32) : (attempt += 1) {
                var ok = true;
                for (ai.param_domains, 0..) |dom_opt, pi| {
                    const dom = dom_opt orelse {
                        ok = false;
                        break;
                    };
                    args[pi] = (sampleDomainValue(&dom_ctx, dom, rnd) catch {
                        ok = false;
                        break;
                    }) orelse {
                        ok = false;
                        break;
                    };
                }
                if (!ok) break;
                const sl = d.evalStepDirect(sa, cur_vals, ai, args, level) catch continue;
                if (sl.states.items.len > 0) {
                    const aj = try d.formatArgsJson(sa, ai.def, args);
                    return .{
                        .ai = ai,
                        .args = try sa.dupe(Value, args),
                        .args_json = aj,
                        .expected_succs = sl.states.items,
                    };
                }
            }
        }

        // Fallback: enumerate Next once if random direct sampling missed a rare guarded action.
        var sl = SuccList{ .a = sa };
        @memset(eval_next, null);
        var c = E.Ctx{
            .p = d.p,
            .a = sa,
            .cur = cur_vals,
            .next = eval_next,
            .init_mode = false,
            .trail = d.trail,
            .same = d.same,
            .level = level,
            .cov_on = true,
            .cov_root = E.coverageRoot(d.p),
        };
        c.act(d.p.next, null, null, .{ .ctx = &sl, .emit = SuccList.emit }) catch return null;
        if (sl.states.items.len == 0) return null;
        const pick = rnd.uintLessThan(usize, sl.states.items.len);
        const nm = E.stepName(d.p, sl.labels.items[pick], sa);
        const ai = d.findActionInfo(nm) orelse return null;
        const chosen_args = sl.args.items[pick];
        if (chosen_args.len != ai.def.params.len) return null;
        // Collect all successors matching this exact (action, args) for non-deterministic actions.
        var matching: std.ArrayList([]const Value) = .empty;
        for (sl.states.items, sl.labels.items, sl.args.items) |st, lb, av| {
            if (lb != sl.labels.items[pick] or av.len != chosen_args.len) continue;
            var same_args = true;
            for (av, chosen_args) |x, y| if (!V.eql(x, y)) {
                same_args = false;
                break;
            };
            if (same_args) try matching.append(sa, st);
        }
        return .{
            .ai = ai,
            .args = chosen_args,
            .args_json = try d.formatArgsJson(sa, ai.def, chosen_args),
            .expected_succs = matching.items,
        };
    }

    const StepOutcome = struct {
        ok: bool = true,
        skipped: bool = false,
        next_model: []const Value = &.{},
        app_vals: []const Value = &.{},
        fail_sig: shrink.FailSig = .{ .kind = .non_conforming },
        fail_msg: []const u8 = "",
        divergence: ?DivergenceDiag = null,
    };

    fn formatValJson(d: *const Driver, sa: std.mem.Allocator, vi: usize, val: Value) ![]const u8 {
        var buf: std.Io.Writer.Allocating = .init(sa);
        const is_tbl = vi < d.p.table_vars.len and d.p.table_vars[vi];
        if (is_tbl) {
            try conform.writeTableJson(d.p.intern.names.items, &buf.writer, val);
        } else {
            try conform.writeValueJson(d.p.intern.names.items, &buf.writer, val);
        }
        return buf.written();
    }

    fn formatStateJsonAlloc(d: *const Driver, sa: std.mem.Allocator, vals: []const Value) ![]const u8 {
        var buf: std.Io.Writer.Allocating = .init(sa);
        try format.writeStateJson(&buf.writer, d.p, vals);
        return buf.written();
    }

    fn buildStateMismatchDiag(d: *const Driver, sa: std.mem.Allocator, expected_succs: []const []const Value, stj: J) !DivergenceDiag {
        if (expected_succs.len == 0 or stj != .object) return .{ .kind = "state-mismatch" };
        const obj = stj.object;
        var best_idx: usize = 0;
        var best_miss: usize = std.math.maxInt(usize);
        for (expected_succs, 0..) |cand, ci| {
            var miss: usize = 0;
            for (d.p.m.variables, 0..) |vn, vi| {
                const jv = obj.get(vn) orelse continue;
                const is_tbl = vi < d.p.table_vars.len and d.p.table_vars[vi];
                const ok = if (is_tbl)
                    conform.jmTable(d.p.intern.names.items, cand[vi], jv)
                else
                    conform.jm(d.p.intern.names.items, cand[vi], jv);
                if (!ok) miss += 1;
            }
            if (miss < best_miss) {
                best_miss = miss;
                best_idx = ci;
            }
        }
        const best = expected_succs[best_idx];
        var diffs: std.ArrayList(VarDiff) = .empty;
        for (d.p.m.variables, 0..) |vn, vi| {
            const jv = obj.get(vn) orelse continue;
            const is_tbl = vi < d.p.table_vars.len and d.p.table_vars[vi];
            const ok = if (is_tbl)
                conform.jmTable(d.p.intern.names.items, best[vi], jv)
            else
                conform.jm(d.p.intern.names.items, best[vi], jv);
            if (!ok) {
                try diffs.append(sa, .{
                    .variable = vn,
                    .expected_json = try d.formatValJson(sa, vi, best[vi]),
                    .actual_json = try std.json.Stringify.valueAlloc(sa, jv, .{}),
                });
            }
        }
        return .{
            .kind = "state-mismatch",
            .diffs = diffs.items,
            .expected_state_json = try d.formatStateJsonAlloc(sa, best),
        };
    }

    fn buildAppRejectedDiag(d: *const Driver, sa: std.mem.Allocator, expected_succs: []const []const Value) !DivergenceDiag {
        return .{
            .kind = "app-rejected",
            .expected_state_json = if (expected_succs.len > 0) try d.formatStateJsonAlloc(sa, expected_succs[0]) else null,
        };
    }

    fn buildGuardViolatedDiag(d: *const Driver, sa: std.mem.Allocator, cur_model: []const Value, ai: *const E.ActionInfo, args: []const Value) !DivergenceDiag {
        var env: E.Env = null;
        for (args) |av| {
            const fr = try sa.create(E.Frame);
            fr.* = .{ .b = .{ .val = av }, .next = env };
            env = fr;
        }
        var guards: std.ArrayList(evalcmd.FailedGuard) = .empty;
        evalcmd.collectFailedGuards(sa, d.p, d.pr.spath, d.pr.line_base, cur_model, ai.def.body, env, ai.name, 0, &guards) catch {};
        if (guards.items.len == 0) return .{ .kind = "guard-violated" };
        var gbuf: std.Io.Writer.Allocating = .init(sa);
        try evalcmd.writeFailedGuardsJson(&gbuf.writer, d.p, guards.items);
        const raw_g = gbuf.written();
        const prefix = ",\"failedGuards\":";
        const arr_json = if (std.mem.startsWith(u8, raw_g, prefix)) raw_g[prefix.len..] else "[]";
        var lines: std.ArrayList([]const u8) = .empty;
        for (guards.items) |g| {
            try lines.append(sa, try std.fmt.allocPrint(sa, "{s}:{d}: {s}", .{ g.file, g.line, g.expr }));
        }
        return .{
            .kind = "guard-violated",
            .failed_guards_json = arr_json,
            .failed_guards_text = lines.items,
        };
    }

    /// Executes one `(action, args_json)` against the real harness and dual-checks:
    /// 1) Direct law check (invariants + `always_step`) on app's returned observable state.
    /// 2) Transition conformance against `model.tlz` via $O(1)$ `actDirect`.
    fn executeAndDualCheck(
        d: *Driver,
        sa: std.mem.Allocator,
        cur_model: []const Value,
        prev_app: []const Value,
        action_name: []const u8,
        args_json: []const u8,
        precomputed_succs: ?[]const []const Value,
        level: u32,
        skip_disabled: bool,
        record_cov: bool,
    ) !StepOutcome {
        const ai = d.findActionInfo(action_name) orelse return .{
            .ok = false,
            .fail_sig = .{ .kind = .harness_error },
            .fail_msg = try std.fmt.allocPrint(sa, "unknown action '{s}'", .{action_name}),
        };

        var expected_succs: []const []const Value = &.{};
        if (precomputed_succs) |ps| {
            expected_succs = ps;
        } else {
            // Parse args_json and bind directly in O(1).
            const nparams = ai.def.params.len;
            const args = try sa.alloc(Value, nparams);
            const next_opt = try sa.alloc(?Value, d.nvars);
            @memset(next_opt, null);
            var dom_ctx = E.Ctx{ .p = d.p, .a = sa, .cur = cur_model, .next = next_opt, .level = level };
            if (nparams > 0) {
                const pj = std.json.parseFromSliceLeaky(J, sa, args_json, .{}) catch {
                    if (skip_disabled) return .{ .ok = true, .skipped = true, .next_model = cur_model, .app_vals = prev_app };
                    return .{ .ok = false, .fail_sig = .{ .kind = .harness_error }, .fail_msg = "malformed args JSON" };
                };
                for (ai.def.params, 0..) |pn, i| {
                    const jv: J = switch (pj) {
                        .object => |obj| obj.get(pn) orelse {
                            if (skip_disabled) return .{ .ok = true, .skipped = true, .next_model = cur_model, .app_vals = prev_app };
                            return .{ .ok = false, .fail_sig = .{ .kind = .harness_error }, .fail_msg = "missing action parameter" };
                        },
                        .array => |arr| if (i < arr.items.len) arr.items[i] else {
                            if (skip_disabled) return .{ .ok = true, .skipped = true, .next_model = cur_model, .app_vals = prev_app };
                            return .{ .ok = false, .fail_sig = .{ .kind = .harness_error }, .fail_msg = "parameter array too short" };
                        },
                        else => return .{ .ok = false, .fail_sig = .{ .kind = .harness_error }, .fail_msg = "args must be object or array" },
                    };
                    const dom = ai.param_domains[i] orelse return .{ .ok = false, .fail_sig = .{ .kind = .harness_error }, .fail_msg = "parameter domain unavailable" };
                    args[i] = (try conform.bindParamFromJson(d.p, &d.model_ids, &dom_ctx, jv, dom)) orelse {
                        if (skip_disabled) return .{ .ok = true, .skipped = true, .next_model = cur_model, .app_vals = prev_app };
                        return .{ .ok = false, .fail_sig = .{ .kind = .non_conforming }, .fail_msg = try std.fmt.allocPrint(sa, "argument '{s}' outside domain of '{s}'", .{ pn, action_name }) };
                    };
                }
            }
            const sl = try d.evalStepDirect(sa, cur_model, ai, args, level);
            if (sl.states.items.len == 0) {
                if (skip_disabled) return .{ .ok = true, .skipped = true, .next_model = cur_model, .app_vals = prev_app };
                return .{
                    .ok = false,
                    .fail_sig = .{ .kind = .non_conforming },
                    .fail_msg = try std.fmt.allocPrint(sa, "action '{s}' is disabled in the model at this state", .{action_name}),
                    .divergence = try d.buildGuardViolatedDiag(sa, cur_model, &ai, args),
                };
            }
            expected_succs = sl.states.items;
        }

        // Send action command to the real app harness.
        var req_buf: std.Io.Writer.Allocating = .init(sa);
        try req_buf.writer.writeAll("{\"op\":\"action\",\"name\":");
        try rt.jsonStr(&req_buf.writer, action_name);
        try req_buf.writer.writeAll(",\"args\":");
        try req_buf.writer.writeAll(args_json);
        try req_buf.writer.writeByte('}');

        if (record_cov) if (d.covIndex(action_name)) |ci| {
            d.cov[ci].calls += 1;
        };

        const raw = d.transport.sendRecv(sa, req_buf.written()) catch |e| {
            return .{
                .ok = false,
                .fail_sig = .{ .kind = .harness_error },
                .fail_msg = try std.fmt.allocPrint(sa, "harness transport failed on '{s}': {s}", .{ action_name, @errorName(e) }),
            };
        };
        const resp = parseHarnessResp(sa, raw);
        if (!resp.ok) {
            if (resp.rejected) {
                if (record_cov) if (d.covIndex(action_name)) |ci| {
                    d.cov[ci].rejected += 1;
                };
                if (skip_disabled) return .{ .ok = true, .skipped = true, .next_model = cur_model, .app_vals = prev_app };
                return .{
                    .ok = false,
                    .app_vals = prev_app,
                    .fail_sig = .{ .kind = .non_conforming },
                    .fail_msg = try std.fmt.allocPrint(sa, "app rejected action '{s}({s})' even though the model enables it", .{ action_name, args_json }),
                    .divergence = try d.buildAppRejectedDiag(sa, expected_succs),
                };
            }
            return .{
                .ok = false,
                .app_vals = prev_app,
                .fail_sig = .{ .kind = .harness_error },
                .fail_msg = if (resp.err_msg.len > 0)
                    try std.fmt.allocPrint(sa, "harness error on '{s}': {s}", .{ action_name, resp.err_msg })
                else
                    try std.fmt.allocPrint(sa, "harness returned ok=false on '{s}'", .{action_name}),
            };
        }
        if (record_cov) if (d.covIndex(action_name)) |ci| {
            d.cov[ci].accepted += 1;
        };

        const stj = resp.state orelse return .{
            .ok = false,
            .app_vals = prev_app,
            .fail_sig = .{ .kind = .harness_error },
            .fail_msg = try std.fmt.allocPrint(sa, "harness response for '{s}' missing \"state\" object", .{action_name}),
        };

        // LIVE DUAL-CHECK #1: Evaluate LAWS (state invariants + `always_step`) directly on app's observable state!
        const app_vals = (try d.overlayAppState(sa, cur_model, stj)) orelse null;
        if (app_vals) |av| {
            if (try d.checkInvariants(sa, av, level + 1)) |bad_law| {
                return .{
                    .ok = false,
                    .app_vals = av,
                    .fail_sig = .{ .kind = .invariant, .name = bad_law },
                    .fail_msg = try std.fmt.allocPrint(sa, "app state after {s}({s}) violates law '{s}'", .{ action_name, args_json, bad_law }),
                };
            }
            if (try d.checkActionProps(sa, prev_app, av, level + 1)) |bad_prop| {
                return .{
                    .ok = false,
                    .app_vals = av,
                    .fail_sig = .{ .kind = .action_property, .name = bad_prop },
                    .fail_msg = try std.fmt.allocPrint(sa, "transition {s}({s}) violates step law '{s}'", .{ action_name, args_json, bad_prop }),
                };
            }
        }

        // LIVE DUAL-CHECK #2: Match app's returned observable state against model successors!
        for (expected_succs) |cand| {
            if (d.matchesAppState(cand, stj)) {
                return .{
                    .ok = true,
                    .next_model = cand,
                    .app_vals = app_vals orelse cand,
                };
            }
        }

        return .{
            .ok = false,
            .app_vals = app_vals orelse cur_model,
            .fail_sig = .{ .kind = .non_conforming },
            .fail_msg = try std.fmt.allocPrint(sa, "app state after {s}({s}) diverged from model", .{ action_name, args_json }),
            .divergence = try d.buildStateMismatchDiag(sa, expected_succs, stj),
        };
    }

    /// Replayer callback for `src/shrink.zig` and `--replay`.
    fn replayForShrink(
        ctx: *anyopaque,
        a: std.mem.Allocator,
        seed: u64,
        steps: []const shrink.StepCmd,
        skip_disabled: bool,
    ) anyerror!shrink.ReplayOutcome {
        const d: *Driver = @ptrCast(@alignCast(ctx));
        var step_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer step_arena.deinit();

        const rst = try d.doReset(step_arena.allocator(), seed);
        if (!rst.ok) {
            return .{ .failed = true, .sig = .{ .kind = rst.fail_sig.kind, .name = try a.dupe(u8, rst.fail_sig.name) } };
        }
        var cur_model = try copyState(a, rst.model_state);
        var cur_app = try copyState(a, rst.app_state);
        var executed: std.ArrayList(shrink.StepCmd) = .empty;

        for (steps, 0..) |cmd, i| {
            _ = step_arena.reset(.retain_capacity);
            const sa = step_arena.allocator();
            const out = try d.executeAndDualCheck(sa, cur_model, cur_app, cmd.action, cmd.args_json, null, @intCast(i + 1), skip_disabled, false);
            if (out.skipped) continue;
            try executed.append(a, .{
                .action = try a.dupe(u8, cmd.action),
                .args_json = try a.dupe(u8, cmd.args_json),
            });
            if (!out.ok) {
                return .{
                    .failed = true,
                    .sig = .{ .kind = out.fail_sig.kind, .name = try a.dupe(u8, out.fail_sig.name) },
                    .executed = executed.items,
                };
            }
            cur_model = try copyState(a, out.next_model);
            cur_app = try copyState(a, out.app_vals);
        }
        return .{ .failed = false, .executed = executed.items };
    }

    /// Replays a finalized command sequence to capture the full `[]TraceEntry` for reporting/dumping.
    fn captureReplayTrace(d: *Driver, a: std.mem.Allocator, seed: u64, steps: []const shrink.StepCmd) !struct {
        trace: []const TraceEntry,
        fail_msg: []const u8,
        fail_sig: shrink.FailSig,
        divergence: ?DivergenceDiag = null,
        failed: bool,
    } {
        var step_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer step_arena.deinit();
        var tr: std.ArrayList(TraceEntry) = .empty;

        const rst = try d.doReset(step_arena.allocator(), seed);
        if (rst.app_state.len > 0) {
            try tr.append(a, .{ .action = null, .args_json = "{}", .vals = try copyState(a, rst.app_state) });
        }
        if (!rst.ok) {
            return .{
                .trace = tr.items,
                .fail_msg = try a.dupe(u8, rst.fail_msg),
                .fail_sig = .{ .kind = rst.fail_sig.kind, .name = try a.dupe(u8, rst.fail_sig.name) },
                .failed = true,
            };
        }
        var cur_model = try copyState(a, rst.model_state);
        var cur_app = try copyState(a, rst.app_state);
        for (steps, 0..) |cmd, i| {
            _ = step_arena.reset(.retain_capacity);
            const sa = step_arena.allocator();
            const out = try d.executeAndDualCheck(sa, cur_model, cur_app, cmd.action, cmd.args_json, null, @intCast(i + 1), false, false);
            try tr.append(a, .{
                .action = try a.dupe(u8, cmd.action),
                .args_json = try a.dupe(u8, cmd.args_json),
                .vals = try copyState(a, if (out.app_vals.len > 0) out.app_vals else cur_app),
            });
            if (!out.ok) {
                return .{
                    .trace = tr.items,
                    .fail_msg = try a.dupe(u8, out.fail_msg),
                    .fail_sig = .{ .kind = out.fail_sig.kind, .name = try a.dupe(u8, out.fail_sig.name) },
                    .divergence = if (out.divergence) |dv| try dupeDivergence(a, dv) else null,
                    .failed = true,
                };
            }
            cur_model = try copyState(a, out.next_model);
            cur_app = try copyState(a, out.app_vals);
        }
        return .{ .trace = tr.items, .fail_msg = "", .fail_sig = .{ .kind = .non_conforming }, .failed = false };
    }
};

// --------------------------------------------------------- repro save / load

fn saveRepro(
    a: std.mem.Allocator,
    io: std.Io,
    dir: []const u8,
    sig: shrink.FailSig,
    seed: u64,
    cmds: []const shrink.StepCmd,
) ![]const u8 {
    const cwd = std.Io.Dir.cwd();
    try cwd.createDirPath(io, dir);
    const raw_tag = if (sig.name.len > 0) sig.name else sig.kind.label();
    // Sanitize filename tag
    const tag = try a.alloc(u8, raw_tag.len);
    for (raw_tag, tag) |ch, *dst| {
        dst.* = if (std.ascii.isAlphanumeric(ch) or ch == '_' or ch == '-') ch else '_';
    }
    const path = try std.fmt.allocPrint(a, "{s}/{s}_{d}.jsonl", .{ dir, tag, seed });
    var buf: std.Io.Writer.Allocating = .init(a);
    const w = &buf.writer;
    try w.print("{{\"op\":\"reset\",\"seed\":{d}}}\n", .{seed});
    for (cmds) |cmd| {
        try w.writeAll("{\"op\":\"action\",\"name\":");
        try rt.jsonStr(w, cmd.action);
        try w.writeAll(",\"args\":");
        try w.writeAll(cmd.args_json);
        try w.writeAll("}\n");
    }
    try cwd.writeFile(io, .{ .sub_path = path, .data = buf.written() });
    return path;
}

const LoadedRepro = struct {
    seed: u64 = 1,
    cmds: []const shrink.StepCmd = &.{},
};

fn loadRepro(a: std.mem.Allocator, io: std.Io, path: []const u8) !LoadedRepro {
    const src = try std.Io.Dir.cwd().readFileAlloc(io, path, a, .limited(64 << 20));
    var seed: u64 = 1;
    var cmds: std.ArrayList(shrink.StepCmd) = .empty;
    var it = std.mem.splitScalar(u8, src, '\n');
    while (it.next()) |raw| {
        const line = std.mem.trim(u8, raw, " \t\r");
        if (line.len == 0) continue;
        const parsed = try std.json.parseFromSliceLeaky(J, a, line, .{});
        if (parsed != .object) continue;
        const op_j = parsed.object.get("op") orelse continue;
        if (op_j != .string) continue;
        if (std.mem.eql(u8, op_j.string, "reset")) {
            if (parsed.object.get("seed")) |sj| if (sj == .integer and sj.integer >= 0) {
                seed = @intCast(sj.integer);
            };
        } else if (std.mem.eql(u8, op_j.string, "action")) {
            const nm = parsed.object.get("name") orelse continue;
            if (nm != .string) continue;
            const args_json = if (parsed.object.get("args")) |aj|
                try std.json.Stringify.valueAlloc(a, aj, .{})
            else
                "{}";
            try cmds.append(a, .{
                .action = try a.dupe(u8, nm.string),
                .args_json = args_json,
            });
        }
    }
    return .{ .seed = seed, .cmds = cmds.items };
}

// ------------------------------------------------------------------ reporting

fn writeCoverageJson(w: *std.Io.Writer, cov: []const ActionCov) !void {
    try w.writeAll(",\"coverage\":[");
    for (cov, 0..) |c, i| {
        if (i > 0) try w.writeByte(',');
        try w.writeAll("{\"action\":");
        try rt.jsonStr(w, c.name);
        try w.print(",\"fault\":{},\"calls\":{d},\"accepted\":{d},\"rejected\":{d}}}", .{ c.is_fault, c.calls, c.accepted, c.rejected });
    }
    try w.writeByte(']');
}

fn writeTraceJson(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, trace: []const TraceEntry) !void {
    try w.writeAll(",\"trace\":[");
    for (trace, 0..) |step, k| {
        if (k > 0) try w.writeByte(',');
        try w.writeAll("{\"action\":");
        if (step.action) |an| try rt.jsonStr(w, an) else try w.writeAll("null");
        if (step.action != null) {
            try w.writeAll(",\"args\":");
            try w.writeAll(step.args_json);
        }
        try w.writeAll(",\"changed\":[");
        if (k > 0) {
            const prev = trace[k - 1].vals;
            var first = true;
            for (step.vals, prev, p.m.variables) |cur_v, prev_v, vn| {
                if (!V.eql(cur_v, prev_v)) {
                    if (!first) try w.writeByte(',');
                    first = false;
                    try rt.jsonStr(w, vn);
                }
            }
        }
        try w.writeAll("],\"state\":");
        try format.writeStateJson(w, p, step.vals);
        try w.writeAll(",\"stateText\":");
        try format.writeStateText(a, w, p, step.vals);
        try w.writeByte('}');
    }
    try w.writeByte(']');
}

fn dumpMbtTrace(io: std.Io, a: std.mem.Allocator, p: *const E.Program, fmt: []const u8, path: []const u8, trace: []const TraceEntry) !void {
    const states = try a.alloc([]const Value, trace.len);
    const labels = try a.alloc(u32, trace.len);
    for (trace, 0..) |step, i| {
        states[i] = step.vals;
        labels[i] = 0;
        if (step.action) |an| {
            for (p.m.defs) |def| {
                if (std.mem.eql(u8, def.name, an)) {
                    labels[i] = E.defLabel(def);
                    break;
                }
            }
        }
    }
    try format.dumpTraceFile(a, io, fmt, path, p, states, labels, null);
}

fn exitCodeFor(kind: shrink.FailKind) u8 {
    return switch (kind) {
        .invariant => 12,
        .action_property => 13,
        .non_conforming => 20,
        .harness_error => 255,
    };
}

// ------------------------------------------------------------------ entrypoint

/// Runs Active Model-Based Testing (`tlz mbt`) against a real service harness.
pub fn run(a: std.mem.Allocator, io: std.Io, pr: *prep.Prep, o: Options) !u8 {
    const t0 = std.Io.Timestamp.now(io, .awake).nanoseconds;
    const p = &pr.p;
    const nvars = p.m.variables.len;

    // Collect initial states from the spec.
    var init_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer init_arena.deinit();
    const trail = try a.alloc(u32, nvars + 1);
    const same = try a.alloc(bool, nvars);
    var inits = SuccList{ .a = init_arena.allocator() };
    {
        const next_opt = try init_arena.allocator().alloc(?Value, nvars);
        @memset(next_opt, null);
        var ic = E.Ctx{ .p = p, .a = init_arena.allocator(), .next = next_opt, .init_mode = true, .trail = trail, .same = same, .level = 1 };
        ic.act(p.init, null, null, .{ .ctx = &inits, .emit = SuccList.emit }) catch |e| {
            var obuf: [2048]u8 = undefined;
            var fw = std.Io.File.stdout().writer(io, &obuf);
            const msg = if (ic.err_msg.len > 0) ic.err_msg else @errorName(e);
            if (o.json) {
                try fw.interface.writeAll("{\"status\":\"error\",\"mode\":\"mbt\",\"message\":");
                try rt.jsonStr(&fw.interface, msg);
                try fw.interface.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            } else {
                try fw.interface.print("Error: failed to compute initial states: {s}\n", .{msg});
            }
            try fw.interface.flush();
            return 255;
        };
    }
    if (inits.states.items.len == 0) {
        var obuf: [1024]u8 = undefined;
        var fw = std.Io.File.stdout().writer(io, &obuf);
        if (o.json) {
            try fw.interface.print("{{\"status\":\"setup-error\",\"kind\":\"semantic\",\"message\":\"spec has no initial states\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        } else {
            try fw.interface.writeAll("Error: spec has no initial states\n");
        }
        try fw.interface.flush();
        return 150;
    }
    const init_states = try a.alloc([]const Value, inits.states.items.len);
    for (inits.states.items, init_states) |st, *dst| dst.* = try Driver.copyState(a, st);

    // Extract top-level actions & mark `.tlz` faults.
    const action_infos = try E.extractActions(p, a);
    if (pr.tlz_checked) |cs| {
        for (action_infos) |*ai| {
            for (cs.actions) |ta| {
                if (std.mem.eql(u8, ta.name, ai.name) and ta.is_fault) {
                    ai.is_fault = true;
                    break;
                }
            }
        }
    }
    const cov = try a.alloc(ActionCov, action_infos.len);
    for (action_infos, cov) |ai, *c| c.* = .{ .name = ai.name, .is_fault = ai.is_fault };

    // Set up transport (--cmd or --http).
    var transport: Transport = if (o.cmd) |cmd_str| .{
        .cmd = .{
            .io = io,
            .cmd_str = cmd_str,
            .in_buf = try a.alloc(u8, 1 << 20),
            .out_buf = try a.alloc(u8, 64 << 10),
        },
    } else if (o.http_url) |url| .{
        .http = .{
            .io = io,
            .url = url,
            .client = .{ .allocator = std.heap.smp_allocator, .io = io },
        },
    } else unreachable;
    defer transport.deinit();

    var drv = Driver{
        .a = a,
        .io = io,
        .pr = pr,
        .p = p,
        .o = o,
        .transport = &transport,
        .action_infos = action_infos,
        .model_ids = try conform.collectModelNames(p, a),
        .init_states = init_states,
        .cov = cov,
        .nvars = nvars,
        .trail = trail,
        .same = same,
    };

    var total_runs: u64 = 0;
    var total_steps: u64 = 0;
    var failure: ?FailureDetail = null;
    var timed_out = false;

    if (o.replay_path) |rpath| {
        // Deterministic replay of a saved .jsonl reproducer.
        const loaded = loadRepro(a, io, rpath) catch |e| {
            var obuf: [1024]u8 = undefined;
            var fw = std.Io.File.stdout().writer(io, &obuf);
            const msg = try std.fmt.allocPrint(a, "cannot read replay file '{s}': {s}", .{ rpath, @errorName(e) });
            if (o.json) {
                try fw.interface.writeAll("{\"status\":\"setup-error\",\"kind\":\"config\",\"message\":");
                try rt.jsonStr(&fw.interface, msg);
                try fw.interface.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            } else {
                try fw.interface.print("Error: {s}\n", .{msg});
            }
            try fw.interface.flush();
            return 151;
        };
        total_runs = 1;
        total_steps = loaded.cmds.len;
        const cap = try drv.captureReplayTrace(a, loaded.seed, loaded.cmds);
        if (cap.failed) {
            failure = .{
                .sig = cap.fail_sig,
                .msg = cap.fail_msg,
                .seed = loaded.seed,
                .run_idx = 1,
                .step_idx = if (cap.trace.len > 0) cap.trace.len - 1 else 0,
                .cmds = loaded.cmds,
                .trace = cap.trace,
                .divergence = cap.divergence,
                .original_steps = loaded.cmds.len,
            };
        }
    } else {
        // Active MBT exploration loop.
        var ep_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer ep_arena.deinit();
        var step_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer step_arena.deinit();

        var run_idx: u64 = 0;
        while (run_idx < o.runs) : (run_idx += 1) {
            if (drv.timedOut()) {
                timed_out = true;
                break;
            }
            _ = ep_arena.reset(.retain_capacity);
            const ea = ep_arena.allocator();
            const ep_seed = o.seed +% run_idx *% 0x9e37_79b9_7f4a_7c15;
            var prng = std.Random.DefaultPrng.init(ep_seed);
            const rnd = prng.random();

            var cmds: std.ArrayList(shrink.StepCmd) = .empty;
            var trace: std.ArrayList(TraceEntry) = .empty;

            _ = step_arena.reset(.retain_capacity);
            const rst = try drv.doReset(step_arena.allocator(), ep_seed);
            total_runs += 1;
            if (rst.app_state.len > 0) {
                try trace.append(ea, .{ .action = null, .args_json = "{}", .vals = try Driver.copyState(ea, rst.app_state) });
            }
            if (!rst.ok) {
                failure = .{
                    .sig = .{ .kind = rst.fail_sig.kind, .name = try a.dupe(u8, rst.fail_sig.name) },
                    .msg = try a.dupe(u8, rst.fail_msg),
                    .seed = ep_seed,
                    .run_idx = run_idx + 1,
                    .step_idx = 0,
                    .cmds = &.{},
                    .trace = try dupeTrace(a, trace.items),
                    .original_steps = 0,
                };
                break;
            }
            var cur_model = try Driver.copyState(ea, rst.model_state);
            var cur_app = try Driver.copyState(ea, rst.app_state);

            var step_i: u64 = 0;
            while (step_i < o.depth) : (step_i += 1) {
                if (drv.timedOut()) {
                    timed_out = true;
                    break;
                }
                _ = step_arena.reset(.retain_capacity);
                const sa = step_arena.allocator();
                const chosen = (try drv.pickEnabledAction(sa, cur_model, rnd, @intCast(step_i + 1))) orelse break;
                const aj_copy = try ea.dupe(u8, chosen.args_json);
                try cmds.append(ea, .{ .action = chosen.ai.name, .args_json = aj_copy });
                total_steps += 1;

                const out = try drv.executeAndDualCheck(
                    sa,
                    cur_model,
                    cur_app,
                    chosen.ai.name,
                    aj_copy,
                    chosen.expected_succs,
                    @intCast(step_i + 1),
                    false,
                    true,
                );
                try trace.append(ea, .{
                    .action = chosen.ai.name,
                    .args_json = aj_copy,
                    .vals = try Driver.copyState(ea, if (out.app_vals.len > 0) out.app_vals else cur_app),
                });
                if (!out.ok) {
                    const dup_cmds = try a.alloc(shrink.StepCmd, cmds.items.len);
                    for (cmds.items, dup_cmds) |c, *dst| dst.* = .{ .action = try a.dupe(u8, c.action), .args_json = try a.dupe(u8, c.args_json) };
                    failure = .{
                        .sig = .{ .kind = out.fail_sig.kind, .name = try a.dupe(u8, out.fail_sig.name) },
                        .msg = try a.dupe(u8, out.fail_msg),
                        .seed = ep_seed,
                        .run_idx = run_idx + 1,
                        .step_idx = cmds.items.len,
                        .cmds = dup_cmds,
                        .trace = try dupeTrace(a, trace.items),
                        .divergence = if (out.divergence) |dv| try dupeDivergence(a, dv) else null,
                        .original_steps = cmds.items.len,
                    };
                    break;
                }
                cur_model = try Driver.copyState(ea, out.next_model);
                cur_app = try Driver.copyState(ea, out.app_vals);
            }
            if (failure != null or timed_out) break;
        }
    }

    // Optional shrinking + reproducer saving on failure.
    if (failure) |*fail| {
        if (o.do_shrink and fail.cmds.len > 0 and fail.sig.kind != .harness_error) {
            const sres = try shrink.shrink(
                a,
                .{ .ctx = &drv, .replayFn = Driver.replayForShrink },
                fail.seed,
                fail.cmds,
                fail.sig,
                .{ .io = io, .deadline_ns = o.deadline_ns },
            );
            fail.flaky = sres.flaky;
            fail.shrink_attempts = sres.attempts;
            if (!sres.flaky and sres.steps.len <= fail.cmds.len) {
                fail.shrunk = sres.shrunk_len < sres.original_len or !sameCmds(fail.cmds, sres.steps);
                fail.cmds = sres.steps;
                // Re-capture trace on the shrunk command list so output/diff/mermaid show minimal trace!
                const cap = try drv.captureReplayTrace(a, fail.seed, fail.cmds);
                if (cap.trace.len > 0) {
                    fail.trace = cap.trace;
                    if (cap.fail_msg.len > 0) fail.msg = cap.fail_msg;
                    if (cap.divergence != null) fail.divergence = cap.divergence;
                }
            }
        }
        if (!o.no_repro and o.replay_path == null and fail.sig.kind != .harness_error) {
            fail.repro_file = saveRepro(a, io, o.repro_dir, fail.sig, fail.seed, fail.cmds) catch null;
        }
        if (o.dump_trace_fmt) |dfmt| if (o.dump_trace_path) |dpath| {
            try dumpMbtTrace(io, a, p, dfmt, dpath, fail.trace);
        };
    }

    const elapsed = @as(f64, @floatFromInt(std.Io.Timestamp.now(io, .awake).nanoseconds - t0)) / 1e9;
    var obuf: [8192]u8 = undefined;
    var fw = std.Io.File.stdout().writer(io, &obuf);
    const w = &fw.interface;

    if (failure) |fail| {
        const status_str = fail.sig.kind.label();
        if (o.json) {
            try w.print("{{\"status\":\"{s}\",\"mode\":\"mbt\"", .{status_str});
            if (fail.sig.name.len > 0) {
                try w.writeAll(",\"name\":");
                try rt.jsonStr(w, fail.sig.name);
            }
            try w.writeAll(",\"message\":");
            try rt.jsonStr(w, fail.msg);
            try w.print(",\"runs\":{d},\"steps\":{d},\"seed\":{d},\"run\":{d},\"flaky\":{},\"shrunk\":{},\"originalSteps\":{d},\"shrunkSteps\":{d}", .{
                total_runs, total_steps, fail.seed, fail.run_idx, fail.flaky, fail.shrunk, fail.original_steps, fail.cmds.len,
            });
            if (fail.repro_file) |rf| {
                try w.writeAll(",\"reproFile\":");
                try rt.jsonStr(w, rf);
            }
            if (fail.divergence) |dv| {
                try writeDivergenceJson(w, dv);
            }
            try writeTraceJson(a, w, p, fail.trace);
            try writeCoverageJson(w, cov);
            try w.print(",\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ elapsed, rt.version, rt.schema });
        } else {
            try w.print("Error: MBT {s}", .{status_str});
            if (fail.sig.name.len > 0) try w.print(" '{s}'", .{fail.sig.name});
            try w.print(" on run {d} (seed {d}): {s}\n", .{ fail.run_idx, fail.seed, fail.msg });
            if (fail.flaky) {
                try w.writeAll("Warning: failure did not reproduce on stability replay (flaky / non-deterministic harness).\n");
            } else if (fail.shrunk) {
                try w.print("Shrunk counterexample from {d} to {d} step(s) in {d} replay attempt(s).\n", .{ fail.original_steps, fail.cmds.len, fail.shrink_attempts });
            }
            if (fail.divergence) |dv| {
                try w.print("Divergence ({s}):\n", .{dv.kind});
                for (dv.diffs) |df| {
                    try w.print("  {s}: expected {s}, got {s}\n", .{ df.variable, df.expected_json, df.actual_json });
                }
                for (dv.failed_guards_text) |gl| {
                    try w.print("  failed guard: {s}\n", .{gl});
                }
            }
            if (fail.trace.len > 0) {
                try w.writeByte('\n');
                for (fail.trace, 0..) |step, k| {
                    if (step.action) |an| {
                        try w.print("State {d}: <{s}({s})>\n", .{ k + 1, an, step.args_json });
                    } else {
                        try w.print("State {d}: <Initial state>\n", .{k + 1});
                    }
                    for (step.vals, p.m.variables, 0..) |v, vn, vi| {
                        if (o.trace_diff and k > 0 and V.eql(v, fail.trace[k - 1].vals[vi])) continue;
                        try w.print("/\\ {s} = ", .{vn});
                        if (vi < p.table_vars.len and p.table_vars[vi]) {
                            try conform.writeTableJson(p.intern.names.items, w, v);
                        } else {
                            try conform.writeValueJson(p.intern.names.items, w, v);
                        }
                        try w.writeByte('\n');
                    }
                    try w.writeByte('\n');
                }
            }
            if (fail.repro_file) |rf| {
                try w.print("Saved reproducer: {s}\n", .{rf});
                if (o.cmd) |cmd_str| {
                    try w.print("Replay: tlz mbt --cmd \"{s}\" --replay {s} {s}\n", .{ cmd_str, rf, o.spec_path });
                } else if (o.http_url) |url| {
                    try w.print("Replay: tlz mbt --http {s} --replay {s} {s}\n", .{ url, rf, o.spec_path });
                }
            }
        }
        try fw.interface.flush();
        return exitCodeFor(fail.sig.kind);
    }

    if (timed_out) {
        if (o.json) {
            try w.print("{{\"status\":\"incomplete\",\"mode\":\"mbt\",\"reason\":\"timeout\",\"runs\":{d},\"steps\":{d},\"seed\":{d}", .{ total_runs, total_steps, o.seed });
            try writeCoverageJson(w, cov);
            try w.print(",\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ elapsed, rt.version, rt.schema });
        } else {
            try w.print("MBT stopped at timeout after {d} run(s), {d} step(s). No error found so far.\n", .{ total_runs, total_steps });
        }
        try fw.interface.flush();
        return 98;
    }

    if (o.json) {
        try w.print("{{\"status\":\"ok\",\"mode\":\"mbt\",\"runs\":{d},\"steps\":{d},\"seed\":{d}", .{ total_runs, total_steps, o.seed });
        try writeCoverageJson(w, cov);
        try w.print(",\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ elapsed, rt.version, rt.schema });
    } else {
        try w.print("MBT passed: {d} run(s), {d} step(s) verified in {d:.2}s (seed {d}).\n", .{ total_runs, total_steps, elapsed, o.seed });
        var uncovered: usize = 0;
        for (cov) |c| {
            if (c.calls == 0) uncovered += 1;
            if (o.verbose or c.calls == 0) {
                try w.print("  {s}{s}: {d} call(s) ({d} accepted, {d} rejected)\n", .{ c.name, if (c.is_fault) " [fault]" else "", c.calls, c.accepted, c.rejected });
            }
        }
        if (uncovered > 0) {
            try w.print("Note: {d} action(s) had 0 calls during MBT.\n", .{uncovered});
        }
    }
    try fw.interface.flush();
    return 0;
}

fn writeDivergenceJson(w: *std.Io.Writer, dv: DivergenceDiag) !void {
    try w.writeAll(",\"divergence\":{\"kind\":");
    try rt.jsonStr(w, dv.kind);
    if (dv.diffs.len > 0) {
        try w.writeAll(",\"diff\":[");
        for (dv.diffs, 0..) |df, i| {
            if (i > 0) try w.writeByte(',');
            try w.writeAll("{\"variable\":");
            try rt.jsonStr(w, df.variable);
            try w.writeAll(",\"expected\":");
            try w.writeAll(df.expected_json);
            try w.writeAll(",\"actual\":");
            try w.writeAll(df.actual_json);
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }
    if (dv.expected_state_json) |es| {
        try w.writeAll(",\"expectedState\":");
        try w.writeAll(es);
    }
    if (dv.failed_guards_json) |fg| {
        try w.writeAll(",\"failedGuards\":");
        try w.writeAll(fg);
    }
    try w.writeByte('}');
}

fn dupeDivergence(a: std.mem.Allocator, dv: DivergenceDiag) !DivergenceDiag {
    const diffs = try a.alloc(VarDiff, dv.diffs.len);
    for (dv.diffs, diffs) |df, *dst| {
        dst.* = .{
            .variable = try a.dupe(u8, df.variable),
            .expected_json = try a.dupe(u8, df.expected_json),
            .actual_json = try a.dupe(u8, df.actual_json),
        };
    }
    const fgt = try a.alloc([]const u8, dv.failed_guards_text.len);
    for (dv.failed_guards_text, fgt) |gl, *dst| dst.* = try a.dupe(u8, gl);
    return .{
        .kind = try a.dupe(u8, dv.kind),
        .diffs = diffs,
        .expected_state_json = if (dv.expected_state_json) |es| try a.dupe(u8, es) else null,
        .failed_guards_json = if (dv.failed_guards_json) |fg| try a.dupe(u8, fg) else null,
        .failed_guards_text = fgt,
    };
}

fn dupeTrace(a: std.mem.Allocator, items: []const TraceEntry) ![]const TraceEntry {
    const out = try a.alloc(TraceEntry, items.len);
    for (items, out) |it, *dst| {
        dst.* = .{
            .action = if (it.action) |an| try a.dupe(u8, an) else null,
            .args_json = try a.dupe(u8, it.args_json),
            .vals = try Driver.copyState(a, it.vals),
        };
    }
    return out;
}

fn sameCmds(a_cmds: []const shrink.StepCmd, b_cmds: []const shrink.StepCmd) bool {
    if (a_cmds.len != b_cmds.len) return false;
    for (a_cmds, b_cmds) |x, y| {
        if (!std.mem.eql(u8, x.action, y.action) or !std.mem.eql(u8, x.args_json, y.args_json)) return false;
    }
    return true;
}
