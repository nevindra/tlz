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
const audit = @import("audit.zig");
const Value = V.Value;
const J = std.json.Value;

pub const ExportReproLang = enum { vitest, pytest, go };

pub const Options = struct {
    cmd: ?[]const u8 = null,
    http_url: ?[]const u8 = null,
    runs: u64 = 100,
    depth: u64 = 50,
    seed: u64 = 1,
    guided: bool = false,
    do_shrink: bool = false,
    replay_path: ?[]const u8 = null,
    repro_dir: []const u8 = ".tlz-repro",
    no_repro: bool = false,
    json: bool = false,
    trace_diff: bool = false,
    dump_trace_fmt: ?[]const u8 = null,
    dump_trace_path: ?[]const u8 = null,
    deadline_ns: ?i96 = null,
    max_mem_bytes: ?u64 = null,
    require_all_actions: bool = false,
    require_all_fields: bool = false,
    require_witnesses: bool = false,
    probe_disabled: u32 = 0,
    no_probe_disabled: bool = false,
    strict_error_order: bool = false,
    export_repro: ?ExportReproLang = null,
    verbose: bool = false,
    spec_path: []const u8 = "",
};

fn effectiveProbeDisabled(o: Options, has_guard_errors: bool) u32 {
    if (o.no_probe_disabled) return 0;
    if (o.probe_disabled > 0) return o.probe_disabled;
    return if (has_guard_errors) 4 else 0;
}

fn errorCodeMatches(actual: []const u8, expected: []const u8) bool {
    const norm_actual = if (actual.len > 0 and actual[0] == ':') actual[1..] else actual;
    const norm_expected = if (expected.len > 0 and expected[0] == ':') expected[1..] else expected;
    return std.mem.eql(u8, norm_actual, norm_expected);
}

const WitnessTrack = struct {
    name: []const u8,
    def: ?*ast.Def = null,
    reached: bool = false,
    prefix: []const shrink.StepCmd = &.{},
    prefix_tried: bool = false,
};

const cov_words = 1024; // 65536 buckets

fn quantizeInt(x: i64) u64 {
    if (x >= -2 and x <= 16) return @intCast(x + 3);
    if (x < 0) return 20 +% @as(u64, 64 - @clz(@abs(x)));
    return 100 +% @as(u64, 64 - @clz(@abs(x)));
}

fn quantizeLen(n: usize) u64 {
    if (n == 0) return 0;
    if (n == 1) return 1;
    if (n == 2) return 2;
    if (n <= 4) return 3;
    if (n <= 8) return 4;
    return 5;
}

fn quantizeValue(v: Value) u64 {
    return switch (v) {
        .boolean => |b| if (b) 1 else 0,
        .int => |x| quantizeInt(x),
        .str => |id| V.mix(0x101, id),
        .model => |id| V.mix(0x202, id),
        .set => |xs| V.mix(0x303, quantizeLen(xs.len)),
        .seq => |xs| blk: {
            var h = V.mix(0x404, quantizeLen(xs.len));
            if (xs.len > 0) h = V.mix(h, quantizeValue(xs[0]));
            break :blk h;
        },
        .func => |f| blk: {
            var h = V.mix(0x505, quantizeLen(f.keys.len));
            for (f.vals[0..@min(f.vals.len, 4)]) |fv| h = V.mix(h, quantizeValue(fv));
            break :blk h;
        },
    };
}

fn mbtCovBucket(st: []const Value, action_idx: usize) u16 {
    var h: u64 = 0x517cc1b727220a95;
    for (st) |v| h = V.mix(h, quantizeValue(v));
    h = V.mix(h, @as(u64, @intCast(action_idx + 1)) *% 0x9e37_79b9_7f4a_7c15);
    return @truncate(h ^ (h >> 16));
}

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
            if (@backingInt(res.status) >= 400) return error.HarnessHttpError;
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
    kind: []const u8, // "state-mismatch" | "app-rejected" | "guard-violated" | "error-code-mismatch"
    diffs: []const VarDiff = &.{},
    expected_state_json: ?[]const u8 = null,
    failed_guards_json: ?[]const u8 = null, // JSON array `[...]`
    failed_guards_text: []const []const u8 = &.{},
    expected_errors: []const []const u8 = &.{},
    actual_error: ?[]const u8 = null,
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
    repro_test_file: ?[]const u8 = null,
    disabled_probe_fail: bool = false,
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
    seen_fields: []bool,
    witnesses: []WitnessTrack,
    cov_bitmap: [cov_words]u64 = @splat(0),
    cov_buckets: u64 = 0,
    nvars: usize,
    trail: []u32,
    same: []bool,
    within: conform.WithinMonitor = .{},
    probe_replay: bool = false,

    fn isBucketNew(d: *const Driver, bucket: u16) bool {
        return (d.cov_bitmap[bucket >> 6] & (@as(u64, 1) << @intCast(bucket & 63))) == 0;
    }

    fn markBucket(d: *Driver, bucket: u16) void {
        const mask = @as(u64, 1) << @intCast(bucket & 63);
        if ((d.cov_bitmap[bucket >> 6] & mask) == 0) {
            d.cov_bitmap[bucket >> 6] |= mask;
            d.cov_buckets += 1;
        }
    }

    fn recordObservedFields(d: *Driver, state_j: J) void {
        if (state_j != .object) return;
        var it = state_j.object.iterator();
        while (it.next()) |kv| {
            for (d.p.m.variables, 0..) |vn, idx| {
                if (std.mem.eql(u8, vn, kv.key_ptr.*)) {
                    if (idx < d.seen_fields.len) d.seen_fields[idx] = true;
                    break;
                }
            }
        }
    }

    fn recordWitnesses(d: *Driver, sa: std.mem.Allocator, vals: []const Value, level: u32) void {
        if (d.witnesses.len == 0 or vals.len == 0) return;
        var ic = E.Ctx{ .p = d.p, .a = sa, .cur = vals, .next = &.{}, .level = level };
        for (d.witnesses) |*wt| {
            if (wt.reached) continue;
            const def = wt.def orelse continue;
            if (ic.evalBool(def.body, null) catch false) wt.reached = true;
        }
    }

    fn hitsUnreachedWitness(d: *const Driver, sa: std.mem.Allocator, vals: []const Value, level: u32) bool {
        if (d.witnesses.len == 0 or vals.len == 0) return false;
        var ic = E.Ctx{ .p = d.p, .a = sa, .cur = vals, .next = &.{}, .level = level };
        for (d.witnesses) |wt| {
            if (wt.reached) continue;
            const def = wt.def orelse continue;
            if (ic.evalBool(def.body, null) catch false) return true;
        }
        return false;
    }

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
    /// Evaluates user business laws before `TypeOK` so bound-violating bugs report the
    /// clearest domain law name (e.g. `no_oversell`) instead of generic `TypeOK`.
    fn checkInvariants(d: *const Driver, sa: std.mem.Allocator, vals: []const Value, level: u32) !?[]const u8 {
        if (d.p.invariants.len == 0) return null;
        var ic = E.Ctx{ .p = d.p, .a = sa, .cur = vals, .next = &.{}, .level = level };
        var typeok_idx: ?usize = null;
        for (d.p.invariants, d.p.invariant_names, 0..) |inv, name, i| {
            if (std.mem.eql(u8, name, "TypeOK")) {
                typeok_idx = i;
                continue;
            }
            const ok = ic.evalBool(inv, null) catch return null;
            if (!ok) return name;
        }
        if (typeok_idx) |ti| {
            const ok = ic.evalBool(d.p.invariants[ti], null) catch return null;
            if (!ok) return d.p.invariant_names[ti];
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
    fn overlayAppState(d: *const Driver, sa: std.mem.Allocator, base_vals: []const Value, state_j: J) !?[]Value {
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
        d.recordObservedFields(stj);

        // 1. Direct law check on returned observable state.
        d.within.reset();
        const surface_opt = if (d.pr.surface) |*sm| sm else null;
        const app_vals = (try d.overlayAppState(sa, d.init_states[0], stj)) orelse null;
        if (app_vals) |av| {
            try conform.updatePastMonitors(d.p, surface_opt, sa, null, av, 1);
            if (try d.checkInvariants(sa, av, 1)) |bad_law| {
                return .{
                    .ok = false,
                    .app_state = av,
                    .fail_sig = .{ .kind = .invariant, .name = bad_law },
                    .fail_msg = try std.fmt.allocPrint(sa, "initial state returned by app violates law '{s}'", .{bad_law}),
                };
            }
            if (try d.within.observe(d.p, &d.pr.live, sa, null, av, 1)) |bad_within| {
                return .{
                    .ok = false,
                    .app_state = av,
                    .fail_sig = .{ .kind = .action_property, .name = bad_within },
                    .fail_msg = try std.fmt.allocPrint(sa, "initial state violates step-bounded law '{s}'", .{bad_within}),
                };
            }
        }

        // 2. Match against spec initial states.
        for (d.init_states) |ist| {
            if (d.matchesAppState(ist, stj)) {
                const av = app_vals orelse ist;
                d.recordWitnesses(sa, av, 1);
                return .{ .ok = true, .model_state = ist, .app_state = av };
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
        ai_idx: usize = 0,
        args: []const Value,
        args_json: []const u8,
        expected_succs: []const []const Value,
    };

    /// Picks an enabled `(action, args)` from `cur_vals`.
    /// When `o.guided` is true, evaluates a candidate pool and scores transitions by
    /// L1 `(action, quantized_state)` novelty, unreached witness hits, uncovered actions,
    /// and fault exploration priority.
    fn pickEnabledAction(d: *Driver, sa: std.mem.Allocator, cur_vals: []const Value, rnd: std.Random, level: u32) !?ChosenStep {
        if (d.action_infos.len == 0) return null;
        // Build permutation of action indices, prioritizing actions with fewer calls (especially 0).
        const order = try sa.alloc(usize, d.action_infos.len);
        for (order, 0..) |*slot, i| slot.* = i;
        rnd.shuffle(usize, order);
        // Move zero-call actions and faults to the front with high probability.
        if (d.o.guided or rnd.uintLessThan(u8, 100) < 75) {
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
        var best_choice: ?ChosenStep = null;
        var best_score: i64 = -1;
        var candidates_found: usize = 0;
        const max_candidates: usize = if (d.o.guided) 8 else 1;

        for (order) |ai_idx| {
            if (candidates_found >= max_candidates) break;
            const ai = d.action_infos[ai_idx];
            if (!ai.direct_ok) continue;
            const nparams = ai.def.params.len;
            var cand_opt: ?ChosenStep = null;
            if (nparams == 0) {
                const sl = d.evalStepDirect(sa, cur_vals, ai, &.{}, level) catch continue;
                if (sl.states.items.len > 0) {
                    cand_opt = .{
                        .ai = ai,
                        .ai_idx = ai_idx,
                        .args = &.{},
                        .args_json = "{}",
                        .expected_succs = sl.states.items,
                    };
                }
            } else {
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
                        cand_opt = .{
                            .ai = ai,
                            .ai_idx = ai_idx,
                            .args = try sa.dupe(Value, args),
                            .args_json = aj,
                            .expected_succs = sl.states.items,
                        };
                        break;
                    }
                }
            }
            if (cand_opt) |cand| {
                candidates_found += 1;
                if (!d.o.guided) return cand;
                var score: i64 = @intCast(rnd.uintLessThan(u32, 32));
                if (d.cov[ai_idx].calls == 0) score += 400;
                if (ai.is_fault and d.cov[ai_idx].calls < 5) score += 150;
                score += @intCast(100 / (1 + d.cov[ai_idx].calls));
                if (cand.expected_succs.len > 0) {
                    const succ0 = cand.expected_succs[0];
                    if (d.isBucketNew(mbtCovBucket(succ0, ai_idx))) score += 250;
                    if (d.hitsUnreachedWitness(sa, succ0, level + 1)) score += 1000;
                }
                if (score > best_score) {
                    best_score = score;
                    best_choice = cand;
                }
            }
        }
        if (best_choice) |bc| return bc;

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
        var pick = rnd.uintLessThan(usize, sl.states.items.len);
        if (d.o.guided) {
            var fb_best: i64 = -1;
            for (sl.states.items, sl.labels.items, 0..) |st, lb, si| {
                const nm0 = E.stepName(d.p, lb, sa);
                const ci = d.covIndex(nm0) orelse 0;
                var sc: i64 = @intCast(rnd.uintLessThan(u32, 32));
                if (ci < d.cov.len and d.cov[ci].calls == 0) sc += 400;
                if (ci < d.action_infos.len and d.action_infos[ci].is_fault and d.cov[ci].calls < 5) sc += 150;
                if (d.isBucketNew(mbtCovBucket(st, ci))) sc += 250;
                if (d.hitsUnreachedWitness(sa, st, level + 1)) sc += 1000;
                if (sc > fb_best) {
                    fb_best = sc;
                    pick = si;
                }
            }
        }
        const nm = E.stepName(d.p, sl.labels.items[pick], sa);
        const ai = d.findActionInfo(nm) orelse return null;
        const ai_idx = d.covIndex(nm) orelse 0;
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
            .ai_idx = ai_idx,
            .args = chosen_args,
            .args_json = try d.formatArgsJson(sa, ai.def, chosen_args),
            .expected_succs = matching.items,
        };
    }

    /// Reconstructs concrete `(action, args_json)` commands for a model trace (used by
    /// `--guided` witness-directed prefix seeding).
    fn traceToStepCmds(d: *Driver, a: std.mem.Allocator, trace: []const []const Value) ![]const shrink.StepCmd {
        if (trace.len <= 1) return &.{};
        var cmds: std.ArrayList(shrink.StepCmd) = .empty;
        var sa_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer sa_arena.deinit();
        const root = E.coverageRoot(d.p);
        for (0..trace.len - 1) |k| {
            _ = sa_arena.reset(.retain_capacity);
            const sa = sa_arena.allocator();
            var sl = SuccList{ .a = sa };
            const next_opt = try sa.alloc(?Value, d.nvars);
            @memset(next_opt, null);
            var c = E.Ctx{
                .p = d.p,
                .a = sa,
                .cur = trace[k],
                .next = next_opt,
                .init_mode = false,
                .trail = d.trail,
                .same = d.same,
                .level = @intCast(k + 1),
                .cov_on = true,
                .cov_root = root,
            };
            c.act(d.p.next, null, null, .{ .ctx = &sl, .emit = SuccList.emit }) catch return &.{};
            var matched_cmd: ?shrink.StepCmd = null;
            for (sl.states.items, sl.labels.items, sl.args.items) |st, lb, av| {
                var same_st = true;
                for (st, trace[k + 1]) |x, y| if (!V.eql(x, y)) {
                    same_st = false;
                    break;
                };
                if (!same_st) continue;
                const nm = E.stepName(d.p, lb, sa);
                const ai = d.findActionInfo(nm) orelse continue;
                if (av.len != ai.def.params.len) continue;
                const aj = try d.formatArgsJson(a, ai.def, av);
                matched_cmd = .{ .action = try a.dupe(u8, ai.name), .args_json = aj };
                break;
            }
            const cmd = matched_cmd orelse return &.{};
            try cmds.append(a, cmd);
        }
        return cmds.items;
    }

    /// Checks whether a precomputed `(action, args_json)` command is enabled in `cur_model`
    /// and returns its model successor states (empty slice if disabled or invalid).
    fn evalPrefixEnabled(
        d: *Driver,
        sa: std.mem.Allocator,
        cur_model: []const Value,
        action_name: []const u8,
        args_json: []const u8,
        level: u32,
    ) ![]const []const Value {
        const ai = d.findActionInfo(action_name) orelse return &.{};
        const nparams = ai.def.params.len;
        const args = try sa.alloc(Value, nparams);
        if (nparams > 0) {
            const pj = std.json.parseFromSliceLeaky(J, sa, args_json, .{}) catch return &.{};
            const next_opt = try sa.alloc(?Value, d.nvars);
            @memset(next_opt, null);
            var dom_ctx = E.Ctx{ .p = d.p, .a = sa, .cur = cur_model, .next = next_opt, .level = level };
            for (ai.def.params, 0..) |pn, i| {
                const jv: J = switch (pj) {
                    .object => |obj| obj.get(pn) orelse return &.{},
                    .array => |arr| if (i < arr.items.len) arr.items[i] else return &.{},
                    else => return &.{},
                };
                const dom = ai.param_domains[i] orelse return &.{};
                args[i] = (try conform.bindParamFromJson(d.p, &d.model_ids, &dom_ctx, jv, dom)) orelse return &.{};
            }
        }
        const sl = d.evalStepDirect(sa, cur_model, ai, args, level) catch return &.{};
        return sl.states.items;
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

    fn actionHasGuardErrors(d: *const Driver, action_name: []const u8) bool {
        const sm = if (d.pr.surface) |*s| s else return false;
        for (sm.guard_errors) |ge| {
            if (std.mem.eql(u8, ge.action, action_name)) return true;
        }
        return false;
    }

    fn evalExpectedGuardErrors(
        d: *const Driver,
        sa: std.mem.Allocator,
        cur_model: []const Value,
        action_name: []const u8,
        args: []const Value,
        level: u32,
    ) ![]const []const u8 {
        const sm = if (d.pr.surface) |*s| s else return &.{};
        if (sm.guard_errors.len == 0) return &.{};
        var expected: std.ArrayList([]const u8) = .empty;
        var ic = E.Ctx{ .p = d.p, .a = sa, .cur = cur_model, .next = &.{}, .level = level };
        var env: E.Env = null;
        for (args) |av| env = try ic.push(env, .{ .val = av });
        for (sm.guard_errors) |ge| {
            if (!std.mem.eql(u8, ge.action, action_name)) continue;
            const def = d.p.m.findDef(ge.pred_op) orelse continue;
            const ok = ic.evalBool(def.body, env) catch continue;
            if (!ok) {
                var dup = false;
                for (expected.items) |prev| {
                    if (std.mem.eql(u8, prev, ge.err_code)) {
                        dup = true;
                        break;
                    }
                }
                if (!dup) try expected.append(sa, ge.err_code);
                if (d.o.strict_error_order) break;
            }
        }
        return expected.items;
    }

    const DisabledProbe = struct {
        ai: E.ActionInfo,
        args: []const Value,
        args_json: []const u8,
    };

    /// Samples a disabled `(action, args)` pair at `cur_model`, prioritizing
    /// actions with `require ... else :err_code` guards.
    fn pickDisabledAction(d: *Driver, sa: std.mem.Allocator, cur_model: []const Value, rnd: std.Random, level: u32) !?DisabledProbe {
        if (d.action_infos.len == 0) return null;
        const order = try sa.alloc(usize, d.action_infos.len);
        for (order, 0..) |*slot, i| slot.* = i;
        rnd.shuffle(usize, order);
        // Move actions that declare `require` guard errors to the front.
        var front: usize = 0;
        for (0..order.len) |i| {
            if (d.actionHasGuardErrors(d.action_infos[order[i]].name)) {
                std.mem.swap(usize, &order[front], &order[i]);
                front += 1;
            }
        }

        const eval_next = try sa.alloc(?Value, d.nvars);
        for (order) |ai_idx| {
            const ai = d.action_infos[ai_idx];
            if (!ai.direct_ok) continue;
            const nparams = ai.def.params.len;
            if (nparams == 0) {
                const sl = d.evalStepDirect(sa, cur_model, ai, &.{}, level) catch continue;
                if (sl.states.items.len == 0) {
                    return .{ .ai = ai, .args = &.{}, .args_json = "{}" };
                }
            } else {
                var dom_ctx = E.Ctx{ .p = d.p, .a = sa, .cur = cur_model, .next = eval_next, .level = level };
                const args = try sa.alloc(Value, nparams);
                var attempt: usize = 0;
                while (attempt < 24) : (attempt += 1) {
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
                    const sl = d.evalStepDirect(sa, cur_model, ai, args, level) catch continue;
                    if (sl.states.items.len == 0) {
                        return .{
                            .ai = ai,
                            .args = try sa.dupe(Value, args),
                            .args_json = try d.formatArgsJson(sa, ai.def, args),
                        };
                    }
                }
            }
        }
        return null;
    }

    /// Executes one `(action, args_json)` against the real harness and dual-checks:
    /// 1) Direct law check (invariants + `always_step`) on app's returned observable state.
    /// 2) Transition conformance against `model.tlz` via $O(1)$ `actDirect`.
    /// When `probe_mode` is true and the action is disabled in the model, sends it to
    /// the app and validates rejection + `:err_code` (set-membership or strict order).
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
        probe_mode: bool,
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
                if (probe_mode) {
                    return try d.probeDisabledStep(sa, cur_model, prev_app, &ai, args, args_json, level, record_cov);
                }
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
        if (record_cov) d.recordObservedFields(stj);

        // LIVE DUAL-CHECK #1: Evaluate LAWS (state invariants + past-time + `always_step` + `within(k)`) directly on app's observable state!
        const surface_opt = if (d.pr.surface) |*sm| sm else null;
        const app_vals = (try d.overlayAppState(sa, cur_model, stj)) orelse null;
        if (app_vals) |av| {
            try conform.updatePastMonitors(d.p, surface_opt, sa, prev_app, av, level + 1);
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
            if (try d.within.observe(d.p, &d.pr.live, sa, prev_app, av, level + 1)) |bad_within| {
                return .{
                    .ok = false,
                    .app_vals = av,
                    .fail_sig = .{ .kind = .action_property, .name = bad_within },
                    .fail_msg = try std.fmt.allocPrint(sa, "transition {s}({s}) violates step-bounded deadline law '{s}'", .{ action_name, args_json, bad_within }),
                };
            }
        }

        // LIVE DUAL-CHECK #2: Match app's returned observable state against model successors!
        for (expected_succs) |cand| {
            if (d.matchesAppState(cand, stj)) {
                const av = app_vals orelse cand;
                if (record_cov) {
                    d.recordWitnesses(sa, av, level + 1);
                    if (d.o.guided) if (d.covIndex(action_name)) |ci| d.markBucket(mbtCovBucket(cand, ci));
                }
                return .{
                    .ok = true,
                    .next_model = cand,
                    .app_vals = av,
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

    /// Sends a known-disabled `(action, args)` to the harness and checks:
    /// - `ok: true` -> FAIL `non_conforming` / `guard-violated`
    /// - `rejected: true` -> check non-empty `"error"` against `expected_errors`
    ///   (all failing `require` codes, or first only if `strict_error_order`).
    ///   If no `require` failed (only `when`), generic rejection is accepted.
    /// - `ok: false, rejected: false` -> FAIL `harness_error`
    fn probeDisabledStep(
        d: *Driver,
        sa: std.mem.Allocator,
        cur_model: []const Value,
        prev_app: []const Value,
        ai: *const E.ActionInfo,
        args: []const Value,
        args_json: []const u8,
        level: u32,
        record_cov: bool,
    ) !StepOutcome {
        var req_buf: std.Io.Writer.Allocating = .init(sa);
        try req_buf.writer.writeAll("{\"op\":\"action\",\"name\":");
        try rt.jsonStr(&req_buf.writer, ai.name);
        try req_buf.writer.writeAll(",\"args\":");
        try req_buf.writer.writeAll(args_json);
        try req_buf.writer.writeByte('}');

        if (record_cov) if (d.covIndex(ai.name)) |ci| {
            d.cov[ci].calls += 1;
        };

        const raw = d.transport.sendRecv(sa, req_buf.written()) catch |e| {
            return .{
                .ok = false,
                .app_vals = prev_app,
                .fail_sig = .{ .kind = .harness_error },
                .fail_msg = try std.fmt.allocPrint(sa, "harness transport failed probing disabled '{s}': {s}", .{ ai.name, @errorName(e) }),
            };
        };
        const resp = parseHarnessResp(sa, raw);
        if (resp.ok) {
            if (record_cov) if (d.covIndex(ai.name)) |ci| {
                d.cov[ci].accepted += 1;
            };
            const app_vals = if (resp.state) |stj| (try d.overlayAppState(sa, cur_model, stj)) orelse prev_app else prev_app;
            return .{
                .ok = false,
                .app_vals = app_vals,
                .fail_sig = .{ .kind = .non_conforming, .name = "guard-violated" },
                .fail_msg = try std.fmt.allocPrint(sa, "app accepted disabled action '{s}({s})' that violates model guards", .{ ai.name, args_json }),
                .divergence = try d.buildGuardViolatedDiag(sa, cur_model, ai, args),
            };
        }
        if (resp.rejected) {
            if (record_cov) if (d.covIndex(ai.name)) |ci| {
                d.cov[ci].rejected += 1;
            };
            const expected_errors = try d.evalExpectedGuardErrors(sa, cur_model, ai.name, args, level);
            if (expected_errors.len > 0 and resp.err_msg.len > 0) {
                var matched = false;
                for (expected_errors) |exp| {
                    if (errorCodeMatches(resp.err_msg, exp)) {
                        matched = true;
                        break;
                    }
                }
                if (!matched) {
                    var exp_buf: std.Io.Writer.Allocating = .init(sa);
                    try exp_buf.writer.writeByte('[');
                    for (expected_errors, 0..) |exp, i| {
                        if (i > 0) try exp_buf.writer.writeAll(", ");
                        try exp_buf.writer.print(":{s}", .{exp});
                    }
                    try exp_buf.writer.writeByte(']');
                    return .{
                        .ok = false,
                        .app_vals = prev_app,
                        .fail_sig = .{ .kind = .non_conforming, .name = "error-code-mismatch" },
                        .fail_msg = try std.fmt.allocPrint(sa, "app rejected disabled action '{s}({s})' with error '{s}', expected one of {s}", .{ ai.name, args_json, resp.err_msg, exp_buf.written() }),
                        .divergence = .{
                            .kind = "error-code-mismatch",
                            .expected_errors = expected_errors,
                            .actual_error = resp.err_msg,
                        },
                    };
                }
            }
            return .{ .ok = true, .skipped = true, .next_model = cur_model, .app_vals = prev_app };
        }
        return .{
            .ok = false,
            .app_vals = prev_app,
            .fail_sig = .{ .kind = .harness_error },
            .fail_msg = if (resp.err_msg.len > 0)
                try std.fmt.allocPrint(sa, "harness crashed probing disabled '{s}': {s}", .{ ai.name, resp.err_msg })
            else
                try std.fmt.allocPrint(sa, "harness returned ok=false (not rejected) probing disabled '{s}'", .{ai.name}),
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
            const out = try d.executeAndDualCheck(sa, cur_model, cur_app, cmd.action, cmd.args_json, null, @intCast(i + 1), skip_disabled, false, d.probe_replay);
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
            const out = try d.executeAndDualCheck(sa, cur_model, cur_app, cmd.action, cmd.args_json, null, @intCast(i + 1), false, false, d.probe_replay);
            if (out.ok and out.skipped) continue;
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

fn sanitizeTag(a: std.mem.Allocator, raw_tag: []const u8) ![]const u8 {
    const tag = try a.alloc(u8, raw_tag.len);
    for (raw_tag, tag) |ch, *dst| {
        dst.* = if (std.ascii.isAlphanumeric(ch) or ch == '_' or ch == '-') ch else '_';
    }
    return tag;
}

fn sanitizeIdent(a: std.mem.Allocator, raw_tag: []const u8) ![]const u8 {
    const out = try a.alloc(u8, raw_tag.len);
    for (raw_tag, out) |ch, *dst| {
        dst.* = if (std.ascii.isAlphanumeric(ch) or ch == '_') ch else '_';
    }
    return out;
}

fn writeJsonStrLit(w: *std.Io.Writer, s: []const u8) !void {
    try rt.jsonStr(w, s);
}

fn writeGoRawOrQuoted(w: *std.Io.Writer, s: []const u8) !void {
    try rt.jsonStr(w, s);
}

fn saveReproTest(
    a: std.mem.Allocator,
    io: std.Io,
    dir: []const u8,
    lang: ExportReproLang,
    fail: FailureDetail,
    cmd_str: ?[]const u8,
    http_url: ?[]const u8,
) ![]const u8 {
    const cwd = std.Io.Dir.cwd();
    try cwd.createDirPath(io, dir);
    const raw_tag = if (fail.sig.name.len > 0) fail.sig.name else fail.sig.kind.label();
    const tag = try sanitizeTag(a, raw_tag);
    const ident_tag = try sanitizeIdent(a, raw_tag);
    const path = switch (lang) {
        .vitest => try std.fmt.allocPrint(a, "{s}/{s}_{d}.test.ts", .{ dir, tag, fail.seed }),
        .pytest => try std.fmt.allocPrint(a, "{s}/test_{s}_{d}.py", .{ dir, ident_tag, fail.seed }),
        .go => try std.fmt.allocPrint(a, "{s}/{s}_{d}_test.go", .{ dir, ident_tag, fail.seed }),
    };

    const is_probe = fail.disabled_probe_fail;
    const expected_errs: []const []const u8 = if (fail.divergence) |dv| dv.expected_errors else &.{};
    var buf: std.Io.Writer.Allocating = .init(a);
    const w = &buf.writer;

    switch (lang) {
        .vitest => {
            try w.writeAll(
                \\// Auto-generated regression test by `tlz mbt --export-repro vitest`.
                \\import { describe, it, expect } from "vitest";
                \\
            );
            if (cmd_str != null) {
                try w.writeAll("import { spawnSync } from \"node:child_process\";\n\n");
            } else {
                try w.writeByte('\n');
            }
            try w.writeAll("const SEED = ");
            try w.print("{d};\n", .{fail.seed});
            try w.writeAll("const COMMANDS = [\n");
            for (fail.cmds) |cmd| {
                try w.writeAll("  { op: \"action\", name: ");
                try writeJsonStrLit(w, cmd.action);
                try w.writeAll(", args: ");
                try w.writeAll(cmd.args_json);
                try w.writeAll(" },\n");
            }
            try w.writeAll("] as const;\n");
            try w.print("const IS_DISABLED_PROBE = {};\n", .{is_probe});
            try w.writeAll("const EXPECTED_ERRORS: readonly string[] = [");
            for (expected_errs, 0..) |e, i| {
                if (i > 0) try w.writeAll(", ");
                try writeJsonStrLit(w, e);
            }
            try w.writeAll("];\n\n");
            if (cmd_str) |cs| {
                try w.writeAll("const CMD = ");
                try writeJsonStrLit(w, cs);
                try w.writeAll(
                    \\;
                    \\
                    \\function sendAll(reqs: unknown[]): any[] {
                    \\  const payload = reqs.map((r) => JSON.stringify(r)).join("\n") + "\n";
                    \\  const res = spawnSync("/bin/sh", ["-c", CMD], { input: payload, encoding: "utf8" });
                    \\  if (res.error) throw res.error;
                    \\  return (res.stdout || "").trim().split("\n").filter(Boolean).map((l) => JSON.parse(l));
                    \\}
                    \\
                    \\
                );
            } else {
                try w.writeAll("const HTTP_URL = ");
                try writeJsonStrLit(w, http_url orelse "");
                try w.writeAll(
                    \\;
                    \\
                    \\async function sendAll(reqs: unknown[]): Promise<any[]> {
                    \\  const out: any[] = [];
                    \\  for (const r of reqs) {
                    \\    const res = await fetch(HTTP_URL, {
                    \\      method: "POST",
                    \\      headers: { "content-type": "application/json" },
                    \\      body: JSON.stringify(r),
                    \\    });
                    \\    expect(res.status).toBeLessThan(400);
                    \\    out.push(await res.json());
                    \\  }
                    \\  return out;
                    \\}
                    \\
                    \\
                );
            }
            try w.writeAll("describe(\"tlz repro\", () => {\n  it(");
            try writeJsonStrLit(w, try std.fmt.allocPrint(a, "does not reproduce {s} (seed {d})", .{ raw_tag, fail.seed }));
            if (cmd_str != null) {
                try w.writeAll(", () => {\n    const resps = sendAll([{ op: \"reset\", seed: SEED }, ...COMMANDS]);\n");
            } else {
                try w.writeAll(", async () => {\n    const resps = await sendAll([{ op: \"reset\", seed: SEED }, ...COMMANDS]);\n");
            }
            try w.writeAll(
                \\    expect(resps.length).toBe(COMMANDS.length + 1);
                \\    expect(resps[0].ok).toBe(true);
                \\    for (let i = 1; i < resps.length; i++) {
                \\      const r = resps[i];
                \\      if (IS_DISABLED_PROBE && i === resps.length - 1) {
                \\        expect(r.ok).toBe(false);
                \\        expect(r.rejected).toBe(true);
                \\        if (EXPECTED_ERRORS.length > 0 && typeof r.error === "string" && r.error.length > 0) {
                \\          const norm = r.error.startsWith(":") ? r.error.slice(1) : r.error;
                \\          expect(EXPECTED_ERRORS).toContain(norm);
                \\        }
                \\      } else {
                \\        expect(r.ok).toBe(true);
                \\      }
                \\    }
                \\  });
                \\});
                \\
            );
        },
        .pytest => {
            try w.writeAll(
                \\# Auto-generated regression test by `tlz mbt --export-repro pytest`.
                \\import json
                \\
            );
            if (cmd_str != null) {
                try w.writeAll("import subprocess\n\n");
            } else {
                try w.writeAll("import urllib.request\n\n");
            }
            try w.print("SEED = {d}\n", .{fail.seed});
            try w.writeAll("COMMANDS = [\n");
            for (fail.cmds) |cmd| {
                try w.writeAll("    {\"op\": \"action\", \"name\": ");
                try writeJsonStrLit(w, cmd.action);
                try w.writeAll(", \"args\": json.loads(");
                try writeJsonStrLit(w, cmd.args_json);
                try w.writeAll(")},\n");
            }
            try w.writeAll("]\n");
            try w.print("IS_DISABLED_PROBE = {s}\n", .{if (is_probe) "True" else "False"});
            try w.writeAll("EXPECTED_ERRORS = [");
            for (expected_errs, 0..) |e, i| {
                if (i > 0) try w.writeAll(", ");
                try writeJsonStrLit(w, e);
            }
            try w.writeAll("]\n\n");
            if (cmd_str) |cs| {
                try w.writeAll("CMD = ");
                try writeJsonStrLit(w, cs);
                try w.writeAll(
                    \\
                    \\
                    \\def _send_all(reqs):
                    \\    payload = "\n".join(json.dumps(r) for r in reqs) + "\n"
                    \\    proc = subprocess.run(["/bin/sh", "-c", CMD], input=payload, text=True, capture_output=True, check=True)
                    \\    return [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
                    \\
                    \\
                );
            } else {
                try w.writeAll("HTTP_URL = ");
                try writeJsonStrLit(w, http_url orelse "");
                try w.writeAll(
                    \\
                    \\
                    \\def _send_all(reqs):
                    \\    out = []
                    \\    for r in reqs:
                    \\        req = urllib.request.Request(
                    \\            HTTP_URL,
                    \\            data=json.dumps(r).encode("utf-8"),
                    \\            headers={"Content-Type": "application/json"},
                    \\            method="POST",
                    \\        )
                    \\        with urllib.request.urlopen(req) as resp:
                    \\            assert resp.status < 400
                    \\            out.append(json.loads(resp.read().decode("utf-8")))
                    \\    return out
                    \\
                    \\
                );
            }
            try w.print("def test_repro_{s}_{d}():\n", .{ ident_tag, fail.seed });
            try w.writeAll(
                \\    resps = _send_all([{"op": "reset", "seed": SEED}, *COMMANDS])
                \\    assert len(resps) == len(COMMANDS) + 1
                \\    assert resps[0].get("ok") is True, resps[0]
                \\    for i in range(1, len(resps)):
                \\        r = resps[i]
                \\        if IS_DISABLED_PROBE and i == len(resps) - 1:
                \\            assert r.get("ok") is False, r
                \\            assert r.get("rejected") is True, r
                \\            err = r.get("error", "")
                \\            if EXPECTED_ERRORS and isinstance(err, str) and err:
                \\                norm = err[1:] if err.startswith(":") else err
                \\                assert norm in EXPECTED_ERRORS, f"got {err!r}, expected one of {EXPECTED_ERRORS!r}"
                \\        else:
                \\            assert r.get("ok") is True, r
                \\
            );
        },
        .go => {
            try w.writeAll(
                \\// Auto-generated regression test by `tlz mbt --export-repro go`.
                \\package tlz_repro_test
                \\
                \\import (
                \\
            );
            if (cmd_str != null) {
                try w.writeAll(
                    "\t\"bufio\"\n" ++
                        "\t\"bytes\"\n" ++
                        "\t\"encoding/json\"\n" ++
                        "\t\"os/exec\"\n" ++
                        "\t\"strings\"\n" ++
                        "\t\"testing\"\n" ++
                        ")\n\n",
                );
            } else {
                try w.writeAll(
                    "\t\"bytes\"\n" ++
                        "\t\"encoding/json\"\n" ++
                        "\t\"io\"\n" ++
                        "\t\"net/http\"\n" ++
                        "\t\"testing\"\n" ++
                        ")\n\n",
                );
            }
            try w.print("func TestRepro_{s}_{d}(t *testing.T) {{\n", .{ ident_tag, fail.seed });
            try w.writeAll("\treqs := []string{\n");
            try w.print("\t\t`{{\"op\":\"reset\",\"seed\":{d}}}`,\n", .{fail.seed});
            for (fail.cmds) |cmd| {
                var line_buf: std.Io.Writer.Allocating = .init(a);
                try line_buf.writer.writeAll("{\"op\":\"action\",\"name\":");
                try rt.jsonStr(&line_buf.writer, cmd.action);
                try line_buf.writer.writeAll(",\"args\":");
                try line_buf.writer.writeAll(cmd.args_json);
                try line_buf.writer.writeByte('}');
                try w.writeAll("\t\t");
                try writeGoRawOrQuoted(w, line_buf.written());
                try w.writeAll(",\n");
            }
            try w.writeAll("\t}\n");
            try w.print("\tisDisabledProbe := {}\n", .{is_probe});
            try w.writeAll("\texpectedErrors := []string{");
            for (expected_errs, 0..) |e, i| {
                if (i > 0) try w.writeAll(", ");
                try writeGoRawOrQuoted(w, e);
            }
            try w.writeAll("}\n");
            try w.writeAll("\tvar resps []map[string]any\n");
            if (cmd_str) |cs| {
                try w.writeAll("\tcmd := exec.Command(\"/bin/sh\", \"-c\", ");
                try writeGoRawOrQuoted(w, cs);
                try w.writeAll(")\n");
                try w.writeAll(
                    "\tcmd.Stdin = bytes.NewBufferString(strings.Join(reqs, \"\\n\") + \"\\n\")\n" ++
                        "\tout, err := cmd.Output()\n" ++
                        "\tif err != nil {\n" ++
                        "\t\tt.Fatalf(\"harness command failed: %v\", err)\n" ++
                        "\t}\n" ++
                        "\tsc := bufio.NewScanner(bytes.NewReader(out))\n" ++
                        "\tfor sc.Scan() {\n" ++
                        "\t\tline := strings.TrimSpace(sc.Text())\n" ++
                        "\t\tif line == \"\" {\n" ++
                        "\t\t\tcontinue\n" ++
                        "\t\t}\n" ++
                        "\t\tvar m map[string]any\n" ++
                        "\t\tif err := json.Unmarshal([]byte(line), &m); err != nil {\n" ++
                        "\t\t\tt.Fatalf(\"invalid JSON response %q: %v\", line, err)\n" ++
                        "\t\t}\n" ++
                        "\t\tresps = append(resps, m)\n" ++
                        "\t}\n",
                );
            } else {
                try w.writeAll("\thttpURL := ");
                try writeGoRawOrQuoted(w, http_url orelse "");
                try w.writeAll("\n");
                try w.writeAll(
                    "\tfor _, req := range reqs {\n" ++
                        "\t\tresp, err := http.Post(httpURL, \"application/json\", bytes.NewBufferString(req))\n" ++
                        "\t\tif err != nil {\n" ++
                        "\t\t\tt.Fatalf(\"HTTP POST failed: %v\", err)\n" ++
                        "\t\t}\n" ++
                        "\t\tbody, _ := io.ReadAll(resp.Body)\n" ++
                        "\t\tresp.Body.Close()\n" ++
                        "\t\tif resp.StatusCode >= 400 {\n" ++
                        "\t\t\tt.Fatalf(\"HTTP %d: %s\", resp.StatusCode, string(body))\n" ++
                        "\t\t}\n" ++
                        "\t\tvar m map[string]any\n" ++
                        "\t\tif err := json.Unmarshal(body, &m); err != nil {\n" ++
                        "\t\t\tt.Fatalf(\"invalid JSON response %q: %v\", string(body), err)\n" ++
                        "\t\t}\n" ++
                        "\t\tresps = append(resps, m)\n" ++
                        "\t}\n",
                );
            }
            try w.writeAll(
                "\tif len(resps) != len(reqs) {\n" ++
                    "\t\tt.Fatalf(\"expected %d responses, got %d\", len(reqs), len(resps))\n" ++
                    "\t}\n" ++
                    "\tif ok, _ := resps[0][\"ok\"].(bool); !ok {\n" ++
                    "\t\tt.Fatalf(\"reset failed: %v\", resps[0])\n" ++
                    "\t}\n" ++
                    "\tfor i := 1; i < len(resps); i++ {\n" ++
                    "\t\tr := resps[i]\n" ++
                    "\t\tok, _ := r[\"ok\"].(bool)\n" ++
                    "\t\tif isDisabledProbe && i == len(resps)-1 {\n" ++
                    "\t\t\trej, _ := r[\"rejected\"].(bool)\n" ++
                    "\t\t\tif ok || !rej {\n" ++
                    "\t\t\t\tt.Fatalf(\"step %d: expected rejection, got %v\", i, r)\n" ++
                    "\t\t\t}\n" ++
                    "\t\t\tif errStr, _ := r[\"error\"].(string); len(expectedErrors) > 0 && errStr != \"\" {\n" ++
                    "\t\t\t\tif len(errStr) > 0 && errStr[0] == ':' {\n" ++
                    "\t\t\t\t\terrStr = errStr[1:]\n" ++
                    "\t\t\t\t}\n" ++
                    "\t\t\t\tmatched := false\n" ++
                    "\t\t\t\tfor _, exp := range expectedErrors {\n" ++
                    "\t\t\t\t\tif errStr == exp {\n" ++
                    "\t\t\t\t\t\tmatched = true\n" ++
                    "\t\t\t\t\t\tbreak\n" ++
                    "\t\t\t\t\t}\n" ++
                    "\t\t\t\t}\n" ++
                    "\t\t\t\tif !matched {\n" ++
                    "\t\t\t\t\tt.Fatalf(\"step %d: got error %q, expected one of %v\", i, errStr, expectedErrors)\n" ++
                    "\t\t\t\t}\n" ++
                    "\t\t\t}\n" ++
                    "\t\t} else if !ok {\n" ++
                    "\t\t\tt.Fatalf(\"step %d failed: %v\", i, r)\n" ++
                    "\t\t}\n" ++
                    "\t}\n" ++
                    "}\n",
            );
        },
    }
    try cwd.writeFile(io, .{ .sub_path = path, .data = buf.written() });
    return path;
}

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

const MbtCovSummary = struct {
    actions_covered: usize = 0,
    actions_total: usize = 0,
    missing_actions: []const []const u8 = &.{},
    fields_covered: usize = 0,
    fields_total: usize = 0,
    missing_fields: []const []const u8 = &.{},
    witnesses_reached: usize = 0,
    witnesses_total: usize = 0,
    missing_witnesses: []const []const u8 = &.{},
};

fn computeMbtCovSummary(a: std.mem.Allocator, drv: *const Driver) !MbtCovSummary {
    var miss_actions: std.ArrayList([]const u8) = .empty;
    var act_cov: usize = 0;
    for (drv.cov) |c| {
        if (c.accepted > 0) {
            act_cov += 1;
        } else {
            try miss_actions.append(a, c.name);
        }
    }

    var exp_fields: std.ArrayList([]const u8) = .empty;
    if (drv.pr.surface) |*sm| {
        var has_obs = false;
        for (sm.vars) |sv| if (sv.kind == .observable) {
            has_obs = true;
            break;
        };
        for (sm.vars) |sv| {
            if (!has_obs or sv.kind == .observable) try exp_fields.append(a, sv.name);
        }
    }
    if (exp_fields.items.len == 0) {
        for (drv.p.m.variables) |vn| try exp_fields.append(a, vn);
    }
    var miss_fields: std.ArrayList([]const u8) = .empty;
    var fld_cov: usize = 0;
    for (exp_fields.items) |fnm| {
        const vi = for (drv.p.m.variables, 0..) |vn, idx| {
            if (std.mem.eql(u8, vn, fnm)) break idx;
        } else continue;
        if (vi < drv.seen_fields.len and drv.seen_fields[vi]) {
            fld_cov += 1;
        } else {
            try miss_fields.append(a, fnm);
        }
    }

    var miss_witnesses: std.ArrayList([]const u8) = .empty;
    var wit_cov: usize = 0;
    for (drv.witnesses) |wt| {
        if (wt.reached) {
            wit_cov += 1;
        } else {
            try miss_witnesses.append(a, wt.name);
        }
    }

    return .{
        .actions_covered = act_cov,
        .actions_total = drv.cov.len,
        .missing_actions = miss_actions.items,
        .fields_covered = fld_cov,
        .fields_total = exp_fields.items.len,
        .missing_fields = miss_fields.items,
        .witnesses_reached = wit_cov,
        .witnesses_total = drv.witnesses.len,
        .missing_witnesses = miss_witnesses.items,
    };
}

fn writeStrListJson(w: *std.Io.Writer, items: []const []const u8) !void {
    try w.writeByte('[');
    for (items, 0..) |s, i| {
        if (i > 0) try w.writeByte(',');
        try rt.jsonStr(w, s);
    }
    try w.writeByte(']');
}

fn writeCovSummaryJson(w: *std.Io.Writer, cs: MbtCovSummary) !void {
    try w.print(",\"coverageSummary\":{{\"actionsCovered\":{d},\"actionsTotal\":{d},\"missingActions\":", .{ cs.actions_covered, cs.actions_total });
    try writeStrListJson(w, cs.missing_actions);
    try w.print(",\"fieldsCovered\":{d},\"fieldsTotal\":{d},\"missingFields\":", .{ cs.fields_covered, cs.fields_total });
    try writeStrListJson(w, cs.missing_fields);
    try w.print(",\"witnessesReached\":{d},\"witnessesTotal\":{d},\"missingWitnesses\":", .{ cs.witnesses_reached, cs.witnesses_total });
    try writeStrListJson(w, cs.missing_witnesses);
    try w.writeByte('}');
}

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
            var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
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
        var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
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
    const seen_fields = try a.alloc(bool, nvars);
    @memset(seen_fields, false);

    // Resolve `.tlz` witness definitions for live tracking & guided prefix seeding.
    const witnesses: []WitnessTrack = if (pr.surface) |*sm| blk: {
        const ws = try a.alloc(WitnessTrack, sm.witness_names.len);
        for (sm.witness_names, ws) |wn, *dst| {
            const def_name = try std.fmt.allocPrint(a, "Witness_{s}", .{wn});
            dst.* = .{ .name = wn, .def = p.m.findDef(def_name) };
        }
        break :blk ws;
    } else &.{};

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
        .seen_fields = seen_fields,
        .witnesses = witnesses,
        .nvars = nvars,
        .trail = trail,
        .same = same,
        .within = try conform.WithinMonitor.init(a, &pr.live),
    };

    // In `--guided` mode, precompute short model prefixes for witnesses (bounded to 15k states / 0.5s)
    // so MBT actively drives the real service to witness states and fuzzes faults from there.
    if (o.guided and o.replay_path == null and witnesses.len > 0) {
        const now_ns = std.Io.Timestamp.now(io, .awake).nanoseconds;
        const cap_dl = now_ns + 500_000_000;
        const w_dl = if (o.deadline_ns) |dl| @min(dl, cap_dl) else cap_dl;
        if (audit.checkWitnesses(a, io, pr, if (pr.surface) |*sm| sm else null, 15_000, w_dl, o.max_mem_bytes)) |wreps| {
            for (wreps, 0..) |wr, wi| {
                if (wi < witnesses.len and wr.status == .reachable) if (wr.trace) |tr| {
                    witnesses[wi].prefix = drv.traceToStepCmds(a, tr) catch &.{};
                };
            }
        } else |_| {}
    }

    var total_runs: u64 = 0;
    var total_steps: u64 = 0;
    var failure: ?FailureDetail = null;
    var timed_out = false;
    var hit_maxmem = false;

    const has_guard_errors = if (pr.surface) |*sm| sm.guard_errors.len > 0 else false;
    const probe_budget = effectiveProbeDisabled(o, has_guard_errors);

    if (o.replay_path) |rpath| {
        // Deterministic replay of a saved .jsonl reproducer.
        const loaded = loadRepro(a, io, rpath) catch |e| {
            var obuf: [1024]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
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
            if (rt.overMaxMem(o.max_mem_bytes, 0)) {
                hit_maxmem = true;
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

            // In `--guided` mode, select an untried witness prefix to steer this episode
            // toward an unreached witness, then keep fuzzing from that deep state.
            var guided_prefix: []const shrink.StepCmd = &.{};
            var guided_pos: usize = 0;
            if (o.guided) {
                for (drv.witnesses) |*wt| {
                    if (!wt.reached and wt.prefix.len > 0 and (!wt.prefix_tried or (run_idx % 8 == 0))) {
                        wt.prefix_tried = true;
                        guided_prefix = wt.prefix;
                        break;
                    }
                }
            }

            var step_i: u64 = 0;
            var probes_done: u32 = 0;
            while (step_i < o.depth) : (step_i += 1) {
                if (drv.timedOut()) {
                    timed_out = true;
                    break;
                }
                _ = step_arena.reset(.retain_capacity);
                const sa = step_arena.allocator();

                // Active disabled-action probing (RFC-0002 Phase 3): checks that
                // disabled actions are rejected (never accepted or 5xx) and that any
                // returned `:err_code` matches failing `require` guard(s).
                if (probes_done < probe_budget and o.depth > step_i) {
                    const rem_steps = o.depth - step_i;
                    const rem_probes: u64 = probe_budget - probes_done;
                    if (rnd.uintLessThan(u64, rem_steps) < rem_probes) {
                        if (try drv.pickDisabledAction(sa, cur_model, rnd, @intCast(step_i + 1))) |dp| {
                            probes_done += 1;
                            total_steps += 1;
                            const daj = try ea.dupe(u8, dp.args_json);
                            const dan = dp.ai.name;
                            const pout = try drv.executeAndDualCheck(
                                sa,
                                cur_model,
                                cur_app,
                                dan,
                                daj,
                                null,
                                @intCast(step_i + 1),
                                false,
                                true,
                                true,
                            );
                            if (!pout.ok) {
                                try cmds.append(ea, .{ .action = dan, .args_json = daj });
                                try trace.append(ea, .{
                                    .action = dan,
                                    .args_json = daj,
                                    .vals = try Driver.copyState(ea, if (pout.app_vals.len > 0) pout.app_vals else cur_app),
                                });
                                const dup_cmds = try a.alloc(shrink.StepCmd, cmds.items.len);
                                for (cmds.items, dup_cmds) |c, *dst| dst.* = .{ .action = try a.dupe(u8, c.action), .args_json = try a.dupe(u8, c.args_json) };
                                drv.probe_replay = true;
                                failure = .{
                                    .sig = .{ .kind = pout.fail_sig.kind, .name = try a.dupe(u8, pout.fail_sig.name) },
                                    .msg = try a.dupe(u8, pout.fail_msg),
                                    .seed = ep_seed,
                                    .run_idx = run_idx + 1,
                                    .step_idx = cmds.items.len,
                                    .cmds = dup_cmds,
                                    .trace = try dupeTrace(a, trace.items),
                                    .divergence = if (pout.divergence) |dv| try dupeDivergence(a, dv) else null,
                                    .original_steps = cmds.items.len,
                                    .disabled_probe_fail = true,
                                };
                                break;
                            }
                            _ = step_arena.reset(.retain_capacity);
                        }
                    }
                }

                const step_a = step_arena.allocator();
                var act_name: []const u8 = undefined;
                var aj_copy: []const u8 = undefined;
                var pre_succs: ?[]const []const Value = null;

                var used_prefix = false;
                if (guided_pos < guided_prefix.len) {
                    const pcmd = guided_prefix[guided_pos];
                    guided_pos += 1;
                    // Verify prefix command is enabled in the current model state before sending.
                    const probe = try drv.evalPrefixEnabled(step_a, cur_model, pcmd.action, pcmd.args_json, @intCast(step_i + 1));
                    if (probe.len > 0) {
                        act_name = pcmd.action;
                        aj_copy = try ea.dupe(u8, pcmd.args_json);
                        pre_succs = probe;
                        used_prefix = true;
                    } else {
                        guided_pos = guided_prefix.len;
                    }
                }
                if (!used_prefix) {
                    const chosen = (try drv.pickEnabledAction(step_a, cur_model, rnd, @intCast(step_i + 1))) orelse break;
                    act_name = chosen.ai.name;
                    aj_copy = try ea.dupe(u8, chosen.args_json);
                    pre_succs = chosen.expected_succs;
                }

                try cmds.append(ea, .{ .action = act_name, .args_json = aj_copy });
                total_steps += 1;

                const out = try drv.executeAndDualCheck(
                    step_a,
                    cur_model,
                    cur_app,
                    act_name,
                    aj_copy,
                    pre_succs,
                    @intCast(step_i + 1),
                    false,
                    true,
                    false,
                );
                try trace.append(ea, .{
                    .action = act_name,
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
            if (failure != null or timed_out or hit_maxmem) break;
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
            if (fail.repro_file != null) if (o.export_repro) |lang| {
                fail.repro_test_file = saveReproTest(a, io, o.repro_dir, lang, fail.*, o.cmd, o.http_url) catch null;
            };
        }
        if (o.dump_trace_fmt) |dfmt| if (o.dump_trace_path) |dpath| {
            try dumpMbtTrace(io, a, p, dfmt, dpath, fail.trace);
        };
    }

    const elapsed = @as(f64, @floatFromInt(std.Io.Timestamp.now(io, .awake).nanoseconds - t0)) / 1e9;
    var obuf: [8192]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &obuf);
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
            if (fail.repro_test_file) |rtf| {
                try w.writeAll(",\"reproTestFile\":");
                try rt.jsonStr(w, rtf);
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
                if (dv.expected_errors.len > 0) {
                    try w.writeAll("  expected errors:");
                    for (dv.expected_errors) |ee| try w.print(" :{s}", .{ee});
                    try w.writeByte('\n');
                }
                if (dv.actual_error) |ae| {
                    try w.print("  actual error: {s}\n", .{ae});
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
                if (fail.repro_test_file) |rtf| {
                    try w.print("Saved reproducer test: {s}\n", .{rtf});
                }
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

    const cov_sum = try computeMbtCovSummary(a, &drv);

    if (hit_maxmem) {
        const rss = rt.currentRssBytes();
        const lim = o.max_mem_bytes orelse 0;
        var mbuf: [32]u8 = undefined;
        const lim_str = rt.formatMemBytes(&mbuf, lim);
        if (o.json) {
            try w.print("{{\"status\":\"incomplete\",\"mode\":\"mbt\",\"reason\":\"maxmem\",\"peakRssBytes\":{d},\"maxMemBytes\":{d},\"runs\":{d},\"steps\":{d},\"seed\":{d}", .{ rss, lim, total_runs, total_steps, o.seed });
            if (o.guided) try w.print(",\"guided\":true,\"coverageBuckets\":{d}", .{drv.cov_buckets});
            try writeCoverageJson(w, cov);
            try writeCovSummaryJson(w, cov_sum);
            try w.print(",\"hint\":\"Memory limit ({s}) reached. Raise -maxmem or reduce --runs/--depth.\",\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ lim_str, elapsed, rt.version, rt.schema });
        } else {
            var pbuf: [32]u8 = undefined;
            try w.print("MBT stopped at -maxmem ({s}, RSS {s}) after {d} run(s), {d} step(s). No error found so far.\n", .{ lim_str, rt.formatMemBytes(&pbuf, rss), total_runs, total_steps });
        }
        try fw.interface.flush();
        return 98;
    }

    if (timed_out) {
        if (o.json) {
            try w.print("{{\"status\":\"incomplete\",\"mode\":\"mbt\",\"reason\":\"timeout\",\"runs\":{d},\"steps\":{d},\"seed\":{d}", .{ total_runs, total_steps, o.seed });
            if (o.guided) try w.print(",\"guided\":true,\"coverageBuckets\":{d}", .{drv.cov_buckets});
            try writeCoverageJson(w, cov);
            try writeCovSummaryJson(w, cov_sum);
            try w.print(",\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ elapsed, rt.version, rt.schema });
        } else {
            try w.print("MBT stopped at timeout after {d} run(s), {d} step(s). No error found so far.\n", .{ total_runs, total_steps });
        }
        try fw.interface.flush();
        return 98;
    }

    const miss_act = o.require_all_actions and cov_sum.missing_actions.len > 0;
    const miss_fld = o.require_all_fields and cov_sum.missing_fields.len > 0;
    const miss_wit = o.require_witnesses and cov_sum.missing_witnesses.len > 0;
    if (miss_act or miss_fld or miss_wit) {
        var mbuf: std.Io.Writer.Allocating = .init(a);
        const mw = &mbuf.writer;
        try mw.writeAll("MBT runs passed, but coverage gate failed:");
        var parts: usize = 0;
        if (miss_act) {
            try mw.print("{s} {d}/{d} actions covered", .{ if (parts > 0) ";" else "", cov_sum.actions_covered, cov_sum.actions_total });
            parts += 1;
        }
        if (miss_fld) {
            try mw.print("{s} {d}/{d} fields covered", .{ if (parts > 0) ";" else "", cov_sum.fields_covered, cov_sum.fields_total });
            parts += 1;
        }
        if (miss_wit) {
            try mw.print("{s} {d}/{d} witnesses reached", .{ if (parts > 0) ";" else "", cov_sum.witnesses_reached, cov_sum.witnesses_total });
        }
        const msg = mbuf.written();
        if (o.json) {
            try w.writeAll("{\"status\":\"audit-failed\",\"mode\":\"mbt\",\"message\":");
            try rt.jsonStr(w, msg);
            try w.print(",\"runs\":{d},\"steps\":{d},\"seed\":{d}", .{ total_runs, total_steps, o.seed });
            if (o.guided) try w.print(",\"guided\":true,\"coverageBuckets\":{d}", .{drv.cov_buckets});
            try writeCoverageJson(w, cov);
            try writeCovSummaryJson(w, cov_sum);
            try w.print(",\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ elapsed, rt.version, rt.schema });
        } else {
            try w.print("Error: {s}\n", .{msg});
            if (miss_act) {
                try w.writeAll("  missing actions:");
                for (cov_sum.missing_actions) |x| try w.print(" {s}", .{x});
                try w.writeByte('\n');
            }
            if (miss_fld) {
                try w.writeAll("  missing fields:");
                for (cov_sum.missing_fields) |x| try w.print(" {s}", .{x});
                try w.writeByte('\n');
            }
            if (miss_wit) {
                try w.writeAll("  unreached witnesses:");
                for (cov_sum.missing_witnesses) |x| try w.print(" {s}", .{x});
                try w.writeByte('\n');
            }
        }
        try fw.interface.flush();
        return 15;
    }

    if (o.json) {
        try w.print("{{\"status\":\"ok\",\"mode\":\"mbt\",\"runs\":{d},\"steps\":{d},\"seed\":{d}", .{ total_runs, total_steps, o.seed });
        if (o.guided) try w.print(",\"guided\":true,\"coverageBuckets\":{d}", .{drv.cov_buckets});
        try writeCoverageJson(w, cov);
        try writeCovSummaryJson(w, cov_sum);
        try w.print(",\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ elapsed, rt.version, rt.schema });
    } else {
        try w.print("MBT passed: {d} run(s), {d} step(s) verified in {d:.2}s (seed {d}).\n", .{ total_runs, total_steps, elapsed, o.seed });
        if (o.guided) {
            try w.print("Guided coverage: {d} bucket(s), {d}/{d} actions, {d}/{d} fields, {d}/{d} witnesses.\n", .{
                drv.cov_buckets, cov_sum.actions_covered, cov_sum.actions_total, cov_sum.fields_covered, cov_sum.fields_total, cov_sum.witnesses_reached, cov_sum.witnesses_total,
            });
        }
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
    if (dv.expected_errors.len > 0) {
        try w.writeAll(",\"expectedErrors\":");
        try writeStrListJson(w, dv.expected_errors);
    }
    if (dv.actual_error) |ae| {
        try w.writeAll(",\"actualError\":");
        try rt.jsonStr(w, ae);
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
    const expe = try a.alloc([]const u8, dv.expected_errors.len);
    for (dv.expected_errors, expe) |ee, *dst| dst.* = try a.dupe(u8, ee);
    return .{
        .kind = try a.dupe(u8, dv.kind),
        .diffs = diffs,
        .expected_state_json = if (dv.expected_state_json) |es| try a.dupe(u8, es) else null,
        .failed_guards_json = if (dv.failed_guards_json) |fg| try a.dupe(u8, fg) else null,
        .failed_guards_text = fgt,
        .expected_errors = expe,
        .actual_error = if (dv.actual_error) |ae| try a.dupe(u8, ae) else null,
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

test "effectiveProbeDisabled and errorCodeMatches" {
    try std.testing.expectEqual(@as(u32, 0), effectiveProbeDisabled(.{}, false));
    try std.testing.expectEqual(@as(u32, 4), effectiveProbeDisabled(.{}, true));
    try std.testing.expectEqual(@as(u32, 9), effectiveProbeDisabled(.{ .probe_disabled = 9 }, true));
    try std.testing.expectEqual(@as(u32, 0), effectiveProbeDisabled(.{ .no_probe_disabled = true, .probe_disabled = 9 }, true));

    try std.testing.expect(errorCodeMatches("not_open", "not_open"));
    try std.testing.expect(errorCodeMatches(":not_open", "not_open"));
    try std.testing.expect(errorCodeMatches("not_open", ":not_open"));
    try std.testing.expect(!errorCodeMatches("other", "not_open"));
}

test "saveReproTest emits vitest, pytest, and go files" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var threaded: std.Io.Threaded = .init(std.testing.allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();

    const tmp_dir = ".zig-cache/tlz_repro_test_check";
    defer std.Io.Dir.cwd().deleteTree(io, tmp_dir) catch {};

    const cmds = [_]shrink.StepCmd{
        .{ .action = "open_order", .args_json = "{\"id\":1,\"amt\":3}" },
        .{ .action = "pay", .args_json = "{\"id\":1}" },
    };
    const fail = FailureDetail{
        .sig = .{ .kind = .non_conforming, .name = "error-code-mismatch" },
        .msg = "mismatch",
        .seed = 42,
        .run_idx = 1,
        .step_idx = 2,
        .cmds = &cmds,
        .trace = &.{},
        .divergence = .{
            .kind = "error-code-mismatch",
            .expected_errors = &.{ "already_settled", "zero_amount" },
            .actual_error = "wrong_err",
        },
        .disabled_probe_fail = true,
    };

    const ts_path = try saveReproTest(a, io, tmp_dir, .vitest, fail, "python3 harness.py", null);
    const py_path = try saveReproTest(a, io, tmp_dir, .pytest, fail, "python3 harness.py", null);
    const go_path = try saveReproTest(a, io, tmp_dir, .go, fail, null, "http://127.0.0.1:8080/mbt");

    const ts_src = try std.Io.Dir.cwd().readFileAlloc(io, ts_path, a, .limited(1 << 20));
    const py_src = try std.Io.Dir.cwd().readFileAlloc(io, py_path, a, .limited(1 << 20));
    const go_src = try std.Io.Dir.cwd().readFileAlloc(io, go_path, a, .limited(1 << 20));

    try std.testing.expect(std.mem.indexOf(u8, ts_src, "EXPECTED_ERRORS") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts_src, "\"already_settled\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, ts_src, "IS_DISABLED_PROBE = true") != null);
    try std.testing.expect(std.mem.indexOf(u8, py_src, "def test_repro_error_code_mismatch_42():") != null);
    try std.testing.expect(std.mem.indexOf(u8, py_src, "IS_DISABLED_PROBE = True") != null);
    try std.testing.expect(std.mem.indexOf(u8, go_src, "func TestRepro_error_code_mismatch_42(t *testing.T)") != null);
    try std.testing.expect(std.mem.indexOf(u8, go_src, "isDisabledProbe := true") != null);
}
