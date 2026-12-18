//! Causal-aware trace shrinker (`src/shrink.zig`) for Active MBT (`tlz mbt`).
//!
//! 1. Verifies replay stability first (re-runs the failing trace once before
//!    shrinking); if non-deterministic, reports `flaky = true` immediately.
//! 2. Runs causal-aware `ddmin`: candidate shortened traces are replayed from
//!    `reset(seed)` with `skip_disabled = true` so dropping an entity-creating
//!    step does not abort replay on dependent steps, keeping only the
//!    causally-valid executed steps that reproduce the exact failure.
//! 3. Minimizes integer argument magnitudes (toward 0 / 1 / halving) while
//!    preserving the failure signature.

const std = @import("std");
const J = std.json.Value;

pub const StepCmd = struct {
    action: []const u8,
    args_json: []const u8,
};

pub const FailKind = enum {
    invariant,
    action_property,
    non_conforming,
    harness_error,

    pub fn label(k: FailKind) []const u8 {
        return switch (k) {
            .invariant => "invariant",
            .action_property => "action-property",
            .non_conforming => "non-conforming",
            .harness_error => "harness-error",
        };
    }
};

pub const FailSig = struct {
    kind: FailKind,
    name: []const u8 = "",

    pub fn matches(a: FailSig, b: FailSig) bool {
        if (a.kind != b.kind) return false;
        if (a.kind == .invariant or a.kind == .action_property) {
            return std.mem.eql(u8, a.name, b.name);
        }
        return true;
    }
};

pub const ReplayOutcome = struct {
    failed: bool = false,
    sig: FailSig = .{ .kind = .non_conforming },
    /// Causally executed prefix of steps that actually ran during replay.
    executed: []const StepCmd = &.{},
};

pub const Replayer = struct {
    ctx: *anyopaque,
    replayFn: *const fn (
        ctx: *anyopaque,
        a: std.mem.Allocator,
        seed: u64,
        steps: []const StepCmd,
        skip_disabled: bool,
    ) anyerror!ReplayOutcome,
};

pub const Opts = struct {
    max_attempts: usize = 250,
    io: ?std.Io = null,
    deadline_ns: ?i96 = null,
};

pub const Result = struct {
    flaky: bool = false,
    original_len: usize = 0,
    shrunk_len: usize = 0,
    attempts: usize = 0,
    steps: []const StepCmd = &.{},
};

fn dupeSteps(a: std.mem.Allocator, steps: []const StepCmd) ![]StepCmd {
    const out = try a.alloc(StepCmd, steps.len);
    for (steps, out) |s, *d| {
        d.* = .{
            .action = try a.dupe(u8, s.action),
            .args_json = try a.dupe(u8, s.args_json),
        };
    }
    return out;
}

fn timedOut(o: Opts) bool {
    if (o.deadline_ns) |dl| {
        if (o.io) |io| {
            return std.Io.Timestamp.now(io, .awake).nanoseconds >= dl;
        }
    }
    return false;
}

/// Shrinks a failing MBT command trace to a minimal causal reproducer.
pub fn shrink(
    a: std.mem.Allocator,
    replayer: Replayer,
    seed: u64,
    failing_steps: []const StepCmd,
    target: FailSig,
    opts: Opts,
) !Result {
    var res = Result{
        .original_len = failing_steps.len,
        .shrunk_len = failing_steps.len,
        .steps = try dupeSteps(a, failing_steps),
    };
    if (failing_steps.len == 0) return res;

    // Step 1: Stability check — verify the failing trace reproduces deterministically.
    var attempt_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer attempt_arena.deinit();

    res.attempts += 1;
    const stable = try replayer.replayFn(replayer.ctx, attempt_arena.allocator(), seed, failing_steps, false);
    if (!stable.failed or !stable.sig.matches(target)) {
        res.flaky = true;
        return res;
    }

    var best: []StepCmd = try dupeSteps(a, if (stable.executed.len > 0 and stable.executed.len < failing_steps.len) stable.executed else failing_steps);

    // Step 2: Causal-aware ddmin.
    var n: usize = 2;
    while (best.len > 1 and res.attempts < opts.max_attempts and !timedOut(opts)) {
        const chunk_size = (best.len + n - 1) / n;
        var reduced = false;

        // 2a. Try keeping a single chunk (fast zoom-in).
        if (n > 1) {
            var i: usize = 0;
            while (i < n and res.attempts < opts.max_attempts and !timedOut(opts)) : (i += 1) {
                const start = i * chunk_size;
                if (start >= best.len) break;
                const end = @min(best.len, start + chunk_size);
                if (end - start >= best.len) continue;
                _ = attempt_arena.reset(.retain_capacity);
                res.attempts += 1;
                const out = try replayer.replayFn(replayer.ctx, attempt_arena.allocator(), seed, best[start..end], true);
                if (out.failed and out.sig.matches(target)) {
                    const cand = if (out.executed.len > 0 and out.executed.len <= end - start) out.executed else best[start..end];
                    if (cand.len < best.len) {
                        best = try dupeSteps(a, cand);
                        n = 2;
                        reduced = true;
                        break;
                    }
                }
            }
        }
        if (reduced) continue;

        // 2b. Try removing each chunk (complement).
        var i: usize = 0;
        while (i < n and res.attempts < opts.max_attempts and !timedOut(opts)) : (i += 1) {
            const start = i * chunk_size;
            if (start >= best.len) break;
            const end = @min(best.len, start + chunk_size);
            _ = attempt_arena.reset(.retain_capacity);
            const sa = attempt_arena.allocator();
            const comp = try sa.alloc(StepCmd, best.len - (end - start));
            @memcpy(comp[0..start], best[0..start]);
            @memcpy(comp[start..], best[end..]);
            res.attempts += 1;
            const out = try replayer.replayFn(replayer.ctx, sa, seed, comp, true);
            if (out.failed and out.sig.matches(target)) {
                const cand = if (out.executed.len > 0 and out.executed.len <= comp.len) out.executed else comp;
                if (cand.len < best.len) {
                    best = try dupeSteps(a, cand);
                    n = @max(2, n - 1);
                    reduced = true;
                    break;
                }
            }
        }
        if (reduced) continue;

        if (n >= best.len) break;
        n = @min(best.len, n * 2);
    }

    // Step 3: Numeric argument magnitude shrinking.
    var idx: usize = 0;
    while (idx < best.len and res.attempts < opts.max_attempts and !timedOut(opts)) : (idx += 1) {
        try shrinkStepArgs(a, &attempt_arena, replayer, seed, best, idx, target, opts, &res.attempts);
    }

    res.steps = best;
    res.shrunk_len = best.len;
    return res;
}

fn shrinkStepArgs(
    a: std.mem.Allocator,
    attempt_arena: *std.heap.ArenaAllocator,
    replayer: Replayer,
    seed: u64,
    best: []StepCmd,
    step_idx: usize,
    target: FailSig,
    opts: Opts,
    attempts: *usize,
) !void {
    const raw = best[step_idx].args_json;
    if (raw.len == 0 or std.mem.eql(u8, raw, "{}") or std.mem.eql(u8, raw, "[]")) return;

    var parse_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer parse_arena.deinit();
    const pa = parse_arena.allocator();
    var parsed = std.json.parseFromSliceLeaky(J, pa, raw, .{}) catch return;

    switch (parsed) {
        .object => |*obj| {
            var it = obj.iterator();
            while (it.next()) |kv| {
                if (attempts.* >= opts.max_attempts or timedOut(opts)) return;
                if (kv.value_ptr.* != .integer) continue;
                try shrinkIntSlot(a, pa, attempt_arena, replayer, seed, best, step_idx, &parsed, kv.value_ptr, target, opts, attempts);
            }
        },
        .array => |*arr| {
            for (arr.items) |*item| {
                if (attempts.* >= opts.max_attempts or timedOut(opts)) return;
                if (item.* != .integer) continue;
                try shrinkIntSlot(a, pa, attempt_arena, replayer, seed, best, step_idx, &parsed, item, target, opts, attempts);
            }
        },
        else => {},
    }
}

fn shrinkIntSlot(
    a: std.mem.Allocator,
    pa: std.mem.Allocator,
    attempt_arena: *std.heap.ArenaAllocator,
    replayer: Replayer,
    seed: u64,
    best: []StepCmd,
    step_idx: usize,
    root: *J,
    slot: *J,
    target: FailSig,
    opts: Opts,
    attempts: *usize,
) !void {
    var cur = slot.integer;
    if (cur == 0 or cur == 1) return;

    // Try 0, 1, then binary search toward 0.
    const quick = [_]i64{ 0, 1 };
    for (quick) |cand| {
        if (attempts.* >= opts.max_attempts or timedOut(opts)) return;
        if (@abs(cand) >= @abs(cur)) continue;
        if (try tryIntCand(a, pa, attempt_arena, replayer, seed, best, step_idx, root, slot, cand, target, attempts)) {
            cur = cand;
            if (cur == 0) return;
        }
    }

    var lo: i64 = if (cur > 0) 1 else cur;
    var hi: i64 = if (cur > 0) cur else -1;
    var iters: usize = 0;
    while (iters < 12 and attempts.* < opts.max_attempts and !timedOut(opts)) : (iters += 1) {
        if (cur > 0) {
            if (hi - lo <= 1) break;
            const mid = lo + @divTrunc(hi - lo, 2);
            if (try tryIntCand(a, pa, attempt_arena, replayer, seed, best, step_idx, root, slot, mid, target, attempts)) {
                cur = mid;
                hi = mid;
            } else {
                lo = mid;
            }
        } else {
            if (hi - lo <= 1) break;
            const mid = lo + @divTrunc(hi - lo, 2);
            if (try tryIntCand(a, pa, attempt_arena, replayer, seed, best, step_idx, root, slot, mid, target, attempts)) {
                cur = mid;
                lo = mid;
            } else {
                hi = mid;
            }
        }
    }
    slot.* = .{ .integer = cur };
}

fn tryIntCand(
    a: std.mem.Allocator,
    pa: std.mem.Allocator,
    attempt_arena: *std.heap.ArenaAllocator,
    replayer: Replayer,
    seed: u64,
    best: []StepCmd,
    step_idx: usize,
    root: *J,
    slot: *J,
    cand: i64,
    target: FailSig,
    attempts: *usize,
) !bool {
    const prev_val = slot.*;
    const prev_json = best[step_idx].args_json;
    slot.* = .{ .integer = cand };
    const next_json = std.json.Stringify.valueAlloc(pa, root.*, .{}) catch {
        slot.* = prev_val;
        return false;
    };
    best[step_idx].args_json = next_json;
    _ = attempt_arena.reset(.retain_capacity);
    attempts.* += 1;
    const out = try replayer.replayFn(replayer.ctx, attempt_arena.allocator(), seed, best, false);
    if (out.failed and out.sig.matches(target)) {
        best[step_idx].args_json = try a.dupe(u8, next_json);
        return true;
    }
    slot.* = prev_val;
    best[step_idx].args_json = prev_json;
    return false;
}

// ---------------------------------------------------------------- unit tests

test "shrink detects flaky failure without shrinking" {
    const FlakyCtx = struct {
        calls: usize = 0,
        fn replay(ctx: *anyopaque, _: std.mem.Allocator, _: u64, _: []const StepCmd, _: bool) anyerror!ReplayOutcome {
            const self: *@This() = @ptrCast(@alignCast(ctx));
            self.calls += 1;
            // Does not reproduce on stability replay
            return .{ .failed = false };
        }
    };
    var fc = FlakyCtx{};
    const trace = [_]StepCmd{
        .{ .action = "checkout", .args_json = "{\"id\":1,\"amt\":10}" },
        .{ .action = "refund", .args_json = "{\"id\":1,\"amt\":15}" },
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const res = try shrink(
        arena.allocator(),
        .{ .ctx = &fc, .replayFn = FlakyCtx.replay },
        42,
        &trace,
        .{ .kind = .invariant, .name = "no_over_refund" },
        .{},
    );
    try std.testing.expect(res.flaky);
    try std.testing.expectEqual(@as(usize, 2), res.shrunk_len);
}

test "shrink minimizes causal trace and numeric arguments" {
    const MockCtx = struct {
        fn replay(_: *anyopaque, a: std.mem.Allocator, _: u64, steps: []const StepCmd, skip_disabled: bool) anyerror!ReplayOutcome {
            var created = false;
            var executed: std.ArrayList(StepCmd) = .empty;
            for (steps) |s| {
                if (std.mem.eql(u8, s.action, "create")) {
                    created = true;
                    try executed.append(a, s);
                } else if (std.mem.eql(u8, s.action, "noise")) {
                    try executed.append(a, s);
                } else if (std.mem.eql(u8, s.action, "bug")) {
                    if (!created) {
                        if (skip_disabled) continue;
                        return .{ .failed = false, .executed = executed.items };
                    }
                    try executed.append(a, s);
                    const pj = std.json.parseFromSliceLeaky(J, a, s.args_json, .{}) catch continue;
                    const amt = pj.object.get("amt").?.integer;
                    if (amt >= 5) {
                        return .{
                            .failed = true,
                            .sig = .{ .kind = .invariant, .name = "money_conservation" },
                            .executed = executed.items,
                        };
                    }
                }
            }
            return .{ .failed = false, .executed = executed.items };
        }
    };
    var mc = MockCtx{};
    const trace = [_]StepCmd{
        .{ .action = "noise", .args_json = "{}" },
        .{ .action = "noise", .args_json = "{}" },
        .{ .action = "create", .args_json = "{\"id\":1}" },
        .{ .action = "noise", .args_json = "{}" },
        .{ .action = "noise", .args_json = "{}" },
        .{ .action = "noise", .args_json = "{}" },
        .{ .action = "bug", .args_json = "{\"id\":1,\"amt\":10000}" },
        .{ .action = "noise", .args_json = "{}" },
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const res = try shrink(
        arena.allocator(),
        .{ .ctx = &mc, .replayFn = MockCtx.replay },
        7,
        &trace,
        .{ .kind = .invariant, .name = "money_conservation" },
        .{},
    );
    try std.testing.expect(!res.flaky);
    try std.testing.expectEqual(@as(usize, 2), res.shrunk_len);
    try std.testing.expectEqualStrings("create", res.steps[0].action);
    try std.testing.expectEqualStrings("bug", res.steps[1].action);
    // Numeric argument amt shrunk from 10000 down to exact boundary 5
    try std.testing.expect(std.mem.indexOf(u8, res.steps[1].args_json, "\"amt\":5") != null);
}
