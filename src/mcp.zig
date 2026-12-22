//! `tlz mcp`: a Model Context Protocol server on stdin/stdout (JSON-RPC 2.0,
//! one message per line). Exposes 6 warm AX tools (`tlz_verify`, `tlz_propose_law`,
//! `tlz_test`, `tlz_debug`, `tlz_diff`, `tlz_guide`) backed by `daemon.WarmEngine`
//! when eligible and self-subprocess execution otherwise so CLI and MCP never drift.
//! `tlz_lock` is intentionally omitted so only humans/CI can lock contracts.

const std = @import("std");
const rt = @import("rt.zig");
const daemon = @import("daemon.zig");
const guide = @import("guide.zig");

const protocol_version = "2025-06-18";

const tools_json =
    \\[
    \\{"name":"tlz_verify","description":"1-turn batched verification of a .tlz or TLA+ (.tla) spec. Defaults to `tlz check -json=agent` (Schema-3: static lints, lock status, shortest counterexample per violated law, witness reachability, dead actions, dynamic redundant-guard notes, and boolean/counted gate checklist). Set `staticOnly: true` for pure static lint, `mutate: true` for mutation auditing with surviving escaped traces, `verdict: true` for the strict CI gate, `sim: true` for random/guided simulation, `summaryMd: true` for a single-pass PR review Markdown summary, or `lockStatusOnly: true` for read-only `.tlz.lock` status.","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tlz or .tla file"},"config":{"type":"string","description":"path of the .cfg file (default: spec name with .cfg)"},"profile":{"type":"string","description":"named `check NAME:` profile in a .tlz file"},"constants":{"type":"object","description":"override cfg CONSTANTS without editing files"},"staticOnly":{"type":"boolean","description":"pure static lint only (no BFS)"},"mutate":{"type":"boolean","description":"run mutation audit and include surviving mutants with escaped traces"},"verdict":{"type":"boolean","description":"strict CI gate: lock + strict-pack + witnesses + dead-actions + cross-check"},"sim":{"type":"boolean","description":"run random or coverage-guided simulation (not a proof)"},"guided":{"type":"boolean","description":"enable coverage-guided simulation when sim=true"},"num":{"type":"integer","description":"simulation behaviours when sim=true"},"depth":{"type":"integer","description":"simulation depth when sim=true"},"summaryMd":{"type":"boolean","description":"return a single-pass PR review Markdown summary with bounded-scope warnings"},"lockStatusOnly":{"type":"boolean","description":"read-only check of .tlz.lock status against the spec"},"collectAll":{"type":"boolean","description":"collect at most 1 shortest counterexample per violated law (max 16)"},"requireLock":{"type":"boolean","description":"require a valid .tlz.lock file (exit 14 if missing or tampered)"},"strictPack":{"type":"boolean","description":"fail compilation if any state variable falls back to heap/boxed Val"},"noWitness":{"type":"boolean","description":"skip witness reachability check on .tlz specs"},"noDeadlock":{"type":"boolean","description":"disable deadlock checking (--no-deadlock)"},"timeout":{"type":"number","description":"seconds before stopping with status incomplete (default: 60)"},"maxStates":{"type":"integer","description":"stop after about this many distinct states (exit 98)"},"maxDepth":{"type":"integer","description":"do not expand states deeper than this (exit 98)"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '4G', '512M', '70%')"},"mode":{"type":"string","enum":["auto","interp","compiled"],"description":"engine mode (default: auto)"},"workers":{"type":"integer","description":"worker threads"},"maxMutants":{"type":"integer","description":"max mutants when mutate=true (default: 32)"},"mutantMaxStates":{"type":"integer","description":"per-mutant state bound when mutate=true"},"mutantTimeout":{"type":"number","description":"per-mutant timeout seconds when mutate=true"},"seed":{"type":"integer","description":"PRNG seed"}},"required":["spec"]}},
    \\{"name":"tlz_propose_law","description":"Read-only hypothetical verifier backed by `tlz check --propose-law`. Checks whether a candidate `law ...` holds on the model, preserves all witnesses, and kills surviving mutant(s), then returns a unified `git diff LAWS.tlz` for human review and `tlz lock`. Never modifies files on disk.","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tlz spec file"},"law":{"type":"string","description":"candidate law snippet (e.g. \"law non_neg: x >= 0\")"},"profile":{"type":"string","description":"named `check NAME:` profile"},"noDeadlock":{"type":"boolean","description":"disable deadlock checking (--no-deadlock)"},"checkMutants":{"type":"boolean","description":"compare surviving mutants before and after (default: true)"},"maxMutants":{"type":"integer","description":"maximum mutants to compare"},"timeout":{"type":"number","description":"timeout in seconds (default: 30)"}},"required":["spec","law"]}},
    \\{"name":"tlz_test","description":"Gate 2 real-code verification backed by `tlz test -json`. Supports `mode: \"mbt\"` (active NDJSON/HTTP MBT with :err_code validation, disabled-action probing, shrinking & native repro export), `mode: \"trace\"` (streaming passive JSONL conformance), and `mode: \"gen\"` (export minimal action/branch-coverage traces).","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tlz or .tla spec"},"mode":{"type":"string","enum":["mbt","trace","gen"],"description":"test mode (inferred from cmd/http/trace/outDir if omitted)"},"cmd":{"type":"string","description":"shell command for NDJSON stdin/stdout harness (mbt)"},"http":{"type":"string","description":"HTTP POST URL for JSON harness endpoint (mbt)"},"runs":{"type":"integer","description":"number of MBT episodes (default: 100)"},"depth":{"type":"integer","description":"max steps per MBT episode or tracegen walk"},"seed":{"type":"integer","description":"PRNG seed"},"guided":{"type":"boolean","description":"coverage-guided and witness-directed scheduler"},"shrink":{"type":"boolean","description":"causal-aware shrinking with flake detection"},"probeDisabled":{"type":"integer","description":"probe disabled actions per episode (mbt)"},"noProbeDisabled":{"type":"boolean","description":"disable probing of disabled actions (mbt)"},"strictErrorOrder":{"type":"boolean","description":"enforce top-to-bottom require error codes (mbt)"},"exportRepro":{"type":"string","enum":["vitest","pytest","go"],"description":"export failing counterexample as a runnable regression test"},"replay":{"type":"string","description":"replay a saved .tlz-repro/*.jsonl file deterministically"},"noRepro":{"type":"boolean","description":"do not save .tlz-repro/*.jsonl on failure"},"requireLock":{"type":"boolean","description":"require valid .tlz.lock (exit 14 if missing or tampered)"},"requireAllActions":{"type":"boolean","description":"fail (exit 15) if any spec action was never accepted/observed"},"requireAllFields":{"type":"boolean","description":"fail (exit 15) if any observable field was never returned/logged"},"requireWitnesses":{"type":"boolean","description":"fail (exit 15) if any .tlz witness was never reached"},"trace":{"type":"string","description":"path to JSON Lines log (trace mode)"},"hidden":{"type":"integer","description":"unlogged steps allowed before each observation (trace mode)"},"stutter":{"type":"boolean","description":"allow observations repeating the state (trace mode)"},"behavior":{"type":"boolean","description":"include one matching behaviour in output (trace mode)"},"limit":{"type":"integer","description":"candidate frontier limit (trace mode)"},"noConstraints":{"type":"boolean","description":"ignore CONSTRAINT and ACTION_CONSTRAINT (trace mode)"},"outDir":{"type":"string","description":"output directory for exported traces (gen mode)"},"format":{"type":"string","enum":["jsonl","itf"],"description":"trace format for gen mode (default: jsonl)"},"coverageTarget":{"type":"string","enum":["actions","branches"],"description":"coverage objective for gen mode (default: actions)"},"maxTraces":{"type":"integer","description":"maximum traces to export in gen mode"},"maxStates":{"type":"integer","description":"maximum BFS states in gen mode"},"timeout":{"type":"number","description":"timeout in seconds (default: 60)"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '2G', '70%')"},"config":{"type":"string","description":"path of the .cfg file"},"profile":{"type":"string","description":"named `check NAME:` profile"},"constants":{"type":"object","description":"override cfg CONSTANTS"}},"required":["spec"]}},
    \\{"name":"tlz_debug","description":"Interactive agent debugger backed by `tlz eval -json` (uses in-process WarmEngine for plain eval/why_not). Modes: `eval` (constant/state expr or action successors), `why_not` (failing guard conjuncts for a disabled action), `inspect_state` (all enabled + disabled actions with failing guard conjuncts in 1 call), `find_path` (shortest path from Init to a state predicate).","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tlz or .tla spec"},"mode":{"type":"string","enum":["eval","why_not","inspect_state","find_path"],"description":"debug mode (default: eval)"},"expr":{"type":"string","description":"TLA+ expression, action, or predicate (optional for inspect_state)"},"state":{"type":"string","description":"state predicate or JSON object (e.g. from a trace step)"},"profile":{"type":"string","description":"named `check NAME:` profile"},"config":{"type":"string","description":"path of the .cfg file"},"constants":{"type":"object","description":"override cfg CONSTANTS"},"maxStates":{"type":"integer","description":"max BFS states for find_path"},"maxDepth":{"type":"integer","description":"max BFS depth for find_path"},"timeout":{"type":"number","description":"timeout in seconds"}},"required":["spec"]}},
    \\{"name":"tlz_diff","description":"Structural, state-space, action-coverage, and optional refinement diff between two spec versions (`tlz diff`).","inputSchema":{"type":"object","properties":{"oldSpec":{"type":"string","description":"path of the baseline OLD spec"},"newSpec":{"type":"string","description":"path of the updated NEW spec"},"checkRefinement":{"type":"boolean","description":"verify every init state and non-stuttering step of NEW is allowed by OLD"},"profile":{"type":"string","description":"named `check NAME:` profile in .tlz specs"},"configOld":{"type":"string","description":"cfg file for OLD spec"},"configNew":{"type":"string","description":"cfg file for NEW spec"},"constants":{"type":"object","description":"override cfg CONSTANTS"},"noDeadlock":{"type":"boolean","description":"disable deadlock checking"},"maxStates":{"type":"integer","description":"bound BFS distinct states"},"maxDepth":{"type":"integer","description":"bound BFS depth"},"timeout":{"type":"number","description":"timeout in seconds (default: 60)"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '4G', '70%')"}},"required":["oldSpec","newSpec"]}},
    \\{"name":"tlz_guide","description":"Return the version-locked embedded tlz reference guide (`tlz` for .tlz syntax & core loop, `tla` for TLA+ workflow, `mbt` for conformance & Active MBT protocol, `patterns` for copy-ready business blueprints).","inputSchema":{"type":"object","properties":{"topic":{"type":"string","enum":["tlz","tla","mbt","patterns"],"description":"guide topic (default: tlz)"}}}}
    \\]
;

const J = std.json.Value;

fn str(args: std.json.ObjectMap, k: []const u8) ?[]const u8 {
    const v = args.get(k) orelse return null;
    return if (v == .string) v.string else null;
}

fn int(args: std.json.ObjectMap, k: []const u8) ?i64 {
    const v = args.get(k) orelse return null;
    return switch (v) {
        .integer => |x| x,
        .float => |f| blk: {
            if (!std.math.isFinite(f)) break :blk null;
            if (f < -9.223372036854775e18 or f > 9.223372036854775e18) break :blk null;
            break :blk @intFromFloat(f);
        },
        else => null,
    };
}

fn num(args: std.json.ObjectMap, k: []const u8) ?f64 {
    const v = args.get(k) orelse return null;
    return switch (v) {
        .integer => |x| @floatFromInt(x),
        .float => |f| if (std.math.isFinite(f)) f else null,
        else => null,
    };
}

fn flag(args: std.json.ObjectMap, k: []const u8) bool {
    const v = args.get(k) orelse return false;
    return v == .bool and v.bool;
}

fn appendConstants(a: std.mem.Allocator, v: *std.ArrayList([]const u8), args: std.json.ObjectMap) !void {
    if (args.get("constants")) |cv| if (cv == .object) {
        var it = cv.object.iterator();
        while (it.next()) |kv| {
            const k = kv.key_ptr.*;
            const expr = switch (kv.value_ptr.*) {
                .string => |s| blk: {
                    const trimmed = std.mem.trimStart(u8, s, " \t");
                    if (std.mem.startsWith(u8, trimmed, "<-"))
                        break :blk try std.fmt.allocPrint(a, "{s} {s}", .{ k, trimmed });
                    break :blk try std.fmt.allocPrint(a, "{s}={s}", .{ k, s });
                },
                .integer => |n| try std.fmt.allocPrint(a, "{s}={d}", .{ k, n }),
                .bool => |b| try std.fmt.allocPrint(a, "{s}={s}", .{ k, if (b) "TRUE" else "FALSE" }),
                else => continue,
            };
            try v.appendSlice(a, &.{ "-const", expr });
        }
    };
}

fn appendCommonSpecOpts(a: std.mem.Allocator, v: *std.ArrayList([]const u8), args: std.json.ObjectMap) !void {
    if (str(args, "config")) |c| try v.appendSlice(a, &.{ "-config", c });
    if (str(args, "profile")) |pf| try v.appendSlice(a, &.{ "--profile", pf });
    try appendConstants(a, v, args);
}

fn appendBounds(a: std.mem.Allocator, v: *std.ArrayList([]const u8), args: std.json.ObjectMap, default_timeout: f64) !void {
    try v.appendSlice(a, &.{ "--timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse default_timeout}) });
    if (int(args, "maxStates")) |n| try v.appendSlice(a, &.{ "--max-states", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (int(args, "maxDepth")) |n| try v.appendSlice(a, &.{ "--max-depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "--max-mem", m });
}

/// The tlz command line for a tool call, or an error.
fn argvFor(a: std.mem.Allocator, self: []const u8, tool: []const u8, args: std.json.ObjectMap) ![]const []const u8 {
    var v: std.ArrayList([]const u8) = .empty;
    try v.append(a, self);

    if (std.mem.eql(u8, tool, "tlz_guide")) {
        try v.appendSlice(a, &.{ "guide", "-json" });
        if (str(args, "topic")) |tp| {
            if (std.mem.eql(u8, tp, "tla")) try v.append(a, "--tla") else if (std.mem.eql(u8, tp, "mbt")) try v.append(a, "--mbt") else if (std.mem.eql(u8, tp, "patterns")) try v.append(a, "--patterns");
        }
        return v.items;
    }

    if (std.mem.eql(u8, tool, "tlz_diff")) {
        const old_spec = str(args, "oldSpec") orelse return error.MissingSpec;
        const new_spec = str(args, "newSpec") orelse return error.MissingSpec;
        try v.appendSlice(a, &.{ "diff", "-json" });
        if (flag(args, "checkRefinement")) try v.append(a, "--check-refinement");
        if (str(args, "configOld")) |co| try v.appendSlice(a, &.{ "-config-old", co });
        if (str(args, "configNew")) |cn| try v.appendSlice(a, &.{ "-config-new", cn });
        if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
        try appendBounds(a, &v, args, 60);
        try appendCommonSpecOpts(a, &v, args);
        try v.appendSlice(a, &.{ "--", old_spec, new_spec });
        return v.items;
    }

    const spec = str(args, "spec") orelse return error.MissingSpec;

    // ── Consolidated 6-tool surface ──
    if (std.mem.eql(u8, tool, "tlz_verify")) {
        try v.append(a, "check");
        if (flag(args, "staticOnly")) {
            try v.appendSlice(a, &.{ "--static", "-json" });
        } else if (flag(args, "lockStatusOnly")) {
            try v.appendSlice(a, &.{ "--lock-status", "-json" });
            if (flag(args, "requireLock")) try v.append(a, "--require-lock");
        } else if (flag(args, "summaryMd")) {
            try v.appendSlice(a, &.{ "--summary-md", "-" });
            try appendBounds(a, &v, args, 60);
            if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
            if (flag(args, "noWitness")) try v.append(a, "--no-witness");
            if (flag(args, "collectAll")) try v.append(a, "--collect-all");
            if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "--workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (str(args, "mode")) |mode| {
                if (std.mem.eql(u8, mode, "interp")) try v.append(a, "--interp") else if (std.mem.eql(u8, mode, "compiled")) try v.append(a, "--compiled");
            }
        } else if (flag(args, "sim")) {
            try v.append(a, "-json");
            if (int(args, "num")) |n| {
                try v.appendSlice(a, &.{ "--sim", try std.fmt.allocPrint(a, "num={d}", .{n}) });
            } else {
                try v.append(a, "--sim");
            }
            if (int(args, "depth")) |d| try v.appendSlice(a, &.{ "-depth", try std.fmt.allocPrint(a, "{d}", .{d}) });
            if (flag(args, "guided")) try v.append(a, "--guided");
            if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
            if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "--workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
            try appendBounds(a, &v, args, 60);
        } else if (flag(args, "verdict")) {
            try v.appendSlice(a, &.{ "-json", "--verdict" });
            if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
            if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "--workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (str(args, "mode")) |mode| {
                if (std.mem.eql(u8, mode, "interp")) try v.append(a, "--interp") else if (std.mem.eql(u8, mode, "compiled")) try v.append(a, "--compiled");
            }
            try appendBounds(a, &v, args, 60);
        } else {
            // Default: 1-turn batched AX verdict (`-json=agent`), optionally with `--mutate`.
            try v.append(a, "-json=agent");
            if (flag(args, "mutate")) try v.append(a, "--mutate");
            if (int(args, "maxMutants")) |n| try v.appendSlice(a, &.{ "--max-mutants", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (int(args, "mutantMaxStates")) |n| try v.appendSlice(a, &.{ "--mutant-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (num(args, "mutantTimeout")) |t| try v.appendSlice(a, &.{ "--mutant-timeout", try std.fmt.allocPrint(a, "{d}", .{t}) });
            if (flag(args, "collectAll")) try v.append(a, "--collect-all");
            if (flag(args, "requireLock")) try v.append(a, "--require-lock");
            if (flag(args, "strictPack")) try v.append(a, "--strict-pack");
            if (flag(args, "noWitness")) try v.append(a, "--no-witness");
            if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
            if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "--workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (str(args, "mode")) |mode| {
                if (std.mem.eql(u8, mode, "interp")) try v.append(a, "--interp") else if (std.mem.eql(u8, mode, "compiled")) try v.append(a, "--compiled");
            }
            try appendBounds(a, &v, args, 60);
        }
        try appendCommonSpecOpts(a, &v, args);
        try v.appendSlice(a, &.{ "--", spec });
        return v.items;
    }

    if (std.mem.eql(u8, tool, "tlz_propose_law")) {
        const law = str(args, "law") orelse return error.MissingLaw;
        try v.appendSlice(a, &.{ "check", "-json", "--propose-law", law });
        if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
        if (args.get("checkMutants")) |cm| {
            if (cm == .bool and !cm.bool) try v.appendSlice(a, &.{ "--max-mutants", "0" });
        }
        if (int(args, "maxMutants")) |n| try v.appendSlice(a, &.{ "--max-mutants", try std.fmt.allocPrint(a, "{d}", .{n}) });
        try appendBounds(a, &v, args, 30);
        try appendCommonSpecOpts(a, &v, args);
        try v.appendSlice(a, &.{ "--", spec });
        return v.items;
    }

    if (std.mem.eql(u8, tool, "tlz_test")) {
        const mode = str(args, "mode") orelse blk: {
            if (str(args, "trace") != null) break :blk "trace";
            if (str(args, "outDir") != null) break :blk "gen";
            break :blk "mbt";
        };
        try v.appendSlice(a, &.{ "test", "-json" });
        if (std.mem.eql(u8, mode, "trace")) {
            const tr = str(args, "trace") orelse return error.MissingTrace;
            try v.appendSlice(a, &.{ "--trace", tr });
            if (int(args, "hidden")) |n| try v.appendSlice(a, &.{ "--hidden", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (flag(args, "stutter")) try v.append(a, "--stutter");
            if (flag(args, "behavior")) try v.append(a, "--behavior");
            if (int(args, "limit")) |n| try v.appendSlice(a, &.{ "--limit", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (flag(args, "noConstraints")) try v.append(a, "--noconstraints");
            if (flag(args, "requireAllActions")) try v.append(a, "--require-all-actions");
            if (flag(args, "requireAllFields")) try v.append(a, "--require-all-fields");
            if (flag(args, "requireWitnesses")) try v.append(a, "--require-witnesses");
            try appendBounds(a, &v, args, 60);
        } else if (std.mem.eql(u8, mode, "gen")) {
            const od = str(args, "outDir") orelse "traces";
            try v.appendSlice(a, &.{ "--gen", od });
            if (str(args, "coverageTarget")) |ct| try v.appendSlice(a, &.{ "--coverage-target", ct });
            if (int(args, "maxTraces")) |n| try v.appendSlice(a, &.{ "--maxtraces", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (str(args, "format")) |fm| try v.appendSlice(a, &.{ "--format", fm });
            if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
            try appendBounds(a, &v, args, 60);
        } else {
            // mbt mode
            if (str(args, "cmd")) |c| try v.appendSlice(a, &.{ "--cmd", c });
            if (str(args, "http")) |h| try v.appendSlice(a, &.{ "--http", h });
            if (int(args, "runs")) |n| try v.appendSlice(a, &.{ "--runs", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (int(args, "depth")) |n| try v.appendSlice(a, &.{ "-depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (flag(args, "guided")) try v.append(a, "--guided");
            if (flag(args, "shrink")) try v.append(a, "--shrink");
            if (int(args, "probeDisabled")) |n| try v.appendSlice(a, &.{ "--probe-disabled", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (flag(args, "noProbeDisabled")) try v.append(a, "--no-probe-disabled");
            if (flag(args, "strictErrorOrder")) try v.append(a, "--strict-error-order");
            if (str(args, "exportRepro")) |er| try v.appendSlice(a, &.{ "--export-repro", er });
            if (str(args, "replay")) |rp| try v.appendSlice(a, &.{ "--replay", rp });
            if (flag(args, "noRepro")) try v.append(a, "--no-repro");
            if (flag(args, "requireLock")) try v.append(a, "--require-lock");
            if (flag(args, "requireAllActions")) try v.append(a, "--require-all-actions");
            if (flag(args, "requireAllFields")) try v.append(a, "--require-all-fields");
            if (flag(args, "requireWitnesses")) try v.append(a, "--require-witnesses");
            try appendBounds(a, &v, args, 60);
        }
        try appendCommonSpecOpts(a, &v, args);
        try v.appendSlice(a, &.{ "--", spec });
        return v.items;
    }

    if (std.mem.eql(u8, tool, "tlz_debug")) {
        const mode = str(args, "mode") orelse "eval";
        try v.appendSlice(a, &.{ "eval", "-json" });
        if (str(args, "state")) |s| try v.appendSlice(a, &.{ "-state", s });
        if (std.mem.eql(u8, mode, "why_not")) {
            try v.append(a, "--why-not");
        } else if (std.mem.eql(u8, mode, "inspect_state")) {
            try v.append(a, "--inspect-state");
        } else if (std.mem.eql(u8, mode, "find_path")) {
            try v.append(a, "--find-path");
            if (int(args, "maxStates")) |n| try v.appendSlice(a, &.{ "--max-states", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (int(args, "maxDepth")) |n| try v.appendSlice(a, &.{ "--max-depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
            if (num(args, "timeout")) |t| try v.appendSlice(a, &.{ "--timeout", try std.fmt.allocPrint(a, "{d}", .{t}) });
        }
        try appendCommonSpecOpts(a, &v, args);
        try v.appendSlice(a, &.{ "--", spec });
        if (!std.mem.eql(u8, mode, "inspect_state")) {
            try v.append(a, str(args, "expr") orelse return error.MissingExpr);
        } else if (str(args, "expr")) |ex| {
            try v.append(a, ex);
        }
        return v.items;
    }

    // ── Silent legacy compatibility aliases (NOT advertised in tools/list) ──
    if (std.mem.eql(u8, tool, "tlz_check")) {
        try v.append(a, "-json");
        const mode = str(args, "mode") orelse "auto";
        if (std.mem.eql(u8, mode, "interp")) try v.append(a, "-interp") else if (std.mem.eql(u8, mode, "compiled")) try v.append(a, "-compiled");
        try v.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
        if (int(args, "maxStates")) |n| try v.appendSlice(a, &.{ "-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "maxDepth")) |n| try v.appendSlice(a, &.{ "-maxdepth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "-maxmem", m });
        if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "-workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (num(args, "budget")) |b| try v.appendSlice(a, &.{ "-budget", try std.fmt.allocPrint(a, "{d}", .{b}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (args.get("reduce")) |rv| switch (rv) {
            .bool => |b| if (b) try v.append(a, "-reduce"),
            .string => |s| try v.append(a, try std.fmt.allocPrint(a, "-reduce={s}", .{s})),
            else => {},
        };
        if (flag(args, "autoSymmetry")) try v.append(a, "-reduce=sym");
        if (flag(args, "autoCanonicalize")) try v.append(a, "-reduce=dead");
        if (flag(args, "por")) try v.append(a, "-reduce=por");
        if (flag(args, "deterministic")) try v.append(a, "-deterministic");
        if (flag(args, "coverage")) try v.append(a, "-coverage");
        if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
        if (flag(args, "requireLock")) try v.append(a, "--require-lock");
        if (flag(args, "strictPack")) try v.append(a, "--strict-pack");
        if (flag(args, "verdict")) try v.append(a, "--verdict");
        if (flag(args, "noWitness")) try v.append(a, "--no-witness");
    } else if (std.mem.eql(u8, tool, "tlz_audit")) {
        try v.appendSlice(a, &.{ "audit", "-json" });
        if (flag(args, "mutate")) try v.append(a, "--mutate");
        if (int(args, "maxMutants")) |n| try v.appendSlice(a, &.{ "--max-mutants", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "mutantMaxStates")) |n| try v.appendSlice(a, &.{ "--mutant-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (num(args, "mutantTimeout")) |t| try v.appendSlice(a, &.{ "--mutant-timeout", try std.fmt.allocPrint(a, "{d}", .{t}) });
        if (flag(args, "requireLock")) try v.append(a, "--require-lock");
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "-maxmem", m });
        if (str(args, "mode")) |m| if (std.mem.eql(u8, m, "interp")) try v.append(a, "-interp");
    } else if (std.mem.eql(u8, tool, "tlz_explain")) {
        try v.appendSlice(a, &.{ "explain", "-json" });
    } else if (std.mem.eql(u8, tool, "tlz_lock_status")) {
        try v.appendSlice(a, &.{ "check", "--lock-status", "-json" });
        if (flag(args, "requireLock")) try v.append(a, "--require-lock");
    } else if (std.mem.eql(u8, tool, "tlz_eval")) {
        try v.appendSlice(a, &.{ "eval", "-json" });
        if (str(args, "state")) |s| try v.appendSlice(a, &.{ "-state", s });
        if (flag(args, "whyNot")) try v.append(a, "--why-not");
    } else if (std.mem.eql(u8, tool, "tlz_simulate")) {
        try v.appendSlice(a, &.{ "sim", "-json", "-num", try std.fmt.allocPrint(a, "{d}", .{int(args, "num") orelse 1000}) });
        try v.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
        if (int(args, "depth")) |n| try v.appendSlice(a, &.{ "-depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "-workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "guided")) try v.append(a, "-guided");
        if (flag(args, "noDeadlock")) try v.append(a, "--no-deadlock");
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "-maxmem", m });
    } else if (std.mem.eql(u8, tool, "tlz_mbt")) {
        try v.appendSlice(a, &.{ "test", "-json" });
        if (str(args, "cmd")) |c| try v.appendSlice(a, &.{ "--cmd", c });
        if (str(args, "http")) |h| try v.appendSlice(a, &.{ "--http", h });
        if (int(args, "runs")) |n| try v.appendSlice(a, &.{ "--runs", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "depth")) |n| try v.appendSlice(a, &.{ "-depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "guided")) try v.append(a, "--guided");
        if (flag(args, "shrink")) try v.append(a, "--shrink");
        if (str(args, "replay")) |rp| try v.appendSlice(a, &.{ "--replay", rp });
        if (flag(args, "noRepro")) try v.append(a, "--no-repro");
        if (flag(args, "requireLock")) try v.append(a, "--require-lock");
        if (flag(args, "requireAllActions")) try v.append(a, "--require-all-actions");
        if (flag(args, "requireAllFields")) try v.append(a, "--require-all-fields");
        if (flag(args, "requireWitnesses")) try v.append(a, "--require-witnesses");
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "--max-mem", m });
        try v.appendSlice(a, &.{ "--timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
    } else if (std.mem.eql(u8, tool, "tlz_conform")) {
        try v.appendSlice(a, &.{ "test", "-json", "--trace", str(args, "trace") orelse return error.MissingTrace });
        if (int(args, "hidden")) |n| try v.appendSlice(a, &.{ "--hidden", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "stutter")) try v.append(a, "--stutter");
        if (flag(args, "behavior")) try v.append(a, "--behavior");
        if (int(args, "limit")) |n| try v.appendSlice(a, &.{ "--limit", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "noConstraints")) try v.append(a, "--noconstraints");
        if (flag(args, "requireAllActions")) try v.append(a, "--require-all-actions");
        if (flag(args, "requireAllFields")) try v.append(a, "--require-all-fields");
        if (flag(args, "requireWitnesses")) try v.append(a, "--require-witnesses");
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "--max-mem", m });
    } else if (std.mem.eql(u8, tool, "tlz_testgen")) {
        try v.appendSlice(a, &.{ "test", "-json", "--gen", str(args, "outDir") orelse "traces" });
        if (str(args, "coverageTarget")) |ct| try v.appendSlice(a, &.{ "--coverage-target", ct });
        if (int(args, "maxTraces")) |n| try v.appendSlice(a, &.{ "--maxtraces", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "maxDepth")) |n| try v.appendSlice(a, &.{ "--max-depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "maxStates")) |n| try v.appendSlice(a, &.{ "--max-states", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (str(args, "format")) |fm| try v.appendSlice(a, &.{ "--format", fm });
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "--max-mem", m });
        try v.appendSlice(a, &.{ "--timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
    } else if (std.mem.eql(u8, tool, "tlz_inspect")) {
        try v.appendSlice(a, &.{ "inspect", "-json" });
    } else if (std.mem.eql(u8, tool, "tlz_lint")) {
        try v.appendSlice(a, &.{ "check", "--static", "-json" });
    } else return error.UnknownTool;

    try appendCommonSpecOpts(a, &v, args);
    // End of options: prevent user-supplied spec/expr starting with '-' from acting as flags.
    try v.append(a, "--");
    try v.append(a, spec);
    if (std.mem.eql(u8, tool, "tlz_eval")) try v.append(a, str(args, "expr") orelse return error.MissingExpr);
    return v.items;
}

fn writeResponse(w: *std.Io.Writer, id: J, result: []const u8) !void {
    try w.writeAll("{\"jsonrpc\":\"2.0\",\"id\":");
    try std.json.Stringify.value(id, .{}, w);
    try w.writeAll(",\"result\":");
    try w.writeAll(result);
    try w.writeAll("}\n");
    try w.flush();
}

fn writeError(w: *std.Io.Writer, id: J, code: i32, msg: []const u8) !void {
    try w.writeAll("{\"jsonrpc\":\"2.0\",\"id\":");
    try std.json.Stringify.value(id, .{}, w);
    try w.print(",\"error\":{{\"code\":{d},\"message\":", .{code});
    try rt.jsonStr(w, msg);
    try w.writeAll("}}\n");
    try w.flush();
}

/// A tools/call result: the tool's JSON as text and as structuredContent.
fn toolResult(a: std.mem.Allocator, text: []const u8, force_error: ?bool) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    try w.writeAll("{\"content\":[{\"type\":\"text\",\"text\":");
    try rt.jsonStr(w, text);
    try w.writeAll("}]");
    var is_error = force_error orelse false;
    if (std.json.parseFromSlice(J, a, text, .{})) |parsed| {
        if (parsed.value == .object) {
            try w.writeAll(",\"structuredContent\":");
            try w.writeAll(text);
            if (force_error == null) if (str(parsed.value.object, "status")) |st| {
                is_error = std.mem.eql(u8, st, "setup-error") or std.mem.eql(u8, st, "trace-error");
            };
        }
    } else |_| {}
    try w.print(",\"isError\":{s}}}", .{if (is_error) "true" else "false"});
    return out.written();
}

fn parseConstOverrides(a: std.mem.Allocator, args: std.json.ObjectMap) ![]const []const u8 {
    var list: std.ArrayList([]const u8) = .empty;
    if (args.get("constants")) |cv| if (cv == .object) {
        var it = cv.object.iterator();
        while (it.next()) |kv| {
            const k = kv.key_ptr.*;
            const expr = switch (kv.value_ptr.*) {
                .string => |s| blk: {
                    const trimmed = std.mem.trimStart(u8, s, " \t");
                    if (std.mem.startsWith(u8, trimmed, "<-"))
                        break :blk try std.fmt.allocPrint(a, "{s} {s}", .{ k, trimmed });
                    break :blk try std.fmt.allocPrint(a, "{s}={s}", .{ k, s });
                },
                .integer => |n| try std.fmt.allocPrint(a, "{s}={d}", .{ k, n }),
                .bool => |b| try std.fmt.allocPrint(a, "{s}={s}", .{ k, if (b) "TRUE" else "FALSE" }),
                else => continue,
            };
            try list.append(a, expr);
        }
    };
    return list.items;
}

fn lastNonEmptyLine(text: []const u8) []const u8 {
    var last: []const u8 = "";
    var it = std.mem.splitScalar(u8, text, '\n');
    while (it.next()) |line| if (std.mem.trim(u8, line, " \r").len > 0) {
        last = line;
    };
    return last;
}

fn callToolInProcess(
    a: std.mem.Allocator,
    io: std.Io,
    engine: *daemon.WarmEngine,
    name: []const u8,
    args: std.json.ObjectMap,
) !?[]const u8 {
    if (std.mem.eql(u8, name, "tlz_guide")) {
        var topic: guide.Topic = .tlz;
        if (str(args, "topic")) |tp| {
            if (std.mem.eql(u8, tp, "tla")) topic = .tla else if (std.mem.eql(u8, tp, "mbt")) topic = .mbt else if (std.mem.eql(u8, tp, "patterns")) topic = .patterns;
        }
        var out: std.Io.Writer.Allocating = .init(a);
        try guide.writeTo(&out.writer, topic, true);
        const last = lastNonEmptyLine(out.written());
        return try toolResult(a, last, null);
    }

    const spec = str(args, "spec") orelse return null;
    const cfg_path = str(args, "config");
    const profile = str(args, "profile");
    const const_overrides = try parseConstOverrides(a, args);

    if (std.mem.eql(u8, name, "tlz_verify") and flag(args, "staticOnly")) {
        const res = try engine.execLint(a, .{
            .spec = spec,
            .cfg_path = cfg_path,
            .profile = profile,
            .const_overrides = const_overrides,
            .json = true,
        });
        const last = lastNonEmptyLine(res.stdout);
        if (last.len == 0) return null;
        return try toolResult(a, last, null);
    }

    if (std.mem.eql(u8, name, "tlz_debug")) {
        const mode = str(args, "mode") orelse "eval";
        if (std.mem.eql(u8, mode, "eval") or std.mem.eql(u8, mode, "why_not")) {
            const expr = str(args, "expr") orelse return null;
            const res = try engine.execEval(a, .{
                .spec = spec,
                .expr = expr,
                .state = str(args, "state"),
                .cfg_path = cfg_path,
                .profile = profile,
                .const_overrides = const_overrides,
                .why_not = std.mem.eql(u8, mode, "why_not"),
                .json = true,
            });
            const last = lastNonEmptyLine(res.stdout);
            if (last.len == 0) return null;
            return try toolResult(a, last, null);
        }
        return null;
    }

    // Legacy in-process warm routing
    if (std.mem.eql(u8, name, "tlz_lint")) {
        const res = try engine.execLint(a, .{
            .spec = spec,
            .cfg_path = cfg_path,
            .profile = profile,
            .const_overrides = const_overrides,
            .json = true,
        });
        const last = lastNonEmptyLine(res.stdout);
        if (last.len == 0) return null;
        return try toolResult(a, last, null);
    }

    if (std.mem.eql(u8, name, "tlz_inspect")) {
        const res = try engine.execInspect(a, .{
            .spec = spec,
            .cfg_path = cfg_path,
            .const_overrides = const_overrides,
            .json = true,
        });
        const last = lastNonEmptyLine(res.stdout);
        if (last.len == 0) return null;
        return try toolResult(a, last, null);
    }

    if (std.mem.eql(u8, name, "tlz_eval")) {
        const expr = str(args, "expr") orelse return null;
        const res = try engine.execEval(a, .{
            .spec = spec,
            .expr = expr,
            .state = str(args, "state"),
            .cfg_path = cfg_path,
            .profile = profile,
            .const_overrides = const_overrides,
            .why_not = flag(args, "whyNot"),
            .json = true,
        });
        const last = lastNonEmptyLine(res.stdout);
        if (last.len == 0) return null;
        return try toolResult(a, last, null);
    }

    if (std.mem.eql(u8, name, "tlz_check")) {
        const mode_str = str(args, "mode") orelse "auto";
        if (std.mem.eql(u8, mode_str, "compiled")) return null;
        if (flag(args, "verdict") or flag(args, "coverage")) return null;

        var auto_sym = flag(args, "autoSymmetry");
        var auto_canon = flag(args, "autoCanonicalize");
        var por = flag(args, "por");
        if (args.get("reduce")) |rv| switch (rv) {
            .bool => |b| if (b) {
                auto_sym = true;
                auto_canon = true;
                por = true;
            },
            .string => |s| {
                var it = std.mem.splitScalar(u8, s, ',');
                while (it.next()) |raw| {
                    const part = std.mem.trim(u8, raw, " \t");
                    if (std.mem.eql(u8, part, "all")) {
                        auto_sym = true;
                        auto_canon = true;
                        por = true;
                    } else if (std.mem.eql(u8, part, "none")) {
                        auto_sym = false;
                        auto_canon = false;
                        por = false;
                    } else if (std.mem.eql(u8, part, "sym") or std.mem.eql(u8, part, "symmetry")) {
                        auto_sym = true;
                    } else if (std.mem.eql(u8, part, "dead") or std.mem.eql(u8, part, "canonicalize")) {
                        auto_canon = true;
                    } else if (std.mem.eql(u8, part, "por")) {
                        por = true;
                    } else return null;
                }
            },
            else => {},
        };

        var max_mem_bytes: ?u64 = null;
        if (str(args, "maxMem")) |ms| {
            max_mem_bytes = rt.parseMemLimit(io, ms) catch return null;
        }
        const workers_i = int(args, "workers");
        const workers: usize = if (workers_i) |n| (if (n > 0) @intCast(n) else 1) else (std.Thread.getCpuCount() catch 1);
        const max_states: ?u64 = if (int(args, "maxStates")) |n| (if (n >= 0) @intCast(n) else return null) else null;
        const max_depth: ?u64 = if (int(args, "maxDepth")) |n| (if (n >= 0) @intCast(n) else return null) else null;
        const seed: ?u64 = if (int(args, "seed")) |n| @bitCast(n) else null;

        const res_opt = try engine.execCheck(a, .{
            .spec = spec,
            .cfg_path = cfg_path,
            .profile = profile,
            .const_overrides = const_overrides,
            .workers = workers,
            .no_deadlock = flag(args, "noDeadlock"),
            .seed = seed,
            .auto_symmetry = auto_sym,
            .auto_canonicalize = auto_canon,
            .por = por,
            .fast = !flag(args, "deterministic"),
            .max_states = max_states,
            .max_depth = max_depth,
            .budget = num(args, "budget"),
            .timeout = num(args, "timeout") orelse 120,
            .max_mem_bytes = max_mem_bytes,
            .mode = if (std.mem.eql(u8, mode_str, "interp")) .interp else .auto,
            .require_lock = flag(args, "requireLock"),
            .strict_pack = flag(args, "strictPack"),
            .no_witness = flag(args, "noWitness"),
            .json = true,
        });
        const res = res_opt orelse return null;
        const last = lastNonEmptyLine(res.stdout);
        if (last.len == 0) return null;
        return try toolResult(a, last, null);
    }

    return null;
}

fn callTool(a: std.mem.Allocator, io: std.Io, engine: *daemon.WarmEngine, self: []const u8, name: []const u8, args: std.json.ObjectMap) ![]const u8 {
    if (callToolInProcess(a, io, engine, name, args) catch null) |res| return res;
    const argv = argvFor(a, self, name, args) catch |e| return toolResult(a, switch (e) {
        error.MissingSpec => "missing argument: spec",
        error.MissingLaw => "missing argument: law",
        error.MissingTrace => "missing argument: trace",
        error.MissingExpr => "missing argument: expr",
        error.UnknownTool => "unknown tool",
        else => @errorName(e),
    }, true);
    const r = std.process.run(a, io, .{ .argv = argv, .stdout_limit = .limited(64 << 20), .stderr_limit = .limited(1 << 20) }) catch |e|
        return toolResult(a, try std.fmt.allocPrint(a, "cannot run tlz: {s}", .{@errorName(e)}), true);
    if (std.mem.eql(u8, name, "tlz_verify") and flag(args, "summaryMd")) {
        const md = std.mem.trimEnd(u8, r.stdout, "\r\n");
        if (md.len > 0) return toolResult(a, md, false);
        return toolResult(a, try std.fmt.allocPrint(a, "tlz printed no summary; stderr: {s}", .{r.stderr[0..@min(r.stderr.len, 2000)]}), true);
    }
    // the result is the last non-empty line of stdout (progress lines come before it)
    const last = lastNonEmptyLine(r.stdout);
    if (last.len == 0) return toolResult(a, try std.fmt.allocPrint(a, "tlz printed no result; stderr: {s}", .{r.stderr[0..@min(r.stderr.len, 2000)]}), true);
    return toolResult(a, last, null);
}

pub fn run(io: std.Io) !u8 {
    const gpa = std.heap.page_allocator;
    const self = try std.process.executablePathAlloc(io, gpa);
    var engine = daemon.WarmEngine.init(gpa, io);
    defer engine.deinit();
    var inbuf: [1 << 20]u8 = undefined;
    var in = std.Io.File.stdin().reader(io, &inbuf);
    var outbuf: [1 << 16]u8 = undefined;
    var out = std.Io.File.stdout().writerStreaming(io, &outbuf);
    const w = &out.interface;
    while (true) {
        const line = in.interface.takeDelimiter('\n') catch |e| switch (e) {
            error.StreamTooLong => {
                // Drain the oversized line up to '\n' so the next message stays framed.
                _ = in.interface.discardDelimiterInclusive('\n') catch return 0;
                try writeError(w, .null, -32600, "request too large");
                continue;
            },
            else => return 0,
        } orelse return 0;
        if (std.mem.trim(u8, line, " \r\t").len == 0) continue;
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        const parsed = std.json.parseFromSlice(J, a, line, .{}) catch {
            try writeError(w, .null, -32700, "parse error");
            continue;
        };
        if (parsed.value != .object) {
            try writeError(w, .null, -32600, "invalid request");
            continue;
        }
        const msg = parsed.value.object;
        const method = str(msg, "method") orelse continue; // a response: ignore
        const id = msg.get("id") orelse continue; // a notification: nothing to answer
        const params: ?std.json.ObjectMap = if (msg.get("params")) |p| (if (p == .object) p.object else null) else null;
        if (std.mem.eql(u8, method, "initialize")) {
            const ver = if (params) |p| str(p, "protocolVersion") orelse protocol_version else protocol_version;
            var res: std.Io.Writer.Allocating = .init(a);
            try res.writer.writeAll("{\"protocolVersion\":");
            try rt.jsonStr(&res.writer, ver);
            try res.writer.print(",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"tlz\",\"version\":\"{s}\"}},\"instructions\":\"tlz verifies .tlz and TLA+ specs. Use tlz_verify for 1-turn batched verification (-json=agent, --static, --mutate, --verdict, --summary-md, --lock-status), tlz_propose_law for read-only candidate law diffs against LAWS.tlz, tlz_test for Gate 2 MBT / trace conformance / testgen, tlz_debug for eval / why_not / inspect_state / find_path, tlz_diff for structural and refinement diffs, and tlz_guide for embedded syntax and patterns. tlz_lock is intentionally omitted (human-only).\"}}", .{rt.version});
            try writeResponse(w, id, res.written());
        } else if (std.mem.eql(u8, method, "ping")) {
            try writeResponse(w, id, "{}");
        } else if (std.mem.eql(u8, method, "tools/list")) {
            // one message per line: the list without its newlines
            const res = try std.fmt.allocPrint(a, "{{\"tools\":{s}}}", .{try std.mem.replaceOwned(u8, a, tools_json, "\n", "")});
            try writeResponse(w, id, res);
        } else if (std.mem.eql(u8, method, "tools/call")) {
            const p = params orelse {
                try writeError(w, id, -32602, "missing params");
                continue;
            };
            const name = str(p, "name") orelse {
                try writeError(w, id, -32602, "missing tool name");
                continue;
            };
            const args: std.json.ObjectMap = if (p.get("arguments")) |x| (if (x == .object) x.object else .empty) else .empty;
            const res = try callTool(a, io, &engine, self, name, args);
            try writeResponse(w, id, res);
        } else {
            try writeError(w, id, -32601, "method not found");
        }
    }
}
