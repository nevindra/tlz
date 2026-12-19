//! `tlz mcp`: a Model Context Protocol server on stdin/stdout (JSON-RPC 2.0,
//! one message per line). Each tool runs this same binary with `-json` and
//! returns its result object, so the tools cannot drift from the command line.

const std = @import("std");
const rt = @import("rt.zig");
const daemon = @import("daemon.zig");
const guide = @import("guide.zig");

const protocol_version = "2025-06-18";

const tools_json =
    \\[
    \\{"name":"tlz_check","description":"Model check a TLA+ (.tla) or .tlz spec (every reachable state) with tlz. Returns tlz's JSON result: status ok | invariant | invariant-init | deadlock | liveness | law-tampered | audit-failed | error | incomplete | setup-error; a counterexample `trace`; setup errors with file, line, col and hint. Bounded by `timeout` (default 120 s).","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tla or .tlz file"},"config":{"type":"string","description":"path of the .cfg file (default: the spec's name with .cfg)"},"profile":{"type":"string","description":"named `check NAME:` profile in a .tlz file"},"constants":{"type":"object","description":"override cfg CONSTANTS without editing files"},"timeout":{"type":"number","description":"seconds before stopping with status incomplete (default 120)"},"maxStates":{"type":"integer","description":"stop after about this many distinct states"},"maxDepth":{"type":"integer","description":"do not expand states deeper than this"},"maxMem":{"type":"string","description":"RSS memory ceiling before stopping with status incomplete (e.g. '4G', '512M', '75%')"},"mode":{"type":"string","enum":["auto","interp","compiled"],"description":"auto (default): interpreter first, compiled when the state space is big"},"workers":{"type":"integer"},"budget":{"type":"number","description":"interpreter seconds before compiling in auto mode (default 2)"},"seed":{"type":"integer","description":"PRNG seed for RandomElement"},"reduce":{"description":"sound safety reductions: true (all), or comma-separated subset of sym,dead,por"},"deterministic":{"type":"boolean","description":"match 1-worker violation tie-breaking across workers"},"coverage":{"type":"boolean","description":"report states per action and actions never enabled (interpreter)"},"noDeadlock":{"type":"boolean","description":"do not check for deadlock"},"requireLock":{"type":"boolean","description":"require a valid .tlz.lock file (exit 14 if missing or tampered)"},"strictPack":{"type":"boolean","description":"fail compilation if any state variable falls back to heap / boxed rt.Val"},"verdict":{"type":"boolean","description":"strict CI gate: enforce .tlz.lock, --strict-pack, witness reachability, zero dead actions, and compiled==interp cross-check"},"noWitness":{"type":"boolean","description":"skip witness reachability check on .tlz specs"}},"required":["spec"]}},
    \\{"name":"tlz_guide","description":"Return the version-locked embedded tlz reference guide (`tlz` for .tlz v0.1 syntax & loop, `tla` for TLA+ workflow, `mbt` for conformance & Active MBT protocol, `patterns` for business-process blueprints).","inputSchema":{"type":"object","properties":{"topic":{"type":"string","enum":["tlz","tla","mbt","patterns"],"description":"guide topic (default: tlz)"}}}},
    \\{"name":"tlz_audit","description":"Audit a .tlz or .tla spec for dead actions, unreachable witnesses, and (with mutate: true) weak laws via single-binary parameterized mutation testing.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"config":{"type":"string"},"profile":{"type":"string"},"constants":{"type":"object"},"mutate":{"type":"boolean","description":"run single-binary parameterized mutation testing"},"maxMutants":{"type":"integer","description":"maximum number of mutants to generate (default 32)"},"mutantMaxStates":{"type":"integer","description":"per-mutant state bound (default 100000)"},"mutantTimeout":{"type":"number","description":"per-mutant timeout in seconds (default 5)"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '4G', '50%')"},"requireLock":{"type":"boolean"},"mode":{"type":"string","enum":["auto","interp"]}},"required":["spec"]}},
    \\{"name":"tlz_explain","description":"Generate a deterministic (non-LLM) human-review summary of a .tlz spec: observable/internal variables, laws, witness reachability, lock status, and a Mermaid diagram.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"profile":{"type":"string"},"constants":{"type":"object"}},"required":["spec"]}},
    \\{"name":"tlz_lock_status","description":"Read-only check of .tlz.lock status against a .tlz spec (modifying .tlz.lock is intentionally human-only via CLI `tlz lock`).","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"requireLock":{"type":"boolean"}},"required":["spec"]}},
    \\{"name":"tlz_eval","description":"Evaluate a TLA+ expression of a spec with the cfg's constants. Without `state`: a constant expression's value. With `state`: a state expression's value in that state (e.g. an invariant), or for an action (Next, Send(\"a\")) the successors of the state, each with its action, params and changed variables. Pass `whyNot: true` to report the failing guard conjuncts when an action is not enabled.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"expr":{"type":"string","description":"a TLA+ expression"},"state":{"type":"string","description":"a predicate (x = 1 /\\ y = <<>>) or a JSON object of variable values, e.g. a trace step"},"whyNot":{"type":"boolean","description":"when an action has no successors, report failing guard conjuncts with file, line, expression and value"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS (e.g. {\"N\":3})"}},"required":["spec","expr"]}},
    \\{"name":"tlz_simulate","description":"Random or coverage-guided simulation of a TLA+/.tlz spec: follow behaviours and check invariants and deadlock on them. Pass guided: true for coverage-guided corpus exploration on deep state spaces. Finding no error proves nothing; PROPERTIES are not checked.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"config":{"type":"string"},"profile":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS"},"num":{"type":"integer","description":"behaviours (default 1000)"},"depth":{"type":"integer","description":"steps per behaviour (default 100)"},"guided":{"type":"boolean","description":"enable coverage-guided simulation with bounded corpus queue"},"workers":{"type":"integer"},"seed":{"type":"integer"},"noDeadlock":{"type":"boolean","description":"do not check for deadlock"},"timeout":{"type":"number","description":"seconds (default 120)"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '2G', '50%')"}},"required":["spec"]}},
    \\{"name":"tlz_mbt","description":"Active Model-Based Testing against a real service via NDJSON subprocess (`cmd`) or HTTP endpoint (`http`). Live dual-checks every step against LAWS (invariants + always_step) and the spec model via O(1) direct binding, with optional coverage-guided scheduling (`guided: true`), strict coverage gates (`requireAllActions`, `requireAllFields`, `requireWitnesses`), causal shrinking (`shrink: true`), and deterministic replay (`replay`).","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tlz or .tla spec"},"cmd":{"type":"string","description":"shell command for NDJSON stdin/stdout harness"},"http":{"type":"string","description":"HTTP POST URL for JSON harness endpoint"},"runs":{"type":"integer","description":"number of test episodes (default 100)"},"depth":{"type":"integer","description":"max steps per episode (default 50)"},"seed":{"type":"integer","description":"PRNG seed (default 1)"},"guided":{"type":"boolean","description":"enable coverage-guided and witness-directed action scheduler"},"shrink":{"type":"boolean","description":"run causal-aware trace shrinker with flake detection on failure"},"replay":{"type":"string","description":"path to a saved .jsonl reproducer to replay deterministically"},"noRepro":{"type":"boolean","description":"do not save .tlz-repro/<kind>_<seed>.jsonl on failure"},"requireLock":{"type":"boolean","description":"require valid .tlz.lock (exit 14 if missing or tampered)"},"requireAllActions":{"type":"boolean","description":"fail (exit 15) if any spec action was never accepted"},"requireAllFields":{"type":"boolean","description":"fail (exit 15) if any observable field was never returned"},"requireWitnesses":{"type":"boolean","description":"fail (exit 15) if any .tlz witness was never reached"},"timeout":{"type":"number","description":"seconds before stopping (default 120)"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '2G', '50%')"},"config":{"type":"string"},"profile":{"type":"string"},"constants":{"type":"object"}},"required":["spec"]}},
    \\{"name":"tlz_conform","description":"Check that a recorded run of the real system (JSON Lines, one observation per line: {\"action\":..., \"params\":..., \"state\":{...}}) is a behaviour of the spec. Supports coverage gates (`requireAllActions`, `requireAllFields`, `requireWitnesses`) and returns a `coverage` summary.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"trace":{"type":"string","description":"path of the JSON Lines log"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS"},"hidden":{"type":"integer","description":"unlogged steps allowed before each observation"},"stutter":{"type":"boolean"},"behavior":{"type":"boolean","description":"include one full-state matching behaviour"},"limit":{"type":"integer","description":"stop when more than N candidate states match (default 100000)"},"noConstraints":{"type":"boolean","description":"ignore CONSTRAINT and ACTION_CONSTRAINT"},"requireAllActions":{"type":"boolean","description":"fail (exit 15) if any spec action was not observed"},"requireAllFields":{"type":"boolean","description":"fail (exit 15) if any observable field was not logged"},"requireWitnesses":{"type":"boolean","description":"fail (exit 15) if any .tlz witness was not reached"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '2G', '50%')"}},"required":["spec","trace"]}},
    \\{"name":"tlz_testgen","description":"Generate a minimal suite of test traces covering reachable spec actions or branches, exporting JSON Lines (compatible with tlz conform) or Apalache ITF JSON.","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tla or .tlz file"},"config":{"type":"string"},"profile":{"type":"string"},"constants":{"type":"object"},"coverageTarget":{"type":"string","enum":["actions","branches"],"description":"coverage objective (default: actions)"},"maxTraces":{"type":"integer","description":"maximum number of traces to export (default: 20)"},"maxDepth":{"type":"integer","description":"maximum BFS/walk depth (default: 30)"},"maxStates":{"type":"integer","description":"maximum states explored during BFS (default: 200000)"},"seed":{"type":"integer","description":"PRNG seed (default: 1)"},"format":{"type":"string","enum":["jsonl","itf"],"description":"output trace format (default: jsonl)"},"outDir":{"type":"string","description":"directory to write trace_001.jsonl / .itf.json files"},"timeout":{"type":"number","description":"seconds before stopping (default 120)"},"maxMem":{"type":"string","description":"RSS memory ceiling (e.g. '2G', '50%')"}},"required":["spec"]}},
    \\{"name":"tlz_inspect","description":"Inspect a TLA+ spec and its optional cfg: returns module name, extends, constants, variables, definitions (with arity and line), assumptions, instances, and cfg directives.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS"}},"required":["spec"]}},
    \\{"name":"tlz_lint","description":"Run static analysis on a .tlz or TLA+ (.tla) spec without running BFS: validates syntax, finite bounds, lowering, and name resolution, and detects unprimed updates (TLA+), missing variable assignments (TLA+), unused variables/constants/definitions, and shadowed names.","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tlz or .tla file"},"config":{"type":"string"},"profile":{"type":"string","description":"named `check NAME:` profile in a .tlz file"},"constants":{"type":"object","description":"override cfg CONSTANTS"}},"required":["spec"]}}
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

/// The tlz command line for a tool call, or an error message.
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
    const spec = str(args, "spec") orelse return error.MissingSpec;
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
        if (flag(args, "noDeadlock")) try v.append(a, "-deadlock");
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
        try v.appendSlice(a, &.{ "lock-status", "-json" });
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
        if (flag(args, "noDeadlock")) try v.append(a, "-deadlock");
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "-maxmem", m });
    } else if (std.mem.eql(u8, tool, "tlz_mbt")) {
        try v.appendSlice(a, &.{ "mbt", "-json" });
        if (str(args, "cmd")) |c| try v.appendSlice(a, &.{ "--cmd", c });
        if (str(args, "http")) |h| try v.appendSlice(a, &.{ "--http", h });
        if (int(args, "runs")) |n| try v.appendSlice(a, &.{ "--runs", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "depth")) |n| try v.appendSlice(a, &.{ "--depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "--seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "guided")) try v.append(a, "--guided");
        if (flag(args, "shrink")) try v.append(a, "--shrink");
        if (str(args, "replay")) |rp| try v.appendSlice(a, &.{ "--replay", rp });
        if (flag(args, "noRepro")) try v.append(a, "--no-repro");
        if (flag(args, "requireLock")) try v.append(a, "--require-lock");
        if (flag(args, "requireAllActions")) try v.append(a, "--require-all-actions");
        if (flag(args, "requireAllFields")) try v.append(a, "--require-all-fields");
        if (flag(args, "requireWitnesses")) try v.append(a, "--require-witnesses");
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "-maxmem", m });
        try v.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
    } else if (std.mem.eql(u8, tool, "tlz_conform")) {
        try v.appendSlice(a, &.{ "conform", "-json", "-trace", str(args, "trace") orelse return error.MissingTrace });
        if (int(args, "hidden")) |n| try v.appendSlice(a, &.{ "-hidden", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "stutter")) try v.append(a, "-stutter");
        if (flag(args, "behavior")) try v.append(a, "-behavior");
        if (int(args, "limit")) |n| try v.appendSlice(a, &.{ "-limit", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "noConstraints")) try v.append(a, "-noconstraints");
        if (flag(args, "requireAllActions")) try v.append(a, "--require-all-actions");
        if (flag(args, "requireAllFields")) try v.append(a, "--require-all-fields");
        if (flag(args, "requireWitnesses")) try v.append(a, "--require-witnesses");
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "-maxmem", m });
    } else if (std.mem.eql(u8, tool, "tlz_testgen")) {
        try v.appendSlice(a, &.{ "testgen", "-json" });
        if (str(args, "coverageTarget")) |ct| try v.appendSlice(a, &.{ "-coverage-target", ct });
        if (int(args, "maxTraces")) |n| try v.appendSlice(a, &.{ "-maxtraces", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "maxDepth")) |n| try v.appendSlice(a, &.{ "-maxdepth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "maxStates")) |n| try v.appendSlice(a, &.{ "-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (str(args, "format")) |fm| try v.appendSlice(a, &.{ "-format", fm });
        if (str(args, "outDir")) |od| try v.appendSlice(a, &.{ "-out", od });
        if (str(args, "maxMem")) |m| try v.appendSlice(a, &.{ "-maxmem", m });
        try v.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
    } else if (std.mem.eql(u8, tool, "tlz_inspect")) {
        try v.appendSlice(a, &.{ "inspect", "-json" });
    } else if (std.mem.eql(u8, tool, "tlz_lint")) {
        try v.appendSlice(a, &.{ "lint", "-json" });
    } else return error.UnknownTool;
    if (str(args, "config")) |c| try v.appendSlice(a, &.{ "-config", c });
    if (str(args, "profile")) |pf| try v.appendSlice(a, &.{ "-profile", pf });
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
        error.MissingTrace => "missing argument: trace",
        error.MissingExpr => "missing argument: expr",
        error.UnknownTool => "unknown tool",
        else => @errorName(e),
    }, true);
    const r = std.process.run(a, io, .{ .argv = argv, .stdout_limit = .limited(64 << 20), .stderr_limit = .limited(1 << 20) }) catch |e|
        return toolResult(a, try std.fmt.allocPrint(a, "cannot run tlz: {s}", .{@errorName(e)}), true);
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
    var out = std.Io.File.stdout().writer(io, &outbuf);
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
            try res.writer.print(",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"tlz\",\"version\":\"{s}\"}},\"instructions\":\"tlz model checks TLA+ specs. Start with tlz_inspect / tlz_lint, then tlz_check (supports constants overrides and reduce), tlz_eval (with whyNot for disabled actions), tlz_simulate for random behaviours, and tlz_conform to verify recorded JSONL logs. Results are schema-{d} JSON objects.\"}}", .{ rt.version, rt.schema });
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
