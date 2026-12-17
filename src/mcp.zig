//! `tlz mcp`: a Model Context Protocol server on stdin/stdout (JSON-RPC 2.0,
//! one message per line). Each tool runs this same binary with `-json` and
//! returns its result object, so the tools cannot drift from the command line.

const std = @import("std");
const rt = @import("rt.zig");

const protocol_version = "2025-06-18";

const tools_json =
    \\[
    \\{"name":"tlz_check","description":"Model check a TLA+ spec (every reachable state) with tlz. Returns tlz's JSON result: status ok | invariant | invariant-init | deadlock | liveness | error | incomplete | setup-error; a counterexample `trace` (each step: action, changed, state as JSON, stateText as TLA+); setup errors with file, line, col and hint. Bounded by `timeout` (default 120 s).","inputSchema":{"type":"object","properties":{"spec":{"type":"string","description":"path of the .tla file"},"config":{"type":"string","description":"path of the .cfg file (default: the spec's name with .cfg)"},"constants":{"type":"object","description":"override cfg CONSTANTS without editing files (e.g. {\"Guard\":\"FALSE\",\"N\":3,\"Procs\":\"{p1,p2}\",\"Op\":\"<- MyOp\"})"},"timeout":{"type":"number","description":"seconds before stopping with status incomplete (default 120)"},"maxStates":{"type":"integer","description":"stop after about this many distinct states"},"maxDepth":{"type":"integer","description":"do not expand states deeper than this"},"mode":{"type":"string","enum":["auto","interp","compiled"],"description":"auto (default): interpreter first, compiled when the state space is big"},"workers":{"type":"integer"},"budget":{"type":"number","description":"interpreter seconds before compiling in auto mode (default 2)"},"seed":{"type":"integer","description":"PRNG seed for RandomElement"},"autoSymmetry":{"type":"boolean","description":"auto-detect symmetric model-value CONSTANT sets (sound for safety/deadlock)"},"autoCanonicalize":{"type":"boolean","description":"collapse provably dead variables under mode guards (sound for safety/deadlock)"},"por":{"type":"boolean","description":"enable sound Partial Order Reduction via Sleep-Set / Ample-Set (safety/deadlock)"},"deterministic":{"type":"boolean","description":"match 1-worker violation tie-breaking across workers"},"coverage":{"type":"boolean","description":"report states per action and actions never enabled (interpreter)"},"noDeadlock":{"type":"boolean","description":"do not check for deadlock"}},"required":["spec"]}},
    \\{"name":"tlz_eval","description":"Evaluate a TLA+ expression of a spec with the cfg's constants. Without `state`: a constant expression's value. With `state`: a state expression's value in that state (e.g. an invariant), or for an action (Next, Send(\"a\")) the successors of the state, each with its action, params and changed variables. Pass `whyNot: true` to report the failing guard conjuncts when an action is not enabled.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"expr":{"type":"string","description":"a TLA+ expression"},"state":{"type":"string","description":"a predicate (x = 1 /\\ y = <<>>) or a JSON object of variable values, e.g. a trace step"},"whyNot":{"type":"boolean","description":"when an action has no successors, report failing guard conjuncts with file, line, expression and value"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS (e.g. {\"N\":3})"}},"required":["spec","expr"]}},
    \\{"name":"tlz_simulate","description":"Random simulation of a TLA+ spec: follow random behaviours and check invariants and deadlock on them. Finds bugs in huge state spaces fast; finding none proves nothing. PROPERTIES are not checked.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS"},"num":{"type":"integer","description":"behaviours (default 1000)"},"depth":{"type":"integer","description":"steps per behaviour (default 100)"},"workers":{"type":"integer"},"seed":{"type":"integer"},"noDeadlock":{"type":"boolean","description":"do not check for deadlock"},"timeout":{"type":"number","description":"seconds (default 120)"}},"required":["spec"]}},
    \\{"name":"tlz_conform","description":"Check that a recorded run of the real system (JSON Lines, one observation per line: {\"action\":..., \"params\":..., \"state\":{...}}) is a behaviour of the spec. A tlz_check trace converted to that form conforms.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"trace":{"type":"string","description":"path of the JSON Lines log"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS"},"hidden":{"type":"integer","description":"unlogged steps allowed before each observation"},"stutter":{"type":"boolean"},"behavior":{"type":"boolean","description":"include one full-state matching behaviour"},"limit":{"type":"integer","description":"stop when more than N candidate states match (default 100000)"},"noConstraints":{"type":"boolean","description":"ignore CONSTRAINT and ACTION_CONSTRAINT"}},"required":["spec","trace"]}},
    \\{"name":"tlz_inspect","description":"Inspect a TLA+ spec and its optional cfg: returns module name, extends, constants, variables, definitions (with arity and line), assumptions, instances, and cfg directives.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS"}},"required":["spec"]}},
    \\{"name":"tlz_lint","description":"Run static analysis on a TLA+ spec and its optional cfg without running BFS: detects unprimed updates (x = x + 1), missing variable assignments in Next branches, unused variables/constants/definitions, and shadowed variable/constant names.","inputSchema":{"type":"object","properties":{"spec":{"type":"string"},"config":{"type":"string"},"constants":{"type":"object","description":"override cfg CONSTANTS"}},"required":["spec"]}}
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
    const spec = str(args, "spec") orelse return error.MissingSpec;
    if (std.mem.eql(u8, tool, "tlz_check")) {
        try v.append(a, "-json");
        const mode = str(args, "mode") orelse "auto";
        if (std.mem.eql(u8, mode, "interp")) try v.append(a, "-interp") else if (std.mem.eql(u8, mode, "compiled")) try v.append(a, "-compiled");
        try v.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
        if (int(args, "maxStates")) |n| try v.appendSlice(a, &.{ "-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "maxDepth")) |n| try v.appendSlice(a, &.{ "-maxdepth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "-workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (num(args, "budget")) |b| try v.appendSlice(a, &.{ "-budget", try std.fmt.allocPrint(a, "{d}", .{b}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "autoSymmetry")) try v.append(a, "-auto-symmetry");
        if (flag(args, "autoCanonicalize")) try v.append(a, "-auto-canonicalize");
        if (flag(args, "por")) try v.append(a, "-por");
        if (flag(args, "deterministic")) try v.append(a, "-deterministic");
        if (flag(args, "coverage")) try v.append(a, "-coverage");
        if (flag(args, "noDeadlock")) try v.append(a, "-deadlock");
    } else if (std.mem.eql(u8, tool, "tlz_eval")) {
        try v.appendSlice(a, &.{ "eval", "-json" });
        if (str(args, "state")) |s| try v.appendSlice(a, &.{ "-state", s });
        if (flag(args, "whyNot")) try v.append(a, "--why-not");
    } else if (std.mem.eql(u8, tool, "tlz_simulate")) {
        try v.appendSlice(a, &.{ "-json", "-simulate", try std.fmt.allocPrint(a, "num={d}", .{int(args, "num") orelse 1000}) });
        try v.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d}", .{num(args, "timeout") orelse 120}) });
        if (int(args, "depth")) |n| try v.appendSlice(a, &.{ "-depth", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "workers")) |n| try v.appendSlice(a, &.{ "-workers", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (int(args, "seed")) |n| try v.appendSlice(a, &.{ "-seed", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "noDeadlock")) try v.append(a, "-deadlock");
    } else if (std.mem.eql(u8, tool, "tlz_conform")) {
        try v.appendSlice(a, &.{ "conform", "-json", "-trace", str(args, "trace") orelse return error.MissingTrace });
        if (int(args, "hidden")) |n| try v.appendSlice(a, &.{ "-hidden", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "stutter")) try v.append(a, "-stutter");
        if (flag(args, "behavior")) try v.append(a, "-behavior");
        if (int(args, "limit")) |n| try v.appendSlice(a, &.{ "-limit", try std.fmt.allocPrint(a, "{d}", .{n}) });
        if (flag(args, "noConstraints")) try v.append(a, "-noconstraints");
    } else if (std.mem.eql(u8, tool, "tlz_inspect")) {
        try v.appendSlice(a, &.{ "inspect", "-json" });
    } else if (std.mem.eql(u8, tool, "tlz_lint")) {
        try v.appendSlice(a, &.{ "lint", "-json" });
    } else return error.UnknownTool;
    if (str(args, "config")) |c| try v.appendSlice(a, &.{ "-config", c });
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

fn callTool(a: std.mem.Allocator, io: std.Io, self: []const u8, name: []const u8, args: std.json.ObjectMap) ![]const u8 {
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
    var last: []const u8 = "";
    var it = std.mem.splitScalar(u8, r.stdout, '\n');
    while (it.next()) |line| if (std.mem.trim(u8, line, " \r").len > 0) {
        last = line;
    };
    if (last.len == 0) return toolResult(a, try std.fmt.allocPrint(a, "tlz printed no result; stderr: {s}", .{r.stderr[0..@min(r.stderr.len, 2000)]}), true);
    return toolResult(a, last, null);
}

pub fn run(io: std.Io) !u8 {
    const gpa = std.heap.page_allocator;
    const self = try std.process.executablePathAlloc(io, gpa);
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
            try res.writer.print(",\"capabilities\":{{\"tools\":{{}}}},\"serverInfo\":{{\"name\":\"tlz\",\"version\":\"{s}\"}},\"instructions\":\"tlz model checks TLA+ specs. Start with tlz_inspect / tlz_lint, then tlz_check (supports constants overrides and autoSymmetry), tlz_eval (with whyNot for disabled actions), tlz_simulate for random behaviours, and tlz_conform to verify recorded JSONL logs. Results are schema-{d} JSON objects.\"}}", .{ rt.version, rt.schema });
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
            const res = try callTool(a, io, self, name, args);
            try writeResponse(w, id, res);
        } else {
            try writeError(w, id, -32601, "method not found");
        }
    }
}
