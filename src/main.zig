const std = @import("std");
const builtin = @import("builtin");
const ast = @import("ast.zig");
const parser = @import("parser.zig");
const cfgp = @import("cfg.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const check = @import("check.zig");
const compile = @import("compile.zig");
const Sym = @import("symmetry.zig");
const L = @import("liveness.zig");
const modules = @import("modules.zig");
const rt = @import("rt.zig");
const conform = @import("conform.zig");
const hint = @import("hint.zig");
const evalcmd = @import("evalcmd.zig");
const sim = @import("sim.zig");
const mcp = @import("mcp.zig");

const usage =
    \\tlz: explicit-state model checker for a TLA+ subset (TLC-compatible command line)
    \\
    \\Usage: tlz [check] [options] SPEC[.tla]
    \\
    \\  -config FILE        configuration file (default: SPEC.cfg)
    \\  -workers N|auto     search with N threads (default: one per core)
    \\  -deadlock           do not check for deadlock (overrides the cfg)
    \\  -json               print one JSON result object (the last line of stdout) instead of
    \\                      TLC-style text; every check ends with one, errors included
    \\  -json=stream        -json plus -progress: NDJSON progress events, then the result
    \\  -progress           report progress at most once a second (stderr; stdout NDJSON with -json)
    \\  -maxstates N        stop after about N distinct states   (status "incomplete", exit 98)
    \\  -maxdepth N         do not expand states deeper than N    (status "incomplete", exit 98)
    \\  -timeout SECS       stop after SECS seconds, compiling included (status "incomplete", exit 98)
    \\  -simulate [num=N]   random simulation: N behaviors (default 1000) from random initial states
    \\  -depth N            simulation: steps per behavior (default 100)
    \\  -seed N             simulation and RandomElement: the seed (the same seed repeats the run)
    \\  -budget SECS        how long the interpreter may try before the spec is compiled
    \\                      (default 2; with -interp: give up with exit 99 after SECS)
    \\  -interp             interpreter only         -compiled   compiled only
    \\  -v                  say which path was taken (stderr), also with -json
    \\  -coverage [N]       per action (the disjuncts of Next, named by the operator they call):
    \\                      distinct new states found and successors generated, and a warning for
    \\                      actions that never fired; also in -json. N is ignored. Interpreter only.
    \\  -fp N, -metadir DIR, -aril N, -lncheck M, -store S
    \\                      accepted and ignored
    \\  -version            print the version
    \\
    \\Without -interp / -compiled, `tlz` (alias `tlz check`) is a hybrid: it emits Zig for the
    \\spec and looks for a binary built from that code in $TLZ_CACHE (default ~/.cache/tlz);
    \\if there is one it runs it, otherwise it runs the interpreter for -budget seconds and,
    \\only when that is not enough, builds the binary with `zig build-exe` and runs it.
    \\Specs the compiler does not support (see the README) use the interpreter without budget.
    \\
    \\Other modes:
    \\  tlz conform [options] -trace FILE SPEC   check a JSON Lines log against the spec
    \\                                 (see `tlz conform -help`)
    \\  tlz mcp                        a Model Context Protocol server (stdio) with the tools
    \\                                 tlz_check, tlz_eval, tlz_simulate and tlz_conform
    \\  tlz eval [options] SPEC 'EXPR' evaluate an expression, an invariant in a state, or an
    \\                                 action's successors (see `tlz eval -help`)
    \\  tlz --parse Spec.tla...        parse only
    \\  tlz --emit-zig DIR [-config FILE.cfg] Spec.tla
    \\                                 write DIR/spec.zig, rt.zig, graph.zig, consts.bin (a compiled checker)
    \\  tlz --stats ...                per-level statistics (stderr)
    \\
    \\cfg: SPECIFICATION/INIT/NEXT, CONSTANT(S), INVARIANT(S), PROPERTY, CHECK_DEADLOCK, CONSTRAINT(S),
    \\ACTION_CONSTRAINT(S) (TLC semantics: a successor outside the model is counted as generated and
    \\checked against the invariants, but not stored, so never expanded; also supported with PROPERTY).
    \\ASSUME statements are evaluated once the constants are bound. TLC module: :> @@ Print PrintT
    \\Assert ToString TLCGet("level") Permutations SortSeq (interpreter; the compiler refuses them).
    \\
    \\Exit codes: 0 success, 10 assumption false or not evaluable, 11 deadlock, 12 safety (invariant),
    \\13 liveness, 150 parse/semantic error, 151 config error, 255 evaluation error,
    \\98 incomplete (-maxstates/-maxdepth/-timeout), 99 over the -budget (-interp only).
    \\Agents: see AGENTS.md for the JSON format and a check-fix loop.
    \\
;

const conform_usage =
    \\tlz conform: check that a recorded run of the real system is a behaviour of the spec
    \\
    \\Usage: tlz conform [options] -trace TRACE SPEC[.tla]
    \\
    \\  -trace FILE      the recorded run: JSON Lines (one observation per line) or one JSON array
    \\  -config FILE     configuration file (default: SPEC.cfg), read as for model checking
    \\  -hidden N        up to N unlogged steps may happen before each observation (default 0)
    \\  -stutter         an observation without an "action" may also be a snapshot of an unchanged state
    \\  -behavior        print one full-state behaviour of the spec that matches the trace
    \\  -limit N         stop when more than N spec states are consistent with the trace (default 100000)
    \\  -noconstraints   ignore CONSTRAINT and ACTION_CONSTRAINT bounds of the configuration
    \\  -json            print a single JSON result object
    \\
    \\An observation is a JSON object; every key is optional and other keys are ignored:
    \\  {"action": "Handle", "params": [1], "state": {"charges": 1, "queue": ["a", "b"]}}
    \\  action   name of the spec action that happened (omit it: any action)
    \\  params   the action's arguments, as an array or as an object by parameter name
    \\  state    values of some or all spec variables after the step; variables left out are unconstrained
    \\The first observation describes the initial state; if it names an action, the initial state is
    \\taken as unlogged. JSON is matched against the spec's value: an array is a sequence or a set, an
    \\object a record or a function, a string a string or a model value. {"k": 1, "...": 0} matches a
    \\record or function with at least the key k.
    \\
    \\Exit status: 0 the trace conforms, 20 it does not, 21 the trace is unreadable or malformed,
    \\22 too many candidate states (no verdict), 12 the recorded behaviour violates an invariant of the
    \\configuration, 10 assumption, 150 parse error, 151 config error, 255 evaluation error.
    \\
;

const eval_usage =
    \\tlz eval: evaluate an expression of a spec, with the cfg's constants
    \\
    \\Usage: tlz eval [options] SPEC[.tla] 'EXPR'
    \\
    \\  -config FILE     configuration file (default: SPEC.cfg; optional when the spec has no CONSTANTS)
    \\  -state STATE     evaluate in this state: a predicate (x = 1 /\\ y = <<>>) or a JSON object
    \\                   of variable values (paste a trace step, or its "stateText")
    \\  -json            print one JSON object
    \\
    \\A constant expression prints its value. With -state, a state expression (an invariant, say)
    \\prints its value in that state, and an action (Next, or Send("a")) lists the successors of
    \\that state, each with the action that made it and the variables it changed.
    \\
    \\  tlz eval Spec.tla 'Cardinality(Nodes)'
    \\  tlz eval Spec.tla 'TypeOK' -state 'x = 3 /\\ q = <<>>'
    \\  tlz eval -json Spec.tla 'Next' -state '{"x": 3, "q": []}'
    \\
    \\Exit status: 0 evaluated, 255 evaluation error, 150/151 spec/config error.
    \\
;

const Mode = enum { auto, interp, compiled };

const Opts = struct {
    workers: usize,
    cfg_path: ?[]const u8 = null,
    spec: ?[]const u8 = null,
    parse_only: bool = false,
    stats: bool = false,
    emit_dir: ?[]const u8 = null,
    budget: ?f64 = null,
    json: bool = false,
    no_deadlock: bool = false,
    mode: Mode = .auto,
    verbose: bool = false,
    coverage: bool = false,
    conform: bool = false,
    trace: ?[]const u8 = null,
    hidden: u32 = 0,
    stutter: bool = false,
    behavior: bool = false,
    limit: usize = 100000,
    noconstraints: bool = false,
    /// search bounds (outcome "incomplete", exit 98)
    max_states: ?u64 = null,
    max_depth: ?u64 = null,
    timeout: ?f64 = null,
    /// absolute end of -timeout (awake clock, ns), set once the options are read
    deadline_ns: ?i96 = null,
    /// progress reports while searching (NDJSON lines with -json)
    progress: bool = false,
    /// tlz eval: the expression and the -state predicate
    eval_mode: bool = false,
    eval_expr: ?[]const u8 = null,
    eval_state: ?[]const u8 = null,
    /// -simulate [num=N]: random behaviours instead of every state
    simulate: bool = false,
    sim_num: u64 = 1000,
    sim_depth: u64 = 100,
    seed: ?u64 = null,
};

/// Prints a progress report at most once a second: an NDJSON line on stdout
/// with -json, a TLC-style line on stderr otherwise.
const ProgressPrinter = struct {
    io: std.Io,
    json: bool,
    t0: std.Io.Timestamp,
    last_s: f64 = 0,

    fn hook(pp: *ProgressPrinter) check.Progress {
        return .{ .ctx = pp, .f = report };
    }

    fn report(ctx: *anyopaque, st: check.Stats) void {
        const pp: *ProgressPrinter = @ptrCast(@alignCast(ctx));
        const t = secsSince(pp.io, pp.t0);
        if (t - pp.last_s < 1.0) return;
        pp.last_s = t;
        var buf: [512]u8 = undefined;
        if (pp.json) {
            var fw = std.Io.File.stdout().writer(pp.io, &buf);
            fw.interface.print("{{\"event\":\"progress\",\"depth\":{d},\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"elapsed\":{d:.3}}}\n", .{ st.depth, st.generated, st.distinct, st.queue, t }) catch return;
            fw.interface.flush() catch return;
        } else std.debug.print("Progress({d}) at {d:.1} s: {d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ st.depth, t, st.generated, st.distinct, st.queue });
    }
};

/// Where a setup problem is, and what may fix it.
const Loc = struct {
    file: ?[]const u8 = null,
    line: u32 = 0,
    col: u32 = 0,
    hint: ?[]const u8 = null,
};

/// The fields every JSON result ends with: the tool version and the schema version.
fn jsonTail(w: *std.Io.Writer) !void {
    try w.print(",\"version\":\"{s}\",\"schema\":{d}", .{ rt.version, rt.schema });
}

/// Reports a problem that stops the run before (or instead of) a search.
const Rep = struct {
    a: std.mem.Allocator,
    io: std.Io,
    json: bool,

    /// kind: "parse", "config", "semantic" (as everystate's setup-error) or
    /// "unsupported" (valid TLA+ that tlz does not handle yet).
    fn fail(r: Rep, kind: []const u8, code: u8, comptime fmt: []const u8, args: anytype) u8 {
        return r.failAt(kind, code, .{}, fmt, args);
    }

    fn failAt(r: Rep, kind: []const u8, code: u8, loc: Loc, comptime fmt: []const u8, args: anytype) u8 {
        const msg = std.fmt.allocPrint(r.a, fmt, args) catch "out of memory";
        if (r.json) {
            var buf: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writer(r.io, &buf);
            const w = &fw.interface;
            r.setupJson(w, kind, msg, loc) catch {};
            w.flush() catch {};
        } else {
            std.debug.print("Error: {s}\n", .{msg});
            if (loc.hint) |h| std.debug.print("Hint: {s}\n", .{h});
        }
        return code;
    }

    fn setupJson(_: Rep, w: *std.Io.Writer, kind: []const u8, msg: []const u8, loc: Loc) !void {
        try w.writeAll("{\"status\":\"setup-error\",\"kind\":");
        try rt.jsonStr(w, kind);
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, msg);
        if (loc.file) |f| {
            try w.writeAll(",\"file\":");
            try rt.jsonStr(w, f);
        }
        if (loc.line > 0) try w.print(",\"line\":{d}", .{loc.line});
        if (loc.col > 0) try w.print(",\"col\":{d}", .{loc.col});
        if (loc.hint) |h| {
            try w.writeAll(",\"hint\":");
            try rt.jsonStr(w, h);
        }
        try jsonTail(w);
        try w.writeAll("}\n");
    }

    /// An ASSUME that is false (status "assumption") or cannot be evaluated
    /// (status "error"): TLC's exit code 10 either way.
    fn assume(r: Rep, status: []const u8, msg: []const u8, loc: Loc) u8 {
        if (r.json) {
            var buf: [2048]u8 = undefined;
            var fw = std.Io.File.stdout().writer(r.io, &buf);
            const w = &fw.interface;
            w.print("{{\"status\":\"{s}\",\"message\":", .{status}) catch return 10;
            rt.jsonStr(w, msg) catch return 10;
            w.writeAll(",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0") catch return 10;
            if (loc.file) |f| {
                w.writeAll(",\"file\":") catch return 10;
                rt.jsonStr(w, f) catch return 10;
                w.print(",\"line\":{d},\"col\":{d}", .{ loc.line, loc.col }) catch return 10;
            }
            jsonTail(w) catch return 10;
            w.writeAll("}\n") catch return 10;
            w.flush() catch return 10;
        } else std.debug.print("Error: {s}\n", .{msg});
        return 10;
    }
};

/// Line and column (1-based) of the first whole-word occurrence of `word` in
/// `src` at or after line `from` (skips \* comments).
fn findWord(src: []const u8, word: []const u8, from: u32) ?struct { line: u32, col: u32 } {
    var line: u32 = 1;
    var col: u32 = 1;
    var i: usize = 0;
    while (i < src.len) : (i += 1) {
        const ch = src[i];
        if (ch == '\n') {
            line += 1;
            col = 1;
            continue;
        }
        if (ch == '\\' and i + 1 < src.len and src[i + 1] == '*') {
            while (i < src.len and src[i] != '\n') i += 1;
            i -%= 1;
            continue;
        }
        if (ch == '"') {
            // a string literal: no words in it
            i += 1;
            col += 1;
            while (i < src.len and src[i] != '"' and src[i] != '\n') : (i += 1) {
                if (src[i] == '\\') {
                    i += 1;
                    col += 1;
                }
                col += 1;
            }
            // the loop's i += 1 moves past the closing quote, not past a newline
            if (i < src.len and src[i] == '\n') i -= 1 else col += 1;
            continue;
        }
        if (ch == '(' and i + 1 < src.len and src[i + 1] == '*') {
            // (* block comment *): keep counting lines
            i += 2;
            while (i + 1 < src.len and !(src[i] == '*' and src[i + 1] == ')')) : (i += 1) {
                if (src[i] == '\n') {
                    line += 1;
                    col = 1;
                } else col += 1;
            }
            i += 1;
            col += 4;
            continue;
        }
        if (line >= from and std.mem.startsWith(u8, src[i..], word)) {
            const before_ok = i == 0 or !isWordChar(src[i - 1]);
            const after = i + word.len;
            const after_ok = after >= src.len or !isWordChar(src[after]);
            if (before_ok and after_ok) return .{ .line = line, .col = col };
        }
        col += 1;
    }
    return null;
}

fn isWordChar(ch: u8) bool {
    return std.ascii.isAlphanumeric(ch) or ch == '_';
}

fn parseHint(near: []const u8) ?[]const u8 {
    if (std.mem.eql(u8, near, "==")) return "a definition must start at the beginning of a line or follow a complete expression";
    return null;
}

/// The location of a name in a cfg (for "X is not defined" errors).
fn cfgLoc(a: std.mem.Allocator, csrc: []const u8, cpath: []const u8, name: []const u8, p: *const E.Program) Loc {
    var l = Loc{ .file = cpath };
    if (findWord(csrc, name, 1)) |pos| {
        l.line = pos.line;
        l.col = pos.col;
    }
    var names: std.ArrayList([]const u8) = .empty;
    for (p.m.defs) |d| names.append(a, d.name) catch break;
    l.hint = hint.didYouMean(a, name, names.items);
    return l;
}

/// The location of a resolver error in the spec.
fn specLoc(src0: []const u8, spath: []const u8, p: *const E.Program) Loc {
    const fl = fileLine(spath, p.err_line);
    const src = if (ast.fileOf(p.err_line)) |f| f.src else src0;
    var l = Loc{ .file = fl.file, .line = fl.line, .hint = p.err_hint };
    if (p.err_name.len > 0) if (findWord(src, p.err_name, fl.line)) |pos| if (pos.line == fl.line) {
        l.col = pos.col;
    };
    return l;
}

fn toValue(p: *E.Program, c: cfgp.CValue) !V.Value {
    return switch (c) {
        .int => |x| .{ .int = x },
        .boolean => |b| .{ .boolean = b },
        .str => |s| .{ .str = try p.intern.id(p.a, s) },
        .model => |s| .{ .model = try p.intern.id(p.a, s) },
        .set => |xs| blk: {
            const out = try p.a.alloc(V.Value, xs.len);
            for (xs, out) |x, *o| o.* = try toValue(p, x);
            break :blk .{ .set = V.normalize(out) };
        },
    };
}

fn identNode(a: std.mem.Allocator, name: []const u8) !*ast.Node {
    const n = try a.create(ast.Node);
    n.* = .{ .line = 0, .data = .{ .ident = .{ .name = name } } };
    return n;
}

fn flattenConj(a: std.mem.Allocator, n: *ast.Node, out: *std.ArrayList(*ast.Node)) !void {
    switch (n.data) {
        .conj => |xs| for (xs) |x| try flattenConj(a, x, out),
        .ident => |x| if (x.ref == .op and x.ref.op.params.len == 0 and isTemporalDef(x.ref.op)) {
            try flattenConj(a, x.ref.op.body, out);
        } else try out.append(a, n),
        else => try out.append(a, n),
    }
}

fn isTemporalDef(d: *ast.Def) bool {
    return isTemporalNode(d.body, 0);
}

fn isTemporalNode(n: *ast.Node, depth: usize) bool {
    if (depth > 32) return false;
    return switch (n.data) {
        .conj => |xs| for (xs) |x| {
            if (isTemporalNode(x, depth + 1)) break true;
        } else false,
        .unop => |u| u.op == .box,
        .fairness => true,
        .ident => |x| x.ref == .op and x.ref.op.params.len == 0 and isTemporalNode(x.ref.op.body, depth + 1),
        else => isFairnessPart(n),
    };
}

/// A conjunct of a SPECIFICATION that is only fairness: WF/SF, possibly under \A, LET, or IF.
fn isFairnessPart(n: *ast.Node) bool {
    return isFairnessPartDepth(n, 0);
}

fn isFairnessPartDepth(n: *ast.Node, depth: usize) bool {
    if (depth > 32) return false;
    return switch (n.data) {
        .fairness => true,
        .forall => |q| isFairnessPartDepth(q.body, depth + 1),
        .let => |l| isFairnessPartDepth(l.body, depth + 1) or for (l.defs) |d| {
            if (isFairnessPartDepth(d.body, depth + 1)) break true;
        } else false,
        .if_ => |x| isFairnessPartDepth(x.t, depth + 1) or isFairnessPartDepth(x.e, depth + 1),
        .conj => |xs| for (xs) |x| {
            if (!isFairnessPartDepth(x, depth + 1)) break false;
        } else true,
        .ident => |x| x.ref == .op and x.ref.op.params.len == 0 and isFairnessPartDepth(x.ref.op.body, depth + 1),
        else => false,
    };
}

/// Everything the interpreter and the compiler need, built from a spec and its cfg.
const Prep = struct {
    p: E.Program,
    cfg: cfgp.Config,
    spath: []const u8,
    cpath: []const u8,
    invs: []*ast.Node,
    prop_nodes: []*ast.Node,
    live: L.Live,
    check_deadlock: bool,
    /// tlz eval: the first line of the appended definitions (0: none)
    line_base: u32 = 0,
};

fn exists(io: std.Io, path: []const u8) bool {
    std.Io.Dir.cwd().access(io, path, .{}) catch return false;
    return true;
}

/// Op <- Def in a cfg: the definition Op becomes Def (Def(params) for an operator).
fn overrideDef(a: std.mem.Allocator, d: *ast.Def, def: []const u8) !void {
    if (d.params.len == 0) d.body = try identNode(a, def) else {
        const args = try a.alloc(*ast.Node, d.params.len);
        for (args, d.params) |*x, pn| x.* = try identNode(a, pn);
        const n = try a.create(ast.Node);
        n.* = .{ .line = d.line, .data = .{ .app = .{ .name = def, .args = args } } };
        d.body = n;
    }
    d.fn_binds = null;
}

/// name(params) == def(params), with the parameters of td (the definition def).
fn aliasDef(a: std.mem.Allocator, name: []const u8, td: *const ast.Def, def: []const u8) !*ast.Def {
    const d = try a.create(ast.Def);
    var body = try identNode(a, def);
    if (td.params.len > 0) {
        const args = try a.alloc(*ast.Node, td.params.len);
        for (args, td.params) |*x, pn| x.* = try identNode(a, pn);
        body = try a.create(ast.Node);
        body.* = .{ .line = 0, .data = .{ .app = .{ .name = def, .args = args } } };
    }
    d.* = .{ .name = name, .params = td.params, .body = body, .line = 0, .arity = td.arity };
    return d;
}

fn indexOfName(xs: []const []const u8, name: []const u8) ?usize {
    for (xs, 0..) |x, i| if (std.mem.eql(u8, x, name)) return i;
    return null;
}

/// The modules the spec EXTENDS and INSTANCEs (files next to it), merged into
/// it; see modules.zig. 0, or the exit code of the reported failure.
fn loadModules(a: std.mem.Allocator, io: std.Io, rep: Rep, spath: []const u8, m: *ast.Module, files: *std.ArrayList(ast.SrcFile)) !u8 {
    var l = modules.Loader{ .a = a, .io = io, .dir = std.fs.path.dirname(spath), .files = files };
    l.flatten(m) catch |e| switch (e) {
        error.ParseFailed => {
            const path = l.parse_path;
            const diag = l.parse_diag;
            return rep.failAt("parse", 150, .{ .file = path, .line = diag.line, .col = diag.col, .hint = parseHint(diag.near) }, "{s}:{d}:{d}: {s} (near '{s}')", .{ path, diag.line, diag.col, diag.msg, diag.near });
        },
        error.Failed => {
            const f = l.failure;
            return rep.failAt(f.kind, 150, .{ .file = f.file, .line = f.line, .col = f.col, .hint = f.hint }, "{s}:{d}: {s}", .{ f.file, f.line, f.msg });
        },
        else => |x| return x,
    };
    return 0;
}

/// The file a line of the spec is in, and the line in it.
fn fileLine(spath: []const u8, line: u32) struct { file: []const u8, line: u32 } {
    if (ast.fileOf(line)) |f| return .{ .file = f.path, .line = ast.localLine(line) };
    return .{ .file = spath, .line = line };
}

/// Parses, resolves and checks the spec and cfg. 0 when `pr` is ready, else the
/// exit code (the problem has been reported).
fn prepare(a: std.mem.Allocator, io: std.Io, o: *const Opts, rep: Rep, pr: *Prep) !u8 {
    const arg = o.spec.?;
    var base = arg;
    var spath = arg;
    if (std.mem.endsWith(u8, arg, ".tla")) {
        base = arg[0 .. arg.len - 4];
    } else {
        const t = try std.fmt.allocPrint(a, "{s}.tla", .{arg});
        if (exists(io, t) or !exists(io, arg)) spath = t;
    }
    const cpath = o.cfg_path orelse try std.fmt.allocPrint(a, "{s}.cfg", .{base});
    pr.spath = spath;
    pr.cpath = cpath;

    const src0 = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 26)) catch
        return rep.failAt("semantic", 150, .{ .file = spath, .hint = "tlz reads SPEC.tla (and SPEC.cfg next to it); check the path" }, "Cannot find source file for module {s} ({s}).", .{ std.fs.path.stem(spath), spath });
    var src = src0;
    pr.line_base = 0;
    if (o.eval_expr) |ex| {
        // tlz eval: the state and the expression become two definitions at the end of the module
        const sp = evalcmd.statePredicate(a, o.eval_state orelse "TRUE") catch
            return rep.failAt("config", 151, .{ .hint = "-state takes a predicate (x = 1 /\\ y = 2) or a JSON object of variable values" }, "-state is not a predicate or a JSON object", .{});
        var cut = src0.len;
        var k: usize = src0.len;
        while (k > 0) : (k -= 1) {
            if (std.mem.startsWith(u8, src0[k - 1 ..], "====") and (k == 1 or src0[k - 2] == '\n')) {
                cut = k - 1;
                break;
            }
        }
        const head = src0[0..cut];
        pr.line_base = @intCast(std.mem.count(u8, head, "\n") + 2);
        src = try std.fmt.allocPrint(a, "{s}\n{s} == {s}\n{s} == {s}\n{s}", .{ head, evalcmd.state_def, sp, evalcmd.expr_def, ex, src0[cut..] });
    }
    const csrc = std.Io.Dir.cwd().readFileAlloc(io, cpath, a, .limited(1 << 22)) catch if (o.eval_mode) @as([]u8, @constCast("")) else return rep.failAt("config", 151, .{ .file = cpath, .hint = "write a cfg with INIT and NEXT (or SPECIFICATION) next to the spec, or pass -config FILE" }, "TLC encountered the following error reading the configuration file {s}:\nFile not found.", .{cpath});

    var diag: parser.Diag = .{};
    const module = parser.parse(a, src, &diag) catch {
        if (pr.line_base > 0 and diag.line >= pr.line_base)
            return rep.failAt("parse", 150, .{ .file = if (diag.line == pr.line_base) "<state>" else "<expr>", .hint = "check the expression's syntax" }, "in the {s}: {s} (near '{s}')", .{ if (diag.line == pr.line_base) "-state" else "expression", diag.msg, diag.near });
        return rep.failAt("parse", 150, .{ .file = spath, .line = diag.line, .col = diag.col, .hint = parseHint(diag.near) }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, diag.line, diag.col, diag.msg, diag.near });
    };
    var module_m = module;
    {
        var files: std.ArrayList(ast.SrcFile) = .empty;
        try files.append(a, .{ .path = spath, .module = module.name, .src = src });
        const code = try loadModules(a, io, rep, spath, &module_m, &files);
        ast.files = files.items;
        if (code != 0) return code;
    }
    var cdiag: cfgp.Diag = .{};
    const cfg = cfgp.parse(a, csrc, &cdiag) catch {
        const unsup = std.mem.indexOf(u8, cdiag.msg, "not supported") != null;
        return rep.failAt(if (unsup) "unsupported" else "config", 151, .{ .file = cpath, .line = cdiag.line, .col = cdiag.col }, "{s}: {s}", .{ cpath, cdiag.msg });
    };
    pr.cfg = cfg;
    pr.check_deadlock = cfg.check_deadlock and !o.no_deadlock;

    // CONSTANT N <- Def: N is the definition Def
    for (cfg.substs.items) |sb| {
        const loc: Loc = .{ .file = cpath, .line = sb.line, .col = sb.col };
        if (module_m.findDef(sb.def) == null) return rep.failAt("config", 151, .{ .file = cpath, .line = sb.line, .col = sb.col, .hint = blk: {
            var names: std.ArrayList([]const u8) = .empty;
            for (module_m.defs) |d| try names.append(a, d.name);
            break :blk hint.didYouMean(a, sb.def, names.items);
        } }, "{s}: {s} <- {s}: {s} is not defined in the specification", .{ cpath, sb.name, sb.def, sb.def });
        // N <- [M] Def: the definition N of module M, which tlz has merged into
        // the spec (EXTENDS: N from M's file) or copied (N2 == INSTANCE M: N2!N)
        if (sb.module) |mn| if (!std.mem.eql(u8, mn, module_m.name)) {
            const suffix = try std.fmt.allocPrint(a, "!{s}", .{sb.name});
            var hit = false;
            for (module_m.defs) |d| {
                const from_m = std.mem.eql(u8, d.name, sb.name) and if (ast.fileOf(d.line)) |f| std.mem.eql(u8, f.module, mn) else false;
                if (!from_m and !std.mem.endsWith(u8, d.name, suffix)) continue;
                try overrideDef(a, d, sb.def);
                hit = true;
            }
            if (hit) continue;
        };
        if (indexOfName(module_m.constants, sb.name)) |ci| {
            var cs: std.ArrayList([]const u8) = .empty;
            try cs.appendSlice(a, module_m.constants[0..ci]);
            try cs.appendSlice(a, module_m.constants[ci + 1 ..]);
            module_m.constants = try cs.toOwnedSlice(a);
            // CONSTANT Op(_, _) <- Def: Op(a, b) is Def(a, b)
            const d = try aliasDef(a, sb.name, module_m.findDef(sb.def).?, sb.def);
            var ds: std.ArrayList(*ast.Def) = .empty;
            try ds.appendSlice(a, module_m.defs);
            try ds.append(a, d);
            module_m.defs = try ds.toOwnedSlice(a);
        } else if (module_m.findDef(sb.name)) |d| {
            try overrideDef(a, d, sb.def);
        } else if (E.isBuiltin(sb.name)) {
            // a standard operator (Nat <- MCNat, Seq <- MCSeq): a definition of
            // that name, with the parameters of the one it stands for, hides it
            const d = try aliasDef(a, sb.name, module_m.findDef(sb.def).?, sb.def);
            var ds: std.ArrayList(*ast.Def) = .empty;
            try ds.appendSlice(a, module_m.defs);
            try ds.append(a, d);
            module_m.defs = try ds.toOwnedSlice(a);
        } else return rep.failAt("config", 151, loc, "{s}: {s} <- {s}: {s} is neither a constant nor a definition of the specification", .{ cpath, sb.name, sb.def, sb.name });
    }

    // NAME = value for a definition NAME (TLC: `Faded = Faded` gives the
    // definition Faded == CHOOSE c : c \notin Color a model value): it becomes
    // a constant with that value
    for (cfg.constants.items) |cv| {
        if (indexOfName(module_m.constants, cv.name) != null) continue;
        if (cv.module) |mn| {
            // NAME = [M] value: the definition NAME of module M, also in the
            // copies N!NAME of N == INSTANCE M, is the constant NAME
            const suffix = try std.fmt.allocPrint(a, "!{s}", .{cv.name});
            var hit = false;
            for (module_m.defs) |d| {
                const from_m = std.mem.eql(u8, d.name, cv.name) and if (ast.fileOf(d.line)) |f| std.mem.eql(u8, f.module, mn) else false;
                if (!from_m and !std.mem.endsWith(u8, d.name, suffix)) continue;
                if (d.params.len != 0) continue;
                d.body = try identNode(a, cv.name);
                d.fn_binds = null;
                hit = true;
            }
            if (hit) {
                var cs: std.ArrayList([]const u8) = .empty;
                try cs.appendSlice(a, module_m.constants);
                try cs.append(a, cv.name);
                module_m.constants = try cs.toOwnedSlice(a);
                continue;
            }
        }
        const d = module_m.findDef(cv.name) orelse continue;
        if (d.params.len != 0) continue;
        var ds: std.ArrayList(*ast.Def) = .empty;
        for (module_m.defs) |x| if (!std.mem.eql(u8, x.name, cv.name)) try ds.append(a, x);
        module_m.defs = try ds.toOwnedSlice(a);
        var cs: std.ArrayList([]const u8) = .empty;
        try cs.appendSlice(a, module_m.constants);
        try cs.append(a, cv.name);
        module_m.constants = try cs.toOwnedSlice(a);
    }

    pr.p = E.Program{ .a = a, .m = module_m, .var_names = module_m.variables, .workers = @intCast(o.workers), .simulate = o.simulate, .seed = o.seed orelse 0 };
    const p = &pr.p;
    // resolve every definition
    var r = E.Resolver{ .p = p };
    for (p.m.defs, 0..) |d, i| d.cov_id = @intCast(i + 1);
    for (p.m.defs) |d| r.def(d) catch {
        if (pr.line_base > 0 and p.err_line >= pr.line_base)
            return rep.failAt("semantic", 150, .{ .file = if (p.err_line == pr.line_base) "<state>" else "<expr>", .hint = p.err_hint }, "in the {s}: {s}", .{ if (p.err_line == pr.line_base) "-state" else "expression", p.err_msg });
        var sl = specLoc(src, spath, p);
        // a standard operator tlz does not have yet: valid TLA+, not a typo
        if (std.mem.eql(u8, p.err_name, "\\cdot")) {
            sl.hint = "action composition (A \\cdot B) is not supported by tlz yet";
            return rep.failAt("unsupported", 150, sl, "{s}:{d}: {s}", .{ sl.file.?, sl.line, p.err_msg });
        }
        return rep.failAt("semantic", 150, sl, "{s}:{d}: {s}", .{ sl.file.?, sl.line, p.err_msg });
    };
    for (p.m.assumes) |as| r.node(as.node) catch {
        const sl = specLoc(src, spath, p);
        return rep.failAt("semantic", 150, sl, "{s}:{d}: {s}", .{ sl.file.?, sl.line, p.err_msg });
    };
    // constants after the spec's strings, so their ids do not depend on the cfg
    p.consts = try a.alloc(V.Value, p.m.constants.len);
    for (p.m.constants, p.consts) |name, *slot| {
        const cv = for (cfg.constants.items) |c| {
            if (std.mem.eql(u8, c.name, name)) break c.val;
        } else return rep.failAt("config", 151, .{ .file = cpath, .hint = try std.fmt.allocPrint(a, "add `{s} = <value>` under CONSTANTS in {s}", .{ name, cpath }) }, "constant {s} has no value in {s}", .{ name, cpath });
        slot.* = try toValue(p, cv);
    }

    // Init and Next
    var init_node: *ast.Node = undefined;
    var next_node: *ast.Node = undefined;
    if (o.eval_mode and cfg.specification == null and (cfg.init == null or cfg.next == null)) {
        // tlz eval needs neither
        init_node = try a.create(ast.Node);
        init_node.* = .{ .line = 0, .data = .{ .boolean = false } };
        next_node = init_node;
    } else if (cfg.specification) |spec_name| {
        const sd = p.m.findDef(spec_name) orelse return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, spec_name, p), "The specification {s} specified in the configuration file\nis not defined in the specification.", .{spec_name});
        var parts: std.ArrayList(*ast.Node) = .empty;
        try flattenConj(a, sd.body, &parts);
        var inits: std.ArrayList(*ast.Node) = .empty;
        var found_next = false;
        for (parts.items) |part| switch (part.data) {
            .unop => |u| if (u.op == .box and u.e.data == .action_sq) {
                next_node = u.e.data.action_sq.a;
                found_next = true;
            } else try inits.append(a, part),
            .fairness => {},
            else => if (!isFairnessPart(part)) try inits.append(a, part),
        };
        if (!found_next or inits.items.len == 0) return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, spec_name, p), "{s} is not of the form Init /\\ [][Next]_vars", .{spec_name});
        if (inits.items.len == 1) init_node = inits.items[0] else {
            init_node = try a.create(ast.Node);
            init_node.* = .{ .line = sd.line, .data = .{ .conj = try inits.toOwnedSlice(a) } };
        }
    } else if (cfg.init == null and cfg.next == null) {
        // no behaviour to check, only the ASSUMEs (as TLC: 0 states)
        init_node = try a.create(ast.Node);
        init_node.* = .{ .line = 0, .data = .{ .boolean = false } };
        next_node = init_node;
    } else {
        init_node = try identNode(a, cfg.init orelse return rep.failAt("config", 151, .{ .file = cpath, .hint = "add `INIT Init` and `NEXT Next` (or `SPECIFICATION Spec`) to the cfg" }, "cfg has neither SPECIFICATION nor INIT", .{}));
        next_node = try identNode(a, cfg.next orelse return rep.failAt("config", 151, .{ .file = cpath, .hint = "add `NEXT Next` to the cfg" }, "cfg has no NEXT", .{}));
        r.node(init_node) catch return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, cfg.init.?, p), "{s}", .{p.err_msg});
        r.node(next_node) catch return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, cfg.next.?, p), "{s}", .{p.err_msg});
    }
    p.init = init_node;
    p.next = next_node;

    const invs = try a.alloc(*ast.Node, cfg.invariants.items.len);
    for (cfg.invariants.items, invs) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, name, p), "The invariant {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    p.invariants = invs;
    p.invariant_names = cfg.invariants.items;
    pr.invs = invs;
    const prop_nodes = try a.alloc(*ast.Node, cfg.properties.items.len);
    for (cfg.properties.items, prop_nodes) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, name, p), "The property {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    pr.prop_nodes = prop_nodes;
    const cons = try a.alloc(*ast.Node, cfg.constraints.items.len);
    for (cfg.constraints.items, cons) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, name, p), "The constraint {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    p.constraints = cons;
    p.constraint_names = cfg.constraints.items;
    const acons = try a.alloc(*ast.Node, cfg.action_constraints.items.len);
    for (cfg.action_constraints.items, acons) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, name, p), "The action constraint {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    p.action_constraints = acons;
    p.action_constraint_names = cfg.action_constraints.items;

    // VIEW, SYMMETRY: which states count as the same; ALIAS only changes how
    // TLC prints a trace, so it is checked to exist and otherwise ignored
    inline for (.{ cfg.view, cfg.symmetry, cfg.alias }, .{ "view", "symmetry", "alias" }) |named, what| if (named) |nm| {
        const n = try identNode(a, nm.name);
        r.node(n) catch return rep.failAt("config", 151, .{ .file = cpath, .line = nm.line, .col = nm.col }, "The " ++ what ++ " {s} specified in the configuration file\nis not defined in the specification.", .{nm.name});
        if (comptime std.mem.eql(u8, what, "view")) {
            p.view = n;
            E.markUsed(n);
        } else if (comptime std.mem.eql(u8, what, "symmetry")) {
            var sc = E.Ctx{ .p = p, .a = a, .next = &.{} };
            const set = sc.eval(n, null) catch return rep.failAt("config", 151, .{ .file = cpath, .line = nm.line, .col = nm.col }, "evaluating the symmetry {s}: {s}", .{ nm.name, sc.err_msg });
            p.sym = Sym.group(a, set) catch |err| return rep.failAt("config", 151, .{ .file = cpath, .line = nm.line, .col = nm.col, .hint = "SYMMETRY Perms with Perms == Permutations(S) for a set S of model values (\\cup for several sets)" }, "the symmetry {s} is not a set of permutations of model values ({s})", .{ nm.name, @errorName(err) });
        }
    };

    // What the run uses: only those definitions are evaluated or folded ahead
    // of the search (an unused, costly CHOOSE must not run, as in TLC).
    E.markUsed(init_node);
    E.markUsed(next_node);
    for (invs) |n| E.markUsed(n);
    for (prop_nodes) |n| E.markUsed(n);
    for (cons) |n| E.markUsed(n);
    for (acons) |n| E.markUsed(n);
    for (p.m.assumes) |as| E.markUsed(as.node);
    if (cfg.specification) |sn| if (p.m.findDef(sn)) |sd| E.markDef(sd);
    // every state-level definition may be an invariant of another cfg of the
    // spec, and the compiled binary is shared by them: keep their code the same
    for (p.m.defs) |d| if (E.readsState(d.body)) E.markDef(d);
    if (pr.line_base > 0) for (p.m.defs) |d| {
        if (d.line >= pr.line_base) E.markDef(d); // tlz eval's expression and state
    };

    // Evaluating ahead of the search makes garbage: do it in scratch memory,
    // and keep only the values.
    var scratch_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

    // Evaluate constant-level zero-arity definitions once.
    for (p.m.defs) |d| {
        if (!d.used) continue;
        if (d.params.len != 0 or d.fn_binds != null) continue;
        if (E.readsState(d.body)) continue;
        defer _ = scratch_arena.reset(.retain_capacity);
        var c = E.Ctx{ .p = p, .a = scratch, .next = &.{}, .precompute = true };
        const v = c.eval(d.body, null) catch {
            if (std.mem.startsWith(u8, c.err_msg, E.not_precomputed)) d.deferred = true;
            continue;
        };
        const slot = try a.create(V.Value);
        slot.* = try V.copyTo(a, v);
        d.cached = slot;
    }

    // ASSUME statements, now that the constants are bound (TLC: exit 10)
    for (p.m.assumes) |as| {
        const afl = fileLine(spath, as.l1);
        const amod = if (ast.fileOf(as.l1)) |f| f.module else p.m.name;
        const loc = try std.fmt.allocPrint(a, "line {d}, col {d} to line {d}, col {d} of module {s}", .{ afl.line, as.c1, ast.localLine(as.l2), as.c2, amod });
        defer _ = scratch_arena.reset(.retain_capacity);
        var c = E.Ctx{ .p = p, .a = scratch, .next = &.{} };
        const ok = c.evalBool(as.node, null) catch
            return rep.assume("error", try std.fmt.allocPrint(a, "Evaluating assumption {s} failed.\n{s}", .{ loc, c.err_msg }), .{ .file = afl.file, .line = afl.line, .col = as.c1 });
        if (!ok) return rep.assume("assumption", try std.fmt.allocPrint(a, "Assumption {s} is false.", .{loc}), .{ .file = afl.file, .line = afl.line, .col = as.c1 });
    }

    // Fold closed constant subexpressions everywhere.
    for (p.m.defs) |d| {
        // a cached value is never evaluated again; a deferred one is too big
        if (!d.used or d.cached != null or d.deferred) continue;
        if (d.fn_binds) |bs| for (bs) |b| E.fold(p, b.set);
        E.fold(p, d.body);
    }
    for (invs) |n| E.fold(p, n);
    for (cons) |n| E.fold(p, n);
    for (acons) |n| E.fold(p, n);

    // Temporal properties: state predicates, fairness actions and the properties
    // over them, flattened (\A over constant sets expanded).
    pr.live = .{};
    if (prop_nodes.len > 0) {
        var lc = L.Compiler{ .p = p };
        if (cfg.specification) |spec_name| {
            const sd = p.m.findDef(spec_name).?;
            lc.fairness(sd.body, null) catch |e| switch (e) {
                error.Unsupported => return rep.failAt("unsupported", 151, .{ .file = cpath }, "{s}: {s}", .{ cpath, lc.err }),
                else => return e,
            };
        }
        if (lc.fair.items.len > L.max_fair) return rep.fail("config", 151, "{s}: more than {d} fairness conditions", .{ cpath, L.max_fair });
        for (prop_nodes, cfg.properties.items) |n, name| {
            lc.name = name;
            lc.prop(n, null) catch |e| switch (e) {
                error.Unsupported => return rep.failAt("unsupported", 151, .{ .file = cpath }, "{s}: {s}", .{ cpath, lc.err }),
                else => return e,
            };
        }
        if (lc.bitsUsed() > 64) return rep.fail("unsupported", 151, "{s}: the properties use more than 64 fairness conditions and actions", .{cpath});
        pr.live = try lc.finish();
    }
    return 0;
}

/// The compiled program for a prepared spec: Zig source and the cfg's constants.
const Emitted = struct { code: []const u8, blob: []const u8 };

/// Why the compiler cannot take a prepared spec although it parses it (the
/// checks it does not do itself), or null.
fn notCompilable(pr: *const Prep) ?[]const u8 {
    for (pr.live.fair) |f| if (!f.cond) return "WF/SF inside a property is checked by the interpreter only";
    if (pr.live.auts.len > 0 or pr.live.atoms.len > 0) return "this temporal property is checked by the interpreter only";
    return null;
}

fn emitZig(a: std.mem.Allocator, pr: *Prep, why: *[]const u8) ?Emitted {
    if (notCompilable(pr)) |w| {
        why.* = w;
        return null;
    }
    var comp = compile.Compiler.create(a, &pr.p) catch |e| {
        why.* = @errorName(e);
        return null;
    };
    if (pr.prop_nodes.len > 0) comp.live = &pr.live;
    const code = compile.emit(&comp, pr.check_deadlock, pr.spath, pr.cpath) catch |e| {
        why.* = if (e == error.CompileFailed) std.fmt.allocPrint(a, "{s}:{d}: {s}", .{ fileLine(pr.spath, comp.err_line).file, fileLine(pr.spath, comp.err_line).line, comp.err_msg }) catch "compile failed" else @errorName(e);
        return null;
    };
    const blob = compile.constsBlob(&comp, pr.check_deadlock) catch {
        why.* = comp.err_msg;
        return null;
    };
    return .{ .code = code, .blob = blob };
}

fn secsSince(io: std.Io, t0: std.Io.Timestamp) f64 {
    return @as(f64, @floatFromInt(t0.durationTo(std.Io.Timestamp.now(io, .awake)).nanoseconds)) / 1e9;
}

fn note(o: *const Opts, comptime fmt: []const u8, args: anytype) void {
    if (!o.json or o.verbose) std.debug.print("tlz: " ++ fmt ++ "\n", args);
}

/// A state as {"var": TLA+ text, ...} (the format of schema 1's "state").
fn writeStateText(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
    try w.writeAll("{");
    for (st, p.m.variables, 0..) |v, name, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, name);
        try w.writeByte(':');
        var vb: std.Io.Writer.Allocating = .init(a);
        defer vb.deinit();
        try V.format(v, p.intern.names.items, &vb.writer);
        try rt.jsonStr(w, vb.written());
    }
    try w.writeAll("}");
}

/// A state as {"var": JSON value, ...}: the format `tlz conform` reads.
fn writeStateJson(w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
    try w.writeAll("{");
    for (st, p.m.variables, 0..) |v, name, k| {
        if (k > 0) try w.writeByte(',');
        try rt.jsonStr(w, name);
        try w.writeByte(':');
        try conform.writeValueJson(p.intern.names.items, w, v);
    }
    try w.writeAll("}");
}

/// ,"trace":[{"action", "changed", "state", "stateText"}, ...]: the step's
/// action (null for an initial state), the variables it changed, and the state.
fn writeTrace(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, tr: []const []const V.Value, labels: ?[]const u32) !void {
    try w.writeAll(",\"trace\":[");
    for (tr, 0..) |st, k| {
        if (k > 0) try w.writeByte(',');
        if (k == 0) try w.writeAll("{\"action\":null") else {
            try w.writeAll("{\"action\":");
            try rt.jsonStr(w, E.stepName(p, if (labels) |ls| ls[k] else 0, a));
            try w.writeAll(",\"changed\":[");
            var n: usize = 0;
            for (st, tr[k - 1], p.m.variables) |x, y, name| if (!V.eql(x, y)) {
                if (n > 0) try w.writeByte(',');
                try rt.jsonStr(w, name);
                n += 1;
            };
            try w.writeByte(']');
        }
        try w.writeAll(",\"state\":");
        try writeStateJson(w, p, st);
        try w.writeAll(",\"stateText\":");
        try writeStateText(a, w, p, st);
        try w.writeByte('}');
    }
    try w.writeByte(']');
}

/// One line of the coverage report: an action and its counts.
const CovLine = struct { name: []const u8, generated: u64, distinct: u64 };

/// The report rows (Init, then Next's actions in order, then any other label seen)
/// and the actions of Next that never produced a successor.
fn coverageReport(a: std.mem.Allocator, p: *const E.Program, res: check.Result, never: *std.ArrayList([]const u8)) ![]CovLine {
    var lines: std.ArrayList(CovLine) = .empty;
    const statics = try E.coverageActions(p, a);
    var order: std.ArrayList(u32) = .empty;
    try order.append(a, E.init_label);
    try order.appendSlice(a, statics);
    for (res.cov) |r| if (std.mem.indexOfScalar(u32, order.items, r.label) == null) try order.append(a, r.label);
    for (order.items) |label| {
        var g: u64 = 0;
        var d: u64 = 0;
        for (res.cov) |r| if (r.label == label) {
            g = r.generated;
            d = r.distinct;
        };
        const name = E.labelName(p, label, a);
        try lines.append(a, .{ .name = name, .generated = g, .distinct = d });
        if (g == 0 and label != E.init_label and std.mem.indexOfScalar(u32, statics, label) != null) try never.append(a, name);
    }
    return lines.items;
}

/// How a result came about, for the JSON tail.
const RunInfo = struct { path: []const u8, secs: f64, spath: []const u8 };

fn jsonResult(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, res: check.Result, coverage: bool, info: RunInfo) !void {
    const trace: ?[]const []const V.Value = res.trace orelse if (res.bad_state) |b| blk: {
        const one = try a.alloc([]const V.Value, 1);
        one[0] = b;
        break :blk one;
    } else null;
    try w.writeAll("{\"status\":");
    switch (res.outcome) {
        .ok => try w.writeAll("\"ok\""),
        .invariant => try w.writeAll(if (trace != null and trace.?.len == 1) "\"invariant-init\"" else "\"invariant\""),
        .deadlock => try w.writeAll("\"deadlock\""),
        // [][A]_v broken by a step: as TLC and everystate call it
        .property => try w.writeAll(if (res.prop_kind == .action_box) "\"action-property\"" else "\"liveness\""),
        .eval_error => try w.writeAll("\"error\""),
        .budget, .bound => try w.writeAll("\"incomplete\""),
    }
    if (res.outcome == .invariant or res.outcome == .property) {
        try w.writeAll(",\"name\":");
        try rt.jsonStr(w, res.bad_invariant);
    }
    if (res.outcome == .eval_error) {
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, res.err_msg);
        try w.writeAll(",\"file\":");
        try rt.jsonStr(w, fileLine(info.spath, res.err_line).file);
        if (res.err_line > 0) try w.print(",\"line\":{d}", .{ast.localLine(res.err_line)});
        if (res.trace != null) try w.writeAll(",\"hint\":\"the error happened while expanding the last state of the trace (computing its successors or checking them)\"");
    }
    if (res.outcome == .budget or res.outcome == .bound) {
        try w.writeAll(",\"reason\":");
        try rt.jsonStr(w, if (res.outcome == .budget) "budget" else @tagName(res.bound));
        try w.writeAll(",\"hint\":\"the search stopped before exploring every state; no error was found in the states explored so far. Raise the bound or add a CONSTRAINT to make the state space finite\"");
    }
    // like everystate, a violation in an initial state counts that state
    const at_init = res.outcome == .invariant and trace != null and trace.?.len == 1;
    try w.print(",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d}", .{ res.generated, if (at_init) 1 else res.distinct, if (at_init) 1 else res.queue_left, if (at_init) 1 else if (res.outcome == .invariant and trace != null) trace.?.len else res.depth });
    if (res.outcome == .property) {
        if (res.back_to) |k| try w.print(",\"loopTo\":{d}", .{k}) else try w.writeAll(",\"loopTo\":-1");
        if (res.jumped) try w.print(",\"hint\":\"{s}\"", .{rt.jumped_note});
    }
    if (trace) |tr| try writeTrace(a, w, p, tr, res.trace_labels);
    if (coverage) {
        var never: std.ArrayList([]const u8) = .empty;
        const lines = try coverageReport(a, p, res, &never);
        try w.writeAll(",\"coverage\":{\"actions\":[");
        for (lines, 0..) |l, k| {
            if (k > 0) try w.writeByte(',');
            try w.writeAll("{\"name\":");
            try rt.jsonStr(w, l.name);
            try w.print(",\"generated\":{d},\"distinct\":{d}}}", .{ l.generated, l.distinct });
        }
        try w.writeAll("],\"neverEnabled\":[");
        for (never.items, 0..) |nm, k| {
            if (k > 0) try w.writeByte(',');
            try rt.jsonStr(w, nm);
        }
        try w.writeAll("]}");
    }
    try w.print(",\"path\":\"{s}\",\"elapsed\":{d:.3}", .{ info.path, info.secs });
    try jsonTail(w);
    try w.writeAll("}\n");
}

fn exitCode(res: check.Result) u8 {
    return switch (res.outcome) {
        .ok => 0,
        .invariant => 12,
        .deadlock => 11,
        .property => 13,
        .eval_error => 255,
        .budget => 99,
        .bound => 98,
    };
}

/// Runs the interpreter and prints its verdict. With `budget_silent`, going over
/// the budget prints nothing (the caller carries on) and sets `over`.
fn runInterp(a: std.mem.Allocator, io: std.Io, o: *const Opts, pr: *Prep, budget: ?f64, over: ?*bool, path_note: ?[]const u8) !u8 {
    const t0 = std.Io.Timestamp.now(io, .awake);
    const p = &pr.p;
    const live: ?*const L.Live = if (pr.prop_nodes.len > 0) &pr.live else null;
    if (over == null and !o.json) std.debug.print("tlz: checking {s} with {s} on {d} worker(s)\n", .{ pr.spath, pr.cpath, o.workers });
    var pp = ProgressPrinter{ .io = io, .json = o.json, .t0 = t0 };
    const res = check.run(p, .{
        .threads = o.workers,
        .check_deadlock = pr.check_deadlock,
        .io = io,
        .stats = o.stats,
        .budget_s = budget,
        .live = live,
        .coverage = o.coverage,
        .max_states = o.max_states,
        .max_depth = o.max_depth,
        .deadline_ns = o.deadline_ns,
        .progress = if (o.progress) pp.hook() else null,
    }) catch |e| {
        const rep = Rep{ .a = a, .io = io, .json = o.json };
        return rep.fail("semantic", 255, "{s}", .{@errorName(e)});
    };
    if (res.outcome == .budget) if (over) |f| {
        f.* = true;
        budget_stats = .{ .depth = res.depth, .generated = res.generated, .distinct = res.distinct, .queue = res.queue_left };
        return 99;
    };
    const secs = secsSince(io, t0);
    const code = exitCode(res);
    if (path_note) |n| note(o, "{s}", .{n});

    var buf: [4096]u8 = undefined;
    if (o.json) {
        var fw = std.Io.File.stdout().writer(io, &buf);
        try jsonResult(a, &fw.interface, p, res, o.coverage, .{ .path = "interp", .secs = secs, .spath = pr.spath });
        try fw.interface.flush();
        return code;
    }
    var fw = std.Io.File.stdout().writer(io, &buf);
    const w = &fw.interface;
    const module = &p.m;
    switch (res.outcome) {
        .ok => try w.print("Model checking completed. No error has been found.\n", .{}),
        .invariant, .deadlock => {
            if (res.outcome == .invariant) {
                try w.print("Error: Invariant {s} is violated.\n", .{res.bad_invariant});
            } else {
                try w.print("Error: Deadlock reached.\n", .{});
            }
            if (res.trace) |trace| {
                try w.print("Error: The behavior up to this point is:\n", .{});
                for (trace, 0..) |st, k| {
                    if (k == 0) try w.print("State 1: <Initial predicate>\n", .{}) else try w.print("State {d}: <{s}>\n", .{ k + 1, if (res.trace_labels) |ls| E.labelName(p, ls[k], a) else "Next" });
                    for (st, module.variables) |v, name| {
                        try w.print("/\\ {s} = ", .{name});
                        try V.format(v, p.intern.names.items, w);
                        try w.print("\n", .{});
                    }
                    try w.print("\n", .{});
                }
            } else {
                try w.print("The violating state (depth {d}):\n", .{res.depth + 1});
                for (res.bad_state.?, module.variables) |v, name| {
                    try w.print("/\\ {s} = ", .{name});
                    try V.format(v, p.intern.names.items, w);
                    try w.print("\n", .{});
                }
            }
        },
        .property => {
            switch (res.prop_kind) {
                .action_box => try w.print("Error: Action property {s} is violated.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .init_pred => try w.print("Error: Property {s} is violated by the initial state.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                else => try w.print("Error: Temporal properties were violated.\nProperty {s} is violated.\n\nError: The following behavior constitutes a counter-example:\n\n", .{res.bad_invariant}),
            }
            for (res.trace.?, 0..) |st, k| {
                try w.print("State {d}: {s}\n", .{ k + 1, if (k == 0) "<Initial predicate>" else "<Next>" });
                for (st, module.variables) |v, name| {
                    try w.print("/\\ {s} = ", .{name});
                    try V.format(v, p.intern.names.items, w);
                    try w.print("\n", .{});
                }
                try w.print("\n", .{});
            }
            if (res.back_to) |k| try w.print("Back to state {d}: <Next>\n\n", .{k + 1});
            if (res.stutter) try w.print("Stuttering\n\n", .{});
            if (res.jumped) try w.print("Note: {s}.\n\n", .{rt.jumped_note});
        },
        .budget, .bound => {
            const why = switch (res.bound) {
                .maxstates => "-maxstates reached",
                .maxdepth => "-maxdepth reached",
                .timeout => "-timeout reached",
                .none => "over the -budget",
            };
            try w.print("Search stopped early ({s}): no error was found in the states explored so far, but not every state was explored.\n", .{why});
        },
        .eval_error => {
            try w.print("Error: {s}:{d}: {s}\n", .{ fileLine(pr.spath, res.err_line).file, ast.localLine(res.err_line), res.err_msg });
            if (res.trace) |trace| {
                try w.print("Error: The error happened while expanding the last state of this behavior:\n", .{});
                for (trace, 0..) |st, k| {
                    if (k == 0) try w.print("State 1: <Initial predicate>\n", .{}) else try w.print("State {d}: <{s}>\n", .{ k + 1, if (res.trace_labels) |ls| E.labelName(p, ls[k], a) else "Next" });
                    for (st, module.variables) |v, name| {
                        try w.print("/\\ {s} = ", .{name});
                        try V.format(v, p.intern.names.items, w);
                        try w.print("\n", .{});
                    }
                    try w.print("\n", .{});
                }
            }
        },
    }
    if (o.coverage) {
        var never: std.ArrayList([]const u8) = .empty;
        const lines = try coverageReport(a, p, res, &never);
        try w.print("The coverage statistics (per action: distinct new states found, successors generated):\n", .{});
        for (lines) |l| try w.print("  <{s}>: {d} new, {d} generated\n", .{ l.name, l.distinct, l.generated });
        for (never.items) |nm| try w.print("Warning: action <{s}> was never enabled (it produced no successor state).\n", .{nm});
    }
    try w.print("{d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ res.generated, res.distinct, res.queue_left });
    try w.print("The depth of the complete state graph search is {d}.\n", .{res.depth});
    const rate: f64 = if (secs > 0) @as(f64, @floatFromInt(res.generated)) / secs / 1e6 else 0;
    try w.print("Finished in {d:.2} s ({d:.1} M states/s).\n", .{ secs, rate });
    try w.flush();
    return code;
}

// ------------------------------------------------------------ simulation

fn printTraceText(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, trace: []const []const V.Value, labels: ?[]const u32) !void {
    for (trace, 0..) |st, k| {
        if (k == 0) try w.print("State 1: <Initial predicate>\n", .{}) else try w.print("State {d}: <{s}>\n", .{ k + 1, if (labels) |ls| E.labelName(p, ls[k], a) else "Next" });
        for (st, p.m.variables) |v, name| {
            try w.print("/\\ {s} = ", .{name});
            try V.format(v, p.intern.names.items, w);
            try w.print("\n", .{});
        }
        try w.print("\n", .{});
    }
}

fn runSim(a: std.mem.Allocator, io: std.Io, o: *const Opts, pr: *Prep) !u8 {
    const t0 = std.Io.Timestamp.now(io, .awake);
    const p = &pr.p;
    const seed = o.seed orelse blk: {
        var b: [8]u8 = undefined;
        io.random(&b);
        break :blk std.mem.readInt(u64, &b, .little) >> 11;
    };
    const res = try sim.run(p, .{ .num = o.sim_num, .depth = o.sim_depth, .seed = seed, .check_deadlock = pr.check_deadlock, .io = io, .deadline_ns = o.deadline_ns }, a);
    const secs = secsSince(io, t0);
    const code: u8 = switch (res.outcome) {
        .ok => 0,
        .invariant => 12,
        .deadlock => 11,
        .eval_error => 255,
        .timeout => 98,
    };
    var buf: [4096]u8 = undefined;
    if (o.json) {
        var fw = std.Io.File.stdout().writer(io, &buf);
        const w = &fw.interface;
        try w.writeAll("{\"status\":");
        try w.writeAll(switch (res.outcome) {
            .ok => "\"ok\"",
            .invariant => if (res.trace != null and res.trace.?.len == 1) "\"invariant-init\"" else "\"invariant\"",
            .deadlock => "\"deadlock\"",
            .eval_error => "\"error\"",
            .timeout => "\"incomplete\",\"reason\":\"timeout\"",
        });
        if (res.outcome == .invariant) {
            try w.writeAll(",\"name\":");
            try rt.jsonStr(w, res.name);
        }
        if (res.outcome == .eval_error) {
            try w.writeAll(",\"message\":");
            try rt.jsonStr(w, res.err_msg);
            try w.writeAll(",\"file\":");
            try rt.jsonStr(w, fileLine(pr.spath, res.err_line).file);
            if (res.err_line > 0) try w.print(",\"line\":{d}", .{ast.localLine(res.err_line)});
        }
        try w.print(",\"mode\":\"simulate\",\"generated\":{d},\"distinct\":-1,\"queue\":-1,\"depth\":{d},\"traces\":{d},\"seed\":{d}", .{ res.generated, res.depth, res.traces, res.seed });
        if (res.outcome == .ok or res.outcome == .timeout)
            try w.writeAll(",\"hint\":\"simulation samples random behaviours: no error in them is not a proof that the spec is correct. Run without -simulate (with -maxstates or -timeout if the state space is large) for a full check\"");
        if (pr.prop_nodes.len > 0) {
            try w.writeAll(",\"propertiesNotChecked\":[");
            for (pr.cfg.properties.items, 0..) |nm, k| {
                if (k > 0) try w.writeByte(',');
                try rt.jsonStr(w, nm);
            }
            try w.writeByte(']');
        }
        if (res.trace) |tr| try writeTrace(a, w, p, tr, res.labels);
        try w.print(",\"path\":\"interp\",\"elapsed\":{d:.3}", .{secs});
        try jsonTail(w);
        try w.writeAll("}\n");
        try w.flush();
        return code;
    }
    var fw = std.Io.File.stdout().writer(io, &buf);
    const w = &fw.interface;
    try w.print("Running random simulation with seed {d}: up to {d} behaviors of up to {d} steps.\n", .{ res.seed, o.sim_num, o.sim_depth });
    if (pr.prop_nodes.len > 0) try w.print("Warning: PROPERTIES are not checked in simulation.\n", .{});
    switch (res.outcome) {
        .ok => try w.print("No error was found in {d} behaviors (this samples the state space; it is not a proof).\n", .{res.traces}),
        .timeout => try w.print("Stopped at -timeout after {d} behaviors: no error was found (not a proof).\n", .{res.traces}),
        .invariant => try w.print("Error: Invariant {s} is violated.\nError: The behavior up to this point is:\n", .{res.name}),
        .deadlock => try w.print("Error: Deadlock reached.\nError: The behavior up to this point is:\n", .{}),
        .eval_error => try w.print("Error: {s}:{d}: {s}\n", .{ fileLine(pr.spath, res.err_line).file, ast.localLine(res.err_line), res.err_msg }),
    }
    if (res.trace) |tr| try printTraceText(a, w, p, tr, res.labels);
    try w.print("The number of states generated: {d}\nSimulation using seed {d}\nFinished in {d:.2} s.\n", .{ res.generated, res.seed, secs });
    try w.flush();
    return code;
}

// ------------------------------------------------------------ hybrid path

fn hex(buf: []u8, bytes: []const u8) void {
    const d = "0123456789abcdef";
    for (bytes, 0..) |b, i| {
        buf[2 * i] = d[b >> 4];
        buf[2 * i + 1] = d[b & 15];
    }
}

fn randomSuffix(io: std.Io, buf: *[8]u8) void {
    var r: [4]u8 = undefined;
    io.random(&r);
    hex(buf, &r);
}

fn childCode(term: std.process.Child.Term) u8 {
    return switch (term) {
        .exited => |c| c,
        .signal => |s| @intCast(128 + @as(u32, @backingInt(s)) % 128),
        else => 255,
    };
}

fn haveZig(io: std.Io) bool {
    var child = std.process.spawn(io, .{
        .argv = &.{ "zig", "version" },
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .ignore,
    }) catch return false;
    const term = child.wait(io) catch return false;
    return childCode(term) == 0;
}

fn runBinary(a: std.mem.Allocator, io: std.Io, o: *const Opts, bin: []const u8, consts: []const u8, spath: []const u8) !u8 {
    var argv: std.ArrayList([]const u8) = .empty;
    try argv.appendSlice(a, &.{ bin, "-workers", try std.fmt.allocPrint(a, "{d}", .{o.workers}), "-consts", consts, "-file", spath });
    if (ast.files.len > 1) for (ast.files[1..]) |f| try argv.appendSlice(a, &.{ "-file", f.path });
    if (o.json) try argv.append(a, "-json");
    if (o.progress) try argv.append(a, "-progress");
    if (o.max_states) |n| try argv.appendSlice(a, &.{ "-maxstates", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (o.max_depth) |n| try argv.appendSlice(a, &.{ "-maxdepth", try std.fmt.allocPrint(a, "{d}", .{n}) });
    if (o.deadline_ns) |d| {
        const left = @max(0, d - std.Io.Timestamp.now(io, .awake).nanoseconds);
        try argv.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d:.3}", .{@as(f64, @floatFromInt(left)) / 1e9}) });
    }
    const rep = Rep{ .a = a, .io = io, .json = o.json };
    var child = std.process.spawn(io, .{ .argv = argv.items }) catch |e| {
        return rep.fail("semantic", 255, "cannot run {s}: {s}", .{ bin, @errorName(e) });
    };
    const term = try child.wait(io);
    if (term == .signal) {
        // it printed nothing (or not all): say what happened
        const code = childCode(term);
        if (o.json) {
            var buf: [1024]u8 = undefined;
            var fw = std.Io.File.stdout().writer(io, &buf);
            const w = &fw.interface;
            try w.print("\n{{\"status\":\"error\",\"message\":\"the compiled checker was killed by signal {d}\",\"hint\":\"often out of memory: add a CONSTRAINT, use -maxstates, or fewer -workers\",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0,\"path\":\"compiled\"", .{@backingInt(term.signal)});
            try jsonTail(w);
            try w.writeAll("}\n");
            try w.flush();
        } else std.debug.print("Error: the compiled checker was killed by signal {d} (often out of memory)\n", .{@backingInt(term.signal)});
        return code;
    }
    return childCode(term);
}

/// Kills a child process (the zig build) at a deadline, unless it is done first.
const Watchdog = struct {
    io: std.Io,
    pid: std.process.Child.Id,
    deadline_ns: ?i96,
    done: std.atomic.Value(bool) = .init(false),

    fn run(d: *Watchdog) void {
        while (!d.done.load(.acquire)) {
            if (std.Io.Timestamp.now(d.io, .awake).nanoseconds >= d.deadline_ns.?) {
                std.posix.kill(d.pid, .KILL) catch {};
                return;
            }
            d.io.sleep(.fromMilliseconds(50), .awake) catch return;
        }
    }
};

/// Builds the binary for spec.zig/rt.zig into `<cache>/<hash>/spec`; null if zig
/// fails (or is killed at `deadline_ns`).
fn buildBinary(a: std.mem.Allocator, io: std.Io, cache: []const u8, hash: []const u8, em: Emitted, deadline_ns: ?i96) !?[]const u8 {
    const cwd = std.Io.Dir.cwd();
    var sfx: [8]u8 = undefined;
    randomSuffix(io, &sfx);
    const tmp = try std.fmt.allocPrint(a, "{s}/{s}.tmp-{s}", .{ cache, hash, sfx });
    const final = try std.fmt.allocPrint(a, "{s}/{s}", .{ cache, hash });
    try cwd.createDirPath(io, tmp);
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/spec.zig", .{tmp}), .data = em.code });
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/rt.zig", .{tmp}), .data = @embedFile("rt.zig") });
    try cwd.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}/graph.zig", .{tmp}), .data = @embedFile("graph.zig") });
    var child = std.process.spawn(io, .{
        .argv = &.{ "zig", "build-exe", "-OReleaseFast", "-fstrip", "spec.zig" },
        .cwd = .{ .path = tmp },
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .ignore,
    }) catch {
        cwd.deleteTree(io, tmp) catch {};
        return null;
    };
    // -timeout: a watchdog kills the build when time is up
    var dog = Watchdog{ .io = io, .pid = child.id.?, .deadline_ns = deadline_ns };
    const dog_t: ?std.Thread = if (deadline_ns != null) std.Thread.spawn(.{}, Watchdog.run, .{&dog}) catch null else null;
    const term = child.wait(io);
    dog.done.store(true, .release);
    if (dog_t) |t| t.join();
    const ok = childCode(try term) == 0;
    if (!ok) {
        cwd.deleteTree(io, tmp) catch {};
        return null;
    }
    cwd.deleteTree(io, try std.fmt.allocPrint(a, "{s}/.zig-cache", .{tmp})) catch {};
    cwd.deleteTree(io, try std.fmt.allocPrint(a, "{s}/spec.o", .{tmp})) catch {};
    // publish atomically; a concurrent build of the same code may have won
    cwd.rename(tmp, cwd, final, io) catch {
        cwd.deleteTree(io, tmp) catch {};
    };
    const bin = try std.fmt.allocPrint(a, "{s}/spec", .{final});
    if (!exists(io, bin)) return null;
    return bin;
}

/// The counts of the interpreter's run that went over its -budget (hybrid).
var budget_stats: check.Stats = .{ .depth = 0, .generated = 0, .distinct = 0, .queue = 0 };

/// -timeout ran out while the compiled checker was being built.
fn timedOutBuilding(rep: Rep, o: *const Opts, secs: f64) u8 {
    if (o.json) {
        var buf: [1024]u8 = undefined;
        var fw = std.Io.File.stdout().writer(rep.io, &buf);
        const w = &fw.interface;
        w.print("{{\"status\":\"incomplete\",\"reason\":\"timeout\",\"hint\":\"-timeout ran out while compiling the spec (the interpreter alone did not finish within -budget). Raise -timeout, or use -interp\",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d},\"path\":\"interp\",\"elapsed\":{d:.3}", .{ budget_stats.generated, budget_stats.distinct, budget_stats.queue, budget_stats.depth, secs }) catch return 98;
        jsonTail(w) catch return 98;
        w.writeAll("}\n") catch return 98;
        w.flush() catch return 98;
    } else std.debug.print("Search stopped early (-timeout reached while compiling the spec): no error was found, but not every state was explored.\n", .{});
    return 98;
}

fn hybrid(init: std.process.Init, o: *Opts) !u8 {
    const io = init.io;
    const t_run = std.Io.Timestamp.now(io, .awake);
    const rep = Rep{ .a = init.arena.allocator(), .io = io, .json = o.json };
    // scratch memory for everything the compiler touches
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const epr = try a.create(Prep);
    const pc = try prepare(a, io, o, rep, epr);
    if (pc != 0) return pc;
    // no INIT or NEXT: only the ASSUMEs, already evaluated; nothing to compile
    if (epr.p.init.data == .boolean and !epr.p.init.data.boolean) return runInterp(a, io, o, epr, null, null, null);
    var why: []const u8 = "";
    const em = emitZig(a, epr, &why);
    if (em == null) {
        if (o.mode == .compiled) return rep.fail("semantic", 150, "cannot compile {s}: {s}", .{ epr.spath, why });
        note(o, "path=interp (not compiled: {s})", .{why[0..@min(why.len, 120)]});
        // Specs the compiler does not support run in the interpreter without budget.
        return runInterp(a, io, o, epr, null, null, null);
    }
    const e = em.?;

    // the cache (never fall back to a shared world-writable /tmp/tlz-cache)
    const env = init.environ_map;
    var cache: []const u8 = undefined;
    if (env.get("TLZ_CACHE")) |c| {
        cache = c;
    } else if (env.get("XDG_CACHE_HOME")) |x| {
        cache = try std.fmt.allocPrint(a, "{s}/tlz", .{x});
    } else if (env.get("HOME")) |h| {
        cache = try std.fmt.allocPrint(a, "{s}/.cache/tlz", .{h});
    } else if (env.get("USER")) |u| {
        cache = try std.fmt.allocPrint(a, "/tmp/tlz-cache-{s}", .{u});
    } else if (builtin.os.tag == .linux) {
        cache = try std.fmt.allocPrint(a, "/tmp/tlz-cache-{d}", .{std.os.linux.getuid()});
    } else {
        var rs: [8]u8 = undefined;
        randomSuffix(io, &rs);
        cache = try std.fmt.allocPrint(a, "/tmp/tlz-cache-{s}", .{rs});
    }
    if (!std.fs.path.isAbsolute(cache)) {
        const cwd_path = try std.process.currentPathAlloc(io, a);
        cache = try std.fs.path.join(a, &.{ cwd_path, cache });
    }
    var dg: [32]u8 = undefined;
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update(rt.version);
    sha.update("\x00");
    sha.update(builtin.zig_version_string);
    sha.update("\x00");
    sha.update(@tagName(builtin.os.tag));
    sha.update("-");
    sha.update(@tagName(builtin.cpu.arch));
    sha.update("\x00");
    sha.update(e.code);
    sha.update("\x00");
    sha.update(@embedFile("rt.zig"));
    sha.update("\x00");
    sha.update(@embedFile("graph.zig"));
    sha.final(&dg);
    var hh: [32]u8 = undefined;
    hex(&hh, dg[0..16]);
    const hash: []const u8 = &hh;
    const cached_bin = try std.fmt.allocPrint(a, "{s}/{s}/spec", .{ cache, hash });
    const cwd = std.Io.Dir.cwd();

    var bin: ?[]const u8 = null;
    var how: []const u8 = "path=compiled (cached)";
    if (exists(io, cached_bin)) {
        bin = cached_bin;
    } else {
        if (!haveZig(io)) {
            if (o.mode == .compiled) return rep.fail("semantic", 150, "zig was not found in PATH; cannot build the compiled checker", .{});
            std.debug.print("tlz: zig not found in PATH: using the interpreter only\n", .{});
            return runInterp(a, io, o, epr, null, null, null);
        }
        var build_s: f64 = 0;
        if (o.mode == .auto) {
            // the interpreter first, on a fresh copy (the compiler's pass may have rewritten the AST)
            var arena2 = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer arena2.deinit();
            // its prepare() points ast.files into arena2: the compiled run needs them back
            const files = ast.files;
            defer ast.files = files;
            const a2 = arena2.allocator();
            const ipr = try a2.create(Prep);
            const pc2 = try prepare(a2, io, o, rep, ipr);
            if (pc2 != 0) return pc2;
            var over = false;
            const budget = o.budget orelse 2.0;
            const code = try runInterp(a2, io, o, ipr, budget, &over, "path=interp");
            if (!over) return code;
        }
        const t0 = std.Io.Timestamp.now(io, .awake);
        cwd.createDirPath(io, cache) catch {};
        bin = try buildBinary(a, io, cache, hash, e, o.deadline_ns);
        build_s = secsSince(io, t0);
        if (bin == null and o.deadline_ns != null and std.Io.Timestamp.now(io, .awake).nanoseconds >= o.deadline_ns.?) {
            // out of time while building: report what the interpreter did not finish
            return timedOutBuilding(rep, o, secsSince(io, t_run));
        }
        if (bin == null) {
            if (o.mode == .compiled) return rep.fail("semantic", 150, "zig build-exe failed for {s}", .{epr.spath});
            note(o, "zig build failed: using the interpreter", .{});
            var arena3 = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer arena3.deinit();
            const a3 = arena3.allocator();
            const ipr = try a3.create(Prep);
            const pc3 = try prepare(a3, io, o, rep, ipr);
            if (pc3 != 0) return pc3;
            return runInterp(a3, io, o, ipr, null, null, null);
        }
        how = try std.fmt.allocPrint(a, "path={s}->compiled build={d:.2}s", .{ if (o.mode == .auto) "interp" else "compiled", build_s });
    }
    // the cfg's constants go next to the run
    var sfx: [8]u8 = undefined;
    randomSuffix(io, &sfx);
    cwd.createDirPath(io, cache) catch {};
    const wd = try std.fmt.allocPrint(a, "{s}/run-{s}", .{ cache, sfx });
    cwd.createDirPath(io, wd) catch return rep.fail("semantic", 255, "cannot create {s}", .{wd});
    defer cwd.deleteTree(io, wd) catch {};
    const cpath = try std.fmt.allocPrint(a, "{s}/consts.bin", .{wd});
    cwd.writeFile(io, .{ .sub_path = cpath, .data = e.blob }) catch return rep.fail("semantic", 255, "cannot write {s}", .{cpath});
    note(o, "{s}", .{how});
    return runBinary(a, io, o, bin.?, cpath, epr.spath);
}

// ------------------------------------------------------------------- main

/// Every option tlz knows, for "did you mean" hints.
const known_options = [_][]const u8{ "config", "workers", "deadlock", "json", "budget", "interp", "compiled", "v", "coverage", "maxstates", "maxdepth", "timeout", "progress", "version", "help", "trace", "hidden", "stutter", "behavior", "limit", "noconstraints", "parse", "emit-zig", "stats", "simulate", "depth", "seed" };

/// Options that take a value and are accepted for TLC compatibility, then ignored.
const ignored_with_value = [_][]const u8{ "fp", "metadir", "aril", "lncheck", "store", "checkpoint", "recover", "dumpTrace", "tool-dir" };
const ignored_flags = [_][]const u8{ "tool", "terse", "nowarning", "cleanup", "gzip", "difftrace", "continue", "noTE", "generateSpecTE", "colorize" };

pub fn main(init: std.process.Init) !u8 {
    return realMain(init) catch |e| {
        // with -json, even an internal error ends in one JSON object
        const args = init.minimal.args.toSlice(init.arena.allocator()) catch return e;
        const json = for (args) |x| {
            if (std.mem.eql(u8, x, "-json") or std.mem.eql(u8, x, "--json") or std.mem.eql(u8, x, "-json=stream") or std.mem.eql(u8, x, "--json=stream")) break true;
        } else false;
        if (!json) return e;
        const rep = Rep{ .a = init.arena.allocator(), .io = init.io, .json = true };
        return rep.failAt("internal", 255, .{ .hint = "this is a bug in tlz; please report it with the spec" }, "internal error: {s}", .{@errorName(e)});
    };
}

fn realMain(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);

    var o = Opts{ .workers = std.Thread.getCpuCount() catch 1 };
    var paths: std.ArrayList([]const u8) = .empty;
    var i: usize = 1;
    if (i < args.len and std.mem.eql(u8, args[i], "check")) i += 1 else if (i < args.len and std.mem.eql(u8, args[i], "conform")) {
        o.conform = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "eval")) {
        o.eval_mode = true;
        i += 1;
    }
    // setup problems found while reading the options
    var bad: ?[]const u8 = null;
    var bad_hint: ?[]const u8 = null;
    if (i == 1 and i < args.len and std.mem.eql(u8, args[i], "mcp")) return mcp.run(io);
    if (i == 1 and i < args.len and std.mem.eql(u8, args[i], "version")) {
        var vb: [64]u8 = undefined;
        var fw = std.Io.File.stdout().writer(io, &vb);
        try fw.interface.print("tlz {s}\n", .{rt.version});
        try fw.interface.flush();
        return 0;
    }
    var end_opts = false;
    args: while (i < args.len) : (i += 1) {
        const x = args[i];
        if (!end_opts and std.mem.eql(u8, x, "--")) {
            end_opts = true;
            continue;
        }
        const looks_option = !end_opts and x.len >= 2 and x[0] == '-' and blk: {
            // in tlz eval, an operand like -1 is the expression, not an option
            if (!o.eval_mode or o.spec == null or o.eval_expr != null) break :blk true;
            const nm = if (std.mem.startsWith(u8, x, "--")) x[2..] else x[1..];
            for (known_options) |k| if (std.mem.eql(u8, nm, k)) break :blk true;
            break :blk std.mem.eql(u8, nm, "state");
        };
        if (!looks_option) {
            // tlz eval SPEC EXPR: the second operand is the expression (it may start with -)
            if (o.eval_mode and o.spec != null) {
                o.eval_expr = x;
                continue;
            }
            try paths.append(a, x);
            o.spec = x;
            continue;
        }
        const name = if (std.mem.startsWith(u8, x, "--")) x[2..] else x[1..];
        const eq = std.mem.eql;
        if (eq(u8, name, "workers")) {
            i += 1;
            if (i >= args.len) {
                bad = "-workers needs a value";
                break;
            }
            if (!eq(u8, args[i], "auto")) o.workers = std.fmt.parseInt(usize, args[i], 10) catch {
                bad = "-workers needs a number or auto";
                break;
            };
            if (o.workers == 0) o.workers = 1;
        } else if (eq(u8, name, "config")) {
            i += 1;
            if (i >= args.len) {
                bad = "-config needs a file";
                break;
            }
            o.cfg_path = args[i];
        } else if (eq(u8, name, "budget")) {
            i += 1;
            if (i >= args.len) {
                bad = "-budget needs seconds";
                break;
            }
            const bval = std.fmt.parseFloat(f64, args[i]) catch {
                bad = "-budget needs a number of seconds";
                break;
            };
            if (!std.math.isFinite(bval) or bval < 0 or bval >= 1e9) {
                bad = "-budget must be a non-negative finite number of seconds";
                break;
            }
            o.budget = bval;
        } else if (eq(u8, name, "maxstates") or eq(u8, name, "maxdepth") or eq(u8, name, "timeout")) {
            i += 1;
            if (i >= args.len) {
                bad = try std.fmt.allocPrint(a, "-{s} needs a value", .{name});
                break;
            }
            if (eq(u8, name, "timeout")) {
                const tval = std.fmt.parseFloat(f64, args[i]) catch {
                    bad = "-timeout needs a number of seconds";
                    break;
                };
                if (!std.math.isFinite(tval) or tval < 0 or tval >= 1e9) {
                    bad = "-timeout must be a non-negative finite number of seconds";
                    break;
                }
                o.timeout = tval;
            } else {
                const n = std.fmt.parseInt(u64, args[i], 10) catch {
                    bad = try std.fmt.allocPrint(a, "-{s} needs a number", .{name});
                    break;
                };
                if (eq(u8, name, "maxstates")) o.max_states = n else o.max_depth = n;
            }
        } else if (o.eval_mode and eq(u8, name, "state")) {
            i += 1;
            if (i >= args.len) {
                bad = "-state needs a predicate or a JSON object";
                break;
            }
            o.eval_state = args[i];
        } else if (eq(u8, name, "simulate")) {
            o.simulate = true;
            // TLC / everystate: -simulate [num=N][,file=PREFIX]
            if (i + 1 < args.len and (std.mem.startsWith(u8, args[i + 1], "num=") or std.mem.startsWith(u8, args[i + 1], "file="))) {
                i += 1;
                var it = std.mem.splitScalar(u8, args[i], ',');
                while (it.next()) |part| if (std.mem.startsWith(u8, part, "num=")) {
                    o.sim_num = std.fmt.parseInt(u64, part[4..], 10) catch {
                        bad = "-simulate num=N needs a number";
                        break :args;
                    };
                };
            }
        } else if (eq(u8, name, "depth")) {
            i += 1;
            if (i >= args.len) {
                bad = "-depth needs a number";
                break;
            }
            o.sim_depth = std.fmt.parseInt(u64, args[i], 10) catch {
                bad = "-depth needs a non-negative number";
                break;
            };
        } else if (eq(u8, name, "seed")) {
            i += 1;
            if (i >= args.len) {
                bad = "-seed needs a number";
                break;
            }
            // TLC allows a negative seed
            o.seed = std.fmt.parseInt(u64, args[i], 10) catch @bitCast(std.fmt.parseInt(i64, args[i], 10) catch {
                bad = "-seed needs a number";
                break;
            });
        } else if (eq(u8, name, "progress")) {
            o.progress = true;
        } else if (eq(u8, name, "json=stream")) {
            o.json = true;
            o.progress = true;
        } else if (eq(u8, name, "version")) {
            var vb: [64]u8 = undefined;
            var fw = std.Io.File.stdout().writer(io, &vb);
            try fw.interface.print("tlz {s}\n", .{rt.version});
            try fw.interface.flush();
            return 0;
        } else if (eq(u8, name, "emit-zig")) {
            i += 1;
            if (i >= args.len) {
                bad = "--emit-zig needs a directory";
                break;
            }
            o.emit_dir = args[i];
        } else if (o.conform and (eq(u8, name, "trace") or eq(u8, name, "hidden") or eq(u8, name, "limit"))) {
            i += 1;
            if (i >= args.len) {
                bad = try std.fmt.allocPrint(a, "-{s} needs a value", .{name});
                break;
            }
            if (eq(u8, name, "trace")) o.trace = args[i] else if (eq(u8, name, "hidden")) {
                o.hidden = std.fmt.parseInt(u32, args[i], 10) catch {
                    bad = "-hidden needs a number";
                    break;
                };
            } else o.limit = std.fmt.parseInt(usize, args[i], 10) catch {
                bad = "-limit needs a number";
                break;
            };
        } else if (o.conform and eq(u8, name, "stutter")) {
            o.stutter = true;
        } else if (o.conform and eq(u8, name, "behavior")) {
            o.behavior = true;
        } else if (o.conform and eq(u8, name, "noconstraints")) {
            o.noconstraints = true;
        } else if (eq(u8, name, "stats")) {
            o.stats = true;
        } else if (eq(u8, name, "parse")) {
            o.parse_only = true;
        } else if (eq(u8, name, "json")) {
            o.json = true;
        } else if (eq(u8, name, "deadlock")) {
            o.no_deadlock = true;
        } else if (eq(u8, name, "coverage")) {
            o.coverage = true;
            // TLC's -coverage takes a number of minutes: accepted, ignored
            if (i + 1 < args.len) if (std.fmt.parseInt(u32, args[i + 1], 10)) |_| {
                i += 1;
            } else |_| {};
        } else if (eq(u8, name, "interp")) {
            o.mode = .interp;
        } else if (eq(u8, name, "compiled")) {
            o.mode = .compiled;
        } else if (eq(u8, name, "v") or eq(u8, name, "verbose")) {
            o.verbose = true;
        } else if (eq(u8, name, "help") or eq(u8, name, "h")) {
            var hb: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writer(io, &hb);
            try fw.interface.writeAll(if (o.conform) conform_usage else if (o.eval_mode) eval_usage else usage);
            try fw.interface.flush();
            return 0;
        } else {
            for (ignored_with_value) |n| if (eq(u8, name, n)) {
                i += 1;
                continue :args;
            };
            for (ignored_flags) |n| if (eq(u8, name, n)) continue :args;
            bad = try std.fmt.allocPrint(a, "unknown option {s}", .{x});
            bad_hint = hint.didYouMean(a, name, &known_options);
            break;
        }
    }
    const rep = Rep{ .a = a, .io = io, .json = o.json };
    if (bad) |msg| return rep.failAt("config", 151, .{ .hint = bad_hint orelse "see `tlz -help`" }, "{s}", .{msg});
    if (o.timeout) |t| o.deadline_ns = std.Io.Timestamp.now(io, .awake).nanoseconds + @as(i96, @intFromFloat(t * 1e9));
    if (o.conform) {
        if (o.spec == null or o.trace == null) {
            if (o.json) return rep.failAt("config", 1, .{ .hint = "tlz conform -trace FILE SPEC" }, "Missing {s}.", .{if (o.trace == null) "trace file (-trace FILE)" else "spec file"});
            var buf: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writer(io, &buf);
            try fw.interface.print("Error: Missing {s}.\n\n{s}", .{ if (o.trace == null) "trace file (-trace FILE)" else "spec file", conform_usage });
            try fw.interface.flush();
            return 1;
        }
        const pr = try a.create(Prep);
        const pc = try prepare(a, io, &o, rep, pr);
        if (pc != 0) return pc;
        return conform.run(a, io, &pr.p, .{ .trace = o.trace.?, .hidden = o.hidden, .stutter = o.stutter, .behavior = o.behavior, .limit = o.limit, .noconstraints = o.noconstraints, .json = o.json });
    }
    if (o.eval_mode) {
        if (o.spec == null or o.eval_expr == null) {
            if (o.json) return rep.failAt("config", 2, .{ .hint = "tlz eval [-config FILE] [-state STATE] [-json] SPEC 'EXPR'" }, "tlz eval needs a spec and an expression", .{});
            std.debug.print("{s}", .{eval_usage});
            return 2;
        }
        const pr = try a.create(Prep);
        const pc = try prepare(a, io, &o, rep, pr);
        if (pc != 0) return pc;
        return evalcmd.run(a, io, &pr.p, .{ .json = o.json, .expr_text = o.eval_expr.?, .has_state = o.eval_state != null }, pr.line_base);
    }
    if (o.spec == null) {
        if (o.json) return rep.failAt("config", 2, .{ .hint = "tlz [options] SPEC.tla (see tlz -help)" }, "no spec file given", .{});
        std.debug.print("{s}", .{usage});
        return 2;
    }

    if (o.coverage) {
        if (o.mode == .compiled) return rep.fail("config", 151, "-coverage needs the interpreter (it cannot be combined with -compiled)", .{});
        o.mode = .interp;
    }

    if (o.parse_only) {
        var failed: u8 = 0;
        for (paths.items) |path| {
            const src = std.Io.Dir.cwd().readFileAlloc(io, path, a, .limited(1 << 26)) catch {
                std.debug.print("FAIL {s}: file not found\n", .{path});
                failed = 150;
                continue;
            };
            var diag: parser.Diag = .{};
            if (parser.parse(a, src, &diag)) |m| {
                var pb: [512]u8 = undefined;
                var fw = std.Io.File.stdout().writer(io, &pb);
                try fw.interface.print("ok   {s}: {d} definitions\n", .{ path, m.defs.len });
                try fw.interface.flush();
            } else |_| {
                std.debug.print("FAIL {s}:{d}:{d}: {s} (near '{s}')\n", .{ path, diag.line, diag.col, diag.msg, diag.near });
                failed = 150;
            }
        }
        return failed;
    }
    if (paths.items.len > 1) return rep.failAt("config", 151, .{ .hint = "pass one SPEC file (or use --parse for several)" }, "unexpected extra spec argument '{s}'", .{paths.items[1]});

    if (o.emit_dir) |dir| {
        const pr = try a.create(Prep);
        const pc = try prepare(a, io, &o, rep, pr);
        if (pc != 0) return pc;
        if (notCompilable(pr)) |w| return rep.fail("semantic", 150, "cannot compile {s}: {s}", .{ pr.spath, w });
        var comp = try compile.Compiler.create(a, &pr.p);
        if (pr.prop_nodes.len > 0) comp.live = &pr.live;
        const code = compile.emit(&comp, pr.check_deadlock, pr.spath, pr.cpath) catch |e| switch (e) {
            error.CompileFailed => return rep.fail("semantic", 150, "{s}:{d}: {s}", .{ fileLine(pr.spath, comp.err_line).file, fileLine(pr.spath, comp.err_line).line, comp.err_msg }),
            else => return e,
        };
        const cwd = std.Io.Dir.cwd();
        cwd.createDirPath(io, dir) catch return rep.fail("semantic", 150, "cannot create {s}", .{dir});
        const sp = try std.fmt.allocPrint(a, "{s}/spec.zig", .{dir});
        const rp = try std.fmt.allocPrint(a, "{s}/rt.zig", .{dir});
        const gp = try std.fmt.allocPrint(a, "{s}/graph.zig", .{dir});
        cwd.writeFile(io, .{ .sub_path = sp, .data = code }) catch return rep.fail("semantic", 150, "cannot write {s}", .{sp});
        cwd.writeFile(io, .{ .sub_path = rp, .data = @embedFile("rt.zig") }) catch return rep.fail("semantic", 150, "cannot write {s}", .{rp});
        cwd.writeFile(io, .{ .sub_path = gp, .data = @embedFile("graph.zig") }) catch return rep.fail("semantic", 150, "cannot write {s}", .{gp});
        const blob = compile.constsBlob(&comp, pr.check_deadlock) catch return rep.fail("semantic", 150, "{s}", .{comp.err_msg});
        const bp = try std.fmt.allocPrint(a, "{s}/consts.bin", .{dir});
        cwd.writeFile(io, .{ .sub_path = bp, .data = blob }) catch return rep.fail("semantic", 150, "cannot write {s}", .{bp});
        std.debug.print("tlz: wrote {s} ({d} bytes)\n", .{ sp, code.len });
        return 0;
    }

    if (o.simulate) {
        const pr = try a.create(Prep);
        const pc = try prepare(a, io, &o, rep, pr);
        if (pc != 0) return pc;
        return runSim(a, io, &o, pr);
    }
    if (o.mode == .interp) {
        const pr = try a.create(Prep);
        const pc = try prepare(a, io, &o, rep, pr);
        if (pc != 0) return pc;
        return runInterp(a, io, &o, pr, o.budget, null, null);
    }
    return hybrid(init, &o);
}
