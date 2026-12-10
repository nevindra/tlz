const std = @import("std");
const ast = @import("ast.zig");
const parser = @import("parser.zig");
const cfgp = @import("cfg.zig");
const E = @import("eval.zig");
const V = @import("value.zig");
const check = @import("check.zig");
const compile = @import("compile.zig");
const L = @import("liveness.zig");
const rt = @import("rt.zig");
const conform = @import("conform.zig");

const usage =
    \\tlz: explicit-state model checker for a TLA+ subset (TLC-compatible command line)
    \\
    \\Usage: tlz [check] [options] SPEC[.tla]
    \\
    \\  -config FILE        configuration file (default: SPEC.cfg)
    \\  -workers N|auto     search with N threads (default: one per core)
    \\  -deadlock           do not check for deadlock (overrides the cfg)
    \\  -json               print one JSON result object (the last line of stdout) instead of
    \\                      TLC-style text
    \\  -budget SECS        how long the interpreter may try before the spec is compiled
    \\                      (default 2; with -interp: give up with exit 99 after SECS)
    \\  -interp             interpreter only         -compiled   compiled only
    \\  -v                  say which path was taken (stderr), also with -json
    \\  -coverage [N]       per action (the disjuncts of Next, named by the operator they call):
    \\                      distinct new states found and successors generated, and a warning for
    \\                      actions that never fired; also in -json. N is ignored. Interpreter only.
    \\  -fp N, -metadir DIR, -depth N, -seed N, -aril N, -lncheck M, -store S
    \\                      accepted and ignored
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
    \\  tlz --parse Spec.tla...        parse only
    \\  tlz --emit-zig DIR [-config FILE.cfg] Spec.tla
    \\                                 write DIR/spec.zig, rt.zig, graph.zig, consts.bin (a compiled checker)
    \\  tlz --stats ...                per-level statistics (stderr)
    \\
    \\cfg: SPECIFICATION/INIT/NEXT, CONSTANT(S), INVARIANT(S), PROPERTY, CHECK_DEADLOCK, CONSTRAINT(S),
    \\ACTION_CONSTRAINT(S) (TLC semantics: a successor outside the model is counted as generated and
    \\checked against the invariants, but not stored, so never expanded; not with PROPERTY).
    \\ASSUME statements are evaluated once the constants are bound. TLC module: :> @@ Print PrintT
    \\Assert ToString TLCGet("level") Permutations SortSeq (interpreter; the compiler refuses them).
    \\
    \\Exit codes: 0 success, 10 assumption false or not evaluable, 11 deadlock, 12 safety (invariant),
    \\13 liveness, 150 parse/semantic error, 151 config error, 255 evaluation error,
    \\99 over the -budget (-interp only).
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
};

/// Reports a problem that stops the run before (or instead of) a search.
const Rep = struct {
    a: std.mem.Allocator,
    io: std.Io,
    json: bool,

    /// kind: "parse", "config" or "semantic" (as everystate's setup-error).
    fn fail(r: Rep, kind: []const u8, code: u8, comptime fmt: []const u8, args: anytype) u8 {
        const msg = std.fmt.allocPrint(r.a, fmt, args) catch "out of memory";
        if (r.json) {
            rt.jsonSetupError(r.io, kind, msg);
        } else std.debug.print("Error: {s}\n", .{msg});
        return code;
    }

    /// An ASSUME that is false (status "assumption") or cannot be evaluated
    /// (status "error"): TLC's exit code 10 either way.
    fn assume(r: Rep, status: []const u8, msg: []const u8) u8 {
        if (r.json) {
            var buf: [2048]u8 = undefined;
            var fw = std.Io.File.stdout().writer(r.io, &buf);
            const w = &fw.interface;
            w.print("{{\"status\":\"{s}\",\"message\":", .{status}) catch return 10;
            rt.jsonStr(w, msg) catch return 10;
            w.writeAll(",\"generated\":0,\"distinct\":0,\"queue\":0,\"depth\":0}\n") catch return 10;
            w.flush() catch return 10;
        } else std.debug.print("Error: {s}\n", .{msg});
        return 10;
    }
};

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
    return switch (d.body.data) {
        .conj => |xs| for (xs) |x| {
            if (x.data == .unop and x.data.unop.op == .box) break true;
            if (x.data == .fairness) break true;
            if (isFairnessPart(x)) break true;
        } else false,
        .unop => |u| u.op == .box,
        .fairness => true,
        else => isFairnessPart(d.body),
    };
}

/// A conjunct of a SPECIFICATION that is only fairness: WF/SF, possibly under \A.
fn isFairnessPart(n: *ast.Node) bool {
    return switch (n.data) {
        .fairness => true,
        .forall => |q| isFairnessPart(q.body),
        .conj => |xs| for (xs) |x| {
            if (!isFairnessPart(x)) break false;
        } else true,
        .ident => |x| x.ref == .op and x.ref.op.params.len == 0 and isFairnessPart(x.ref.op.body),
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
};

fn exists(io: std.Io, path: []const u8) bool {
    std.Io.Dir.cwd().access(io, path, .{}) catch return false;
    return true;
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

    const src = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 26)) catch
        return rep.fail("semantic", 150, "Cannot find source file for module {s} ({s}).", .{ std.fs.path.stem(spath), spath });
    const csrc = std.Io.Dir.cwd().readFileAlloc(io, cpath, a, .limited(1 << 22)) catch
        return rep.fail("config", 151, "TLC encountered the following error reading the configuration file {s}:\nFile not found.", .{cpath});

    var diag: parser.Diag = .{};
    const module = parser.parse(a, src, &diag) catch
        return rep.fail("parse", 150, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, diag.line, diag.col, diag.msg, diag.near });
    var cerr: []const u8 = "";
    const cfg = cfgp.parse(a, csrc, &cerr) catch return rep.fail("config", 151, "{s}: {s}", .{ cpath, cerr });
    if (cfg.unsupported) |w| return rep.fail("config", 151, "{s}: {s} is not supported yet", .{ cpath, w });
    pr.cfg = cfg;
    pr.check_deadlock = cfg.check_deadlock and !o.no_deadlock;

    pr.p = E.Program{ .a = a, .m = module, .var_names = module.variables };
    const p = &pr.p;
    // resolve every definition
    var r = E.Resolver{ .p = p };
    for (p.m.defs, 0..) |d, i| d.cov_id = @intCast(i + 1);
    for (p.m.defs) |d| r.def(d) catch return rep.fail("semantic", 150, "{s}:{d}: {s}", .{ spath, p.err_line, p.err_msg });
    for (p.m.assumes) |as| r.node(as.node) catch return rep.fail("semantic", 150, "{s}:{d}: {s}", .{ spath, p.err_line, p.err_msg });
    // constants after the spec's strings, so their ids do not depend on the cfg
    p.consts = try a.alloc(V.Value, p.m.constants.len);
    for (p.m.constants, p.consts) |name, *slot| {
        const cv = for (cfg.constants.items) |c| {
            if (std.mem.eql(u8, c.name, name)) break c.val;
        } else return rep.fail("config", 151, "constant {s} has no value in {s}", .{ name, cpath });
        slot.* = try toValue(p, cv);
    }

    // Init and Next
    var init_node: *ast.Node = undefined;
    var next_node: *ast.Node = undefined;
    if (cfg.specification) |spec_name| {
        const sd = p.m.findDef(spec_name) orelse return rep.fail("config", 151, "The specification {s} specified in the configuration file\nis not defined in the specification.", .{spec_name});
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
        if (!found_next or inits.items.len == 0) return rep.fail("config", 151, "{s} is not of the form Init /\\ [][Next]_vars", .{spec_name});
        if (inits.items.len == 1) init_node = inits.items[0] else {
            init_node = try a.create(ast.Node);
            init_node.* = .{ .line = sd.line, .data = .{ .conj = try inits.toOwnedSlice(a) } };
        }
    } else {
        init_node = try identNode(a, cfg.init orelse return rep.fail("config", 151, "cfg has neither SPECIFICATION nor INIT", .{}));
        next_node = try identNode(a, cfg.next orelse return rep.fail("config", 151, "cfg has no NEXT", .{}));
        r.node(init_node) catch return rep.fail("config", 151, "{s}", .{p.err_msg});
        r.node(next_node) catch return rep.fail("config", 151, "{s}", .{p.err_msg});
    }
    p.init = init_node;
    p.next = next_node;

    const invs = try a.alloc(*ast.Node, cfg.invariants.items.len);
    for (cfg.invariants.items, invs) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.fail("config", 151, "The invariant {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    p.invariants = invs;
    p.invariant_names = cfg.invariants.items;
    pr.invs = invs;
    const prop_nodes = try a.alloc(*ast.Node, cfg.properties.items.len);
    for (cfg.properties.items, prop_nodes) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.fail("config", 151, "The property {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    pr.prop_nodes = prop_nodes;
    const cons = try a.alloc(*ast.Node, cfg.constraints.items.len);
    for (cfg.constraints.items, cons) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.fail("config", 151, "The constraint {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    p.constraints = cons;
    p.constraint_names = cfg.constraints.items;
    const acons = try a.alloc(*ast.Node, cfg.action_constraints.items.len);
    for (cfg.action_constraints.items, acons) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.fail("config", 151, "The action constraint {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    p.action_constraints = acons;
    p.action_constraint_names = cfg.action_constraints.items;
    if (prop_nodes.len > 0 and (cons.len > 0 or acons.len > 0))
        return rep.fail("config", 151, "{s}: PROPERTY together with CONSTRAINT / ACTION_CONSTRAINT is not supported", .{cpath});

    // Evaluate constant-level zero-arity definitions once.
    for (p.m.defs) |d| {
        if (d.params.len != 0 or d.fn_binds != null) continue;
        if (E.readsState(d.body)) continue;
        var c = E.Ctx{ .p = p, .a = a, .next = &.{} };
        const v = c.eval(d.body, null) catch continue;
        const slot = try a.create(V.Value);
        slot.* = v;
        d.cached = slot;
    }

    // ASSUME statements, now that the constants are bound (TLC: exit 10)
    for (p.m.assumes) |as| {
        if (E.readsState(as.node)) return rep.fail("semantic", 150, "{s}:{d}: an ASSUME cannot refer to a variable", .{ spath, as.l1 });
        const loc = try std.fmt.allocPrint(a, "line {d}, col {d} to line {d}, col {d} of module {s}", .{ as.l1, as.c1, as.l2, as.c2, p.m.name });
        var c = E.Ctx{ .p = p, .a = a, .next = &.{} };
        const ok = c.evalBool(as.node, null) catch
            return rep.assume("error", try std.fmt.allocPrint(a, "Evaluating assumption {s} failed.\n{s}", .{ loc, c.err_msg }));
        if (!ok) return rep.assume("assumption", try std.fmt.allocPrint(a, "Assumption {s} is false.", .{loc}));
    }

    // Fold closed constant subexpressions everywhere.
    for (p.m.defs) |d| {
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
                error.Unsupported => return rep.fail("config", 151, "{s}: {s}", .{ cpath, lc.err }),
                else => return e,
            };
        }
        if (lc.fair.items.len > L.max_fair) return rep.fail("config", 151, "{s}: more than {d} fairness conditions", .{ cpath, L.max_fair });
        for (prop_nodes, cfg.properties.items) |n, name| {
            lc.name = name;
            lc.prop(n, null) catch |e| switch (e) {
                error.Unsupported => return rep.fail("config", 151, "{s}: {s}", .{ cpath, lc.err }),
                else => return e,
            };
        }
        pr.live = lc.finish();
    }
    return 0;
}

/// The compiled program for a prepared spec: Zig source and the cfg's constants.
const Emitted = struct { code: []const u8, blob: []const u8 };

fn emitZig(a: std.mem.Allocator, pr: *Prep, why: *[]const u8) ?Emitted {
    var comp = compile.Compiler.create(a, &pr.p) catch |e| {
        why.* = @errorName(e);
        return null;
    };
    if (pr.prop_nodes.len > 0) comp.live = &pr.live;
    const code = compile.emit(&comp, pr.check_deadlock, pr.spath, pr.cpath) catch |e| {
        why.* = if (e == error.CompileFailed) std.fmt.allocPrint(a, "{s}:{d}: {s}", .{ pr.spath, comp.err_line, comp.err_msg }) catch "compile failed" else @errorName(e);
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

fn writeState(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, st: []const V.Value) !void {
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

fn jsonResult(a: std.mem.Allocator, w: *std.Io.Writer, p: *const E.Program, res: check.Result, coverage: bool) !void {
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
        .property => try w.writeAll("\"liveness\""),
        .eval_error => try w.writeAll("\"error\""),
        .budget => try w.writeAll("\"budget\""),
    }
    if (res.outcome == .invariant or res.outcome == .property) {
        try w.writeAll(",\"name\":");
        try rt.jsonStr(w, res.bad_invariant);
    }
    if (res.outcome == .eval_error) {
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, res.err_msg);
    }
    // like everystate, a violation in an initial state counts that state
    const at_init = res.outcome == .invariant and trace != null and trace.?.len == 1;
    try w.print(",\"generated\":{d},\"distinct\":{d},\"queue\":{d},\"depth\":{d}", .{ res.generated, if (at_init) 1 else res.distinct, if (at_init) 1 else res.queue_left, if (at_init) 1 else if (res.outcome == .invariant and trace != null) trace.?.len else res.depth });
    if (res.outcome == .property) {
        if (res.back_to) |k| try w.print(",\"loopTo\":{d}", .{k}) else try w.writeAll(",\"loopTo\":-1");
    }
    if (trace) |tr| {
        try w.writeAll(",\"trace\":[");
        for (tr, 0..) |st, k| {
            if (k > 0) try w.writeByte(',');
            if (k == 0) try w.writeAll("{\"action\":null,\"state\":") else {
                try w.writeAll("{\"action\":");
                try rt.jsonStr(w, if (res.trace_labels) |ls| E.labelName(p, ls[k], a) else "Next");
                try w.writeAll(",\"state\":");
            }
            try writeState(a, w, p, st);
            try w.writeByte('}');
        }
        try w.writeByte(']');
    }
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
    };
}

/// Runs the interpreter and prints its verdict. With `budget_silent`, going over
/// the budget prints nothing (the caller carries on) and sets `over`.
fn runInterp(a: std.mem.Allocator, io: std.Io, o: *const Opts, pr: *Prep, budget: ?f64, over: ?*bool, path_note: ?[]const u8) !u8 {
    const t0 = std.Io.Timestamp.now(io, .awake);
    const p = &pr.p;
    const live: ?*const L.Live = if (pr.prop_nodes.len > 0) &pr.live else null;
    if (over == null and !o.json) std.debug.print("tlz: checking {s} with {s} on {d} worker(s)\n", .{ pr.spath, pr.cpath, o.workers });
    const res = check.run(p, .{ .threads = o.workers, .check_deadlock = pr.check_deadlock, .io = io, .stats = o.stats, .budget_s = budget, .live = live, .coverage = o.coverage }) catch |e| {
        const rep = Rep{ .a = a, .io = io, .json = o.json };
        return rep.fail("semantic", 255, "{s}", .{@errorName(e)});
    };
    if (res.outcome == .budget) {
        if (over) |f| {
            f.* = true;
            return 99;
        }
        std.debug.print("tlz: over the {d} s budget at depth {d}\n", .{ budget.?, res.depth });
        return 99;
    }
    const secs = secsSince(io, t0);
    const code = exitCode(res);
    if (path_note) |n| note(o, "{s}", .{n});

    var buf: [4096]u8 = undefined;
    if (o.json) {
        var fw = std.Io.File.stdout().writer(io, &buf);
        try jsonResult(a, &fw.interface, p, res, o.coverage);
        try fw.interface.flush();
        return code;
    }
    var fw = std.Io.File.stderr().writer(io, &buf);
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
        },
        .budget => unreachable,
        .eval_error => try w.print("Error: {s}:{d}: {s}\n", .{ pr.spath, res.err_line, res.err_msg }),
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
    try w.print("Finished in {d:.2} s ({d:.1} M states/s).\n", .{ secs, @as(f64, @floatFromInt(res.generated)) / secs / 1e6 });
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
        .signal => |s| @intCast(128 + @as(u32, @intFromEnum(s)) % 128),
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

fn runBinary(a: std.mem.Allocator, io: std.Io, o: *const Opts, bin: []const u8, consts: []const u8) !u8 {
    var argv: std.ArrayList([]const u8) = .empty;
    try argv.appendSlice(a, &.{ bin, "-workers", try std.fmt.allocPrint(a, "{d}", .{o.workers}), "-consts", consts });
    if (o.json) try argv.append(a, "-json");
    var child = std.process.spawn(io, .{ .argv = argv.items }) catch |e| {
        const rep = Rep{ .a = a, .io = io, .json = o.json };
        return rep.fail("semantic", 255, "cannot run {s}: {s}", .{ bin, @errorName(e) });
    };
    return childCode(try child.wait(io));
}

/// Builds the binary for spec.zig/rt.zig into `<cache>/<hash>/spec`; null if zig fails.
fn buildBinary(a: std.mem.Allocator, io: std.Io, cache: []const u8, hash: []const u8, em: Emitted) !?[]const u8 {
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
        .argv = &.{ "zig", "build-exe", "-OReleaseFast", "spec.zig" },
        .cwd = .{ .path = tmp },
        .stdin = .ignore,
        .stdout = .ignore,
        .stderr = .inherit,
    }) catch {
        cwd.deleteTree(io, tmp) catch {};
        return null;
    };
    const ok = childCode(try child.wait(io)) == 0;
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

fn hybrid(init: std.process.Init, o: *Opts) !u8 {
    const io = init.io;
    const rep = Rep{ .a = init.arena.allocator(), .io = io, .json = o.json };
    // scratch memory for everything the compiler touches
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const epr = try a.create(Prep);
    const pc = try prepare(a, io, o, rep, epr);
    if (pc != 0) return pc;
    var why: []const u8 = "";
    const em = emitZig(a, epr, &why);
    if (em == null) {
        if (o.mode == .compiled) return rep.fail("semantic", 150, "cannot compile {s}: {s}", .{ epr.spath, why });
        note(o, "path=interp (not compiled: {s})", .{why[0..@min(why.len, 120)]});
        return runInterp(a, io, o, epr, o.budget, null, null);
    }
    const e = em.?;

    // the cache
    const env = init.environ_map;
    var cache: []const u8 = undefined;
    if (env.get("TLZ_CACHE")) |c| {
        cache = c;
    } else if (env.get("HOME")) |h| {
        cache = try std.fmt.allocPrint(a, "{s}/.cache/tlz", .{h});
    } else cache = "/tmp/tlz-cache";
    if (!std.fs.path.isAbsolute(cache)) {
        const cwd_path = try std.process.currentPathAlloc(io, a);
        cache = try std.fs.path.join(a, &.{ cwd_path, cache });
    }
    var dg: [32]u8 = undefined;
    var sha = std.crypto.hash.sha2.Sha256.init(.{});
    sha.update(e.code);
    sha.update(@embedFile("rt.zig"));
    sha.update(@embedFile("graph.zig"));
    sha.final(&dg);
    var hh: [16]u8 = undefined;
    hex(&hh, dg[0..8]);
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
        bin = try buildBinary(a, io, cache, hash, e);
        build_s = secsSince(io, t0);
        if (bin == null) {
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
    return runBinary(a, io, o, bin.?, cpath);
}

// ------------------------------------------------------------------- main

/// Options that take a value and are accepted for TLC compatibility, then ignored.
const ignored_with_value = [_][]const u8{ "fp", "metadir", "depth", "seed", "aril", "lncheck", "store", "checkpoint", "recover", "dumpTrace", "tool-dir" };
const ignored_flags = [_][]const u8{ "tool", "terse", "nowarning", "cleanup", "gzip", "difftrace", "continue", "noTE", "generateSpecTE", "colorize" };

pub fn main(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);

    var o = Opts{ .workers = std.Thread.getCpuCount() catch 1 };
    var paths: std.ArrayList([]const u8) = .empty;
    var i: usize = 1;
    if (i < args.len and std.mem.eql(u8, args[i], "check")) i += 1 else if (i < args.len and std.mem.eql(u8, args[i], "conform")) {
        o.conform = true;
        i += 1;
    }
    // setup problems found while reading the options
    var bad: ?[]const u8 = null;
    args: while (i < args.len) : (i += 1) {
        const x = args[i];
        if (x.len < 2 or x[0] != '-') {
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
            o.budget = std.fmt.parseFloat(f64, args[i]) catch {
                bad = "-budget needs a number of seconds";
                break;
            };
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
            std.debug.print("{s}", .{if (o.conform) conform_usage else usage});
            return 0;
        } else {
            for (ignored_with_value) |n| if (eq(u8, name, n)) {
                i += 1;
                continue :args;
            };
            for (ignored_flags) |n| if (eq(u8, name, n)) continue :args;
            bad = try std.fmt.allocPrint(a, "unknown option {s}", .{x});
            break;
        }
    }
    const rep = Rep{ .a = a, .io = io, .json = o.json };
    if (bad) |msg| return rep.fail("config", 151, "{s}", .{msg});
    if (o.conform) {
        if (o.spec == null or o.trace == null) {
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
    if (o.spec == null) {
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
            const src = try std.Io.Dir.cwd().readFileAlloc(io, path, a, .limited(1 << 26));
            var diag: parser.Diag = .{};
            if (parser.parse(a, src, &diag)) |m| {
                std.debug.print("ok   {s}: {d} definitions\n", .{ path, m.defs.len });
            } else |_| {
                std.debug.print("FAIL {s}:{d}:{d}: {s} (near '{s}')\n", .{ path, diag.line, diag.col, diag.msg, diag.near });
                failed = 150;
            }
        }
        return failed;
    }

    if (o.emit_dir) |dir| {
        const pr = try a.create(Prep);
        const pc = try prepare(a, io, &o, rep, pr);
        if (pc != 0) return pc;
        var comp = try compile.Compiler.create(a, &pr.p);
        if (pr.prop_nodes.len > 0) comp.live = &pr.live;
        const code = compile.emit(&comp, pr.check_deadlock, pr.spath, pr.cpath) catch |e| switch (e) {
            error.CompileFailed => return rep.fail("semantic", 150, "{s}:{d}: {s}", .{ pr.spath, comp.err_line, comp.err_msg }),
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

    if (o.mode == .interp) {
        const pr = try a.create(Prep);
        const pc = try prepare(a, io, &o, rep, pr);
        if (pc != 0) return pc;
        return runInterp(a, io, &o, pr, o.budget, null, null);
    }
    return hybrid(init, &o);
}
