//! Spec and configuration preparation: parsing, module flattening, cfg
//! overrides, name resolution, constant folding, assumption checking,
//! liveness compilation, and Zig code emission.

const std = @import("std");
const ast = @import("ast.zig");
const parser = @import("parser.zig");
const modules = @import("modules.zig");
const cfgp = @import("cfg.zig");
const E = @import("eval.zig");
const byname = @import("byname.zig");
const V = @import("value.zig");
const L = @import("liveness.zig");
const Sym = @import("symmetry.zig");
const reduce = @import("reduce.zig");
const compile = @import("compile.zig");
const evalcmd = @import("evalcmd.zig");
const hint = @import("hint.zig");
const format = @import("format.zig");
const cache = @import("cache.zig");
const tlz_parse = @import("tlz_parse.zig");
const tlz_type = @import("tlz_type.zig");
const tlz_lower = @import("tlz_lower.zig");
const lock = @import("lock.zig");

const Loc = format.Loc;
const Rep = format.Rep;

/// Minimal options needed to prepare a spec + cfg.
pub const Opts = struct {
    spec: ?[]const u8 = null,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    workers: usize = 1,
    no_deadlock: bool = false,
    simulate: bool = false,
    seed: ?u64 = null,
    eval_mode: bool = false,
    eval_expr: ?[]const u8 = null,
    eval_state: ?[]const u8 = null,
    search_paths: []const []const u8 = &.{},
    auto_symmetry: bool = false,
    auto_canonicalize: bool = false,
    por: bool = false,
    profile: ?[]const u8 = null,
    require_lock: bool = false,
    strict_pack: bool = false,
    skip_lock: bool = false,
    inductive_type: ?[]const u8 = null,
    inv_overrides: []const []const u8 = &.{},
};

/// Everything the interpreter and the compiler need, built from a spec and its cfg.
pub const Prep = struct {
    p: E.Program,
    cfg: cfgp.Config,
    spath: []const u8,
    cpath: []const u8,
    invs: []*ast.Node,
    prop_nodes: []*ast.Node,
    live: L.Live,
    check_deadlock: bool,
    auto_sym_orbits: usize = 0,
    order_dep_builtin: ?[]const u8 = null,
    /// tlz eval: the first line of the appended definitions (0: none)
    line_base: u32 = 0,
    /// `.tlz` surface language metadata (null for `.tla` specs)
    surface: ?tlz_lower.SurfaceMap = null,
    tlz_checked: ?*tlz_type.CheckedSpec = null,
    lowered_tla: ?[]const u8 = null,
    lowered_cfg: ?[]const u8 = null,
    lock_status: ?lock.VerifyStatus = null,
    strict_pack: bool = false,
    strict_pack_err: bool = false,
    inductive: bool = false,
    orig_init: ?*ast.Node = null,

    pub fn deinit(pr: *Prep) void {
        pr.p.deinit();
    }
};

/// Line and column (1-based) of the first whole-word occurrence of `word` in
/// `src` at or after line `from` (skips \* and (* *) comments and strings).
pub fn findWord(src: []const u8, word: []const u8, from: u32) ?struct { line: u32, col: u32 } {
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
            i += 1;
            col += 1;
            while (i < src.len and src[i] != '"' and src[i] != '\n') : (i += 1) {
                if (src[i] == '\\') {
                    i += 1;
                    col += 1;
                }
                col += 1;
            }
            if (i < src.len and src[i] == '\n') i -= 1 else col += 1;
            continue;
        }
        if (ch == '(' and i + 1 < src.len and src[i + 1] == '*') {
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

pub fn parseHint(near: []const u8) ?[]const u8 {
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
    const fl = ast.fileLine(p.src_files, spath, p.err_line);
    const src = if (ast.fileOf(p.src_files, p.err_line)) |f| f.src else src0;
    var l = Loc{ .file = fl.file, .line = fl.line, .hint = p.err_hint };
    if (p.err_name.len > 0) if (findWord(src, p.err_name, fl.line)) |pos| if (pos.line == fl.line) {
        l.col = pos.col;
    };
    return l;
}

pub fn toValue(p: *E.Program, c: cfgp.CValue) !V.Value {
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
/// Loads EXTENDS/INSTANCE modules into `module_m` and appends their sources to `files`.
pub fn loadModules(a: std.mem.Allocator, io: std.Io, rep: Rep, spath: []const u8, search_paths: []const []const u8, m: *ast.Module, files: *std.ArrayList(ast.SrcFile)) !u8 {
    var l = modules.Loader{ .a = a, .io = io, .dir = std.fs.path.dirname(spath), .search_paths = search_paths, .files = files };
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

pub fn resolveTlzLawsFile(
    a: std.mem.Allocator,
    io: std.Io,
    spec_path: []const u8,
    follows: []const u8,
    imports: []const []const u8,
    search_paths: []const []const u8,
) !?struct { path: []const u8, src: []const u8 } {
    const dir = std.fs.path.dirname(spec_path);
    var cands: std.ArrayList([]const u8) = .empty;
    // 1. Explicit imports first
    for (imports) |imp| {
        const with_ext = if (std.mem.endsWith(u8, imp, ".tlz")) imp else try std.fmt.allocPrint(a, "{s}.tlz", .{imp});
        if (dir) |d| try cands.append(a, try std.fmt.allocPrint(a, "{s}/{s}", .{ d, with_ext }));
        try cands.append(a, with_ext);
    }
    // 2. `<dir>/<follows>.tlz` and `<dir>/LAWS.tlz`
    if (dir) |d| {
        try cands.append(a, try std.fmt.allocPrint(a, "{s}/{s}.tlz", .{ d, follows }));
        try cands.append(a, try std.fmt.allocPrint(a, "{s}/LAWS.tlz", .{d}));
    } else {
        try cands.append(a, try std.fmt.allocPrint(a, "{s}.tlz", .{follows}));
        try cands.append(a, "LAWS.tlz");
    }
    for (search_paths) |sp| {
        try cands.append(a, try std.fmt.allocPrint(a, "{s}/{s}.tlz", .{ sp, follows }));
        try cands.append(a, try std.fmt.allocPrint(a, "{s}/LAWS.tlz", .{sp}));
    }
    for (cands.items) |cand| {
        const src = std.Io.Dir.cwd().readFileAlloc(io, cand, a, .limited(1 << 24)) catch continue;
        // Confirm it declares `laws <follows>:` (or matches path)
        return .{ .path = cand, .src = src };
    }
    return null;
}

/// Loads, parses, type-checks, and optionally lock-checks a `.tlz` spec from disk.
pub fn loadTlz(a: std.mem.Allocator, io: std.Io, o: Opts, rep: Rep, spath: []const u8, pr: *Prep) !u8 {
    const src0 = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 24)) catch
        return rep.failAt("semantic", 150, .{ .file = spath }, "Cannot read .tlz specification file '{s}'.", .{spath});

    var pdiag = tlz_parse.Diag{};
    const sf_ptr = try a.create(tlz_parse.File);
    sf_ptr.* = tlz_parse.parse(a, src0, &pdiag) catch |e| switch (e) {
        error.ParseFailed => return rep.failAt("parse", 150, .{ .file = spath, .line = pdiag.line, .col = pdiag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, pdiag.line, pdiag.col, pdiag.msg, pdiag.near }),
        else => return e,
    };

    var lf_ptr: ?*tlz_parse.File = null;
    var lf_path: ?[]const u8 = null;
    if (sf_ptr.follows) |fl| {
        const found = (try resolveTlzLawsFile(a, io, spath, fl, sf_ptr.imports, o.search_paths)) orelse
            return rep.failAt("semantic", 150, .{ .file = spath, .line = sf_ptr.line, .hint = "create LAWS.tlz or <LawsName>.tlz next to the spec (or pass -I DIR)" }, "cannot find followed laws module '{s}'", .{fl});
        var ldiag = tlz_parse.Diag{};
        const lp = try a.create(tlz_parse.File);
        lp.* = tlz_parse.parse(a, found.src, &ldiag) catch |e| switch (e) {
            error.ParseFailed => return rep.failAt("parse", 150, .{ .file = found.path, .line = ldiag.line, .col = ldiag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ found.path, ldiag.line, ldiag.col, ldiag.msg, ldiag.near }),
            else => return e,
        };
        lf_ptr = lp;
        lf_path = found.path;
    }

    var tdiag = tlz_type.Diag{};
    const cs_ptr = try a.create(tlz_type.CheckedSpec);
    cs_ptr.* = tlz_type.check(a, sf_ptr, spath, lf_ptr, lf_path, &tdiag) catch |e| switch (e) {
        error.TypeFailed => return rep.failAt("semantic", 150, .{ .file = tdiag.file, .line = tdiag.line, .col = tdiag.col, .hint = tdiag.hint }, "{s}:{d}:{d}: {s}", .{ tdiag.file, tdiag.line, tdiag.col, tdiag.msg }),
        else => return e,
    };
    pr.tlz_checked = cs_ptr;

    if (!o.skip_lock) {
        const lst = try lock.verify(a, io, cs_ptr, o.require_lock);
        pr.lock_status = lst;
        if (!lst.ok) {
            if (rep.json) {
                if (rep.out_w) |w| {
                    try lock.writeLockStatusJson(w, lst);
                } else {
                    try lock.printLockStatusJson(io, lst);
                }
            } else if (rep.err_w) |ew| {
                try ew.print("Error: LAW TAMPERED: {s}\n", .{lst.reason orelse "lock mismatch"});
            } else {
                std.debug.print("Error: LAW TAMPERED: {s}\n", .{lst.reason orelse "lock mismatch"});
            }
            return 14;
        }
    }

    var ldiag = tlz_lower.Diag{};
    const lowered = tlz_lower.lower(a, cs_ptr, o.profile, &ldiag) catch |e| switch (e) {
        error.LowerFailed => return rep.failAt("semantic", 150, .{ .file = ldiag.file, .line = ldiag.line, .col = ldiag.col, .hint = ldiag.hint }, "{s}:{d}:{d}: {s}", .{ ldiag.file, ldiag.line, ldiag.col, ldiag.msg }),
        else => return e,
    };
    pr.surface = lowered.surface;
    pr.lowered_tla = lowered.tla_src;
    pr.lowered_cfg = lowered.cfg_src;
    pr.strict_pack = o.strict_pack;

    const csrc = o.cfg_content orelse lowered.cfg_src;
    const cpath = if (o.cfg_content != null) "<stdin>" else o.cfg_path orelse spath;
    const rc = try prepareBuffers(a, io, o, rep, spath, cpath, lowered.tla_src, csrc, pr);
    if (rc == 0) {
        const tv = try a.alloc(bool, pr.p.var_names.len);
        for (pr.p.var_names, 0..) |vn, vi| tv[vi] = lowered.surface.isTableVar(vn);
        pr.p.table_vars = tv;
    }
    return rc;
}

/// Parses, resolves and checks the spec and cfg from disk. 0 when `pr` is ready,
/// else the exit code (the problem has been reported via `rep`).
pub fn prepare(a: std.mem.Allocator, io: std.Io, o: Opts, rep: Rep, pr: *Prep) !u8 {
    pr.strict_pack = o.strict_pack;
    pr.strict_pack_err = false;
    pr.surface = null;
    pr.tlz_checked = null;
    pr.lowered_tla = null;
    pr.lowered_cfg = null;
    pr.lock_status = null;

    const arg = o.spec.?;
    if (std.mem.endsWith(u8, arg, ".tlz")) {
        return loadTlz(a, io, o, rep, arg, pr);
    }
    var base = arg;
    var spath = arg;
    if (std.mem.endsWith(u8, arg, ".tla")) {
        base = arg[0 .. arg.len - 4];
    } else {
        const tlz_cand = try std.fmt.allocPrint(a, "{s}.tlz", .{arg});
        const tla_cand = try std.fmt.allocPrint(a, "{s}.tla", .{arg});
        if (cache.exists(io, tla_cand)) {
            spath = tla_cand;
        } else if (cache.exists(io, tlz_cand)) {
            return loadTlz(a, io, o, rep, tlz_cand, pr);
        } else if (!cache.exists(io, arg)) {
            spath = tla_cand;
        }
    }
    const cpath = if (o.cfg_content != null) "<stdin>" else o.cfg_path orelse try std.fmt.allocPrint(a, "{s}.cfg", .{base});

    const src0 = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 26)) catch
        return rep.failAt("semantic", 150, .{ .file = spath, .hint = "tlz reads SPEC.tla (and SPEC.cfg next to it) or SPEC.tlz; check the path" }, "Cannot find source file for module {s} ({s}).", .{ std.fs.path.stem(spath), spath });
    const csrc = o.cfg_content orelse (std.Io.Dir.cwd().readFileAlloc(io, cpath, a, .limited(1 << 22)) catch if (o.eval_mode) @as([]const u8, "") else return rep.failAt("config", 151, .{ .file = cpath, .hint = "write a cfg with INIT and NEXT (or SPECIFICATION) next to the spec, or pass -config FILE" }, "TLC encountered the following error reading the configuration file {s}:\nFile not found.", .{cpath}));

    return prepareBuffers(a, io, o, rep, spath, cpath, src0, csrc, pr);
}

/// Parses, resolves and checks in-memory TLA+ and CFG sources.
/// `io` is optional (only needed if the spec EXTENDS/INSTANCEs external files on disk).
pub fn prepareBuffers(
    a: std.mem.Allocator,
    io: ?std.Io,
    o: Opts,
    rep: Rep,
    spath: []const u8,
    cpath: []const u8,
    src0: []const u8,
    csrc: []const u8,
    pr: *Prep,
) !u8 {
    pr.spath = spath;
    pr.cpath = cpath;

    var src = src0;
    pr.line_base = 0;
    if (o.eval_expr) |ex| {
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

    var diag: parser.Diag = .{};
    const module = parser.parse(a, src, &diag) catch {
        if (pr.line_base > 0 and diag.line >= pr.line_base)
            return rep.failAt("parse", 150, .{ .file = if (diag.line == pr.line_base) "<state>" else "<expr>", .hint = "check the expression's syntax" }, "in the {s}: {s} (near '{s}')", .{ if (diag.line == pr.line_base) "-state" else "expression", diag.msg, diag.near });
        return rep.failAt("parse", 150, .{ .file = spath, .line = diag.line, .col = diag.col, .hint = parseHint(diag.near) }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, diag.line, diag.col, diag.msg, diag.near });
    };
    var module_m = module;
    var files: std.ArrayList(ast.SrcFile) = .empty;
    try files.append(a, .{ .path = spath, .module = module.name, .src = src });
    if (io) |real_io| {
        const code = try loadModules(a, real_io, rep, spath, o.search_paths, &module_m, &files);
        if (code != 0) return code;
    }
    const src_files = files.items;

    var cdiag: cfgp.Diag = .{};
    var cfg = cfgp.parse(a, csrc, &cdiag) catch {
        const unsup = std.mem.indexOf(u8, cdiag.msg, "not supported") != null;
        return rep.failAt(if (unsup) "unsupported" else "config", 151, .{ .file = cpath, .line = cdiag.line, .col = cdiag.col }, "{s}: {s}", .{ cpath, cdiag.msg });
    };
    if (o.const_overrides.len > 0) {
        var odiag: cfgp.Diag = .{};
        cfgp.applyOverrides(a, &cfg, o.const_overrides, &odiag) catch
            return rep.failAt("config", 151, .{ .hint = "use -const NAME=VALUE (e.g. -const N=3 -const Guard=FALSE -const S={a,b}) or -const NAME<-Def" }, "-const: {s}", .{odiag.msg});
    }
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
        if (sb.module) |mn| if (!std.mem.eql(u8, mn, module_m.name)) {
            const suffix = try std.fmt.allocPrint(a, "!{s}", .{sb.name});
            var hit = false;
            for (module_m.defs) |d| {
                const from_m = std.mem.eql(u8, d.name, sb.name) and if (ast.fileOf(src_files, d.line)) |f| std.mem.eql(u8, f.module, mn) else false;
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
            const d = try aliasDef(a, sb.name, module_m.findDef(sb.def).?, sb.def);
            var ds: std.ArrayList(*ast.Def) = .empty;
            try ds.appendSlice(a, module_m.defs);
            try ds.append(a, d);
            module_m.defs = try ds.toOwnedSlice(a);
        } else if (module_m.findDef(sb.name)) |d| {
            try overrideDef(a, d, sb.def);
        } else if (E.isBuiltin(sb.name)) {
            const d = try aliasDef(a, sb.name, module_m.findDef(sb.def).?, sb.def);
            var ds: std.ArrayList(*ast.Def) = .empty;
            try ds.appendSlice(a, module_m.defs);
            try ds.append(a, d);
            module_m.defs = try ds.toOwnedSlice(a);
        } else return rep.failAt("config", 151, loc, "{s}: {s} <- {s}: {s} is neither a constant nor a definition of the specification", .{ cpath, sb.name, sb.def, sb.name });
    }

    // NAME = value for a definition NAME
    for (cfg.constants.items) |cv| {
        if (indexOfName(module_m.constants, cv.name) != null) continue;
        if (cv.module) |mn| {
            const suffix = try std.fmt.allocPrint(a, "!{s}", .{cv.name});
            var hit = false;
            for (module_m.defs) |d| {
                const from_m = std.mem.eql(u8, d.name, cv.name) and if (ast.fileOf(src_files, d.line)) |f| std.mem.eql(u8, f.module, mn) else false;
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

    pr.p = E.Program{
        .a = a,
        .m = module_m,
        .src_files = src_files,
        .var_names = module_m.variables,
        .workers = @intCast(o.workers),
        .simulate = o.simulate,
        .seed = o.seed orelse 0,
    };
    const p = &pr.p;

    var r = E.Resolver{ .p = p };
    for (p.m.defs, 0..) |d, i| d.cov_id = @intCast(i + 1);
    for (p.m.defs) |d| r.def(d) catch {
        if (pr.line_base > 0 and p.err_line >= pr.line_base)
            return rep.failAt("semantic", 150, .{ .file = if (p.err_line == pr.line_base) "<state>" else "<expr>", .hint = p.err_hint }, "in the {s}: {s}", .{ if (p.err_line == pr.line_base) "-state" else "expression", p.err_msg });
        const sl = specLoc(src, spath, p);
        return rep.failAt("semantic", 150, sl, "{s}:{d}: {s}", .{ sl.file.?, sl.line, p.err_msg });
    };
    for (p.m.assumes) |as| r.node(as.node) catch {
        const sl = specLoc(src, spath, p);
        return rep.failAt("semantic", 150, sl, "{s}:{d}: {s}", .{ sl.file.?, sl.line, p.err_msg });
    };
    byname.run(a, &p.m) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        error.TooDeep => return rep.failAt("unsupported", 150, .{ .file = spath, .hint = "write the action out for the variable, or pass it the values it needs" }, "{s}: a recursive operator primes a parameter that keeps changing", .{spath}),
    };

    p.consts = try a.alloc(V.Value, p.m.constants.len);
    for (p.m.constants, p.consts) |name, *slot| {
        const cv = for (cfg.constants.items) |c| {
            if (std.mem.eql(u8, c.name, name)) break c.val;
        } else return rep.failAt("config", 151, .{ .file = cpath, .hint = try std.fmt.allocPrint(a, "add `{s} = <value>` under CONSTANTS in {s}", .{ name, cpath }) }, "constant {s} has no value in {s}", .{ name, cpath });
        slot.* = try toValue(p, cv);
    }

    pr.auto_sym_orbits = 0;
    pr.order_dep_builtin = null;
    var init_node: *ast.Node = undefined;
    var next_node: *ast.Node = undefined;
    var spec_temps: std.ArrayList(*ast.Node) = .empty;
    if (o.eval_mode and cfg.specification == null and (cfg.init == null or cfg.next == null)) {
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
            } else if (try L.isTemporal(a, part)) {
                try spec_temps.append(a, part);
            } else try inits.append(a, part),
            .fairness => {},
            else => if (isFairnessPart(part)) {} else if (try L.isTemporal(a, part)) {
                try spec_temps.append(a, part);
            } else try inits.append(a, part),
        };
        if (!found_next or inits.items.len == 0) return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, spec_name, p), "{s} is not of the form Init /\\ [][Next]_vars", .{spec_name});
        if (inits.items.len == 1) init_node = inits.items[0] else {
            init_node = try a.create(ast.Node);
            init_node.* = .{ .line = sd.line, .data = .{ .conj = try inits.toOwnedSlice(a) } };
        }
    } else if (cfg.init == null and cfg.next == null) {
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

    if (o.inv_overrides.len > 0) {
        cfg.invariants.clearRetainingCapacity();
        for (o.inv_overrides) |nm| try cfg.invariants.append(a, nm);
    }

    const invs = try a.alloc(*ast.Node, cfg.invariants.items.len);
    for (cfg.invariants.items, invs) |name, *n| {
        n.* = try identNode(a, name);
        r.node(n.*) catch return rep.failAt("config", 151, cfgLoc(a, csrc, cpath, name, p), "The invariant {s} specified in the configuration file\nis not defined in the specification ({s}).", .{ name, p.err_msg });
    }
    p.invariants = invs;
    p.invariant_names = cfg.invariants.items;
    pr.invs = invs;

    pr.inductive = false;
    pr.orig_init = null;
    if (o.inductive_type) |tname| {
        if (invs.len == 0) {
            return rep.failAt("config", 151, .{ .file = cpath, .hint = "specify an invariant via INVARIANT in .cfg or -inv NAME" }, "-inductive requires at least one invariant", .{});
        }
        const tnode = try identNode(a, tname);
        r.node(tnode) catch return rep.failAt("config", 151, .{ .file = spath, .hint = p.err_hint }, "The inductive type predicate {s} is not defined in the specification ({s}).", .{ tname, p.err_msg });
        pr.inductive = true;
        pr.orig_init = init_node;
        var conj_parts: std.ArrayList(*ast.Node) = .empty;
        try conj_parts.append(a, tnode);
        for (invs, cfg.invariants.items) |inv_n, inv_nm| {
            if (std.mem.eql(u8, inv_nm, tname)) continue;
            try conj_parts.append(a, inv_n);
        }
        if (conj_parts.items.len == 1) {
            init_node = conj_parts.items[0];
        } else {
            const cn = try a.create(ast.Node);
            cn.* = .{ .line = tnode.line, .data = .{ .conj = try conj_parts.toOwnedSlice(a) } };
            init_node = cn;
        }
        p.init = init_node;
    }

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

    inline for (.{ cfg.view, cfg.symmetry, cfg.alias, cfg.postcondition }, .{ "view", "symmetry", "alias", "postcondition" }) |named, what| if (named) |nm| {
        const n = try identNode(a, nm.name);
        r.node(n) catch return rep.failAt("config", 151, .{ .file = cpath, .line = nm.line, .col = nm.col }, "The " ++ what ++ " {s} specified in the configuration file\nis not defined in the specification.", .{nm.name});
        if (comptime std.mem.eql(u8, what, "view")) {
            p.view = n;
            E.markUsed(n);
        } else if (comptime std.mem.eql(u8, what, "alias")) {
            p.alias = n;
            E.markUsed(n);
        } else if (comptime std.mem.eql(u8, what, "postcondition")) {
            p.postcondition = n;
            p.postcondition_name = nm.name;
            E.markUsed(n);
        } else if (comptime std.mem.eql(u8, what, "symmetry")) {
            var sc = E.Ctx{ .p = p, .a = a, .next = &.{} };
            if (try extractSymOrbits(&sc, a, n)) |grp| {
                p.sym = grp;
            } else {
                const set = sc.eval(n, null) catch return rep.failAt("config", 151, .{ .file = cpath, .line = nm.line, .col = nm.col }, "evaluating the symmetry {s}: {s}", .{ nm.name, sc.err_msg });
                p.sym = Sym.groupFromSet(a, set) catch |err| return rep.failAt("config", 151, .{ .file = cpath, .line = nm.line, .col = nm.col, .hint = "SYMMETRY Perms with Perms == Permutations(S) for a set S of model values (\\cup for several sets)" }, "the symmetry {s} is not a set of permutations of model values ({s})", .{ nm.name, @errorName(err) });
            }
        }
    };

    if (pr.orig_init) |oi| E.markUsed(oi);
    E.markUsed(init_node);
    E.markUsed(next_node);
    for (invs) |n| E.markUsed(n);
    for (prop_nodes) |n| E.markUsed(n);
    for (cons) |n| E.markUsed(n);
    for (acons) |n| E.markUsed(n);
    for (p.m.assumes) |as| E.markUsed(as.node);
    if (cfg.specification) |sn| if (p.m.findDef(sn)) |sd| E.markDef(sd);
    for (p.m.defs) |d| _ = E.defNoAction(d);
    for (p.m.defs) |d| if (E.readsState(d.body)) E.markDef(d);
    if (pr.line_base > 0) for (p.m.defs) |d| {
        if (d.line >= pr.line_base) E.markDef(d);
    };

    var scratch_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch_arena.deinit();
    const scratch = scratch_arena.allocator();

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

    for (p.m.assumes) |as| {
        const afl = ast.fileLine(p.src_files, spath, as.l1);
        const amod = if (ast.fileOf(p.src_files, as.l1)) |f| f.module else p.m.name;
        const loc = try std.fmt.allocPrint(a, "line {d}, col {d} to line {d}, col {d} of module {s}", .{ afl.line, as.c1, ast.localLine(as.l2), as.c2, amod });
        defer _ = scratch_arena.reset(.retain_capacity);
        var c = E.Ctx{ .p = p, .a = scratch, .next = &.{} };
        const ok = c.evalBool(as.node, null) catch
            return rep.assume("error", try std.fmt.allocPrint(a, "Evaluating assumption {s} failed.\n{s}", .{ loc, c.err_msg }), .{ .file = afl.file, .line = afl.line, .col = as.c1 });
        if (!ok) return rep.assume("assumption", try std.fmt.allocPrint(a, "Assumption {s} is false.", .{loc}), .{ .file = afl.file, .line = afl.line, .col = as.c1 });
    }

    for (p.m.defs) |d| {
        if (!d.used or d.cached != null or d.deferred) continue;
        if (d.fn_binds) |bs| for (bs) |b| E.fold(p, b.set);
        E.fold(p, d.body);
    }
    for (invs) |n| E.fold(p, n);
    for (cons) |n| E.fold(p, n);
    for (acons) |n| E.fold(p, n);
    if (p.alias) |an| E.fold(p, an);
    if (p.postcondition) |pn| E.fold(p, pn);

    pr.live = .{};
    if (prop_nodes.len > 0 and !pr.inductive) {
        var lc = L.Compiler{ .p = p };
        if (cfg.specification) |spec_name| {
            const sd = p.m.findDef(spec_name).?;
            lc.fairness(sd.body, null) catch |e| switch (e) {
                error.Unsupported => return rep.failAt("unsupported", 151, .{ .file = cpath }, "{s}: {s}", .{ cpath, lc.err }),
                else => return e,
            };
        }
        if (lc.fair.items.len > L.max_fair) return rep.fail("config", 151, "{s}: more than {d} fairness conditions", .{ cpath, L.max_fair });
        var extra_temp: ?*ast.Node = null;
        if (spec_temps.items.len == 1) {
            extra_temp = spec_temps.items[0];
        } else if (spec_temps.items.len > 1) {
            const tn = try a.create(ast.Node);
            tn.* = .{ .line = spec_temps.items[0].line, .data = .{ .conj = try spec_temps.toOwnedSlice(a) } };
            extra_temp = tn;
        }
        for (prop_nodes, cfg.properties.items) |n, name| {
            lc.name = name;
            var target = n;
            if (extra_temp) |et| {
                const imp = try a.create(ast.Node);
                imp.* = .{ .line = n.line, .data = .{ .binop = .{ .op = .implies, .l = et, .r = n } } };
                target = imp;
            }
            lc.prop(target, null) catch |e| switch (e) {
                error.Unsupported => return rep.failAt("unsupported", 151, .{ .file = cpath }, "{s}: {s}", .{ cpath, lc.err }),
                else => return e,
            };
        }
        if (lc.bitsUsed() > 64) return rep.fail("unsupported", 151, "{s}: the properties use more than 64 fairness conditions and actions", .{cpath});
        pr.live = try lc.finish();
    }
    if (o.auto_symmetry and p.sym.isEmpty() and prop_nodes.len == 0) {
        const auto_grp = try detectAutoSymmetry(a, p);
        if (!auto_grp.isEmpty()) {
            p.sym = auto_grp;
            pr.auto_sym_orbits = auto_grp.orbits.len;
        }
    }
    pr.order_dep_builtin = try findOrderDependentBuiltin(p, prop_nodes);
    if (o.auto_canonicalize and pr.order_dep_builtin == null and !pr.inductive) {
        p.dead_rules = try reduce.analyzeDeadVars(a, p, prop_nodes);
    }
    if (o.por and pr.order_dep_builtin == null and p.dead_rules.len == 0 and !pr.inductive) {
        p.por = try reduce.analyzePor(a, p, prop_nodes);
    }
    return 0;
}

/// Statically detects builtins whose semantics depend on exploration order
/// (`RandomElement`, `TLCSet`, register-indexed `TLCGet`, `Print`, `PrintT`).
pub fn findOrderDependentBuiltin(p: *const E.Program, prop_nodes: []const *ast.Node) error{OutOfMemory}!?[]const u8 {
    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();
    const sa = scratch.allocator();
    var visited: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    if (try astOrderDep(p.init, &visited, sa)) |name| return name;
    if (try astOrderDep(p.next, &visited, sa)) |name| return name;
    for (p.invariants) |n| if (try astOrderDep(n, &visited, sa)) |name| return name;
    for (p.constraints) |n| if (try astOrderDep(n, &visited, sa)) |name| return name;
    for (p.action_constraints) |n| if (try astOrderDep(n, &visited, sa)) |name| return name;
    if (p.view) |vn| if (try astOrderDep(vn, &visited, sa)) |name| return name;
    for (prop_nodes) |n| if (try astOrderDep(n, &visited, sa)) |name| return name;
    return null;
}

fn astOrderDep(n: *const ast.Node, visited: *std.AutoHashMapUnmanaged(*const ast.Def, void), a: std.mem.Allocator) error{OutOfMemory}!?[]const u8 {
    switch (n.data) {
        .ident => |id| switch (id.ref) {
            .builtin => |b| switch (b) {
                .random_element => return "RandomElement",
                .tlc_set => return "TLCSet",
                .tlc_get => return "TLCGet",
                .print => return "Print",
                .print_t => return "PrintT",
                else => return null,
            },
            .op => |d| {
                if (visited.contains(d)) return null;
                try visited.put(a, d, {});
                if (d.fn_binds) |bs| for (bs) |b| if (try astOrderDep(b.set, visited, a)) |hit| return hit;
                return astOrderDep(d.body, visited, a);
            },
            else => return null,
        },
        .app => |ap| {
            switch (ap.ref) {
                .builtin => |b| switch (b) {
                    .random_element => return "RandomElement",
                    .tlc_set => return "TLCSet",
                    .tlc_get => {
                        // TLCGet("level") and TLCGet("config") are pure; integer register indices are stateful.
                        if (ap.args.len != 1 or ap.args[0].data != .str) return "TLCGet";
                    },
                    .print => return "Print",
                    .print_t => return "PrintT",
                    else => {},
                },
                .op => |d| {
                    if (!visited.contains(d)) {
                        try visited.put(a, d, {});
                        if (d.fn_binds) |bs| for (bs) |b| if (try astOrderDep(b.set, visited, a)) |hit| return hit;
                        if (try astOrderDep(d.body, visited, a)) |hit| return hit;
                    }
                },
                else => {},
            }
            for (ap.args) |arg| if (try astOrderDep(arg, visited, a)) |hit| return hit;
            return null;
        },
        .choose => |ch| {
            if (try astOrderDep(ch.set, visited, a)) |hit| return hit;
            return astOrderDep(ch.body, visited, a);
        },
        .prime => |e| return astOrderDep(e, visited, a),
        .unop => |u| return astOrderDep(u.e, visited, a),
        .binop => |b| return (try astOrderDep(b.l, visited, a)) orelse try astOrderDep(b.r, visited, a),
        .conj, .disj, .set_enum, .product, .tuple => |xs| {
            for (xs) |x| if (try astOrderDep(x, visited, a)) |hit| return hit;
            return null;
        },
        .if_ => |x| return (try astOrderDep(x.c, visited, a)) orelse (try astOrderDep(x.t, visited, a)) orelse try astOrderDep(x.e, visited, a),
        .case_ => |x| {
            for (x.arms) |arm| {
                if (try astOrderDep(arm.cond, visited, a)) |hit| return hit;
                if (try astOrderDep(arm.val, visited, a)) |hit| return hit;
            }
            if (x.other) |o| return astOrderDep(o, visited, a);
            return null;
        },
        .let => |l| {
            for (l.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| if (try astOrderDep(b.set, visited, a)) |hit| return hit;
                if (try astOrderDep(d.body, visited, a)) |hit| return hit;
            }
            return astOrderDep(l.body, visited, a);
        },
        .exists, .forall => |q| {
            for (q.binds) |b| if (try astOrderDep(b.set, visited, a)) |hit| return hit;
            return astOrderDep(q.body, visited, a);
        },
        .set_filter => |x| return (try astOrderDep(x.set, visited, a)) orelse try astOrderDep(x.pred, visited, a),
        .set_map => |x| {
            for (x.binds) |b| if (try astOrderDep(b.set, visited, a)) |hit| return hit;
            return astOrderDep(x.e, visited, a);
        },
        .record, .record_set => |fs| {
            for (fs) |f| if (try astOrderDep(f.e, visited, a)) |hit| return hit;
            return null;
        },
        .func => |f| {
            for (f.binds) |b| if (try astOrderDep(b.set, visited, a)) |hit| return hit;
            return astOrderDep(f.body, visited, a);
        },
        .func_set => |fs| return (try astOrderDep(fs.dom, visited, a)) orelse try astOrderDep(fs.rng, visited, a),
        .apply => |ap| {
            if (try astOrderDep(ap.f, visited, a)) |hit| return hit;
            for (ap.args) |arg| if (try astOrderDep(arg, visited, a)) |hit| return hit;
            return null;
        },
        .dot => |d| return astOrderDep(d.e, visited, a),
        .except => |ex| {
            if (try astOrderDep(ex.f, visited, a)) |hit| return hit;
            for (ex.updates) |u| {
                for (u.path) |pe| if (pe == .index) for (pe.index) |ix| if (try astOrderDep(ix, visited, a)) |hit| return hit;
                if (try astOrderDep(u.val, visited, a)) |hit| return hit;
            }
            return null;
        },
        .action_sq, .action_angle => |as| return (try astOrderDep(as.a, visited, a)) orelse try astOrderDep(as.sub, visited, a),
        .fairness => |f| return (try astOrderDep(f.sub, visited, a)) orelse try astOrderDep(f.a, visited, a),
        .lambda => |d| return astOrderDep(d.body, visited, a),
        .num, .str, .boolean, .boolean_set, .at => return null,
    }
}

fn isModelFreeChooseSet(n: *const ast.Node) bool {
    switch (n.data) {
        .boolean_set => return true,
        .ident => |id| return id.ref == .builtin and (id.ref.builtin == .nat or id.ref.builtin == .int),
        .binop => |b| return b.op == .dotdot,
        else => {},
    }
    if (n.kval) |kp| {
        const v = @as(*const V.Value, @ptrCast(@alignCast(kp))).*;
        if (v == .set) {
            for (v.set) |e| if (e != .int and e != .boolean) return false;
            return true;
        }
    }
    return false;
}

fn astIsSymmetrySafe(n: *const ast.Node, visited: *std.AutoHashMapUnmanaged(*const ast.Def, void), a: std.mem.Allocator) error{OutOfMemory}!bool {
    switch (n.data) {
        .ident => |id| switch (id.ref) {
            .builtin => |b| switch (b) {
                .sort_seq, .to_string, .tlc_get, .tlc_set, .print, .print_t, .random_element, .permutations => return false,
                else => return true,
            },
            .op => |d| {
                if (visited.contains(d)) return true;
                try visited.put(a, d, {});
                if (d.fn_binds) |bs| for (bs) |b| if (!try astIsSymmetrySafe(b.set, visited, a)) return false;
                return astIsSymmetrySafe(d.body, visited, a);
            },
            else => return true,
        },
        .app => |ap| {
            switch (ap.ref) {
                .builtin => |b| switch (b) {
                    .sort_seq, .to_string, .tlc_get, .tlc_set, .print, .print_t, .random_element, .permutations => return false,
                    else => {},
                },
                .op => |d| {
                    if (!visited.contains(d)) {
                        try visited.put(a, d, {});
                        if (d.fn_binds) |bs| for (bs) |b| if (!try astIsSymmetrySafe(b.set, visited, a)) return false;
                        if (!try astIsSymmetrySafe(d.body, visited, a)) return false;
                    }
                },
                else => {},
            }
            for (ap.args) |arg| if (!try astIsSymmetrySafe(arg, visited, a)) return false;
            return true;
        },
        .choose => |ch| {
            if (!isModelFreeChooseSet(ch.set)) return false;
            if (!try astIsSymmetrySafe(ch.set, visited, a)) return false;
            return astIsSymmetrySafe(ch.body, visited, a);
        },
        .prime => |e| return astIsSymmetrySafe(e, visited, a),
        .unop => |u| return astIsSymmetrySafe(u.e, visited, a),
        .binop => |b| return (try astIsSymmetrySafe(b.l, visited, a)) and try astIsSymmetrySafe(b.r, visited, a),
        .conj, .disj, .set_enum, .product, .tuple => |xs| {
            for (xs) |x| if (!try astIsSymmetrySafe(x, visited, a)) return false;
            return true;
        },
        .if_ => |x| return (try astIsSymmetrySafe(x.c, visited, a)) and (try astIsSymmetrySafe(x.t, visited, a)) and try astIsSymmetrySafe(x.e, visited, a),
        .case_ => |x| {
            for (x.arms) |arm| if (!(try astIsSymmetrySafe(arm.cond, visited, a)) or !try astIsSymmetrySafe(arm.val, visited, a)) return false;
            if (x.other) |o| return astIsSymmetrySafe(o, visited, a);
            return true;
        },
        .let => |l| {
            for (l.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| if (!try astIsSymmetrySafe(b.set, visited, a)) return false;
                if (!try astIsSymmetrySafe(d.body, visited, a)) return false;
            }
            return astIsSymmetrySafe(l.body, visited, a);
        },
        .exists, .forall => |q| {
            for (q.binds) |b| if (!try astIsSymmetrySafe(b.set, visited, a)) return false;
            return astIsSymmetrySafe(q.body, visited, a);
        },
        .set_filter => |x| return (try astIsSymmetrySafe(x.set, visited, a)) and try astIsSymmetrySafe(x.pred, visited, a),
        .set_map => |x| {
            for (x.binds) |b| if (!try astIsSymmetrySafe(b.set, visited, a)) return false;
            return astIsSymmetrySafe(x.e, visited, a);
        },
        .record, .record_set => |fs| {
            for (fs) |f| if (!try astIsSymmetrySafe(f.e, visited, a)) return false;
            return true;
        },
        .func => |f| {
            for (f.binds) |b| if (!try astIsSymmetrySafe(b.set, visited, a)) return false;
            return astIsSymmetrySafe(f.body, visited, a);
        },
        .func_set => |fs| return (try astIsSymmetrySafe(fs.dom, visited, a)) and try astIsSymmetrySafe(fs.rng, visited, a),
        .apply => |ap| {
            if (!try astIsSymmetrySafe(ap.f, visited, a)) return false;
            for (ap.args) |arg| if (!try astIsSymmetrySafe(arg, visited, a)) return false;
            return true;
        },
        .dot => |d| return astIsSymmetrySafe(d.e, visited, a),
        .except => |ex| {
            if (!try astIsSymmetrySafe(ex.f, visited, a)) return false;
            for (ex.updates) |u| {
                for (u.path) |pe| if (pe == .index) for (pe.index) |ix| if (!try astIsSymmetrySafe(ix, visited, a)) return false;
                if (!try astIsSymmetrySafe(u.val, visited, a)) return false;
            }
            return true;
        },
        .action_sq, .action_angle => |as| return (try astIsSymmetrySafe(as.a, visited, a)) and try astIsSymmetrySafe(as.sub, visited, a),
        .fairness => |f| return (try astIsSymmetrySafe(f.sub, visited, a)) and try astIsSymmetrySafe(f.a, visited, a),
        .lambda => |d| return astIsSymmetrySafe(d.body, visited, a),
        .num, .str, .boolean, .boolean_set, .at => return true,
    }
}

/// Soundly detects product-of-symmetric-groups orbits from model-value CONSTANT
/// sets whose elements are never distinguished by other constants or by
/// symmetry-breaking AST constructs (CHOOSE on non-scalar sets, SortSeq, etc.).
pub fn detectAutoSymmetry(a: std.mem.Allocator, p: *const E.Program) error{OutOfMemory}!Sym.Group {
    var scratch = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer scratch.deinit();
    const sa = scratch.allocator();

    var visited: std.AutoHashMapUnmanaged(*const ast.Def, void) = .empty;
    if (!try astIsSymmetrySafe(p.init, &visited, sa)) return .{};
    if (!try astIsSymmetrySafe(p.next, &visited, sa)) return .{};
    for (p.invariants) |n| if (!try astIsSymmetrySafe(n, &visited, sa)) return .{};
    for (p.constraints) |n| if (!try astIsSymmetrySafe(n, &visited, sa)) return .{};
    for (p.action_constraints) |n| if (!try astIsSymmetrySafe(n, &visited, sa)) return .{};
    if (p.view) |vn| if (!try astIsSymmetrySafe(vn, &visited, sa)) return .{};

    var valid_orbits: std.ArrayList([]const u32) = .empty;
    for (p.consts, 0..) |cv, ci| {
        if (cv != .set or cv.set.len < 2) continue;
        var all_model = true;
        var max_id: u32 = 0;
        for (cv.set) |e| {
            if (e != .model) {
                all_model = false;
                break;
            }
            max_id = @max(max_id, e.model);
        }
        if (!all_model) continue;

        const orb = try sa.alloc(u32, cv.set.len);
        for (cv.set, orb) |e, *slot| slot.* = e.model;
        std.mem.sort(u32, orb, {}, std.sort.asc(u32));
        var w: usize = 0;
        for (orb) |x| {
            if (w == 0 or orb[w - 1] != x) {
                orb[w] = x;
                w += 1;
            }
        }
        if (w < 2) continue;
        const uniq = orb[0..w];

        // S_k is generated by star transpositions (uniq[0], uniq[r]) for r = 1..k-1.
        // Every other constant must be invariant under all generators.
        const map = try sa.alloc(u32, @as(usize, max_id) + 1);
        for (map, 0..) |*slot, k| slot.* = @intCast(k);
        var invariant = true;
        for (1..uniq.len) |r| {
            const x0 = uniq[0];
            const xr = uniq[r];
            map[x0] = xr;
            map[xr] = x0;
            for (p.consts, 0..) |other, cj| {
                if (cj == ci) continue;
                const mapped = try Sym.permute(sa, other, map);
                if (!V.eql(mapped, other)) {
                    invariant = false;
                    break;
                }
            }
            map[x0] = x0;
            map[xr] = xr;
            if (!invariant) break;
        }
        if (invariant) try valid_orbits.append(sa, uniq);
    }
    if (valid_orbits.items.len == 0) return .{};
    return Sym.fromOrbitSets(a, valid_orbits.items);
}

/// Symbolically extracts orbits from `Permutations(S)` and unions
/// `Permutations(S1) \cup Permutations(S2)` without materializing N! maps.
/// Returns null for arbitrary symmetry expressions (falling back to evaluation).
fn extractSymOrbits(sc: *E.Ctx, a: std.mem.Allocator, root: *const ast.Node) error{OutOfMemory}!?Sym.Group {
    var raw: std.ArrayList([]const u32) = .empty;
    if (!try collectPermSets(sc, a, root, &raw, 0)) return null;
    return try Sym.fromOrbitSets(a, raw.items);
}

fn collectPermSets(sc: *E.Ctx, a: std.mem.Allocator, n: *const ast.Node, out: *std.ArrayList([]const u32), depth: usize) error{OutOfMemory}!bool {
    if (depth > 32) return false;
    switch (n.data) {
        .ident => |id| {
            if (id.ref == .op and id.ref.op.params.len == 0 and id.ref.op.fn_binds == null) {
                return collectPermSets(sc, a, id.ref.op.body, out, depth + 1);
            }
            return false;
        },
        .binop => |b| {
            if (b.op == .cup) {
                return (try collectPermSets(sc, a, b.l, out, depth + 1)) and
                    (try collectPermSets(sc, a, b.r, out, depth + 1));
            }
            return false;
        },
        .app => |ap| {
            if (ap.ref == .builtin and ap.ref.builtin == .permutations and ap.args.len == 1) {
                const v = sc.eval(ap.args[0], null) catch return false;
                if (v != .set) return false;
                const ids = try a.alloc(u32, v.set.len);
                for (v.set, ids) |e, *dst| {
                    if (e != .model) return false;
                    dst.* = e.model;
                }
                try out.append(a, ids);
                return true;
            }
            return false;
        },
        else => return false,
    }
}

/// Why the compiler cannot take a prepared spec although it parses it, or null.
pub fn notCompilable(pr: *const Prep) ?[]const u8 {
    if (pr.p.postcondition != null) return "POSTCONDITION is checked by the interpreter only";
    return null;
}

pub fn emitZig(a: std.mem.Allocator, pr: *Prep, why: *[]const u8) ?cache.Emitted {
    var comp: compile.Compiler = undefined;
    return emitZigWith(a, pr, .{}, &comp, why);
}

/// The Zig source without the compact layouts of `deny`; `comp` is what made it.
pub fn emitZigWith(a: std.mem.Allocator, pr: *Prep, deny: compile.Deny, comp: *compile.Compiler, why: *[]const u8) ?cache.Emitted {
    if (notCompilable(pr)) |w| {
        why.* = w;
        return null;
    }
    comp.* = compile.Compiler.create(a, &pr.p) catch |e| {
        why.* = @errorName(e);
        return null;
    };
    comp.deny = deny;
    if (pr.prop_nodes.len > 0) comp.live = &pr.live;
    comp.strict_pack = pr.strict_pack;
    const code = compile.emit(comp, pr.check_deadlock, pr.spath, pr.cpath) catch |e| {
        pr.strict_pack_err = comp.strict_pack_err;
        const fl = ast.fileLine(pr.p.src_files, pr.spath, comp.err_line);
        why.* = if (e == error.CompileFailed) std.fmt.allocPrint(a, "{s}:{d}: {s}", .{ fl.file, fl.line, comp.err_msg }) catch "compile failed" else @errorName(e);
        return null;
    };
    const blob = compile.constsBlob(comp, pr.check_deadlock) catch {
        why.* = comp.err_msg;
        return null;
    };
    return .{ .code = code, .blob = blob };
}

/// The Zig source of the layout to run: the first one without a note in the
/// cache that a run left it (see cache.saveSpill).
pub const Settled = struct {
    comp: compile.Compiler,
    em: cache.Emitted,
    hash: []const u8,

    /// Notes that a run with this layout ended with `spill`.
    pub fn spilled(s: *const Settled, a: std.mem.Allocator, io: std.Io, cache_dir: []const u8, spill: u32) void {
        cache.saveSpill(a, io, cache_dir, s.hash, spill);
    }
};

/// Null with `why` empty: every layout was tried and left, use the interpreter.
pub fn settle(a: std.mem.Allocator, io: std.Io, pr: *Prep, cache_dir: []const u8, mcpu: []const u8, why: *[]const u8) error{OutOfMemory}!?*Settled {
    const s = try a.create(Settled);
    var deny: compile.Deny = .{};
    while (true) {
        s.em = emitZigWith(a, pr, deny, &s.comp, why) orelse {
            // the spec did compile with the layout before this one
            if (deny.all or deny.vars.len + deny.doms.len > 0) why.* = "";
            return null;
        };
        s.hash = try a.dupe(u8, &cache.cacheKeyFor(s.em.code, mcpu));
        const spill = cache.readSpill(a, io, cache_dir, s.hash) orelse return s;
        deny = (s.comp.denyMore(spill) catch return error.OutOfMemory) orelse {
            why.* = "";
            return null;
        };
    }
}
