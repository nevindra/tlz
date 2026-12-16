//! Modules other than the spec: EXTENDS and INSTANCE of modules next to it.
//!
//! Both are flattened into one module before name resolution, so the rest of
//! tlz (evaluator, compiler) sees a single module:
//! - EXTENDS M adds M's constants, variables, definitions and assumptions;
//! - INSTANCE M WITH p <- e adds a copy of each definition of M in which each
//!   parameter p of M (a constant or variable) is replaced by e (by default the
//!   name p of the instantiating module), named N!D for N == INSTANCE M, and D
//!   for an unnamed INSTANCE M.
//! The lines of the k-th file read are numbered from k * ast.line_stride, so
//! nodes copied from it still say where they come from.

const std = @import("std");
const ast = @import("ast.zig");
const parser = @import("parser.zig");
const stdlib = @import("stdlib.zig");
const Node = ast.Node;

/// Standard modules, built into tlz: never read from a file.
pub const builtin_modules = [_][]const u8{
    "Naturals",          "Integers",         "Sequences",            "FiniteSets",
    "TLC",               "Reals",            "Bags",                 "TLCExt",
    "Randomization",     "TLAPS",            "NaturalsInduction",    "WellFoundedInduction",
    "FiniteSetTheorems", "SequenceTheorems", "SequencesExtTheorems", "FunctionTheorems",
};

pub const Error = error{ ParseFailed, Failed, OutOfMemory };

/// Why loading failed (error.Failed).
pub const Failure = struct {
    kind: []const u8,
    file: []const u8,
    line: u32 = 0,
    col: u32 = 0,
    msg: []const u8,
    hint: ?[]const u8 = null,
};

pub const Loader = struct {
    a: std.mem.Allocator,
    io: std.Io,
    dir: ?[]const u8,
    search_paths: []const []const u8 = &.{},
    files: *std.ArrayList(ast.SrcFile),
    /// error.ParseFailed: the file, its text and the parser's diagnosis
    parse_path: []const u8 = "",
    parse_src: []const u8 = "",
    parse_diag: parser.Diag = .{},
    /// error.Failed
    failure: Failure = undefined,
    /// flattened modules by name (null: no such file)
    cache: std.StringHashMapUnmanaged(?ast.Module) = .empty,
    /// modules being loaded, against cycles
    loading: std.ArrayList([]const u8) = .empty,

    fn fail(l: *Loader, f: Failure) Error {
        l.failure = f;
        return error.Failed;
    }

    /// Merges what m extends and instantiates into m.
    pub fn flatten(l: *Loader, m: *ast.Module) Error!void {
        try l.loading.append(l.a, m.name);
        defer l.loading.items.len -= 1;
        var consts: std.ArrayList([]const u8) = .empty;
        var vars: std.ArrayList([]const u8) = .empty;
        var defs: std.ArrayList(*ast.Def) = .empty;
        var assumes: std.ArrayList(ast.Assume) = .empty;
        // extended modules first (TLC orders the variables so); one copy of a
        // module reached twice (the cache gives the same definitions)
        const here = if (l.files.items.len > 0) l.files.items[l.files.items.len - 1].path else m.name;
        for (m.extends) |name| {
            const x = (try l.load(name)) orelse {
                if (indexOf(&builtin_modules, name) != null) continue;
                return l.fail(.{ .kind = "semantic", .file = here, .msg = try std.fmt.allocPrint(l.a, "EXTENDS {s}: there is no {s}.tla next to the spec", .{ name, name }) });
            };
            for (x.constants) |c| if (indexOf(consts.items, c) == null) try consts.append(l.a, c);
            for (x.variables) |v| if (indexOf(vars.items, v) == null) try vars.append(l.a, v);
            for (x.defs) |d| if (std.mem.indexOfScalar(*ast.Def, defs.items, d) == null) try defs.append(l.a, d);
            for (x.assumes) |as| {
                const dup = for (assumes.items) |ex| {
                    if (ex.l1 == as.l1 and ex.c1 == as.c1) break true;
                } else false;
                if (!dup) try assumes.append(l.a, as);
            }
        }
        for (m.constants) |c| if (indexOf(consts.items, c) == null) try consts.append(l.a, c);
        for (m.variables) |v| if (indexOf(vars.items, v) == null) try vars.append(l.a, v);
        // instances, before the module's own definitions (which win a clash)
        for (m.instances) |inst| try l.instantiate(m, inst, &defs);
        try defs.appendSlice(l.a, m.defs);
        try assumes.appendSlice(l.a, m.assumes);
        m.constants = consts.items;
        m.variables = vars.items;
        m.defs = defs.items;
        m.assumes = assumes.items;
        m.extends = &.{};
        m.instances = &.{};
    }

    /// The module `name` from the file next to the spec, flattened; null if
    /// it is a standard module or there is no such file.
    fn load(l: *Loader, name: []const u8) Error!?ast.Module {
        if (l.cache.get(name)) |m| return m;
        if (indexOf(l.loading.items, name) != null) return l.fail(.{ .kind = "semantic", .file = name, .msg = try std.fmt.allocPrint(l.a, "module {s} extends or instantiates itself", .{name}) });
        const fname = try std.fmt.allocPrint(l.a, "{s}.tla", .{name});
        var path = if (l.dir) |d| try std.fs.path.join(l.a, &.{ d, fname }) else fname;
        // a standard module is never read from a file; a CommunityModules one
        // is, if the spec ships its own (in spec dir or -I / TLA_LIBRARY dirs)
        var file: ?[]u8 = null;
        if (indexOf(&builtin_modules, name) == null) {
            file = std.Io.Dir.cwd().readFileAlloc(l.io, path, l.a, .limited(1 << 26)) catch null;
            if (file == null) {
                for (l.search_paths) |sd| {
                    const cand = try std.fs.path.join(l.a, &.{ sd, fname });
                    if (std.Io.Dir.cwd().readFileAlloc(l.io, cand, l.a, .limited(1 << 26))) |buf| {
                        path = cand;
                        file = buf;
                        break;
                    } else |_| {}
                }
            }
        }
        const src = file orelse blk: {
            const s = stdlib.source(name) orelse {
                try l.cache.put(l.a, name, null);
                return null;
            };
            path = try std.fmt.allocPrint(l.a, "(tlz)/{s}", .{fname});
            break :blk s;
        };
        const k: u32 = @intCast(l.files.items.len);
        try l.files.append(l.a, .{ .path = path, .module = name, .src = src });
        var diag: parser.Diag = .{};
        var mod = parser.parseAt(l.a, src, k * ast.line_stride, &diag) catch |e| switch (e) {
            error.ParseError => {
                l.parse_path = path;
                l.parse_src = src;
                l.parse_diag = diag;
                return error.ParseFailed;
            },
            else => |x| return x,
        };
        try l.flatten(&mod);
        try mangleLocals(l.a, &mod);
        try l.cache.put(l.a, name, mod);
        return mod;
    }

    fn instantiate(l: *Loader, m: *const ast.Module, inst: ast.Instance, out: *std.ArrayList(*ast.Def)) Error!void {
        const fi = inst.line / ast.line_stride;
        const here = if (fi < l.files.items.len) l.files.items[fi].path else if (l.files.items.len > 0) l.files.items[0].path else "";
        const iline = ast.localLine(inst.line);
        const mod = (try l.load(inst.module)) orelse {
            if (indexOf(&builtin_modules, inst.module) != null) {
                if (inst.name) |iname| try emitBuiltinInstance(l.a, inst.module, iname, inst.line, inst.local, out);
                return;
            }
            return l.fail(.{ .kind = "semantic", .file = here, .line = iline, .col = inst.col, .msg = try std.fmt.allocPrint(l.a, "INSTANCE {s}: there is no {s}.tla next to the spec", .{ inst.module, inst.module }) });
        };
        _ = m;
        // the parameters of the instantiated module, and what replaces each
        var params: std.ArrayList([]const u8) = .empty;
        try params.appendSlice(l.a, mod.constants);
        try params.appendSlice(l.a, mod.variables);
        const with = try l.a.alloc(*Node, params.items.len);
        for (params.items, with) |p, *w| {
            w.* = try l.a.create(Node);
            w.*.* = .{ .line = inst.line, .data = .{ .ident = .{ .name = p } } };
        }
        for (inst.substs) |s| {
            const i = indexOf(params.items, s.param) orelse return l.fail(.{ .kind = "semantic", .file = here, .line = iline, .col = inst.col, .msg = try std.fmt.allocPrint(l.a, "INSTANCE {s} WITH {s} <- ...: {s} is not a constant or variable of {s}", .{ inst.module, s.param, s.param, inst.module }) });
            with[i] = s.e;
        }
        const prefix = if (inst.name) |n| try std.fmt.allocPrint(l.a, "{s}!", .{n}) else "";
        var names: std.StringHashMapUnmanaged(void) = .empty;
        for (mod.defs) |d| try names.put(l.a, d.name, {});
        var subst_free: std.StringHashMapUnmanaged(void) = .empty;
        for (with) |w| try collectFree(l.a, w, &subst_free);
        for (inst.params) |ip| try subst_free.put(l.a, ip, {});
        var c = Cloner{ .a = l.a, .params = params.items, .with = with, .names = &names, .prefix = prefix, .subst_free = &subst_free, .inst_params = inst.params };
        for (mod.defs) |d| {
            const nd = try c.def(d);
            nd.name = if (prefix.len > 0) try std.fmt.allocPrint(l.a, "{s}{s}", .{ prefix, d.name }) else d.name;
            if (inst.params.len > 0) {
                const np = try l.a.alloc([]const u8, inst.params.len + nd.params.len);
                @memcpy(np[0..inst.params.len], inst.params);
                @memcpy(np[inst.params.len..], nd.params);
                nd.params = np;
                if (nd.arity.len > 0) {
                    const na = try l.a.alloc(u8, inst.params.len + nd.arity.len);
                    @memset(na[0..inst.params.len], 0);
                    @memcpy(na[inst.params.len..], nd.arity);
                    nd.arity = na;
                }
            }
            nd.local = inst.local or d.local;
            try out.append(l.a, nd);
        }
    }
};

fn emitBuiltinInstance(a: std.mem.Allocator, mod: []const u8, iname: []const u8, line: u32, is_local: bool, out: *std.ArrayList(*ast.Def)) error{OutOfMemory}!void {
    const Op = struct { name: []const u8, arity: u8 };
    const ops: []const Op = if (std.mem.eql(u8, mod, "Sequences"))
        &.{ .{ .name = "Len", .arity = 1 }, .{ .name = "Head", .arity = 1 }, .{ .name = "Tail", .arity = 1 }, .{ .name = "Append", .arity = 2 }, .{ .name = "SubSeq", .arity = 3 }, .{ .name = "Seq", .arity = 1 }, .{ .name = "SelectSeq", .arity = 2 } }
    else if (std.mem.eql(u8, mod, "FiniteSets"))
        &.{ .{ .name = "Cardinality", .arity = 1 }, .{ .name = "IsFiniteSet", .arity = 1 } }
    else if (std.mem.eql(u8, mod, "Naturals"))
        &.{.{ .name = "Nat", .arity = 0 }}
    else if (std.mem.eql(u8, mod, "Integers"))
        &.{ .{ .name = "Nat", .arity = 0 }, .{ .name = "Int", .arity = 0 } }
    else if (std.mem.eql(u8, mod, "TLC"))
        &.{ .{ .name = "Print", .arity = 2 }, .{ .name = "PrintT", .arity = 1 }, .{ .name = "Assert", .arity = 2 }, .{ .name = "ToString", .arity = 1 }, .{ .name = "TLCGet", .arity = 1 }, .{ .name = "TLCSet", .arity = 2 }, .{ .name = "RandomElement", .arity = 1 }, .{ .name = "Permutations", .arity = 1 }, .{ .name = "SortSeq", .arity = 2 } }
    else
        return;
    for (ops) |op| {
        const ps = try a.alloc([]const u8, op.arity);
        const args = try a.alloc(*Node, op.arity);
        for (0..op.arity) |i| {
            ps[i] = try std.fmt.allocPrint(a, "p{d}", .{i});
            args[i] = try a.create(Node);
            args[i].* = .{ .line = line, .data = .{ .ident = .{ .name = ps[i] } } };
        }
        const body = try a.create(Node);
        body.* = if (op.arity == 0)
            .{ .line = line, .data = .{ .ident = .{ .name = op.name } } }
        else
            .{ .line = line, .data = .{ .app = .{ .name = op.name, .args = args } } };
        const d = try a.create(ast.Def);
        d.* = .{
            .name = try std.fmt.allocPrint(a, "{s}!{s}", .{ iname, op.name }),
            .params = ps,
            .body = body,
            .line = line,
            .local = is_local,
        };
        try out.append(a, d);
    }
}

/// Renames `LOCAL` definitions of a loaded secondary module to private names so
/// they cannot be called by importers or collide across modules.
fn mangleLocals(a: std.mem.Allocator, m: *ast.Module) error{OutOfMemory}!void {
    var names: std.StringHashMapUnmanaged(void) = .empty;
    var any = false;
    for (m.defs) |d| if (d.local) {
        try names.put(a, d.name, {});
        any = true;
    };
    if (!any) return;
    const prefix = try std.fmt.allocPrint(a, "{s}$local!", .{m.name});
    const empty_free: std.StringHashMapUnmanaged(void) = .empty;
    var c = Cloner{ .a = a, .params = &.{}, .with = &.{}, .names = &names, .prefix = prefix, .subst_free = &empty_free };
    const new_defs = try a.alloc(*ast.Def, m.defs.len);
    for (m.defs, new_defs) |d, *o| {
        const nd = try c.def(d);
        if (d.local) nd.name = try std.fmt.allocPrint(a, "{s}{s}", .{ prefix, d.name });
        o.* = nd;
    }
    m.defs = new_defs;
    if (m.assumes.len > 0) {
        const new_assumes = try a.alloc(ast.Assume, m.assumes.len);
        for (m.assumes, new_assumes) |as, *o| {
            o.* = as;
            o.node = try c.node(as.node);
        }
        m.assumes = new_assumes;
    }
}

/// Collects every identifier name appearing in `n` (conservative superset of free names,
/// used to trigger capture-avoiding alpha-renaming during INSTANCE WITH).
fn collectFree(a: std.mem.Allocator, n: *const Node, out: *std.StringHashMapUnmanaged(void)) error{OutOfMemory}!void {
    switch (n.data) {
        .ident => |x| try out.put(a, x.name, {}),
        .app => |x| {
            try out.put(a, x.name, {});
            for (x.args) |e| try collectFree(a, e, out);
        },
        .prime => |e| try collectFree(a, e, out),
        .unop => |x| try collectFree(a, x.e, out),
        .binop => |x| {
            try collectFree(a, x.l, out);
            try collectFree(a, x.r, out);
        },
        .conj, .disj, .set_enum, .tuple, .product => |xs| for (xs) |e| try collectFree(a, e, out),
        .if_ => |x| {
            try collectFree(a, x.c, out);
            try collectFree(a, x.t, out);
            try collectFree(a, x.e, out);
        },
        .case_ => |x| {
            for (x.arms) |arm| {
                try collectFree(a, arm.cond, out);
                try collectFree(a, arm.val, out);
            }
            if (x.other) |o| try collectFree(a, o, out);
        },
        .let => |x| {
            for (x.defs) |d| {
                if (d.fn_binds) |bs| for (bs) |b| try collectFree(a, b.set, out);
                try collectFree(a, d.body, out);
            }
            try collectFree(a, x.body, out);
        },
        .exists, .forall => |x| {
            for (x.binds) |b| try collectFree(a, b.set, out);
            try collectFree(a, x.body, out);
        },
        .choose => |x| {
            try collectFree(a, x.set, out);
            try collectFree(a, x.body, out);
        },
        .set_filter => |x| {
            try collectFree(a, x.set, out);
            try collectFree(a, x.pred, out);
        },
        .set_map => |x| {
            for (x.binds) |b| try collectFree(a, b.set, out);
            try collectFree(a, x.e, out);
        },
        .func => |x| {
            for (x.binds) |b| try collectFree(a, b.set, out);
            try collectFree(a, x.body, out);
        },
        .record, .record_set => |fs| for (fs) |f| try collectFree(a, f.e, out),
        .func_set => |x| {
            try collectFree(a, x.dom, out);
            try collectFree(a, x.rng, out);
        },
        .apply => |x| {
            try collectFree(a, x.f, out);
            for (x.args) |e| try collectFree(a, e, out);
        },
        .dot => |x| try collectFree(a, x.e, out),
        .except => |x| {
            try collectFree(a, x.f, out);
            for (x.updates) |u| {
                try collectFree(a, u.val, out);
                for (u.path) |pe| if (pe == .index) for (pe.index) |e| try collectFree(a, e, out);
            }
        },
        .action_sq, .action_angle => |x| {
            try collectFree(a, x.a, out);
            try collectFree(a, x.sub, out);
        },
        .fairness => |x| {
            try collectFree(a, x.sub, out);
            try collectFree(a, x.a, out);
        },
        .lambda => |d| try collectFree(a, d.body, out),
        .num, .str, .boolean, .boolean_set, .at => {},
    }
}

fn indexOf(xs: []const []const u8, name: []const u8) ?usize {
    for (xs, 0..) |x, i| if (std.mem.eql(u8, x, name)) return i;
    return null;
}

/// Copies definitions of an instantiated module: its parameters replaced by
/// their substitutes, references to its definitions renamed with the prefix,
/// and names bound inside (quantifiers, LET, parameters) left alone.
const Cloner = struct {
    a: std.mem.Allocator,
    params: []const []const u8,
    with: []const *Node,
    names: *const std.StringHashMapUnmanaged(void),
    prefix: []const u8,
    subst_free: *const std.StringHashMapUnmanaged(void),
    inst_params: []const []const u8 = &.{},
    scope: std.ArrayList([]const u8) = .empty,
    /// alpha-renamings for binders that would otherwise capture names in `with`
    alpha: std.ArrayList(struct { from: []const u8, to: []const u8 }) = .empty,
    alpha_seq: u32 = 0,
    /// copying a substitute (an expression of the instantiating module): no renaming
    raw: bool = false,

    const Err = error{OutOfMemory};

    fn bound(c: *const Cloner, name: []const u8) bool {
        return indexOf(c.scope.items, name) != null;
    }

    fn alphaOf(c: *const Cloner, name: []const u8) ?[]const u8 {
        var i = c.alpha.items.len;
        while (i > 0) {
            i -= 1;
            if (std.mem.eql(u8, c.alpha.items[i].from, name)) return c.alpha.items[i].to;
        }
        return null;
    }

    /// Binds `name` in scope, alpha-renaming it if it could capture a free name of `with`.
    fn bindOne(c: *Cloner, name: []const u8) Err![]const u8 {
        try c.scope.append(c.a, name);
        if (!c.raw and c.subst_free.contains(name)) {
            c.alpha_seq += 1;
            const fresh = try std.fmt.allocPrint(c.a, "{s}$a{d}", .{ name, c.alpha_seq });
            try c.alpha.append(c.a, .{ .from = name, .to = fresh });
            return fresh;
        }
        return name;
    }

    fn bindSlice(c: *Cloner, names: []const []const u8) Err![]const []const u8 {
        const out = try c.a.alloc([]const u8, names.len);
        for (names, out) |nm, *o| o.* = try c.bindOne(nm);
        return out;
    }

    /// Clones a bind list: domain sets are cloned under the OUTER scope first,
    /// then the bound names are pushed (and alpha-renamed if needed).
    fn cloneBinds(c: *Cloner, bs: []const ast.Bind) Err![]ast.Bind {
        const out = try c.a.alloc(ast.Bind, bs.len);
        for (bs, out) |b, *o| {
            o.* = b;
            o.set = try c.node(b.set);
        }
        for (out) |*o| o.names = try c.bindSlice(o.names);
        return out;
    }

    fn def(c: *Cloner, d: *const ast.Def) Err!*ast.Def {
        const out = try c.a.create(ast.Def);
        out.* = d.*;
        const s0 = c.scope.items.len;
        const a0 = c.alpha.items.len;
        defer {
            c.scope.items.len = s0;
            c.alpha.items.len = a0;
        }
        out.params = try c.bindSlice(d.params);
        out.fn_binds = if (d.fn_binds) |bs| try c.cloneBinds(bs) else null;
        out.body = try c.node(d.body);
        return out;
    }

    /// The name a free reference to `name` has in the copy.
    fn rename(c: *Cloner, name: []const u8) Err![]const u8 {
        if (c.names.contains(name) and c.prefix.len > 0) return std.fmt.allocPrint(c.a, "{s}{s}", .{ c.prefix, name });
        return name;
    }

    fn node(c: *Cloner, n: *const Node) Err!*Node {
        if (!c.raw) switch (n.data) {
            .ident => |x| if (!c.bound(x.name)) if (indexOf(c.params, x.name)) |i| {
                // a parameter: a copy of its substitute
                c.raw = true;
                defer c.raw = false;
                const e = try c.node(c.with[i]);
                if (n.paren) e.paren = true;
                return e;
            },
            else => {},
        };
        const out = try c.a.create(Node);
        out.* = n.*;
        const s0 = c.scope.items.len;
        const a0 = c.alpha.items.len;
        defer {
            c.scope.items.len = s0;
            c.alpha.items.len = a0;
        }
        switch (n.data) {
            .exists => |q| {
                const bs = try c.cloneBinds(q.binds);
                out.data = .{ .exists = .{ .binds = bs, .body = try c.node(q.body) } };
            },
            .forall => |q| {
                const bs = try c.cloneBinds(q.binds);
                out.data = .{ .forall = .{ .binds = bs, .body = try c.node(q.body) } };
            },
            .set_map => |x| {
                const bs = try c.cloneBinds(x.binds);
                out.data = .{ .set_map = .{ .binds = bs, .e = try c.node(x.e) } };
            },
            .func => |x| {
                const bs = try c.cloneBinds(x.binds);
                out.data = .{ .func = .{ .binds = bs, .body = try c.node(x.body) } };
            },
            .choose => |x| {
                const set = try c.node(x.set);
                const nm = try c.bindOne(x.name);
                out.data = .{ .choose = .{ .name = nm, .set = set, .body = try c.node(x.body) } };
            },
            .set_filter => |x| {
                const set = try c.node(x.set);
                const nm = try c.bindOne(x.name);
                out.data = .{ .set_filter = .{ .name = nm, .set = set, .pred = try c.node(x.pred) } };
            },
            .let => |x| {
                const ds = try c.a.alloc(*ast.Def, x.defs.len);
                for (x.defs, ds) |d, *o| {
                    const nm = try c.bindOne(d.name);
                    const nd = try c.def(d);
                    nd.name = nm;
                    o.* = nd;
                }
                out.data = .{ .let = .{ .defs = ds, .body = try c.node(x.body) } };
            },
            else => {
                out.data = switch (n.data) {
                    inline else => |payload, tag| @unionInit(Node.Data, @tagName(tag), try c.copy(@TypeOf(payload), payload)),
                };
            },
        }
        if (!c.raw) switch (out.data) {
            .ident => |*x| if (c.bound(x.name)) {
                if (c.alphaOf(x.name)) |to| x.name = to;
            } else {
                const orig = x.name;
                const ren = try c.rename(orig);
                if (c.inst_params.len > 0 and c.names.contains(orig) and c.prefix.len > 0) {
                    const iargs = try c.a.alloc(*Node, c.inst_params.len);
                    for (c.inst_params, iargs) |ip, *ia| {
                        const in = try c.a.create(Node);
                        in.* = .{ .line = out.line, .data = .{ .ident = .{ .name = ip } } };
                        ia.* = in;
                    }
                    out.data = .{ .app = .{ .name = ren, .args = iargs } };
                } else x.name = ren;
            },
            .app => |*x| if (c.bound(x.name)) {
                if (c.alphaOf(x.name)) |to| x.name = to;
            } else {
                if (indexOf(c.params, x.name)) |i| {
                    // an operator parameter replaced by an operator's name
                    if (c.with[i].data == .ident) x.name = c.with[i].data.ident.name;
                } else {
                    const orig = x.name;
                    x.name = try c.rename(orig);
                    if (c.inst_params.len > 0 and c.names.contains(orig) and c.prefix.len > 0) {
                        const nargs = try c.a.alloc(*Node, c.inst_params.len + x.args.len);
                        for (c.inst_params, 0..) |ip, idx| {
                            const in = try c.a.create(Node);
                            in.* = .{ .line = out.line, .data = .{ .ident = .{ .name = ip } } };
                            nargs[idx] = in;
                        }
                        @memcpy(nargs[c.inst_params.len..], x.args);
                        x.args = nargs;
                    }
                }
            },
            else => {},
        };
        return out;
    }

    /// A deep copy of part of a node.
    fn copy(c: *Cloner, comptime T: type, x: T) Err!T {
        if (T == ast.Ref) return x;
        switch (@typeInfo(T)) {
            .pointer => |p| switch (p.size) {
                .one => {
                    if (p.child == Node) return c.node(x);
                    if (p.child == ast.Def) return c.def(x);
                    return x;
                },
                .slice => {
                    if (p.child == u8 or p.child == []const u8) return x;
                    const out = try c.a.alloc(p.child, x.len);
                    for (x, out) |e, *o| o.* = try c.copy(p.child, e);
                    return out;
                },
                else => return x,
            },
            .optional => |o| return if (x) |v| try c.copy(o.child, v) else null,
            .@"struct" => |s| {
                var out: T = x;
                inline for (s.field_names, s.field_types) |f, FT| @field(out, f) = try c.copy(FT, @field(x, f));
                return out;
            },
            .@"union" => switch (x) {
                inline else => |payload, tag| return @unionInit(T, @tagName(tag), try c.copy(@TypeOf(payload), payload)),
            },
            else => return x,
        }
    }
};
