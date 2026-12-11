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
pub const builtin_modules = [_][]const u8{ "Naturals", "Integers", "Sequences", "FiniteSets", "TLC", "Reals", "Bags", "TLCExt", "Randomization" };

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
        for (m.extends) |name| {
            const x = (try l.load(name)) orelse continue;
            for (x.constants) |c| if (indexOf(consts.items, c) == null) try consts.append(l.a, c);
            for (x.variables) |v| if (indexOf(vars.items, v) == null) try vars.append(l.a, v);
            for (x.defs) |d| if (std.mem.indexOfScalar(*ast.Def, defs.items, d) == null) try defs.append(l.a, d);
            try assumes.appendSlice(l.a, x.assumes);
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
        // is, if the spec ships its own
        const file = if (indexOf(&builtin_modules, name) != null) null else std.Io.Dir.cwd().readFileAlloc(l.io, path, l.a, .limited(1 << 26)) catch null;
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
        try l.cache.put(l.a, name, mod);
        return mod;
    }

    fn instantiate(l: *Loader, m: *const ast.Module, inst: ast.Instance, out: *std.ArrayList(*ast.Def)) Error!void {
        const here = if (ast.fileOf(inst.line)) |f| f.path else if (l.files.items.len > 0) l.files.items[0].path else "";
        const iline = ast.localLine(inst.line);
        const mod = (try l.load(inst.module)) orelse {
            if (indexOf(&builtin_modules, inst.module) != null) return; // INSTANCE Naturals: as EXTENDS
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
        var c = Cloner{ .a = l.a, .params = params.items, .with = with, .names = &names, .prefix = prefix };
        for (mod.defs) |d| {
            const nd = try c.def(d);
            nd.name = if (prefix.len > 0) try std.fmt.allocPrint(l.a, "{s}{s}", .{ prefix, d.name }) else d.name;
            try out.append(l.a, nd);
        }
    }
};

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
    scope: std.ArrayList([]const u8) = .empty,
    /// copying a substitute (an expression of the instantiating module): no renaming
    raw: bool = false,

    const Err = error{OutOfMemory};

    fn bound(c: *const Cloner, name: []const u8) bool {
        return indexOf(c.scope.items, name) != null;
    }

    fn push(c: *Cloner, names: []const []const u8) Err!usize {
        try c.scope.appendSlice(c.a, names);
        return names.len;
    }

    fn pushBinds(c: *Cloner, bs: []const ast.Bind) Err!usize {
        var k: usize = 0;
        for (bs) |b| k += try c.push(b.names);
        return k;
    }

    fn def(c: *Cloner, d: *const ast.Def) Err!*ast.Def {
        const out = try c.a.create(ast.Def);
        out.* = d.*;
        var k = try c.push(d.params);
        if (d.fn_binds) |bs| k += try c.pushBinds(bs);
        defer c.scope.items.len -= k;
        out.fn_binds = if (d.fn_binds) |bs| try c.copy([]ast.Bind, bs) else null;
        out.body = try c.node(d.body);
        return out;
    }

    /// The name a free reference to `name` has in the copy (null: a parameter).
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
        var k: usize = 0;
        switch (n.data) {
            .exists, .forall => |q| k = try c.pushBinds(q.binds),
            .set_map => |x| k = try c.pushBinds(x.binds),
            .func => |x| k = try c.pushBinds(x.binds),
            .choose => |x| k = try c.push(&.{x.name}),
            .set_filter => |x| k = try c.push(&.{x.name}),
            .let => |x| for (x.defs) |d| {
                k += try c.push(&.{d.name});
            },
            else => {},
        }
        defer c.scope.items.len -= k;
        const out = try c.a.create(Node);
        out.* = n.*;
        out.data = switch (n.data) {
            inline else => |payload, tag| @unionInit(Node.Data, @tagName(tag), try c.copy(@TypeOf(payload), payload)),
        };
        if (!c.raw) switch (out.data) {
            .ident => |*x| if (!c.bound(x.name)) {
                x.name = try c.rename(x.name);
            },
            .app => |*x| if (!c.bound(x.name)) {
                if (indexOf(c.params, x.name)) |i| {
                    // an operator parameter replaced by an operator's name
                    if (c.with[i].data == .ident) x.name = c.with[i].data.ident.name;
                } else x.name = try c.rename(x.name);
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
