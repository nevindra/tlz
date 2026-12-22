//! `tlz lint`: fast static analysis on the resolved AST for common TLA+ spec
//! mistakes (unprimed updates, missing variable assignments, unused declarations,
//! and shadowed variable/constant names) without running BFS.

const std = @import("std");
const ast = @import("ast.zig");
const parser = @import("parser.zig");
const cfgp = @import("cfg.zig");
const E = @import("eval.zig");
const prep = @import("prep.zig");
const format = @import("format.zig");
const cache = @import("cache.zig");
const rt = @import("rt.zig");
const tlz_parse = @import("tlz_parse.zig");
const tlz_type = @import("tlz_type.zig");
const tlz_lower = @import("tlz_lower.zig");

const Node = ast.Node;
const Def = ast.Def;

pub const Opts = struct {
    spec: []const u8,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    profile: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    search_paths: []const []const u8 = &.{},
    json: bool = false,
    out_w: ?*std.Io.Writer = null,
    err_w: ?*std.Io.Writer = null,
    deps_out: ?*std.ArrayList([]const u8) = null,
};

pub const Diagnostic = struct {
    code: []const u8,
    severity: []const u8 = "warning",
    file: []const u8,
    line: u32,
    col: u32 = 1,
    message: []const u8,
    suggested_patch: ?[]const u8 = null,
};

const Linter = struct {
    a: std.mem.Allocator,
    p: *const E.Program,
    spath: []const u8,
    src: []const u8,
    diags: std.ArrayList(Diagnostic) = .empty,

    fn emit(self: *Linter, code: []const u8, line: u32, col_hint: ?[]const u8, msg: []const u8) !void {
        const fl = ast.fileLine(self.p.src_files, self.spath, line);
        // Only emit diagnostics for the primary spec file.
        if (line >= ast.line_stride) return;
        var col: u32 = 1;
        if (col_hint) |word| if (fl.line > 0) {
            if (findWordOnLine(self.src, fl.line, word)) |c| col = c;
        };
        // Deduplicate identical (code, line, message)
        for (self.diags.items) |d| {
            if (d.line == fl.line and std.mem.eql(u8, d.code, code) and std.mem.eql(u8, d.message, msg)) return;
        }
        try self.diags.append(self.a, .{
            .code = code,
            .file = fl.file,
            .line = fl.line,
            .col = col,
            .message = msg,
        });
    }

    fn isStateOrConst(self: *const Linter, name: []const u8) ?[]const u8 {
        for (self.p.m.variables) |v| if (std.mem.eql(u8, v, name)) return "variable";
        for (self.p.m.constants) |c| if (std.mem.eql(u8, c, name)) return "constant";
        return null;
    }

    /// Rule 1: shadowed-name — local LET, quantifier, or LAMBDA binding shadowing a VARIABLE or CONSTANT.
    fn checkShadowing(self: *Linter) !void {
        for (self.p.m.defs) |d| {
            if (d.line >= ast.line_stride) continue;
            if (d.fn_binds) |bs| try self.checkBindsShadow(bs, d.line);
            try self.checkNodeShadow(d.body);
        }
    }

    fn checkBindsShadow(self: *Linter, bs: []const ast.Bind, fallback_line: u32) anyerror!void {
        for (bs) |b| {
            try self.checkNodeShadow(b.set);
            const names = b.pattern orelse b.names;
            for (names) |nm| {
                if (self.isStateOrConst(nm)) |kind| {
                    try self.emit(
                        "shadowed-name",
                        if (b.set.line > 0) b.set.line else fallback_line,
                        nm,
                        try std.fmt.allocPrint(self.a, "local binding '{s}' shadows {s} '{s}'", .{ nm, kind, nm }),
                    );
                }
            }
        }
    }

    fn checkNodeShadow(self: *Linter, n: *const Node) anyerror!void {
        switch (n.data) {
            .num, .str, .boolean, .boolean_set, .at, .ident => {},
            .app => |ap| for (ap.args) |arg| try self.checkNodeShadow(arg),
            .prime => |e| try self.checkNodeShadow(e),
            .unop => |u| try self.checkNodeShadow(u.e),
            .binop => |b| {
                try self.checkNodeShadow(b.l);
                try self.checkNodeShadow(b.r);
            },
            .conj, .disj, .set_enum, .product, .tuple => |xs| for (xs) |x| try self.checkNodeShadow(x),
            .if_ => |x| {
                try self.checkNodeShadow(x.c);
                try self.checkNodeShadow(x.t);
                try self.checkNodeShadow(x.e);
            },
            .case_ => |x| {
                for (x.arms) |arm| {
                    try self.checkNodeShadow(arm.cond);
                    try self.checkNodeShadow(arm.val);
                }
                if (x.other) |o| try self.checkNodeShadow(o);
            },
            .let => |l| {
                for (l.defs) |d| {
                    if (self.isStateOrConst(d.name)) |kind| {
                        try self.emit(
                            "shadowed-name",
                            d.line,
                            d.name,
                            try std.fmt.allocPrint(self.a, "LET definition '{s}' shadows {s} '{s}'", .{ d.name, kind, d.name }),
                        );
                    }
                    if (d.fn_binds) |bs| try self.checkBindsShadow(bs, d.line);
                    try self.checkNodeShadow(d.body);
                }
                try self.checkNodeShadow(l.body);
            },
            .exists, .forall => |q| {
                try self.checkBindsShadow(q.binds, n.line);
                try self.checkNodeShadow(q.body);
            },
            .choose => |ch| {
                try self.checkNodeShadow(ch.set);
                if (self.isStateOrConst(ch.name)) |kind| {
                    try self.emit(
                        "shadowed-name",
                        n.line,
                        ch.name,
                        try std.fmt.allocPrint(self.a, "CHOOSE binding '{s}' shadows {s} '{s}'", .{ ch.name, kind, ch.name }),
                    );
                }
                try self.checkNodeShadow(ch.body);
            },
            .set_filter => |sf| {
                try self.checkNodeShadow(sf.set);
                if (self.isStateOrConst(sf.name)) |kind| {
                    try self.emit(
                        "shadowed-name",
                        n.line,
                        sf.name,
                        try std.fmt.allocPrint(self.a, "set-filter binding '{s}' shadows {s} '{s}'", .{ sf.name, kind, sf.name }),
                    );
                }
                try self.checkNodeShadow(sf.pred);
            },
            .set_map => |sm| {
                try self.checkBindsShadow(sm.binds, n.line);
                try self.checkNodeShadow(sm.e);
            },
            .record, .record_set => |fs| for (fs) |f| try self.checkNodeShadow(f.e),
            .func => |f| {
                try self.checkBindsShadow(f.binds, n.line);
                try self.checkNodeShadow(f.body);
            },
            .func_set => |fs| {
                try self.checkNodeShadow(fs.dom);
                try self.checkNodeShadow(fs.rng);
            },
            .apply => |ap| {
                try self.checkNodeShadow(ap.f);
                for (ap.args) |arg| try self.checkNodeShadow(arg);
            },
            .dot => |d| try self.checkNodeShadow(d.e),
            .except => |ex| {
                try self.checkNodeShadow(ex.f);
                for (ex.updates) |u| {
                    for (u.path) |pe| if (pe == .index) for (pe.index) |ix| try self.checkNodeShadow(ix);
                    try self.checkNodeShadow(u.val);
                }
            },
            .action_sq, .action_angle => |as| {
                try self.checkNodeShadow(as.a);
                try self.checkNodeShadow(as.sub);
            },
            .fairness => |f| {
                try self.checkNodeShadow(f.sub);
                try self.checkNodeShadow(f.a);
            },
            .lambda => |d| {
                for (d.params) |pm| {
                    if (self.isStateOrConst(pm)) |kind| {
                        try self.emit(
                            "shadowed-name",
                            n.line,
                            pm,
                            try std.fmt.allocPrint(self.a, "LAMBDA parameter '{s}' shadows {s} '{s}'", .{ pm, kind, pm }),
                        );
                    }
                }
                try self.checkNodeShadow(d.body);
            },
        }
    }

    /// Rules 2 & 3: unprimed-update and missing-assignment on Next action branches.
    fn checkNextAction(self: *Linter, next_node: *const Node, next_name: []const u8) !void {
        if (self.p.m.variables.len == 0) return;
        var branches: std.ArrayList(Branch) = .empty;
        const init_assigned = try self.a.alloc(bool, self.p.m.variables.len);
        @memset(init_assigned, false);
        var b0 = Branch{
            .name = next_name,
            .line = next_node.line,
            .assigned = init_assigned,
        };
        try self.collectBranches(next_node, &b0, &branches, 0);
        for (branches.items) |br| {
            if (br.opaque_or_false) continue;
            // Check unprimed-update suspects on this branch
            for (br.suspects.items) |sus| {
                if (!br.assigned[sus.var_idx]) {
                    const vname = self.p.m.variables[sus.var_idx];
                    var eb: std.Io.Writer.Allocating = .init(self.a);
                    try ast.formatExpr(&eb.writer, sus.node);
                    try self.emit(
                        "unprimed-update",
                        sus.node.line,
                        vname,
                        try std.fmt.allocPrint(self.a, "'{s}' inside action {s} compares unprimed {s}; did you mean \"{s}' = ...\"?", .{ eb.written(), br.name, vname, vname }),
                    );
                }
            }
            // Check missing-assignment only if this branch actually updates at least one variable
            // (a branch with 0 assignments is usually a pure guard or UNCHANGED-only or stub).
            var any_assigned = false;
            for (br.assigned) |ok| if (ok) {
                any_assigned = true;
                break;
            };
            if (!any_assigned) continue;
            for (br.assigned, 0..) |ok, vi| {
                if (!ok) {
                    const vname = self.p.m.variables[vi];
                    try self.emit(
                        "missing-assignment",
                        br.line,
                        br.name,
                        try std.fmt.allocPrint(self.a, "branch '{s}' never assigns or UNCHANGEDs variable '{s}'", .{ br.name, vname }),
                    );
                }
            }
        }
    }

    const Suspect = struct { var_idx: u32, node: *const Node };

    const Branch = struct {
        name: []const u8,
        line: u32,
        assigned: []bool,
        suspects: std.ArrayList(Suspect) = .empty,
        opaque_or_false: bool = false,

        fn clone(b: *const Branch, a: std.mem.Allocator) !Branch {
            var sus: std.ArrayList(Suspect) = .empty;
            try sus.appendSlice(a, b.suspects.items);
            return .{
                .name = b.name,
                .line = b.line,
                .assigned = try a.dupe(bool, b.assigned),
                .suspects = sus,
                .opaque_or_false = b.opaque_or_false,
            };
        }
    };

    fn collectBranches(self: *Linter, n: *const Node, cur: *Branch, out: *std.ArrayList(Branch), depth: u32) anyerror!void {
        if (out.items.len >= 128 or depth > 14) {
            cur.opaque_or_false = true;
            try out.append(self.a, cur.*);
            return;
        }
        switch (n.data) {
            .boolean => |b| {
                if (!b) cur.opaque_or_false = true;
                try out.append(self.a, cur.*);
            },
            .disj => |xs| {
                for (xs) |x| {
                    var copy = try cur.clone(self.a);
                    try self.collectBranches(x, &copy, out, depth + 1);
                }
            },
            .conj => |xs| {
                var active: std.ArrayList(Branch) = .empty;
                try active.append(self.a, cur.*);
                for (xs) |x| {
                    var next_active: std.ArrayList(Branch) = .empty;
                    for (active.items) |*br| {
                        if (br.opaque_or_false or next_active.items.len >= 128) {
                            br.opaque_or_false = true;
                            try next_active.append(self.a, br.*);
                            continue;
                        }
                        try self.collectBranches(x, br, &next_active, depth + 1);
                    }
                    active = next_active;
                }
                for (active.items) |br| try out.append(self.a, br);
            },
            .if_ => |x| {
                var bt = try cur.clone(self.a);
                try self.collectBranches(x.t, &bt, out, depth + 1);
                var be = try cur.clone(self.a);
                try self.collectBranches(x.e, &be, out, depth + 1);
            },
            .case_ => |x| {
                for (x.arms) |arm| {
                    var bc = try cur.clone(self.a);
                    try self.collectBranches(arm.val, &bc, out, depth + 1);
                }
                if (x.other) |o| {
                    var bo = try cur.clone(self.a);
                    try self.collectBranches(o, &bo, out, depth + 1);
                }
            },
            .exists => |q| {
                try self.collectBranches(q.body, cur, out, depth + 1);
            },
            .let => |l| {
                try self.collectBranches(l.body, cur, out, depth + 1);
            },
            .ident => |id| {
                switch (id.ref) {
                    .op => |d| {
                        if (d.fn_binds == null and d.params.len == 0) {
                            cur.name = d.name;
                            if (d.line > 0) cur.line = d.line;
                            try self.collectBranches(d.body, cur, out, depth + 1);
                            return;
                        }
                    },
                    .local => {
                        cur.opaque_or_false = true;
                    },
                    else => {},
                }
                try out.append(self.a, cur.*);
            },
            .app => |ap| {
                if (ap.ref == .builtin and ap.ref.builtin == .cdot and ap.args.len == 2) {
                    try self.collectBranches(ap.args[1], cur, out, depth + 1);
                    return;
                }
                // Any primed variable passed by name as an argument counts as assigned.
                for (ap.args) |arg| markPrimesIn(arg, cur.assigned);
                switch (ap.ref) {
                    .op => |d| {
                        if (d.fn_binds == null and !d.higherOrder()) {
                            cur.name = d.name;
                            if (d.line > 0) cur.line = d.line;
                            try self.collectBranches(d.body, cur, out, depth + 1);
                            return;
                        }
                        cur.opaque_or_false = true;
                    },
                    .local => cur.opaque_or_false = true,
                    else => {},
                }
                try out.append(self.a, cur.*);
            },
            .unop => |u| {
                if (u.op == .unchanged) {
                    var visited: std.AutoHashMapUnmanaged(*const Def, void) = .empty;
                    try markUnchangedVars(self.a, u.e, cur.assigned, &visited);
                }
                try out.append(self.a, cur.*);
            },
            .binop => |b| {
                if (b.op == .eq or b.op == .in) {
                    if (b.l.data == .prime) {
                        markAssignedTarget(b.l.data.prime, cur.assigned);
                    } else if (b.op == .eq and b.l.data == .ident and b.l.data.ident.ref == .variable) {
                        const vi = b.l.data.ident.ref.variable;
                        if (isSuspiciousSelfUpdate(b.r, vi)) {
                            try cur.suspects.append(self.a, .{ .var_idx = vi, .node = n });
                        }
                    } else if (b.l.data == .ident and b.l.data.ident.ref == .local) {
                        // Assignment to an operator parameter that may be x'
                        cur.opaque_or_false = true;
                    }
                } else if (b.op == .implies) {
                    // Guarded implication (P => Q) inside an action is often a conditional update or guard
                    var b1 = try cur.clone(self.a);
                    try self.collectBranches(b.r, &b1, out, depth + 1);
                    return;
                }
                try out.append(self.a, cur.*);
            },
            else => {
                // Any other expression (e.g., primed expression or guard)
                markPrimesIn(n, cur.assigned);
                try out.append(self.a, cur.*);
            },
        }
    }
};

fn markAssignedTarget(n: *const Node, assigned: []bool) void {
    switch (n.data) {
        .ident => |id| if (id.ref == .variable) {
            assigned[id.ref.variable] = true;
        },
        .tuple => |xs| for (xs) |x| markAssignedTarget(x, assigned),
        else => {},
    }
}

fn markPrimesIn(n: *const Node, assigned: []bool) void {
    switch (n.data) {
        .prime => |e| markAssignedTarget(e, assigned),
        .tuple => |xs| for (xs) |x| markPrimesIn(x, assigned),
        .conj, .disj => |xs| for (xs) |x| markPrimesIn(x, assigned),
        .binop => |b| {
            markPrimesIn(b.l, assigned);
            markPrimesIn(b.r, assigned);
        },
        .unop => |u| markPrimesIn(u.e, assigned),
        .app => |ap| for (ap.args) |arg| markPrimesIn(arg, assigned),
        else => {},
    }
}

fn markUnchangedVars(a: std.mem.Allocator, n: *const Node, assigned: []bool, visited: *std.AutoHashMapUnmanaged(*const Def, void)) error{OutOfMemory}!void {
    switch (n.data) {
        .ident => |id| switch (id.ref) {
            .variable => |vi| assigned[vi] = true,
            .op => |d| {
                if (visited.contains(d)) return;
                try visited.put(a, d, {});
                if (d.params.len == 0 and d.fn_binds == null) try markUnchangedVars(a, d.body, assigned, visited);
            },
            else => {},
        },
        .tuple => |xs| for (xs) |x| try markUnchangedVars(a, x, assigned, visited),
        else => {},
    }
}

fn referencesVar(n: *const Node, vi: u32) bool {
    return switch (n.data) {
        .ident => |id| id.ref == .variable and id.ref.variable == vi,
        .binop => |b| referencesVar(b.l, vi) or referencesVar(b.r, vi),
        .unop => |u| referencesVar(u.e, vi),
        .app => |ap| for (ap.args) |arg| {
            if (referencesVar(arg, vi)) break true;
        } else false,
        .apply => |ap| referencesVar(ap.f, vi) or for (ap.args) |arg| {
            if (referencesVar(arg, vi)) break true;
        } else false,
        .except => |ex| referencesVar(ex.f, vi),
        .tuple, .set_enum => |xs| for (xs) |x| {
            if (referencesVar(x, vi)) break true;
        } else false,
        .dot => |d| referencesVar(d.e, vi),
        else => false,
    };
}

/// TRUE when `rhs` in `v = rhs` looks like a state update of `v` that forgot a prime `'`
/// (e.g., `x = x + 1`, `s = Append(s, m)`, `s = Tail(s)`, `f = [f EXCEPT ![i] = e]`, `s = s \cup {m}`).
fn isSuspiciousSelfUpdate(rhs: *const Node, vi: u32) bool {
    return switch (rhs.data) {
        .binop => |b| switch (b.op) {
            .plus, .minus, .cup, .setminus => referencesVar(b.l, vi) or referencesVar(b.r, vi),
            else => false,
        },
        .except => |ex| referencesVar(ex.f, vi),
        .app => |ap| switch (ap.ref) {
            .builtin => |bi| switch (bi) {
                .append, .tail, .concat, .subseq => ap.args.len > 0 and referencesVar(ap.args[0], vi),
                else => false,
            },
            else => false,
        },
        else => false,
    };
}

fn findWordOnLine(src: []const u8, target_line: u32, word: []const u8) ?u32 {
    var line: u32 = 1;
    var i: usize = 0;
    while (i < src.len and line < target_line) : (i += 1) {
        if (src[i] == '\n') line += 1;
    }
    if (line != target_line) return null;
    const start = i;
    var end = start;
    while (end < src.len and src[end] != '\n') end += 1;
    const slice = src[start..end];
    if (std.mem.indexOf(u8, slice, word)) |pos| return @intCast(pos + 1);
    return null;
}

/// Extracts the Init and Next nodes from a SPECIFICATION body (`Init /\ [][Next]_v /\ ...`).
fn extractSpecParts(n: *const Node, init_out: *?*const Node, next_out: *?*const Node, next_name_out: *[]const u8, depth: u32) void {
    if (depth > 8) return;
    switch (n.data) {
        .ident => |id| if (id.ref == .op and id.ref.op.params.len == 0 and id.ref.op.fn_binds == null) {
            extractSpecParts(id.ref.op.body, init_out, next_out, next_name_out, depth + 1);
        },
        .conj => |xs| for (xs) |x| extractSpecParts(x, init_out, next_out, next_name_out, depth + 1),
        .unop => |u| if (u.op == .box and u.e.data == .action_sq) {
            next_out.* = u.e.data.action_sq.a;
            if (u.e.data.action_sq.a.data == .ident) next_name_out.* = u.e.data.action_sq.a.data.ident.name;
        },
        .fairness => {},
        else => if (init_out.* == null) {
            init_out.* = n;
        },
    }
}

/// Marks all variables, constants, and definitions transitively reachable from `n`.
const Usage = struct {
    a: std.mem.Allocator,
    vars: []bool,
    consts: []bool,
    defs: std.AutoHashMapUnmanaged(*const Def, void) = .empty,

    fn markDef(u: *Usage, d: *const Def) error{OutOfMemory}!void {
        if (u.defs.contains(d)) return;
        try u.defs.put(u.a, d, {});
        if (d.fn_binds) |bs| for (bs) |b| try u.markNode(b.set);
        try u.markNode(d.body);
    }

    fn markNode(u: *Usage, n: *const Node) error{OutOfMemory}!void {
        switch (n.data) {
            .num, .str, .boolean, .boolean_set, .at => {},
            .ident => |id| switch (id.ref) {
                .variable => |vi| u.vars[vi] = true,
                .constant => |ci| u.consts[ci] = true,
                .op => |d| try u.markDef(d),
                else => {},
            },
            .app => |ap| {
                switch (ap.ref) {
                    .op => |d| try u.markDef(d),
                    .constant => |ci| u.consts[ci] = true,
                    else => {},
                }
                for (ap.args) |arg| try u.markNode(arg);
            },
            .prime => |e| try u.markNode(e),
            .unop => |x| try u.markNode(x.e),
            .binop => |b| {
                try u.markNode(b.l);
                try u.markNode(b.r);
            },
            .conj, .disj, .set_enum, .product, .tuple => |xs| for (xs) |x| try u.markNode(x),
            .if_ => |x| {
                try u.markNode(x.c);
                try u.markNode(x.t);
                try u.markNode(x.e);
            },
            .case_ => |x| {
                for (x.arms) |arm| {
                    try u.markNode(arm.cond);
                    try u.markNode(arm.val);
                }
                if (x.other) |o| try u.markNode(o);
            },
            .let => |l| {
                for (l.defs) |d| {
                    if (d.fn_binds) |bs| for (bs) |b| try u.markNode(b.set);
                    try u.markNode(d.body);
                }
                try u.markNode(l.body);
            },
            .exists, .forall => |q| {
                for (q.binds) |b| try u.markNode(b.set);
                try u.markNode(q.body);
            },
            .choose => |ch| {
                try u.markNode(ch.set);
                try u.markNode(ch.body);
            },
            .set_filter => |sf| {
                try u.markNode(sf.set);
                try u.markNode(sf.pred);
            },
            .set_map => |sm| {
                for (sm.binds) |b| try u.markNode(b.set);
                try u.markNode(sm.e);
            },
            .record, .record_set => |fs| for (fs) |f| try u.markNode(f.e),
            .func => |f| {
                for (f.binds) |b| try u.markNode(b.set);
                try u.markNode(f.body);
            },
            .func_set => |fs| {
                try u.markNode(fs.dom);
                try u.markNode(fs.rng);
            },
            .apply => |ap| {
                try u.markNode(ap.f);
                for (ap.args) |arg| try u.markNode(arg);
            },
            .dot => |d| try u.markNode(d.e),
            .except => |ex| {
                try u.markNode(ex.f);
                for (ex.updates) |up| {
                    for (up.path) |pe| if (pe == .index) for (pe.index) |ix| try u.markNode(ix);
                    try u.markNode(up.val);
                }
            },
            .action_sq, .action_angle => |as| {
                try u.markNode(as.a);
                try u.markNode(as.sub);
            },
            .fairness => |f| {
                try u.markNode(f.sub);
                try u.markNode(f.a);
            },
            .lambda => |d| try u.markNode(d.body),
        }
    }
};

fn isCommonSpecDef(name: []const u8) bool {
    const common = [_][]const u8{ "Spec", "FairSpec", "Liveness", "TypeOK", "TypeInv", "TypeInvariant", "vars", "Symmetry", "Symm", "Perms" };
    for (common) |c| if (std.mem.eql(u8, name, c)) return true;
    return false;
}

const TlzLinter = struct {
    a: std.mem.Allocator,
    spath: []const u8,
    vars: std.StringHashMapUnmanaged(void) = .empty,
    consts: std.StringHashMapUnmanaged(void) = .empty,
    used: std.StringHashMapUnmanaged(void) = .empty,
    diags: std.ArrayList(Diagnostic) = .empty,

    fn emit(self: *TlzLinter, code: []const u8, line: u32, col: u32, msg: []const u8) !void {
        const c = if (col == 0) 1 else col;
        for (self.diags.items) |d| {
            if (d.line == line and std.mem.eql(u8, d.code, code) and std.mem.eql(u8, d.message, msg)) return;
        }
        try self.diags.append(self.a, .{
            .code = code,
            .file = self.spath,
            .line = line,
            .col = c,
            .message = msg,
        });
    }

    fn isVarOrConst(self: *const TlzLinter, name: []const u8) ?[]const u8 {
        if (self.vars.contains(name)) return "variable";
        if (self.consts.contains(name)) return "constant";
        return null;
    }

    fn checkShadow(self: *TlzLinter, kind_label: []const u8, name: []const u8, line: u32, col: u32) !void {
        if (std.mem.eql(u8, name, "_") or std.mem.eql(u8, name, "None")) return;
        if (self.isVarOrConst(name)) |decl_kind| {
            try self.emit(
                "shadowed-name",
                line,
                col,
                try std.fmt.allocPrint(self.a, "{s} '{s}' shadows {s} '{s}'", .{ kind_label, name, decl_kind, name }),
            );
        }
    }

    fn checkBindsShadow(self: *TlzLinter, kind_label: []const u8, binds: []const tlz_parse.BindParam) anyerror!void {
        for (binds) |b| {
            try self.checkExprShadow(b.domain);
            for (b.names) |nm| try self.checkShadow(kind_label, nm, b.line, b.col);
        }
    }

    fn checkMatchPatShadow(self: *TlzLinter, pat: tlz_parse.MatchPat, line: u32) !void {
        switch (pat) {
            .ident => |nm| try self.checkShadow("match binding", nm, line, 1),
            .variant => |v| for (v.fields) |fnm| try self.checkShadow("match binding", fnm, line, 1),
            else => {},
        }
    }

    fn checkExprShadow(self: *TlzLinter, e: *const tlz_parse.Expr) anyerror!void {
        switch (e.data) {
            .num, .boolean, .str, .sym, .ident => {},
            .prime => |inner| try self.checkExprShadow(inner),
            .unop => |u| try self.checkExprShadow(u.e),
            .binop => |b| {
                try self.checkExprShadow(b.l);
                try self.checkExprShadow(b.r);
            },
            .if_then_else => |x| {
                try self.checkExprShadow(x.c);
                try self.checkExprShadow(x.t);
                try self.checkExprShadow(x.e);
            },
            .let_expr => |le| {
                try self.checkExprShadow(le.val);
                try self.checkShadow("let binding", le.name, e.line, e.col);
                try self.checkExprShadow(le.body);
            },
            .quant => |q| {
                try self.checkBindsShadow("local binding", q.binds);
                try self.checkExprShadow(q.body);
            },
            .agg => |ag| {
                if (ag.direct) |d| try self.checkExprShadow(d);
                try self.checkBindsShadow("local binding", ag.binds);
                if (ag.filter) |f| try self.checkExprShadow(f);
                if (ag.expr) |ex| try self.checkExprShadow(ex);
            },
            .set_lit, .seq_lit, .tuple_lit => |xs| for (xs) |x| try self.checkExprShadow(x),
            .set_comp => |sc| {
                try self.checkBindsShadow("local binding", sc.binds);
                if (sc.filter) |f| try self.checkExprShadow(f);
                try self.checkExprShadow(sc.expr);
            },
            .map_lit => |ms| for (ms) |m| {
                try self.checkExprShadow(m.key);
                try self.checkExprShadow(m.val);
            },
            .map_comp => |mc| {
                try self.checkBindsShadow("local binding", mc.binds);
                if (mc.filter) |f| try self.checkExprShadow(f);
                try self.checkExprShadow(mc.key);
                try self.checkExprShadow(mc.val);
            },
            .rec_lit => |rc| {
                if (rc.spread) |sp| try self.checkExprShadow(sp);
                for (rc.fields) |f| try self.checkExprShadow(f.val);
            },
            .call => |cl| {
                try self.checkExprShadow(cl.callee);
                for (cl.args) |arg| try self.checkExprShadow(arg.val);
            },
            .field => |fd| try self.checkExprShadow(fd.target),
            .index => |ix| {
                try self.checkExprShadow(ix.target);
                try self.checkExprShadow(ix.idx);
            },
            .match_expr => |me| {
                try self.checkExprShadow(me.scrutinee);
                for (me.arms) |arm| {
                    try self.checkMatchPatShadow(arm.pat, arm.line);
                    if (arm.guard) |g| try self.checkExprShadow(g);
                    try self.checkExprShadow(arm.body);
                }
            },
            .within => |w| try self.checkExprShadow(w.body),
        }
    }

    fn checkStmtsShadow(self: *TlzLinter, stmts: []const *tlz_parse.Stmt) anyerror!void {
        for (stmts) |s| switch (s.data) {
            .when => |e| try self.checkExprShadow(e),
            .require_ => |rq| try self.checkExprShadow(rq.cond),
            .pick => |pk| {
                try self.checkExprShadow(pk.domain);
                try self.checkShadow("pick binding", pk.name, s.line, s.col);
                if (pk.filter) |f| try self.checkExprShadow(f);
            },
            .let_ => |le| {
                try self.checkExprShadow(le.val);
                try self.checkShadow("let binding", le.name, s.line, s.col);
            },
            .with_ => |w| {
                try self.checkExprShadow(w.target);
                try self.checkShadow("with alias", w.alias, s.line, s.col);
                try self.checkStmtsShadow(w.body);
            },
            .if_ => |x| {
                try self.checkExprShadow(x.cond);
                try self.checkStmtsShadow(x.then_body);
                if (x.else_body) |eb| try self.checkStmtsShadow(eb);
            },
            .match_ => |m| {
                try self.checkExprShadow(m.scrutinee);
                for (m.arms) |arm| {
                    try self.checkMatchPatShadow(arm.pat, arm.line);
                    if (arm.guard) |g| try self.checkExprShadow(g);
                    try self.checkStmtsShadow(arm.body);
                }
            },
            .either_ => |bs| for (bs) |b| try self.checkStmtsShadow(b),
            .for_where => |fw| {
                try self.checkExprShadow(fw.iter);
                try self.checkShadow("for binding", fw.key, s.line, s.col);
                if (fw.val) |vn| try self.checkShadow("for binding", vn, s.line, s.col);
                if (fw.filter) |f| try self.checkExprShadow(f);
                try self.checkStmtsShadow(fw.body);
            },
            .noop, .reject => {},
            .assign => |as| {
                try self.checkExprShadow(as.target);
                try self.checkExprShadow(as.val);
            },
            .swap => |sw| {
                try self.checkExprShadow(sw.lhs1);
                try self.checkExprShadow(sw.lhs2);
                try self.checkExprShadow(sw.rhs1);
                try self.checkExprShadow(sw.rhs2);
            },
            .expr_call => |cl| try self.checkExprShadow(cl),
        };
    }

    fn checkFileShadow(self: *TlzLinter, f: *const tlz_parse.File) !void {
        for (f.states) |st| if (st.init) |e| try self.checkExprShadow(e);
        for (f.internals) |it| if (it.init) |e| try self.checkExprShadow(e);
        for (f.pures) |pr| try self.checkExprShadow(pr.body);
        for (f.steps) |st| try self.checkStmtsShadow(st.body);
        for (f.actions) |act| {
            try self.checkBindsShadow("action parameter", act.params);
            try self.checkStmtsShadow(act.body);
        }
        for (f.fairs) |fr| {
            try self.checkBindsShadow("fair binding", fr.binds);
            for (fr.calls) |cl| for (cl.args) |arg| try self.checkExprShadow(arg);
        }
        for (f.laws) |lw| try self.checkExprShadow(lw.body);
        for (f.witnesses) |wt| try self.checkExprShadow(wt.body);
        for (f.min_checks) |mc| try self.checkExprShadow(mc);
        for (f.constraints) |cn| try self.checkExprShadow(cn);
        for (f.views) |vw| try self.checkExprShadow(vw);
    }

    fn markType(self: *TlzLinter, ty: *const tlz_parse.TypeExpr) anyerror!void {
        switch (ty.data) {
            .bool_, .int_, .nat_ => {},
            .named => |nm| try self.used.put(self.a, nm, {}),
            .range => |rg| {
                try self.markExpr(rg.lo);
                try self.markExpr(rg.hi);
            },
            .variant => |arms| for (arms) |arm| switch (arm) {
                .sym => {},
                .ctor => |ct| for (ct.fields) |f| try self.markType(f.ty),
            },
            .record => |fs| for (fs) |f| try self.markType(f.ty),
            .tuple => |ts| for (ts) |et| try self.markType(et),
            .set, .option => |et| try self.markType(et),
            .map => |m| {
                try self.markType(m.k);
                try self.markType(m.v);
            },
            .table => |m| {
                try self.markType(m.k);
                try self.markType(m.v);
            },
            .seq => |sq| {
                try self.markType(sq.elem);
                try self.markExpr(sq.max);
            },
        }
    }

    fn markBinds(self: *TlzLinter, binds: []const tlz_parse.BindParam) anyerror!void {
        for (binds) |b| try self.markExpr(b.domain);
    }

    fn markExpr(self: *TlzLinter, e: *const tlz_parse.Expr) anyerror!void {
        switch (e.data) {
            .num, .boolean, .str, .sym => {},
            .ident => |nm| try self.used.put(self.a, nm, {}),
            .prime => |inner| try self.markExpr(inner),
            .unop => |u| try self.markExpr(u.e),
            .binop => |b| {
                try self.markExpr(b.l);
                try self.markExpr(b.r);
            },
            .if_then_else => |x| {
                try self.markExpr(x.c);
                try self.markExpr(x.t);
                try self.markExpr(x.e);
            },
            .let_expr => |le| {
                try self.markExpr(le.val);
                try self.markExpr(le.body);
            },
            .quant => |q| {
                try self.markBinds(q.binds);
                try self.markExpr(q.body);
            },
            .agg => |ag| {
                if (ag.direct) |d| try self.markExpr(d);
                try self.markBinds(ag.binds);
                if (ag.filter) |f| try self.markExpr(f);
                if (ag.expr) |ex| try self.markExpr(ex);
            },
            .set_lit, .seq_lit, .tuple_lit => |xs| for (xs) |x| try self.markExpr(x),
            .set_comp => |sc| {
                try self.markBinds(sc.binds);
                if (sc.filter) |f| try self.markExpr(f);
                try self.markExpr(sc.expr);
            },
            .map_lit => |ms| for (ms) |m| {
                try self.markExpr(m.key);
                try self.markExpr(m.val);
            },
            .map_comp => |mc| {
                try self.markBinds(mc.binds);
                if (mc.filter) |f| try self.markExpr(f);
                try self.markExpr(mc.key);
                try self.markExpr(mc.val);
            },
            .rec_lit => |rc| {
                if (rc.spread) |sp| try self.markExpr(sp);
                for (rc.fields) |f| try self.markExpr(f.val);
            },
            .call => |cl| {
                try self.markExpr(cl.callee);
                for (cl.args) |arg| try self.markExpr(arg.val);
            },
            .field => |fd| try self.markExpr(fd.target),
            .index => |ix| {
                try self.markExpr(ix.target);
                try self.markExpr(ix.idx);
            },
            .match_expr => |me| {
                try self.markExpr(me.scrutinee);
                for (me.arms) |arm| {
                    if (arm.guard) |g| try self.markExpr(g);
                    try self.markExpr(arm.body);
                }
            },
            .within => |w| try self.markExpr(w.body),
        }
    }

    fn markStmts(self: *TlzLinter, stmts: []const *tlz_parse.Stmt) anyerror!void {
        for (stmts) |s| switch (s.data) {
            .when => |e| try self.markExpr(e),
            .require_ => |rq| try self.markExpr(rq.cond),
            .pick => |pk| {
                try self.markExpr(pk.domain);
                if (pk.filter) |f| try self.markExpr(f);
            },
            .let_ => |le| try self.markExpr(le.val),
            .with_ => |w| {
                try self.markExpr(w.target);
                try self.markStmts(w.body);
            },
            .if_ => |x| {
                try self.markExpr(x.cond);
                try self.markStmts(x.then_body);
                if (x.else_body) |eb| try self.markStmts(eb);
            },
            .match_ => |m| {
                try self.markExpr(m.scrutinee);
                for (m.arms) |arm| {
                    if (arm.guard) |g| try self.markExpr(g);
                    try self.markStmts(arm.body);
                }
            },
            .either_ => |bs| for (bs) |b| try self.markStmts(b),
            .for_where => |fw| {
                try self.markExpr(fw.iter);
                if (fw.filter) |f| try self.markExpr(f);
                try self.markStmts(fw.body);
            },
            .noop, .reject => {},
            .assign => |as| {
                try self.markExpr(as.target);
                try self.markExpr(as.val);
            },
            .swap => |sw| {
                try self.markExpr(sw.lhs1);
                try self.markExpr(sw.lhs2);
                try self.markExpr(sw.rhs1);
                try self.markExpr(sw.rhs2);
            },
            .expr_call => |cl| try self.markExpr(cl),
        };
    }

    fn markFileUsage(self: *TlzLinter, f: *const tlz_parse.File) !void {
        for (f.types) |td| try self.markType(td.ty);
        for (f.observables) |obs| if (obs.ty) |ty| try self.markType(ty);
        for (f.states) |st| {
            if (st.ty) |ty| try self.markType(ty);
            if (st.init) |e| try self.markExpr(e);
        }
        for (f.internals) |it| {
            if (it.ty) |ty| try self.markType(ty);
            if (it.init) |e| try self.markExpr(e);
        }
        for (f.pures) |pr| {
            for (pr.params) |pm| try self.markType(pm.ty);
            try self.markType(pr.ret);
            try self.markExpr(pr.body);
        }
        for (f.steps) |st| {
            for (st.params) |pm| try self.markType(pm.ty);
            try self.markStmts(st.body);
        }
        for (f.actions) |act| {
            try self.markBinds(act.params);
            try self.markStmts(act.body);
        }
        for (f.fairs) |fr| {
            try self.markBinds(fr.binds);
            for (fr.calls) |cl| {
                try self.used.put(self.a, cl.name, {});
                for (cl.args) |arg| try self.markExpr(arg);
            }
        }
        for (f.laws) |lw| try self.markExpr(lw.body);
        for (f.witnesses) |wt| try self.markExpr(wt.body);
        for (f.min_checks) |mc| try self.markExpr(mc);
        for (f.constraints) |cn| try self.markExpr(cn);
        for (f.views) |vw| try self.markExpr(vw);
    }
};

fn writeOutputTo(w: *std.Io.Writer, spath: []const u8, diags: []const Diagnostic, json: bool) !void {
    if (json) {
        const status = if (diags.len == 0) "ok" else "warn";
        try w.print("{{\"status\":\"{s}\",\"diagnostics\":[", .{status});
        for (diags, 0..) |d, di| {
            if (di > 0) try w.writeByte(',');
            try w.writeAll("{\"code\":");
            try rt.jsonStr(w, d.code);
            try w.writeAll(",\"severity\":");
            try rt.jsonStr(w, d.severity);
            try w.writeAll(",\"file\":");
            try rt.jsonStr(w, d.file);
            try w.print(",\"line\":{d},\"col\":{d},\"message\":", .{ d.line, d.col });
            try rt.jsonStr(w, d.message);
            if (d.suggested_patch) |sp| {
                try w.writeAll(",\"suggestedPatch\":");
                try rt.jsonStr(w, sp);
            }
            try w.writeByte('}');
        }
        try w.writeByte(']');
        try format.jsonTail(w);
        try w.writeAll("}\n");
    } else {
        if (diags.len == 0) {
            try w.print("tlz lint: no issues found in {s}\n", .{spath});
        } else {
            for (diags) |d| {
                try w.print("{s}:{d}:{d}: {s} [{s}]: {s}\n", .{ d.file, d.line, d.col, d.severity, d.code, d.message });
                if (d.suggested_patch) |sp| {
                    try w.print("  suggestion: {s}\n", .{sp});
                }
            }
            try w.print("{d} warning(s) found.\n", .{diags.len});
        }
    }
}

fn writeOutput(io: std.Io, out_w: ?*std.Io.Writer, spath: []const u8, diags: []const Diagnostic, json: bool) !void {
    if (out_w) |w| {
        try writeOutputTo(w, spath, diags, json);
        return;
    }
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    try writeOutputTo(&fw.interface, spath, diags, json);
    try fw.interface.flush();
}

fn runTlz(a: std.mem.Allocator, io: std.Io, o: Opts, rep: format.Rep, spath: []const u8) !u8 {
    if (o.deps_out) |dl| try dl.append(a, spath);
    const src0 = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 24)) catch
        return rep.failAt("semantic", 150, .{ .file = spath }, "Cannot find source file {s}.", .{spath});

    var pdiag = tlz_parse.Diag{};
    const sf_ptr = try a.create(tlz_parse.File);
    sf_ptr.* = tlz_parse.parse(a, src0, &pdiag) catch |e| switch (e) {
        error.ParseFailed => return rep.failAt("parse", 150, .{ .file = spath, .line = pdiag.line, .col = pdiag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, pdiag.line, pdiag.col, pdiag.msg, pdiag.near }),
        else => return e,
    };

    var lf_ptr: ?*tlz_parse.File = null;
    var lf_path: ?[]const u8 = null;
    var cs_opt: ?tlz_type.CheckedSpec = null;

    if (sf_ptr.kind == .laws) {
        var tdiag = tlz_type.Diag{};
        tlz_type.checkLaws(a, sf_ptr, spath, &tdiag) catch |e| switch (e) {
            error.TypeFailed => return rep.failAt("semantic", 150, .{ .file = tdiag.file, .line = tdiag.line, .col = tdiag.col, .hint = tdiag.hint }, "{s}:{d}:{d}: {s}", .{ tdiag.file, tdiag.line, tdiag.col, tdiag.msg }),
            else => return e,
        };
    } else {
        if (sf_ptr.follows) |fl| {
            const found = (try prep.resolveTlzLawsFile(a, io, spath, fl, sf_ptr.imports, o.search_paths)) orelse
                return rep.failAt("semantic", 150, .{ .file = spath, .line = sf_ptr.line, .hint = "create LAWS.tlz or <LawsName>.tlz next to the spec (or pass -I DIR)" }, "cannot find followed laws module '{s}'", .{fl});
            var ldiag = tlz_parse.Diag{};
            const lp = try a.create(tlz_parse.File);
            lp.* = tlz_parse.parse(a, found.src, &ldiag) catch |e| switch (e) {
                error.ParseFailed => return rep.failAt("parse", 150, .{ .file = found.path, .line = ldiag.line, .col = ldiag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ found.path, ldiag.line, ldiag.col, ldiag.msg, ldiag.near }),
                else => return e,
            };
            lf_ptr = lp;
            lf_path = found.path;
            if (o.deps_out) |dl| try dl.append(a, found.path);
        }

        var tdiag = tlz_type.Diag{};
        const cs = tlz_type.check(a, sf_ptr, spath, lf_ptr, lf_path, &tdiag) catch |e| switch (e) {
            error.TypeFailed => return rep.failAt("semantic", 150, .{ .file = tdiag.file, .line = tdiag.line, .col = tdiag.col, .hint = tdiag.hint }, "{s}:{d}:{d}: {s}", .{ tdiag.file, tdiag.line, tdiag.col, tdiag.msg }),
            else => return e,
        };
        cs_opt = cs;

        var low_diag = tlz_lower.Diag{};
        const lowered = tlz_lower.lower(a, &cs, o.profile, &low_diag) catch |e| switch (e) {
            error.LowerFailed => return rep.failAt("semantic", 150, .{ .file = low_diag.file, .line = low_diag.line, .col = low_diag.col, .hint = low_diag.hint }, "{s}:{d}:{d}: {s}", .{ low_diag.file, low_diag.line, low_diag.col, low_diag.msg }),
            else => return e,
        };

        // Statically parse & resolve lowered TLA+ to catch undefined identifiers and bad arities.
        var p_diag = parser.Diag{};
        const module_m = parser.parse(a, lowered.tla_src, &p_diag) catch
            return rep.failAt("parse", 150, .{ .file = spath }, "{s}: lowered TLA+ parse error: {s} (near '{s}')", .{ spath, p_diag.msg, p_diag.near });
        var files: std.ArrayList(ast.SrcFile) = .empty;
        try files.append(a, .{ .path = spath, .module = module_m.name, .src = lowered.tla_src });
        var p = E.Program{
            .a = a,
            .m = module_m,
            .src_files = files.items,
            .var_names = module_m.variables,
        };
        var r = E.Resolver{ .p = &p };
        for (p.m.defs) |d| r.def(d) catch
            return rep.failAt("semantic", 150, .{ .file = spath, .hint = p.err_hint }, "{s}: {s}", .{ spath, p.err_msg });
        for (p.m.assumes) |as| r.node(as.node) catch
            return rep.failAt("semantic", 150, .{ .file = spath, .hint = p.err_hint }, "{s}: {s}", .{ spath, p.err_msg });
    }

    var tl = TlzLinter{ .a = a, .spath = spath };
    var laws_obs: std.StringHashMapUnmanaged(void) = .empty;
    if (lf_ptr) |lf| {
        for (lf.observables) |obs| {
            try tl.vars.put(a, obs.name, {});
            try laws_obs.put(a, obs.name, {});
        }
        for (lf.consts) |c| try tl.consts.put(a, c.name, {});
        for (lf.symmetrics) |s| try tl.consts.put(a, s.name, {});
    }
    for (sf_ptr.observables) |obs| try tl.vars.put(a, obs.name, {});
    for (sf_ptr.states) |st| try tl.vars.put(a, st.name, {});
    for (sf_ptr.internals) |it| try tl.vars.put(a, it.name, {});
    for (sf_ptr.consts) |c| try tl.consts.put(a, c.name, {});
    for (sf_ptr.symmetrics) |s| try tl.consts.put(a, s.name, {});

    // 1. Shadowing in the primary `.tlz` file
    try tl.checkFileShadow(sf_ptr);

    // 2. Usage across both primary file and followed `laws` file
    if (lf_ptr) |lf| try tl.markFileUsage(lf);
    try tl.markFileUsage(sf_ptr);

    // 3. Unused vars / consts / defs declared in the primary `.tlz` file
    if (sf_ptr.kind == .laws) {
        for (sf_ptr.observables) |obs| {
            if (!tl.used.contains(obs.name)) {
                try tl.emit("unused-var", obs.line, obs.col, try std.fmt.allocPrint(a, "declared observable '{s}' is never referenced", .{obs.name}));
            }
        }
    } else {
        for (sf_ptr.states) |st| {
            if (laws_obs.contains(st.name)) continue;
            if (!tl.used.contains(st.name)) {
                try tl.emit("unused-var", st.line, st.col, try std.fmt.allocPrint(a, "declared state variable '{s}' is never referenced", .{st.name}));
            }
        }
        for (sf_ptr.internals) |it| {
            if (!tl.used.contains(it.name)) {
                try tl.emit("unused-var", it.line, it.col, try std.fmt.allocPrint(a, "declared internal variable '{s}' is never referenced", .{it.name}));
            }
        }
    }
    for (sf_ptr.consts) |c| {
        if (!tl.used.contains(c.name)) {
            try tl.emit("unused-const", c.line, c.col, try std.fmt.allocPrint(a, "declared constant '{s}' is never referenced", .{c.name}));
        }
    }
    for (sf_ptr.symmetrics) |s| {
        if (!tl.used.contains(s.name)) {
            try tl.emit("unused-const", s.line, s.col, try std.fmt.allocPrint(a, "declared symmetric set '{s}' is never referenced", .{s.name}));
        }
    }
    for (sf_ptr.pures) |pr| {
        if (!tl.used.contains(pr.name)) {
            try tl.emit("unused-def", pr.line, pr.col, try std.fmt.allocPrint(a, "pure helper '{s}' is never referenced", .{pr.name}));
        }
    }
    for (sf_ptr.steps) |st| {
        if (!tl.used.contains(st.name)) {
            try tl.emit("unused-def", st.line, st.col, try std.fmt.allocPrint(a, "step helper '{s}' is never referenced", .{st.name}));
        }
    }

    // 4. Smart static `.tlz` lints (symmetry-undeclared, symmetric-literal-leak, tautology-bound)
    if (cs_opt) |*cs| {
        try lintTlz(a, cs, &tl.diags);
    }

    try writeOutput(io, o.out_w, spath, tl.diags.items, o.json);
    return 0;
}

pub fn run(a: std.mem.Allocator, io: std.Io, o: Opts) !u8 {
    const rep = format.Rep{ .a = a, .io = io, .json = o.json, .out_w = o.out_w, .err_w = o.err_w };
    if (std.mem.endsWith(u8, o.spec, ".tlz")) {
        return runTlz(a, io, o, rep, o.spec);
    }
    var base = o.spec;
    var spath = o.spec;
    if (std.mem.endsWith(u8, o.spec, ".tla")) {
        base = o.spec[0 .. o.spec.len - 4];
    } else {
        const t = try std.fmt.allocPrint(a, "{s}.tla", .{o.spec});
        if (cache.exists(io, t)) {
            spath = t;
        } else {
            const z = try std.fmt.allocPrint(a, "{s}.tlz", .{o.spec});
            if (cache.exists(io, z) and !cache.exists(io, o.spec)) {
                return runTlz(a, io, o, rep, z);
            }
            if (!cache.exists(io, o.spec)) spath = t;
        }
    }
    const cpath = if (o.cfg_content != null) "<stdin>" else o.cfg_path orelse try std.fmt.allocPrint(a, "{s}.cfg", .{base});

    const src = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 26)) catch
        return rep.failAt("semantic", 150, .{ .file = spath }, "Cannot find source file {s}.", .{spath});
    if (o.deps_out) |dl| try dl.append(a, spath);

    var diag: parser.Diag = .{};
    var module_m = parser.parse(a, src, &diag) catch
        return rep.failAt("parse", 150, .{ .file = spath, .line = diag.line, .col = diag.col, .hint = prep.parseHint(diag.near) }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, diag.line, diag.col, diag.msg, diag.near });

    var files: std.ArrayList(ast.SrcFile) = .empty;
    try files.append(a, .{ .path = spath, .module = module_m.name, .src = src });
    const lcode = try prep.loadModules(a, io, rep, spath, o.search_paths, &module_m, &files);
    if (lcode != 0) return lcode;
    if (o.deps_out) |dl| for (files.items) |f| if (f.path.len > 0) try dl.append(a, f.path);

    // Optional cfg: parse if present (or required when explicitly given via -config).
    var cfg_opt: ?cfgp.Config = null;
    if (o.cfg_content) |csrc| {
        var cdiag: cfgp.Diag = .{};
        cfg_opt = cfgp.parse(a, csrc, &cdiag) catch
            return rep.failAt("config", 151, .{ .file = cpath, .line = cdiag.line, .col = cdiag.col }, "{s}: {s}", .{ cpath, cdiag.msg });
    } else if (std.Io.Dir.cwd().readFileAlloc(io, cpath, a, .limited(1 << 22))) |csrc| {
        if (o.deps_out) |dl| try dl.append(a, cpath);
        var cdiag: cfgp.Diag = .{};
        cfg_opt = cfgp.parse(a, csrc, &cdiag) catch
            return rep.failAt("config", 151, .{ .file = cpath, .line = cdiag.line, .col = cdiag.col }, "{s}: {s}", .{ cpath, cdiag.msg });
    } else |_| {
        if (o.deps_out) |dl| try dl.append(a, cpath);
        if (o.cfg_path != null)
            return rep.failAt("config", 151, .{ .file = cpath }, "Cannot read configuration file {s}.", .{cpath});
    }
    if (o.const_overrides.len > 0) {
        if (cfg_opt == null) cfg_opt = .{};
        var odiag: cfgp.Diag = .{};
        cfgp.applyOverrides(a, &cfg_opt.?, o.const_overrides, &odiag) catch
            return rep.failAt("config", 151, .{ .hint = "use -const NAME=VALUE or -const NAME<-Def" }, "-const: {s}", .{odiag.msg});
    }

    var p = E.Program{
        .a = a,
        .m = module_m,
        .src_files = files.items,
        .var_names = module_m.variables,
    };
    var r = E.Resolver{ .p = &p };
    for (p.m.defs) |d| r.def(d) catch
        return rep.failAt("semantic", 150, .{ .file = spath, .line = ast.localLine(p.err_line), .hint = p.err_hint }, "{s}:{d}: {s}", .{ spath, ast.localLine(p.err_line), p.err_msg });
    for (p.m.assumes) |as| r.node(as.node) catch
        return rep.failAt("semantic", 150, .{ .file = spath, .line = ast.localLine(p.err_line), .hint = p.err_hint }, "{s}:{d}: {s}", .{ spath, ast.localLine(p.err_line), p.err_msg });

    var linter = Linter{ .a = a, .p = &p, .spath = spath, .src = src };

    // 1. Shadowing check
    try linter.checkShadowing();

    // 2. Locate Next & roots for usage + action checks
    var next_node: ?*const Node = null;
    var next_name: []const u8 = "Next";
    const used_vars = try a.alloc(bool, p.m.variables.len);
    @memset(used_vars, false);
    const used_consts = try a.alloc(bool, p.m.constants.len);
    @memset(used_consts, false);
    var usage = Usage{ .a = a, .vars = used_vars, .consts = used_consts };

    for (p.m.assumes) |as| try usage.markNode(as.node);

    if (cfg_opt) |cfg| {
        if (cfg.specification) |sn| if (p.m.findDef(sn)) |sd| {
            try usage.markDef(sd);
            var init_tmp: ?*const Node = null;
            extractSpecParts(sd.body, &init_tmp, &next_node, &next_name, 0);
        };
        if (cfg.init) |inm| if (p.m.findDef(inm)) |d| try usage.markDef(d);
        if (cfg.next) |nnm| if (p.m.findDef(nnm)) |d| {
            try usage.markDef(d);
            next_node = d.body;
            next_name = d.name;
        };
        for (cfg.invariants.items) |nm| if (p.m.findDef(nm)) |d| try usage.markDef(d);
        for (cfg.properties.items) |nm| if (p.m.findDef(nm)) |d| try usage.markDef(d);
        for (cfg.constraints.items) |nm| if (p.m.findDef(nm)) |d| try usage.markDef(d);
        for (cfg.action_constraints.items) |nm| if (p.m.findDef(nm)) |d| try usage.markDef(d);
        if (cfg.view) |nm| if (p.m.findDef(nm.name)) |d| try usage.markDef(d);
        if (cfg.alias) |nm| if (p.m.findDef(nm.name)) |d| try usage.markDef(d);
        if (cfg.postcondition) |nm| if (p.m.findDef(nm.name)) |d| try usage.markDef(d);
        if (cfg.symmetry) |nm| if (p.m.findDef(nm.name)) |d| try usage.markDef(d);
        for (cfg.substs.items) |sb| if (p.m.findDef(sb.def)) |d| try usage.markDef(d);
    } else {
        // No cfg: mark standard entrypoints + all defs when checking variable/const usage
        if (p.m.findDef("Spec")) |sd| {
            var init_tmp: ?*const Node = null;
            extractSpecParts(sd.body, &init_tmp, &next_node, &next_name, 0);
        }
        if (next_node == null) if (p.m.findDef("Next")) |nd| {
            next_node = nd.body;
            next_name = nd.name;
        };
        for (p.m.defs) |d| try usage.markDef(d);
    }

    // 3. Action rules (unprimed-update + missing-assignment)
    if (next_node) |nn| try linter.checkNextAction(nn, next_name);

    // 4. Unused vars / consts / defs
    for (p.m.variables, 0..) |vname, vi| {
        if (!used_vars[vi]) {
            const loc = prep.findWord(src, vname, 1);
            try linter.emit(
                "unused-var",
                if (loc) |l| l.line else 1,
                vname,
                try std.fmt.allocPrint(a, "declared variable '{s}' is never referenced", .{vname}),
            );
        }
    }
    for (p.m.constants, 0..) |cname, ci| {
        if (!used_consts[ci]) {
            const loc = prep.findWord(src, cname, 1);
            try linter.emit(
                "unused-const",
                if (loc) |l| l.line else 1,
                cname,
                try std.fmt.allocPrint(a, "declared constant '{s}' is never referenced", .{cname}),
            );
        }
    }
    if (cfg_opt != null) {
        for (p.m.defs) |d| {
            if (d.line >= ast.line_stride) continue;
            if (usage.defs.contains(d)) continue;
            if (isCommonSpecDef(d.name)) continue;
            try linter.emit(
                "unused-def",
                d.line,
                d.name,
                try std.fmt.allocPrint(a, "definition '{s}' is never referenced by the checked specification or cfg", .{d.name}),
            );
        }
    }

    // Output
    try writeOutput(io, o.out_w, spath, linter.diags.items, o.json);
    return 0;
}

// ------------------------------------------------------------------- Smart `.tlz` Static Lints

const RangeBound = struct {
    lo_expr: ?*const tlz_parse.Expr = null,
    lo_int: ?i64 = null,
    hi_expr: ?*const tlz_parse.Expr = null,
    hi_int: ?i64 = null,
};

fn emitSmartDiag(
    a: std.mem.Allocator,
    diags: *std.ArrayList(Diagnostic),
    code: []const u8,
    file: []const u8,
    line: u32,
    col: u32,
    msg: []const u8,
    suggested_patch: ?[]const u8,
) !void {
    const c = if (col == 0) 1 else col;
    for (diags.items) |d| {
        if (d.line == line and std.mem.eql(u8, d.code, code) and std.mem.eql(u8, d.file, file) and std.mem.eql(u8, d.message, msg)) return;
    }
    try diags.append(a, .{
        .code = code,
        .severity = "warning",
        .file = file,
        .line = line,
        .col = c,
        .message = msg,
        .suggested_patch = suggested_patch,
    });
}

fn evalConstInt(e: *const tlz_parse.Expr, const_ints: *const std.StringHashMapUnmanaged(i64), depth: u32) ?i64 {
    if (depth > 8) return null;
    return switch (e.data) {
        .num => |v| v,
        .ident => |nm| const_ints.get(nm),
        .unop => |u| if (u.op == .neg) blk: {
            const v = evalConstInt(u.e, const_ints, depth + 1) orelse break :blk null;
            break :blk -v;
        } else null,
        else => null,
    };
}

fn boundFromExpr(e: *const tlz_parse.Expr, const_ints: *const std.StringHashMapUnmanaged(i64)) ?RangeBound {
    if (e.data == .binop and e.data.binop.op == .dotdot) {
        const b = e.data.binop;
        return .{
            .lo_expr = b.l,
            .lo_int = evalConstInt(b.l, const_ints, 0),
            .hi_expr = b.r,
            .hi_int = evalConstInt(b.r, const_ints, 0),
        };
    }
    return null;
}

fn boundFromType(
    ty0: *const tlz_parse.TypeExpr,
    type_map: *const std.StringHashMapUnmanaged(*tlz_parse.TypeExpr),
    const_ints: *const std.StringHashMapUnmanaged(i64),
    depth: u32,
) ?RangeBound {
    if (depth > 16) return null;
    return switch (ty0.data) {
        .named => |nm| if (type_map.get(nm)) |res| boundFromType(res, type_map, const_ints, depth + 1) else null,
        .range => |rg| .{
            .lo_expr = rg.lo,
            .lo_int = evalConstInt(rg.lo, const_ints, 0),
            .hi_expr = rg.hi,
            .hi_int = evalConstInt(rg.hi, const_ints, 0),
        },
        .nat_ => .{ .lo_int = 0 },
        else => null,
    };
}

fn exprMatchesBound(a: *const tlz_parse.Expr, b: *const tlz_parse.Expr, const_ints: *const std.StringHashMapUnmanaged(i64)) bool {
    if (a.data == .num and b.data == .num) return a.data.num == b.data.num;
    if (a.data == .ident and b.data == .ident and std.mem.eql(u8, a.data.ident, b.data.ident)) return true;
    const ai = evalConstInt(a, const_ints, 0);
    const bi = evalConstInt(b, const_ints, 0);
    if (ai != null and bi != null) return ai.? == bi.?;
    return false;
}

fn fmtExprShortTlz(a: std.mem.Allocator, e: *const tlz_parse.Expr) ![]const u8 {
    var buf: std.ArrayList(u8) = .empty;
    try tlz_parse.fmtExpr(a, &buf, e);
    return buf.items;
}

fn collectSymRefsExpr(
    a: std.mem.Allocator,
    e: *const tlz_parse.Expr,
    refs: *std.StringHashMapUnmanaged(void),
    leak_map: ?*const std.StringHashMapUnmanaged([]const u8),
    file: []const u8,
    diags: ?*std.ArrayList(Diagnostic),
) anyerror!void {
    switch (e.data) {
        .num, .boolean, .str, .ident => {},
        .sym => |s| {
            try refs.put(a, s, {});
            if (leak_map) |lm| if (lm.get(s)) |set_name| {
                if (diags) |ds| {
                    try emitSmartDiag(
                        a,
                        ds,
                        "symmetric-literal-leak",
                        file,
                        e.line,
                        e.col,
                        try std.fmt.allocPrint(a, "explicit reference to ':{s}' from symmetric set '{s}' breaks symmetry; symmetry reduction may be unsound", .{ s, set_name }),
                        try std.fmt.allocPrint(a, "replace 'symmetric {s}' with 'const {s}' or quantify over {s}", .{ set_name, set_name, set_name }),
                    );
                }
            };
        },
        .prime => |inner| try collectSymRefsExpr(a, inner, refs, leak_map, file, diags),
        .unop => |u| try collectSymRefsExpr(a, u.e, refs, leak_map, file, diags),
        .binop => |b| {
            try collectSymRefsExpr(a, b.l, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, b.r, refs, leak_map, file, diags);
        },
        .if_then_else => |x| {
            try collectSymRefsExpr(a, x.c, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, x.t, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, x.e, refs, leak_map, file, diags);
        },
        .let_expr => |le| {
            try collectSymRefsExpr(a, le.val, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, le.body, refs, leak_map, file, diags);
        },
        .quant => |q| {
            for (q.binds) |bp| try collectSymRefsExpr(a, bp.domain, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, q.body, refs, leak_map, file, diags);
        },
        .agg => |ag| {
            if (ag.direct) |d| try collectSymRefsExpr(a, d, refs, leak_map, file, diags);
            for (ag.binds) |bp| try collectSymRefsExpr(a, bp.domain, refs, leak_map, file, diags);
            if (ag.filter) |f| try collectSymRefsExpr(a, f, refs, leak_map, file, diags);
            if (ag.expr) |ex| try collectSymRefsExpr(a, ex, refs, leak_map, file, diags);
        },
        .set_lit, .seq_lit, .tuple_lit => |xs| for (xs) |x| try collectSymRefsExpr(a, x, refs, leak_map, file, diags),
        .set_comp => |sc| {
            for (sc.binds) |bp| try collectSymRefsExpr(a, bp.domain, refs, leak_map, file, diags);
            if (sc.filter) |f| try collectSymRefsExpr(a, f, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, sc.expr, refs, leak_map, file, diags);
        },
        .map_lit => |ms| for (ms) |m| {
            try collectSymRefsExpr(a, m.key, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, m.val, refs, leak_map, file, diags);
        },
        .map_comp => |mc| {
            for (mc.binds) |bp| try collectSymRefsExpr(a, bp.domain, refs, leak_map, file, diags);
            if (mc.filter) |f| try collectSymRefsExpr(a, f, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, mc.key, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, mc.val, refs, leak_map, file, diags);
        },
        .rec_lit => |rc| {
            if (rc.spread) |sp| try collectSymRefsExpr(a, sp, refs, leak_map, file, diags);
            for (rc.fields) |f| try collectSymRefsExpr(a, f.val, refs, leak_map, file, diags);
        },
        .call => |cl| {
            try collectSymRefsExpr(a, cl.callee, refs, leak_map, file, diags);
            for (cl.args) |arg| try collectSymRefsExpr(a, arg.val, refs, leak_map, file, diags);
        },
        .field => |fd| try collectSymRefsExpr(a, fd.target, refs, leak_map, file, diags),
        .index => |ix| {
            try collectSymRefsExpr(a, ix.target, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, ix.idx, refs, leak_map, file, diags);
        },
        .match_expr => |me| {
            try collectSymRefsExpr(a, me.scrutinee, refs, leak_map, file, diags);
            for (me.arms) |arm| {
                if (arm.pat == .sym) {
                    const s = arm.pat.sym;
                    try refs.put(a, s, {});
                    if (leak_map) |lm| if (lm.get(s)) |set_name| {
                        if (diags) |ds| {
                            try emitSmartDiag(
                                a,
                                ds,
                                "symmetric-literal-leak",
                                file,
                                arm.line,
                                1,
                                try std.fmt.allocPrint(a, "match pattern ':{s}' references element of symmetric set '{s}'; symmetry reduction may be unsound", .{ s, set_name }),
                                try std.fmt.allocPrint(a, "replace 'symmetric {s}' with 'const {s}'", .{ set_name, set_name }),
                            );
                        }
                    };
                }
                if (arm.guard) |g| try collectSymRefsExpr(a, g, refs, leak_map, file, diags);
                try collectSymRefsExpr(a, arm.body, refs, leak_map, file, diags);
            }
        },
        .within => |w| try collectSymRefsExpr(a, w.body, refs, leak_map, file, diags),
    }
}

fn collectSymRefsStmts(
    a: std.mem.Allocator,
    stmts: []const *tlz_parse.Stmt,
    refs: *std.StringHashMapUnmanaged(void),
    leak_map: ?*const std.StringHashMapUnmanaged([]const u8),
    file: []const u8,
    diags: ?*std.ArrayList(Diagnostic),
) anyerror!void {
    for (stmts) |st| switch (st.data) {
        .when => |e| try collectSymRefsExpr(a, e, refs, leak_map, file, diags),
        .require_ => |rq| try collectSymRefsExpr(a, rq.cond, refs, leak_map, file, diags),
        .pick => |pk| {
            try collectSymRefsExpr(a, pk.domain, refs, leak_map, file, diags);
            if (pk.filter) |f| try collectSymRefsExpr(a, f, refs, leak_map, file, diags);
        },
        .let_ => |le| try collectSymRefsExpr(a, le.val, refs, leak_map, file, diags),
        .with_ => |w| {
            try collectSymRefsExpr(a, w.target, refs, leak_map, file, diags);
            try collectSymRefsStmts(a, w.body, refs, leak_map, file, diags);
        },
        .if_ => |x| {
            try collectSymRefsExpr(a, x.cond, refs, leak_map, file, diags);
            try collectSymRefsStmts(a, x.then_body, refs, leak_map, file, diags);
            if (x.else_body) |eb| try collectSymRefsStmts(a, eb, refs, leak_map, file, diags);
        },
        .match_ => |m| {
            try collectSymRefsExpr(a, m.scrutinee, refs, leak_map, file, diags);
            for (m.arms) |arm| {
                if (arm.pat == .sym) {
                    const s = arm.pat.sym;
                    try refs.put(a, s, {});
                    if (leak_map) |lm| if (lm.get(s)) |set_name| {
                        if (diags) |ds| {
                            try emitSmartDiag(
                                a,
                                ds,
                                "symmetric-literal-leak",
                                file,
                                arm.line,
                                1,
                                try std.fmt.allocPrint(a, "match pattern ':{s}' references element of symmetric set '{s}'; symmetry reduction may be unsound", .{ s, set_name }),
                                try std.fmt.allocPrint(a, "replace 'symmetric {s}' with 'const {s}'", .{ set_name, set_name }),
                            );
                        }
                    };
                }
                if (arm.guard) |g| try collectSymRefsExpr(a, g, refs, leak_map, file, diags);
                try collectSymRefsStmts(a, arm.body, refs, leak_map, file, diags);
            }
        },
        .either_ => |bs| for (bs) |b| try collectSymRefsStmts(a, b, refs, leak_map, file, diags),
        .for_where => |fw| {
            try collectSymRefsExpr(a, fw.iter, refs, leak_map, file, diags);
            if (fw.filter) |f| try collectSymRefsExpr(a, f, refs, leak_map, file, diags);
            try collectSymRefsStmts(a, fw.body, refs, leak_map, file, diags);
        },
        .noop, .reject => {},
        .assign => |as| {
            try collectSymRefsExpr(a, as.target, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, as.val, refs, leak_map, file, diags);
        },
        .swap => |sw| {
            try collectSymRefsExpr(a, sw.lhs1, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, sw.lhs2, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, sw.rhs1, refs, leak_map, file, diags);
            try collectSymRefsExpr(a, sw.rhs2, refs, leak_map, file, diags);
        },
        .expr_call => |cl| try collectSymRefsExpr(a, cl, refs, leak_map, file, diags),
    };
}

fn collectSymRefsFile(
    a: std.mem.Allocator,
    f: *const tlz_parse.File,
    file_path: []const u8,
    refs: *std.StringHashMapUnmanaged(void),
    leak_map: *const std.StringHashMapUnmanaged([]const u8),
    diags: *std.ArrayList(Diagnostic),
) !void {
    for (f.states) |st| if (st.init) |e| try collectSymRefsExpr(a, e, refs, leak_map, file_path, diags);
    for (f.internals) |it| if (it.init) |e| try collectSymRefsExpr(a, e, refs, leak_map, file_path, diags);
    for (f.pures) |pr| try collectSymRefsExpr(a, pr.body, refs, leak_map, file_path, diags);
    for (f.steps) |st| try collectSymRefsStmts(a, st.body, refs, leak_map, file_path, diags);
    for (f.actions) |act| {
        for (act.params) |bp| try collectSymRefsExpr(a, bp.domain, refs, leak_map, file_path, diags);
        try collectSymRefsStmts(a, act.body, refs, leak_map, file_path, diags);
    }
    for (f.fairs) |fr| {
        for (fr.binds) |bp| try collectSymRefsExpr(a, bp.domain, refs, leak_map, file_path, diags);
        for (fr.calls) |cl| for (cl.args) |arg| try collectSymRefsExpr(a, arg, refs, leak_map, file_path, diags);
    }
    for (f.laws) |lw| try collectSymRefsExpr(a, lw.body, refs, leak_map, file_path, diags);
    for (f.witnesses) |wt| try collectSymRefsExpr(a, wt.body, refs, leak_map, file_path, diags);
    for (f.min_checks) |mc| try collectSymRefsExpr(a, mc, refs, leak_map, file_path, diags);
    for (f.terminals) |tm| try collectSymRefsExpr(a, tm, refs, leak_map, file_path, diags);
    for (f.constraints) |cn| try collectSymRefsExpr(a, cn, refs, leak_map, file_path, diags);
    for (f.views) |vw| try collectSymRefsExpr(a, vw, refs, leak_map, file_path, diags);
}

fn checkTautologyExpr(
    a: std.mem.Allocator,
    file: []const u8,
    e: *const tlz_parse.Expr,
    bounds: *const std.StringHashMapUnmanaged(RangeBound),
    const_ints: *const std.StringHashMapUnmanaged(i64),
    diags: *std.ArrayList(Diagnostic),
) anyerror!void {
    if (e.data != .binop) return;
    const b = e.data.binop;
    if (b.op == .and_) {
        try checkTautologyExpr(a, file, b.l, bounds, const_ints, diags);
        try checkTautologyExpr(a, file, b.r, bounds, const_ints, diags);
        return;
    }

    var var_name: []const u8 = "";
    var rhs: *const tlz_parse.Expr = undefined;
    var op: tlz_parse.BinOp = b.op;
    if (b.l.data == .ident and bounds.contains(b.l.data.ident)) {
        var_name = b.l.data.ident;
        rhs = b.r;
    } else if (b.r.data == .ident and bounds.contains(b.r.data.ident)) {
        var_name = b.r.data.ident;
        rhs = b.l;
        op = switch (b.op) {
            .lt => .gt,
            .le => .ge,
            .gt => .lt,
            .ge => .le,
            else => return,
        };
    } else {
        return;
    }

    const rb = bounds.get(var_name) orelse return;
    const rhs_int = evalConstInt(rhs, const_ints, 0);
    const is_taut = switch (op) {
        .ge => (rb.lo_expr != null and exprMatchesBound(rhs, rb.lo_expr.?, const_ints)) or
            (rb.lo_int != null and rhs_int != null and rhs_int.? <= rb.lo_int.?),
        .gt => rb.lo_int != null and rhs_int != null and rhs_int.? < rb.lo_int.?,
        .le => (rb.hi_expr != null and exprMatchesBound(rhs, rb.hi_expr.?, const_ints)) or
            (rb.hi_int != null and rhs_int != null and rhs_int.? >= rb.hi_int.?),
        .lt => rb.hi_int != null and rhs_int != null and rhs_int.? > rb.hi_int.?,
        else => false,
    };
    if (!is_taut) return;

    const expr_s = try fmtExprShortTlz(a, e);
    const lo_s = if (rb.lo_expr) |le| try fmtExprShortTlz(a, le) else if (rb.lo_int) |li| try std.fmt.allocPrint(a, "{d}", .{li}) else "-inf";
    const hi_s = if (rb.hi_expr) |he| try fmtExprShortTlz(a, he) else if (rb.hi_int) |hi| try std.fmt.allocPrint(a, "{d}", .{hi}) else "+inf";
    try emitSmartDiag(
        a,
        diags,
        "tautology-bound",
        file,
        e.line,
        e.col,
        try std.fmt.allocPrint(a, "guard '{s}' is always true for '{s}' bounded to {s}..{s}", .{ expr_s, var_name, lo_s, hi_s }),
        try std.fmt.allocPrint(a, "remove redundant guard '{s}'", .{expr_s}),
    );
}

fn checkTautologyStmts(
    a: std.mem.Allocator,
    file: []const u8,
    stmts: []const *tlz_parse.Stmt,
    bounds: *std.StringHashMapUnmanaged(RangeBound),
    type_map: *const std.StringHashMapUnmanaged(*tlz_parse.TypeExpr),
    const_ints: *const std.StringHashMapUnmanaged(i64),
    diags: *std.ArrayList(Diagnostic),
) anyerror!void {
    for (stmts) |st| switch (st.data) {
        .when => |e| try checkTautologyExpr(a, file, e, bounds, const_ints, diags),
        .require_ => |rq| try checkTautologyExpr(a, file, rq.cond, bounds, const_ints, diags),
        .pick => |pk| {
            const mb = boundFromExpr(pk.domain, const_ints) orelse
                if (pk.domain.data == .ident)
                    if (type_map.get(pk.domain.data.ident)) |ty| boundFromType(ty, type_map, const_ints, 0) else null
                else
                    null;
            if (mb) |rb| {
                try bounds.put(a, pk.name, rb);
            } else {
                _ = bounds.remove(pk.name);
            }
            if (pk.filter) |flt| try checkTautologyExpr(a, file, flt, bounds, const_ints, diags);
        },
        .let_ => |le| _ = bounds.remove(le.name),
        .with_ => |w| {
            var sub = try bounds.clone(a);
            _ = sub.remove(w.alias);
            try checkTautologyStmts(a, file, w.body, &sub, type_map, const_ints, diags);
        },
        .if_ => |x| {
            var sub_t = try bounds.clone(a);
            try checkTautologyStmts(a, file, x.then_body, &sub_t, type_map, const_ints, diags);
            if (x.else_body) |eb| {
                var sub_e = try bounds.clone(a);
                try checkTautologyStmts(a, file, eb, &sub_e, type_map, const_ints, diags);
            }
        },
        .match_ => |m| {
            for (m.arms) |arm| {
                var sub = try bounds.clone(a);
                switch (arm.pat) {
                    .ident => |nm| _ = sub.remove(nm),
                    .variant => |v| for (v.fields) |fnm| {
                        _ = sub.remove(fnm);
                    },
                    else => {},
                }
                if (arm.guard) |g| try checkTautologyExpr(a, file, g, &sub, const_ints, diags);
                try checkTautologyStmts(a, file, arm.body, &sub, type_map, const_ints, diags);
            }
        },
        .either_ => |bs| for (bs) |b| {
            var sub = try bounds.clone(a);
            try checkTautologyStmts(a, file, b, &sub, type_map, const_ints, diags);
        },
        .for_where => |fw| {
            var sub = try bounds.clone(a);
            _ = sub.remove(fw.key);
            if (fw.val) |vn| _ = sub.remove(vn);
            try checkTautologyStmts(a, file, fw.body, &sub, type_map, const_ints, diags);
        },
        .assign => |as| {
            if (as.target.data == .ident) _ = bounds.remove(as.target.data.ident);
        },
        .swap => |sw| {
            if (sw.lhs1.data == .ident) _ = bounds.remove(sw.lhs1.data.ident);
            if (sw.lhs2.data == .ident) _ = bounds.remove(sw.lhs2.data.ident);
        },
        .noop, .reject, .expr_call => {},
    };
}

fn isAllSymSet(e: *const tlz_parse.Expr) ?[]const *tlz_parse.Expr {
    if (e.data != .set_lit) return null;
    const xs = e.data.set_lit;
    if (xs.len < 2) return null;
    for (xs) |x| if (x.data != .sym) return null;
    return xs;
}

/// Pure static smart lints on a type-checked `.tlz` specification:
/// - `symmetry-undeclared`: `const` set of >= 2 `:sym` values never referenced individually
/// - `symmetric-literal-leak`: explicit reference to a profile element of a `symmetric` set
/// - `tautology-bound`: `when`/guard comparison guaranteed true by variable/param range type
pub fn lintTlz(
    a: std.mem.Allocator,
    cs: *const tlz_type.CheckedSpec,
    diags: *std.ArrayList(Diagnostic),
) !void {
    // Build map of symmetric-set literal elements -> symmetric set name (for symmetric-literal-leak).
    var leak_map: std.StringHashMapUnmanaged([]const u8) = .empty;
    for (cs.symmetrics) |sym| {
        for (cs.checks) |ck| {
            for (ck.assigns) |as| {
                if (!std.mem.eql(u8, as.name, sym.name)) continue;
                if (as.val.data == .set_lit) {
                    for (as.val.data.set_lit) |el| {
                        if (el.data == .sym) try leak_map.put(a, el.data.sym, sym.name);
                    }
                }
            }
        }
        if (cs.findConst(sym.name)) |c| {
            if (c.val) |cv| if (cv.data == .set_lit) {
                for (cv.data.set_lit) |el| {
                    if (el.data == .sym) try leak_map.put(a, el.data.sym, sym.name);
                }
            };
        }
    }

    // Collect all `:sym` references across spec_file & laws_file (excluding const decls and check profiles)
    // and emit `symmetric-literal-leak` in the same walk.
    var sym_refs: std.StringHashMapUnmanaged(void) = .empty;
    if (cs.laws_file) |lf| {
        try collectSymRefsFile(a, lf, cs.laws_path orelse cs.spec_path, &sym_refs, &leak_map, diags);
    }
    try collectSymRefsFile(a, cs.spec_file, cs.spec_path, &sym_refs, &leak_map, diags);

    // 1. symmetry-undeclared: check `const` sets of >= 2 atomic `:sym` elements.
    var checked_consts: std.StringHashMapUnmanaged(void) = .empty;
    for (cs.consts) |c| {
        if (cs.isSymmetric(c.name)) continue;
        if (checked_consts.contains(c.name)) continue;
        var elems: ?[]const *tlz_parse.Expr = null;
        if (c.val) |cv| elems = isAllSymSet(cv);
        if (elems == null) {
            // Check abstract consts bound in `check` profiles
            for (cs.checks) |ck| {
                for (ck.assigns) |as| {
                    if (!std.mem.eql(u8, as.name, c.name)) continue;
                    if (isAllSymSet(as.val)) |se| {
                        elems = se;
                        break;
                    }
                }
                if (elems != null) break;
            }
        }
        const syms = elems orelse continue;
        try checked_consts.put(a, c.name, {});

        var any_ref = false;
        for (syms) |el| {
            if (sym_refs.contains(el.data.sym)) {
                any_ref = true;
                break;
            }
        }
        if (any_ref) continue;

        // Determine declaration file (laws_file vs spec_file)
        var decl_file: []const u8 = cs.spec_path;
        if (cs.laws_file) |lf| {
            for (lf.consts) |lc| {
                if (std.mem.eql(u8, lc.name, c.name) and lc.line == c.line) {
                    decl_file = cs.laws_path orelse cs.spec_path;
                    break;
                }
            }
        }
        try emitSmartDiag(
            a,
            diags,
            "symmetry-undeclared",
            decl_file,
            c.line,
            c.col,
            try std.fmt.allocPrint(a, "const set '{s}' has {d} atomic symbols never referenced individually; declare 'symmetric {s}' to enable symmetry reduction", .{ c.name, syms.len, c.name }),
            try std.fmt.allocPrint(a, "symmetric {s}", .{c.name}),
        );
    }

    // 3. tautology-bound: check `when`/guards against declared variable & param range bounds.
    var type_map: std.StringHashMapUnmanaged(*tlz_parse.TypeExpr) = .empty;
    for (cs.types) |td| try type_map.put(a, td.name, td.ty);

    var const_ints: std.StringHashMapUnmanaged(i64) = .empty;
    for (cs.consts) |c| {
        if (c.val) |cv| {
            if (evalConstInt(cv, &const_ints, 0)) |iv| try const_ints.put(a, c.name, iv);
        }
    }

    var base_bounds: std.StringHashMapUnmanaged(RangeBound) = .empty;
    for (cs.vars) |v| {
        if (boundFromType(v.ty, &type_map, &const_ints, 0)) |rb| {
            try base_bounds.put(a, v.name, rb);
        }
    }

    for (cs.actions) |act| {
        var b = try base_bounds.clone(a);
        for (act.params) |bp| {
            const mb = boundFromExpr(bp.domain, &const_ints) orelse
                if (bp.domain.data == .ident)
                    if (type_map.get(bp.domain.data.ident)) |ty| boundFromType(ty, &type_map, &const_ints, 0) else null
                else
                    null;
            for (bp.names) |pn| {
                if (mb) |rb| {
                    try b.put(a, pn, rb);
                } else {
                    _ = b.remove(pn);
                }
            }
        }
        try checkTautologyStmts(a, cs.spec_path, act.body, &b, &type_map, &const_ints, diags);
    }
    for (cs.steps) |st| {
        var b = try base_bounds.clone(a);
        for (st.params) |pm| {
            if (boundFromType(pm.ty, &type_map, &const_ints, 0)) |rb| {
                try b.put(a, pm.name, rb);
            } else {
                _ = b.remove(pm.name);
            }
        }
        try checkTautologyStmts(a, cs.spec_path, st.body, &b, &type_map, &const_ints, diags);
    }
}

test "lintTlz: symmetry-undeclared, symmetric-literal-leak, tautology-bound" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. symmetry-undeclared (Merchant) vs referenced sym (Role) vs declared symmetric (User)
    {
        const clean_src =
            \\spec SymUndecl:
            \\  symmetric User
            \\  const Merchant = {:m1, :m2}
            \\  const Role = {:admin, :guest}
            \\  state:
            \\    cur : Role = :guest
            \\    bal : Map[Merchant, 0..2] = { m => 0 for m in Merchant }
            \\    u_ok : Map[User, Bool] = { u => true for u in User }
            \\  on pay(m in Merchant):
            \\    when bal[m] < 2
            \\    bal[m] += 1
            \\  on promote:
            \\    cur = :admin
            \\  check small: User = {:u1, :u2}
            \\
        ;
        var pd = tlz_parse.Diag{};
        const sf = try tlz_parse.parse(a, clean_src, &pd);
        var td = tlz_type.Diag{};
        const cs = try tlz_type.check(a, &sf, "SymUndecl.tlz", null, null, &td);
        var diags: std.ArrayList(Diagnostic) = .empty;
        try lintTlz(a, &cs, &diags);

        var found_merchant = false;
        var found_role = false;
        var found_user = false;
        for (diags.items) |d| {
            if (std.mem.eql(u8, d.code, "symmetry-undeclared")) {
                if (std.mem.indexOf(u8, d.message, "Merchant") != null) {
                    found_merchant = true;
                    try std.testing.expectEqualStrings("symmetric Merchant", d.suggested_patch.?);
                }
                if (std.mem.indexOf(u8, d.message, "Role") != null) found_role = true;
                if (std.mem.indexOf(u8, d.message, "User") != null) found_user = true;
            }
        }
        try std.testing.expect(found_merchant);
        try std.testing.expect(!found_role);
        try std.testing.expect(!found_user);
    }

    // 2. symmetric-literal-leak
    {
        const src =
            \\spec SymLeak:
            \\  symmetric Node
            \\  state:
            \\    leader : Node = :n1
            \\    count : 0..2 = 0
            \\  on bump(n in Node):
            \\    when n == :n1 and count < 2
            \\    count += 1
            \\  check small: Node = {:n1, :n2}
            \\
        ;
        var pd = tlz_parse.Diag{};
        const sf = try tlz_parse.parse(a, src, &pd);
        var td = tlz_type.Diag{};
        const cs = try tlz_type.check(a, &sf, "SymLeak.tlz", null, null, &td);
        var diags: std.ArrayList(Diagnostic) = .empty;
        try lintTlz(a, &cs, &diags);

        var leak_count: usize = 0;
        for (diags.items) |d| {
            if (std.mem.eql(u8, d.code, "symmetric-literal-leak")) {
                leak_count += 1;
                try std.testing.expect(d.suggested_patch != null);
            }
        }
        try std.testing.expectEqual(@as(usize, 2), leak_count);
    }

    // 3. tautology-bound
    {
        const src =
            \\spec Taut:
            \\  const Max = 5
            \\  state:
            \\    x : 0..Max = 0
            \\  on inc(d in 1..3):
            \\    when x >= 0 and x <= Max and d >= 1 and x < Max
            \\    x += 1
            \\  law bound_ok:
            \\    x >= 0 and x <= Max
            \\
        ;
        var pd = tlz_parse.Diag{};
        const sf = try tlz_parse.parse(a, src, &pd);
        var td = tlz_type.Diag{};
        const cs = try tlz_type.check(a, &sf, "Taut.tlz", null, null, &td);
        var diags: std.ArrayList(Diagnostic) = .empty;
        try lintTlz(a, &cs, &diags);

        var taut_count: usize = 0;
        for (diags.items) |d| {
            if (std.mem.eql(u8, d.code, "tautology-bound")) {
                taut_count += 1;
                try std.testing.expect(d.suggested_patch != null);
            }
        }
        // x >= 0, x <= Max, d >= 1 (NOT x < Max, NOT law bound_ok!)
        try std.testing.expectEqual(@as(usize, 3), taut_count);
    }
}
