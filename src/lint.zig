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

const Node = ast.Node;
const Def = ast.Def;

pub const Opts = struct {
    spec: []const u8,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    search_paths: []const []const u8 = &.{},
    json: bool = false,
};

pub const Diagnostic = struct {
    code: []const u8,
    severity: []const u8 = "warning",
    file: []const u8,
    line: u32,
    col: u32 = 1,
    message: []const u8,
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

pub fn run(a: std.mem.Allocator, io: std.Io, o: Opts) !u8 {
    const rep = format.Rep{ .a = a, .io = io, .json = o.json };
    var base = o.spec;
    var spath = o.spec;
    if (std.mem.endsWith(u8, o.spec, ".tla")) {
        base = o.spec[0 .. o.spec.len - 4];
    } else {
        const t = try std.fmt.allocPrint(a, "{s}.tla", .{o.spec});
        if (cache.exists(io, t) or !cache.exists(io, o.spec)) spath = t;
    }
    const cpath = if (o.cfg_content != null) "<stdin>" else o.cfg_path orelse try std.fmt.allocPrint(a, "{s}.cfg", .{base});

    const src = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 26)) catch
        return rep.failAt("semantic", 150, .{ .file = spath }, "Cannot find source file {s}.", .{spath});

    var diag: parser.Diag = .{};
    var module_m = parser.parse(a, src, &diag) catch
        return rep.failAt("parse", 150, .{ .file = spath, .line = diag.line, .col = diag.col, .hint = prep.parseHint(diag.near) }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, diag.line, diag.col, diag.msg, diag.near });

    var files: std.ArrayList(ast.SrcFile) = .empty;
    try files.append(a, .{ .path = spath, .module = module_m.name, .src = src });
    const lcode = try prep.loadModules(a, io, rep, spath, o.search_paths, &module_m, &files);
    if (lcode != 0) return lcode;

    // Optional cfg: parse if present (or required when explicitly given via -config).
    var cfg_opt: ?cfgp.Config = null;
    if (o.cfg_content) |csrc| {
        var cdiag: cfgp.Diag = .{};
        cfg_opt = cfgp.parse(a, csrc, &cdiag) catch
            return rep.failAt("config", 151, .{ .file = cpath, .line = cdiag.line, .col = cdiag.col }, "{s}: {s}", .{ cpath, cdiag.msg });
    } else if (std.Io.Dir.cwd().readFileAlloc(io, cpath, a, .limited(1 << 22))) |csrc| {
        var cdiag: cfgp.Diag = .{};
        cfg_opt = cfgp.parse(a, csrc, &cdiag) catch
            return rep.failAt("config", 151, .{ .file = cpath, .line = cdiag.line, .col = cdiag.col }, "{s}: {s}", .{ cpath, cdiag.msg });
    } else |_| {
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
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writer(io, &buf);
    const w = &fw.interface;
    if (o.json) {
        const status = if (linter.diags.items.len == 0) "ok" else "warn";
        try w.print("{{\"status\":\"{s}\",\"diagnostics\":[", .{status});
        for (linter.diags.items, 0..) |d, di| {
            if (di > 0) try w.writeByte(',');
            try w.writeAll("{\"code\":");
            try rt.jsonStr(w, d.code);
            try w.writeAll(",\"severity\":");
            try rt.jsonStr(w, d.severity);
            try w.writeAll(",\"file\":");
            try rt.jsonStr(w, d.file);
            try w.print(",\"line\":{d},\"col\":{d},\"message\":", .{ d.line, d.col });
            try rt.jsonStr(w, d.message);
            try w.writeByte('}');
        }
        try w.writeByte(']');
        try format.jsonTail(w);
        try w.writeAll("}\n");
    } else {
        if (linter.diags.items.len == 0) {
            try w.print("tlz lint: no issues found in {s}\n", .{spath});
        } else {
            for (linter.diags.items) |d| {
                try w.print("{s}:{d}:{d}: {s} [{s}]: {s}\n", .{ d.file, d.line, d.col, d.severity, d.code, d.message });
            }
            try w.print("{d} warning(s) found.\n", .{linter.diags.items.len});
        }
    }
    try w.flush();
    return 0;
}
