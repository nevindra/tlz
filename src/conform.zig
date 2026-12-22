//! `tlz conform`: checks that a recorded run of a real system (JSON Lines) is a
//! behaviour of the spec. Interpreter only.
//!
//! Each log entry is an observation `{"action":..,"params":..,"state":{..}}`.
//! We keep the set of full spec states consistent with the log so far (the
//! frontier, deduplicated by fingerprint) and advance it one observation at a
//! time: the first one must match an initial state, every next one a successor
//! (by Next, by the named action if given) of a frontier state. Variables an
//! observation leaves out are unconstrained, which is why there can be many
//! candidates. Exit codes follow `everystate conform`; `-json` emits schema-2 JSON.

const std = @import("std");
const V = @import("value.zig");
const E = @import("eval.zig");
const L = @import("liveness.zig");
const ast = @import("ast.zig");
const rt = @import("rt.zig");
const tlz_lower = @import("tlz_lower.zig");
const Value = V.Value;
const J = std.json.Value;

pub const Options = struct {
    trace: []const u8,
    hidden: u32 = 0,
    stutter: bool = false,
    behavior: bool = false,
    limit: usize = 100000,
    noconstraints: bool = false,
    json: bool = false,
    live: ?*const L.Live = null,
    surface: ?*const tlz_lower.SurfaceMap = null,
    require_all_actions: bool = false,
    require_all_fields: bool = false,
    require_witnesses: bool = false,
    max_mem_bytes: ?u64 = null,
};

const NONE: u32 = std.math.maxInt(u32);
const fp_seed: u64 = 0x5eed_7a1a;
const var_seed: u64 = 0x7a1a_5eed;

// ------------------------------------------------------------ observations

const StVar = struct { idx: u32, val: J };

const Obs = struct {
    line: usize,
    raw: []const u8,
    action: ?[]const u8 = null,
    params: ?J = null,
    state: []const StVar = &.{},
};

const TraceError = struct { line: ?usize, msg: []const u8 };

const Loaded = struct {
    obs: []Obs = &.{},
    ignored: usize = 0,
    err: ?TraceError = null,
};

fn stringify(a: std.mem.Allocator, j: J) []const u8 {
    return std.json.Stringify.valueAlloc(a, j, .{}) catch "?";
}

fn terr(l: *Loaded, line: ?usize, msg: []const u8) void {
    l.err = .{ .line = line, .msg = msg };
}

// ------------------------------------------------------------------ engine

const Node = struct { vals: []const Value, parent: u32, label: u32, args: []const Value, line: usize };

const Step = struct { label: u32, args: []const Value, vals: []const Value, from: u32, outside: bool };

const Seen = std.AutoHashMapUnmanaged(u64, u32);

const Eng = struct {
    a: std.mem.Allocator,
    io: std.Io,
    p: *const E.Program,
    o: Options,
    nvars: usize,
    nodes: std.ArrayList(Node) = .empty,
    names: []const []const u8,
    root: ?*ast.Def,
    action_infos: []const E.ActionInfo = &.{},
    model_ids: std.StringHashMapUnmanaged(u32) = .empty,
    err_msg: []const u8 = "",
    err_line: u32 = 0,
    buf: std.ArrayList(u8) = .empty,
    trail: []u32,
    same: []bool,
    seen_fields: []bool,
    seen_actions: std.StringHashMapUnmanaged(void) = .empty,

    fn isTableVar(e: *const Eng, idx: usize) bool {
        return idx < e.p.table_vars.len and e.p.table_vars[idx];
    }

    fn varMatches(e: *const Eng, idx: usize, v: Value, j: J) bool {
        if (e.isTableVar(idx)) return jmTable(e.names, v, j);
        return jm(e.names, v, j);
    }

    fn writeVarJson(e: *const Eng, w: *std.Io.Writer, idx: usize, v: Value) !void {
        if (e.isTableVar(idx)) return writeTableJson(e.names, w, v);
        return writeValueJson(e.names, w, v);
    }

    fn findActionInfo(e: *const Eng, name: []const u8) ?E.ActionInfo {
        for (e.action_infos) |ai| {
            if (std.mem.eql(u8, ai.name, name)) return ai;
        }
        return null;
    }

    fn fpOf(vals: []const Value) u64 {
        var fp: u64 = fp_seed;
        for (vals) |v| fp = V.mix(fp, V.hash(var_seed, v));
        return fp;
    }

    /// Copies values out of a scratch arena into the long-lived one.
    fn keep(e: *Eng, vals: []const Value) ![]const Value {
        e.buf.clearRetainingCapacity();
        for (vals) |v| try V.serialize(&e.buf, e.a, v);
        var rd = V.Reader{ .b = e.buf.items };
        const out = try e.a.alloc(Value, vals.len);
        for (out) |*v| v.* = try rd.read(e.a);
        return out;
    }

    fn addNode(e: *Eng, vals: []const Value, parent: u32, label: u32, args: []const Value, line: usize) !u32 {
        const kv = try e.keep(vals);
        const kargs = if (args.len == 0) args else try e.keep(args);
        try e.nodes.append(e.a, .{ .vals = kv, .parent = parent, .label = label, .args = kargs, .line = line });
        return @intCast(e.nodes.items.len - 1);
    }

    fn stateMatches(e: *const Eng, vals: []const Value, obs: *const Obs) bool {
        for (obs.state) |sv| if (!e.varMatches(sv.idx, vals[sv.idx], sv.val)) return false;
        return true;
    }

    fn labelIs(e: *const Eng, label: u32, name: []const u8) bool {
        return label != E.init_label and std.mem.eql(u8, e.root_label(label), name);
    }

    fn defOf(e: *const Eng, label: u32) ?*ast.Def {
        if (label == 0 or label == E.init_label or label & E.line_bit != 0) return null;
        return e.p.m.defs[label - 1];
    }

    fn paramsMatch(e: *const Eng, label: u32, args: []const Value, params: J) bool {
        switch (params) {
            .array => |arr| {
                if (arr.items.len != args.len) return false;
                for (arr.items, args) |j, v| if (!jm(e.names, v, j)) return false;
                return true;
            },
            .object => |obj| {
                const d = e.defOf(label) orelse return obj.count() == 0;
                var it = obj.iterator();
                while (it.next()) |kv| {
                    const i = for (d.params, 0..) |pn, k| {
                        if (std.mem.eql(u8, pn, kv.key_ptr.*)) break k;
                    } else return false;
                    if (i >= args.len or !jm(e.names, args[i], kv.value_ptr.*)) return false;
                }
                return true;
            },
            else => return false,
        }
    }

    fn actionMatches(e: *const Eng, obs: *const Obs, label: u32, args: []const Value) bool {
        const name = obs.action orelse return true;
        if (!e.labelIs(label, name)) return false;
        if (obs.params) |pj| return e.paramsMatch(label, args, pj);
        return true;
    }

    fn describe(e: *const Eng, w: *std.Io.Writer, label: u32, args: []const Value) !void {
        if (label == E.init_label) return w.writeAll("initial state");
        const nm = e.root_label(label);
        try w.writeAll(nm);
        if (args.len > 0) {
            try w.writeByte('(');
            for (args, 0..) |v, i| {
                if (i > 0) try w.writeAll(", ");
                try V.format(v, e.names, w);
            }
            try w.writeByte(')');
        }
    }

    fn root_label(e: *const Eng, label: u32) []const u8 {
        return E.stepName(e.p, label, e.a);
    }

    fn describeAlloc(e: *const Eng, label: u32, args: []const Value) []const u8 {
        var aw: std.Io.Writer.Allocating = .init(e.a);
        e.describe(&aw.writer, label, args) catch {};
        return aw.written();
    }
};

const Mode = enum { filter, any, all };

/// Receives the successors (or initial states) of one state.
const Sink = struct {
    e: *Eng,
    parent: u32,
    mode: Mode,
    obs: ?*const Obs,
    init_mode: bool,
    line: usize,
    seen: *Seen,
    list: *std.ArrayList(u32),
    steps: ?*std.ArrayList(Step) = null,
    limit: usize,

    fn outside(s: *Sink, c: *E.Ctx, vals: []const Value) !bool {
        const e = s.e;
        if (e.o.noconstraints) return false;
        if (!s.init_mode) for (e.p.action_constraints) |n| {
            if (!try c.evalBool(n, null)) return true;
        };
        var ic = E.Ctx{ .p = e.p, .a = c.a, .cur = vals, .next = &.{}, .level = 2 };
        for (e.p.constraints) |n| {
            if (!try ic.evalBool(n, null)) return true;
        }
        return false;
    }

    fn emit(ctx: *anyopaque, c: *E.Ctx) anyerror!void {
        const s: *Sink = @ptrCast(@alignCast(ctx));
        const e = s.e;
        const vals = try c.a.alloc(Value, c.next.len);
        for (c.next, vals, 0..) |nv, *v, i| {
            v.* = nv orelse {
                c.err_msg = std.fmt.allocPrint(c.a, "successor state does not assign variable '{s}'", .{e.p.var_names[i]}) catch "";
                return error.EvalFailed;
            };
        }
        const label: u32 = if (s.init_mode) E.init_label else c.cov_label;
        const args = c.cov_args;
        const out = if (s.init_mode) false else try s.outside(c, vals);
        if (s.steps) |st| {
            try st.append(e.a, .{ .label = label, .args = try e.keep(args), .vals = try e.keep(vals), .from = s.parent, .outside = out });
        }
        if (s.mode == .all or out) return;
        if (s.mode == .filter) {
            const obs = s.obs.?;
            if (!e.actionMatches(obs, label, args)) return;
            if (!e.stateMatches(vals, obs)) return;
        }
        const fp = Eng.fpOf(vals);
        const g = try s.seen.getOrPut(e.a, fp);
        if (g.found_existing) return;
        const idx = try e.addNode(vals, s.parent, label, args, s.line);
        g.value_ptr.* = idx;
        try s.list.append(e.a, idx);
        if (s.mode == .filter and s.list.items.len > s.limit) return error.Limit;
    }
};

fn runAct(e: *Eng, node: ?u32, sink: *Sink) !void {
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const sa = arena.allocator();
    const next = try sa.alloc(?Value, e.nvars);
    @memset(next, null);
    var c = E.Ctx{
        .p = e.p,
        .a = sa,
        .cur = if (node) |n| e.nodes.items[n].vals else &.{},
        .next = next,
        .init_mode = node == null,
        .trail = e.trail,
        .same = e.same,
        .level = if (node == null) 1 else 2,
        .cov_on = node != null,
        .cov_root = e.root,
    };
    const body = if (node == null) e.p.init else e.p.next;
    body_blk: {
        c.act(body, null, null, .{ .ctx = sink, .emit = Sink.emit }) catch |er| {
            if (er == error.EvalFailed) {
                e.err_msg = e.a.dupe(u8, c.err_msg) catch "";
                e.err_line = c.err_line;
            }
            return er;
        };
        break :body_blk;
    }
}

/// Attempts $O(1)$ direct invocation of a named action with fully specified params.
/// Returns `true` if handled directly (even if 0 successors matched), or `false`
/// to fall back to full `Next` enumeration.
fn tryRunActDirect(e: *Eng, node: u32, obs: *const Obs, sink: *Sink) !bool {
    const aname = obs.action orelse return false;
    const ai = e.findActionInfo(aname) orelse return false;
    if (!ai.direct_ok) return false;
    const nparams = ai.def.params.len;
    if (nparams > 0 and obs.params == null) return false;

    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const sa = arena.allocator();

    // Extract JSON parameter slice in parameter order.
    const jargs = try sa.alloc(J, nparams);
    if (nparams > 0) {
        const pj = obs.params.?;
        switch (pj) {
            .array => |arr| {
                if (arr.items.len != nparams) return true; // arity mismatch -> 0 successors
                @memcpy(jargs, arr.items);
            },
            .object => |obj| {
                if (obj.count() < nparams) return false; // partial params -> fall back to Next
                for (ai.def.params, 0..) |pn, i| {
                    jargs[i] = obj.get(pn) orelse return false;
                }
            },
            else => return true,
        }
    } else if (obs.params) |pj| {
        switch (pj) {
            .array => |arr| if (arr.items.len != 0) return true,
            .object => |obj| if (obj.count() != 0) return true,
            else => return true,
        }
    }

    const next = try sa.alloc(?Value, e.nvars);
    @memset(next, null);
    var c = E.Ctx{
        .p = e.p,
        .a = sa,
        .cur = e.nodes.items[node].vals,
        .next = next,
        .init_mode = false,
        .trail = e.trail,
        .same = e.same,
        .level = 2,
        .cov_on = true,
        .cov_root = e.root,
    };

    const args = try sa.alloc(Value, nparams);
    for (jargs, 0..) |jv, i| {
        const dom = ai.param_domains[i] orelse return false;
        // Resolve JSON param to Value and validate domain membership in O(1) via `c.isIn`.
        const v_opt = bindParamFromJson(e.p, &e.model_ids, &c, jv, dom) catch |er| {
            if (er == error.EvalFailed) {
                e.err_msg = e.a.dupe(u8, c.err_msg) catch "";
                e.err_line = c.err_line;
            }
            return er;
        };
        args[i] = v_opt orelse return true; // outside parameter domain -> 0 successors in O(1)
    }

    c.actDirect(ai.def, args, .{ .ctx = sink, .emit = Sink.emit }) catch |er| {
        if (er == error.EvalFailed) {
            e.err_msg = e.a.dupe(u8, c.err_msg) catch "";
            e.err_line = c.err_line;
        }
        return er;
    };
    return true;
}

/// Converts a JSON argument `j` into a `Value` that belongs to `dom` (tested in $O(1)$
/// via `c.isIn`), disambiguating `.model` vs `.str` and `.set` vs `.seq` automatically.
pub fn bindParamFromJson(
    p: *const E.Program,
    model_ids: *const std.StringHashMapUnmanaged(u32),
    c: *E.Ctx,
    j: J,
    dom: *ast.Node,
) E.Error!?Value {
    if (j == .string) {
        const s = j.string;
        if (model_ids.get(s)) |mid| {
            const mv = Value{ .model = mid };
            if (try c.isIn(mv, dom, null)) return mv;
        }
        if (p.intern.map.get(s)) |sid| {
            const sv = Value{ .str = sid };
            if (try c.isIn(sv, dom, null)) return sv;
        }
        return null;
    }
    if (j == .array) {
        if (try jsonToValue(p, model_ids, c.a, j, null, false)) |seqv| {
            if (try c.isIn(seqv, dom, null)) return seqv;
        }
        // Try as set if sequence membership failed.
        const items = try c.a.alloc(Value, j.array.items.len);
        var ok_all = true;
        for (j.array.items, items) |el, *dst| {
            dst.* = (try jsonToValue(p, model_ids, c.a, el, null, false)) orelse {
                ok_all = false;
                break;
            };
        }
        if (ok_all) {
            const setv = Value{ .set = V.normalize(items) };
            if (try c.isIn(setv, dom, null)) return setv;
        }
        return null;
    }
    const v = (try jsonToValue(p, model_ids, c.a, j, null, false)) orelse return null;
    if (try c.isIn(v, dom, null)) return v;
    return null;
}

const Layer = struct {
    list: std.ArrayList(u32) = .empty,
    seen: Seen = .empty,
};

fn initNodes(e: *Eng, line: usize) !std.ArrayList(u32) {
    var l = Layer{};
    var sink = Sink{ .e = e, .parent = NONE, .mode = .any, .obs = null, .init_mode = true, .line = line, .seen = &l.seen, .list = &l.list, .limit = e.o.limit };
    try runAct(e, null, &sink);
    return l.list;
}

fn addExisting(e: *Eng, l: *Layer, idx: u32) !void {
    const g = try l.seen.getOrPut(e.a, Eng.fpOf(e.nodes.items[idx].vals));
    if (g.found_existing) return;
    g.value_ptr.* = idx;
    try l.list.append(e.a, idx);
    if (l.list.items.len > e.o.limit) return error.Limit;
}

/// The nodes consistent with `obs` once up to `hidden` unlogged steps have
/// happened from `from`. With `as_state`, `from` are states the observation
/// itself describes (the first observation, no action): it is matched against
/// them and their hidden successors; otherwise it is matched against the
/// successors by one logged step.
fn advance(e: *Eng, from: []const u32, obs: *const Obs, hidden: u32, as_state: bool) !std.ArrayList(u32) {
    var out = Layer{};
    var visited: Seen = .empty;
    for (from) |f| try visited.put(e.a, Eng.fpOf(e.nodes.items[f].vals), f);
    var layer: std.ArrayList(u32) = .empty;
    try layer.appendSlice(e.a, from);
    var h: u32 = 0;
    while (true) {
        if (as_state) {
            for (layer.items) |n| if (e.stateMatches(e.nodes.items[n].vals, obs)) try addExisting(e, &out, n);
        } else {
            for (layer.items) |n| {
                var sink = Sink{ .e = e, .parent = n, .mode = .filter, .obs = obs, .init_mode = false, .line = obs.line, .seen = &out.seen, .list = &out.list, .limit = e.o.limit };
                if (!try tryRunActDirect(e, n, obs, &sink)) {
                    try runAct(e, n, &sink);
                }
            }
            if (obs.action == null and e.o.stutter) {
                for (layer.items) |n| if (e.stateMatches(e.nodes.items[n].vals, obs)) try addExisting(e, &out, n);
            }
        }
        if (h >= hidden) break;
        var next: std.ArrayList(u32) = .empty;
        for (layer.items) |n| {
            var sink = Sink{ .e = e, .parent = n, .mode = .any, .obs = null, .init_mode = false, .line = obs.line, .seen = &visited, .list = &next, .limit = e.o.limit };
            try runAct(e, n, &sink);
            if (next.items.len > e.o.limit * 10) return error.Limit;
        }
        if (next.items.len == 0) break;
        layer = next;
        h += 1;
    }
    return out.list;
}

// ------------------------------------------------------------ JSON <-> value

fn keyMatches(names: []const []const u8, k: Value, s: []const u8) bool {
    return switch (k) {
        .str, .model => |i| std.mem.eql(u8, names[i], s),
        .int => |x| blk: {
            var buf: [24]u8 = undefined;
            break :blk std.mem.eql(u8, std.fmt.bufPrint(&buf, "{d}", .{x}) catch unreachable, s);
        },
        // another key (a tuple, say) is written as its TLA+ text, as tlz writes it
        else => blk: {
            var aw: std.Io.Writer.Allocating = .init(std.heap.smp_allocator);
            defer aw.deinit();
            V.format(k, names, &aw.writer) catch break :blk false;
            break :blk std.mem.eql(u8, aw.written(), s);
        },
    };
}

fn isSeqFunc(f: *const V.Func) bool {
    for (f.keys, 0..) |k, i| if (k != .int or k.int != @as(i64, @intCast(i + 1))) return false;
    return true;
}

/// Every element of the set with an element of the array of its own. An object
/// with "..." can match several elements, so one that is placed may have to move.
fn setMatches(names: []const []const u8, xs: []const Value, ys: []const J) bool {
    if (xs.len != ys.len) return false;
    var stack_owner: [64]?usize = undefined;
    var stack_seen: [64]bool = undefined;
    const heap = xs.len > stack_owner.len;
    const a = std.heap.smp_allocator;
    const owner: []?usize = if (heap) (a.alloc(?usize, xs.len) catch return false) else stack_owner[0..xs.len];
    defer if (heap) a.free(owner);
    const seen: []bool = if (heap) (a.alloc(bool, xs.len) catch return false) else stack_seen[0..xs.len];
    defer if (heap) a.free(seen);
    @memset(owner, null);
    for (0..ys.len) |y| {
        @memset(seen, false);
        if (!place(names, xs, ys, y, owner, seen)) return false;
    }
    return true;
}

/// Finds an element of the set for ys[y]; owner[i] is the index in ys that has xs[i].
fn place(names: []const []const u8, xs: []const Value, ys: []const J, y: usize, owner: []?usize, seen: []bool) bool {
    for (xs, owner) |x, *o| if (o.* == null and jm(names, x, ys[y])) {
        o.* = y;
        return true;
    };
    for (xs, owner, seen) |x, *o, *s| {
        if (s.* or o.* == null or !jm(names, x, ys[y])) continue;
        s.* = true;
        if (place(names, xs, ys, o.*.?, owner, seen)) {
            o.* = y;
            return true;
        }
    }
    return false;
}

/// Does the spec value `v` match the observed JSON `j`? Arrays match sequences
/// and sets, objects records and functions, strings strings and model values;
/// an object with a "..." key matches a record or function having at least its keys.
pub fn jm(names: []const []const u8, v: Value, j: J) bool {
    switch (j) {
        .null => return false,
        .bool => |b| return v == .boolean and v.boolean == b,
        .integer => |x| return v == .int and v.int == x,
        .float => |f| return v == .int and @as(f64, @floatFromInt(v.int)) == f,
        .number_string => |s| {
            const x = std.fmt.parseInt(i64, s, 10) catch return false;
            return v == .int and v.int == x;
        },
        .string => |s| return switch (v) {
            .str, .model => |i| std.mem.eql(u8, names[i], s),
            else => false,
        },
        .array => |arr| switch (v) {
            .seq => |xs| {
                if (xs.len != arr.items.len) return false;
                for (xs, arr.items) |x, y| if (!jm(names, x, y)) return false;
                return true;
            },
            .func => |f| {
                if (!isSeqFunc(f) or f.vals.len != arr.items.len) return false;
                for (f.vals, arr.items) |x, y| if (!jm(names, x, y)) return false;
                return true;
            },
            .set => |xs| return setMatches(names, xs, arr.items),
            else => return false,
        },
        .object => |obj| switch (v) {
            .func => |f| {
                const wild = obj.contains("...");
                const n = obj.count() - @as(usize, if (wild) 1 else 0);
                if (!wild and n != f.keys.len) return false;
                if (n > f.keys.len) return false;
                var it = obj.iterator();
                while (it.next()) |kv| {
                    if (std.mem.eql(u8, kv.key_ptr.*, "...")) continue;
                    const i = for (f.keys, 0..) |k, idx| {
                        if (keyMatches(names, k, kv.key_ptr.*)) break idx;
                    } else return false;
                    if (!jm(names, f.vals[i], kv.value_ptr.*)) return false;
                }
                return true;
            },
            // a sequence is the function on 1..n: {"1": a, "2": b}
            .seq => |xs| {
                const wild = obj.contains("...");
                const n = obj.count() - @as(usize, if (wild) 1 else 0);
                if (n > xs.len or (!wild and n != xs.len)) return false;
                var it = obj.iterator();
                while (it.next()) |kv| {
                    if (std.mem.eql(u8, kv.key_ptr.*, "...")) continue;
                    const i = std.fmt.parseInt(usize, kv.key_ptr.*, 10) catch return false;
                    if (i < 1 or i > xs.len or !keyMatches(names, .{ .int = @intCast(i) }, kv.key_ptr.*)) return false;
                    if (!jm(names, xs[i - 1], kv.value_ptr.*)) return false;
                }
                return true;
            },
            else => return false,
        },
    }
}

fn extractTableSlot(names: []const []const u8, fv: Value) ?Value {
    if (fv != .func) return null;
    var present = false;
    var payload: ?Value = null;
    for (fv.func.keys, fv.func.vals) |sk, sv| {
        if (sk == .str and sk.str < names.len) {
            if (std.mem.eql(u8, names[sk.str], "__present") and sv == .boolean) present = sv.boolean;
            if (std.mem.eql(u8, names[sk.str], "__val")) payload = sv;
        }
    }
    if (!present) return null;
    return payload orelse fv;
}

/// SurfaceMap matcher for `.tlz` `Table[K, V]` lowered variables (`[__present, __val]` slots).
pub fn jmTable(names: []const []const u8, v: Value, j: J) bool {
    if (j != .object) return false;
    const obj = j.object;
    const wild = obj.contains("...");
    const n = obj.count() - @as(usize, if (wild) 1 else 0);
    switch (v) {
        .seq => |xs| {
            var present_cnt: usize = 0;
            for (xs) |fv| if (extractTableSlot(names, fv) != null) {
                present_cnt += 1;
            };
            if (!wild and n != present_cnt) return false;
            if (n > present_cnt) return false;
            var it = obj.iterator();
            while (it.next()) |kv| {
                if (std.mem.eql(u8, kv.key_ptr.*, "...")) continue;
                const i = std.fmt.parseInt(usize, kv.key_ptr.*, 10) catch return false;
                if (i < 1 or i > xs.len or !keyMatches(names, .{ .int = @intCast(i) }, kv.key_ptr.*)) return false;
                const payload = extractTableSlot(names, xs[i - 1]) orelse return false;
                if (!jm(names, payload, kv.value_ptr.*)) return false;
            }
            return true;
        },
        .func => |f| {
            var present_cnt: usize = 0;
            for (f.vals) |fv| if (extractTableSlot(names, fv) != null) {
                present_cnt += 1;
            };
            if (!wild and n != present_cnt) return false;
            if (n > present_cnt) return false;
            var it = obj.iterator();
            while (it.next()) |kv| {
                if (std.mem.eql(u8, kv.key_ptr.*, "...")) continue;
                const i = for (f.keys, 0..) |k, idx| {
                    if (keyMatches(names, k, kv.key_ptr.*)) break idx;
                } else return false;
                const payload = extractTableSlot(names, f.vals[i]) orelse return false;
                if (!jm(names, payload, kv.value_ptr.*)) return false;
            }
            return true;
        },
        else => return jm(names, v, j),
    }
}

/// SurfaceMap JSON writer for `.tlz` `Table[K, V]` lowered variables.
pub fn writeTableJson(names: []const []const u8, w: *std.Io.Writer, v: Value) !void {
    if (v != .func and v != .seq) return writeValueJson(names, w, v);
    try w.writeByte('{');
    var first = true;
    if (v == .seq) {
        for (v.seq, 1..) |fv, idx| {
            const payload = extractTableSlot(names, fv) orelse continue;
            if (!first) try w.writeByte(',');
            first = false;
            try w.print("\"{d}\":", .{idx});
            try writeValueJson(names, w, payload);
        }
        try w.writeByte('}');
        return;
    }
    for (v.func.keys, v.func.vals) |fk, fv| {
        const payload = extractTableSlot(names, fv) orelse continue;
        if (!first) try w.writeByte(',');
        first = false;
        try writeKey(names, w, fk);
        try w.writeByte(':');
        try writeValueJson(names, w, payload);
    }
    try w.writeByte('}');
}

/// Collects all interned `.model` value names reachable in `p.consts`.
pub fn collectModelNames(p: *const E.Program, a: std.mem.Allocator) !std.StringHashMapUnmanaged(u32) {
    var out: std.StringHashMapUnmanaged(u32) = .empty;
    for (p.consts) |cv| try collectModelsRec(p.intern.names.items, cv, &out, a);
    return out;
}

fn collectModelsRec(names: []const []const u8, v: Value, out: *std.StringHashMapUnmanaged(u32), a: std.mem.Allocator) !void {
    switch (v) {
        .model => |id| if (id < names.len) try out.put(a, names[id], id),
        .set, .seq => |xs| for (xs) |x| try collectModelsRec(names, x, out, a),
        .func => |f| {
            for (f.keys) |k| try collectModelsRec(names, k, out, a);
            for (f.vals) |x| try collectModelsRec(names, x, out, a);
        },
        else => {},
    }
}

fn makeSortedFunc(a: std.mem.Allocator, ks: []Value, vs: []Value) !Value {
    var i: usize = 1;
    while (i < ks.len) : (i += 1) {
        var j = i;
        while (j > 0 and V.cmp(ks[j - 1], ks[j]) == .gt) : (j -= 1) {
            std.mem.swap(Value, &ks[j - 1], &ks[j]);
            std.mem.swap(Value, &vs[j - 1], &vs[j]);
        }
    }
    const f = try a.create(V.Func);
    f.* = .{ .keys = ks, .vals = vs };
    V.shaped(f);
    return .{ .func = f };
}

fn makeAbsentSlot(a: std.mem.Allocator, present_id: u32) !Value {
    const ks = try a.alloc(Value, 1);
    const vs = try a.alloc(Value, 1);
    ks[0] = .{ .str = present_id };
    vs[0] = .{ .boolean = false };
    return makeSortedFunc(a, ks, vs);
}

fn makePresentSlot(a: std.mem.Allocator, present_id: u32, val_id: u32, payload: Value) !Value {
    const ks = try a.alloc(Value, 2);
    const vs = try a.alloc(Value, 2);
    ks[0] = .{ .str = present_id };
    vs[0] = .{ .boolean = true };
    ks[1] = .{ .str = val_id };
    vs[1] = payload;
    return makeSortedFunc(a, ks, vs);
}

/// Converts a JSON value `j` into a `tlz` `Value`, using an optional `template`
/// (typically the spec's initial/current value for that variable) to preserve
/// `Table[K, V]` `[__present, __val]` packing, `Set` vs `Seq`, and `.model` vs `.str`.
pub fn jsonToValue(
    p: *const E.Program,
    model_ids: *const std.StringHashMapUnmanaged(u32),
    a: std.mem.Allocator,
    j: J,
    template: ?Value,
    is_table: bool,
) !?Value {
    const names = p.intern.names.items;
    switch (j) {
        .null => return null,
        .bool => |b| return .{ .boolean = b },
        .integer => |x| return .{ .int = x },
        .float => |f| {
            const x: i64 = @intFromFloat(f);
            if (@as(f64, @floatFromInt(x)) != f) return null;
            return .{ .int = x };
        },
        .number_string => |s| {
            const x = std.fmt.parseInt(i64, s, 10) catch return null;
            return .{ .int = x };
        },
        .string => |s| {
            if (template) |tv| switch (tv) {
                .model => if (model_ids.get(s)) |mid| return .{ .model = mid },
                .str => if (p.intern.map.get(s)) |sid| return .{ .str = sid },
                else => {},
            };
            if (model_ids.get(s)) |mid| return .{ .model = mid };
            if (p.intern.map.get(s)) |sid| return .{ .str = sid };
            return null;
        },
        .array => |arr| {
            const items = try a.alloc(Value, arr.items.len);
            const elem_tmpl: ?Value = if (template) |tv| switch (tv) {
                .set => |xs| if (xs.len > 0) xs[0] else null,
                .seq => |xs| if (xs.len > 0) xs[0] else null,
                else => null,
            } else null;
            for (arr.items, items) |el, *dst| {
                dst.* = (try jsonToValue(p, model_ids, a, el, elem_tmpl, false)) orelse return null;
            }
            if (template) |tv| if (tv == .set) return .{ .set = V.normalize(items) };
            return .{ .seq = items };
        },
        .object => |obj| {
            if (is_table) {
                const tv = template orelse return null;
                const present_id = p.intern.map.get("__present") orelse return null;
                const val_id = p.intern.map.get("__val") orelse return null;
                const absent = try makeAbsentSlot(a, present_id);
                // Find any present slot in template to guide nested value conversion.
                var slot_tmpl: ?Value = null;
                switch (tv) {
                    .seq => |xs| {
                        for (xs) |fv| if (extractTableSlot(names, fv)) |pl| {
                            slot_tmpl = pl;
                            break;
                        };
                        const out = try a.alloc(Value, xs.len);
                        var matched_keys: usize = 0;
                        for (out, 1..) |*slot, idx| {
                            var kbuf: [24]u8 = undefined;
                            const ks = std.fmt.bufPrint(&kbuf, "{d}", .{idx}) catch unreachable;
                            if (obj.get(ks)) |jv| {
                                matched_keys += 1;
                                const pv = (try jsonToValue(p, model_ids, a, jv, slot_tmpl, false)) orelse return null;
                                slot.* = try makePresentSlot(a, present_id, val_id, pv);
                            } else {
                                slot.* = absent;
                            }
                        }
                        if (matched_keys != obj.count()) return null;
                        return .{ .seq = out };
                    },
                    .func => |f| {
                        for (f.vals) |fv| if (extractTableSlot(names, fv)) |pl| {
                            slot_tmpl = pl;
                            break;
                        };
                        const vs = try a.alloc(Value, f.keys.len);
                        var matched_keys: usize = 0;
                        for (f.keys, vs) |fk, *slot| {
                            var hit: ?J = null;
                            var it = obj.iterator();
                            while (it.next()) |kv| {
                                if (keyMatches(names, fk, kv.key_ptr.*)) {
                                    hit = kv.value_ptr.*;
                                    break;
                                }
                            }
                            if (hit) |jv| {
                                matched_keys += 1;
                                const pv = (try jsonToValue(p, model_ids, a, jv, slot_tmpl, false)) orelse return null;
                                slot.* = try makePresentSlot(a, present_id, val_id, pv);
                            } else {
                                slot.* = absent;
                            }
                        }
                        if (matched_keys != obj.count()) return null;
                        const nf = try a.create(V.Func);
                        nf.* = .{ .keys = if (f.shape != 0) f.keys else try a.dupe(Value, f.keys), .vals = vs, .shape = f.shape };
                        return .{ .func = nf };
                    },
                    else => return null,
                }
            }
            if (template) |tv| switch (tv) {
                .func => |f| {
                    if (obj.count() != f.keys.len) return null;
                    const vs = try a.alloc(Value, f.keys.len);
                    for (f.keys, f.vals, vs) |fk, fv, *dst| {
                        var hit: ?J = null;
                        var it = obj.iterator();
                        while (it.next()) |kv| {
                            if (keyMatches(names, fk, kv.key_ptr.*)) {
                                hit = kv.value_ptr.*;
                                break;
                            }
                        }
                        const jv = hit orelse return null;
                        dst.* = (try jsonToValue(p, model_ids, a, jv, fv, false)) orelse return null;
                    }
                    const nf = try a.create(V.Func);
                    nf.* = .{ .keys = if (f.shape != 0) f.keys else try a.dupe(Value, f.keys), .vals = vs, .shape = f.shape };
                    return .{ .func = nf };
                },
                .seq => |xs| {
                    if (obj.count() != xs.len) return null;
                    const out = try a.alloc(Value, xs.len);
                    for (out, 1..) |*dst, idx| {
                        var kbuf: [24]u8 = undefined;
                        const ks = std.fmt.bufPrint(&kbuf, "{d}", .{idx}) catch unreachable;
                        const jv = obj.get(ks) orelse return null;
                        dst.* = (try jsonToValue(p, model_ids, a, jv, xs[idx - 1], false)) orelse return null;
                    }
                    return .{ .seq = out };
                },
                else => {},
            };
            // Generic object -> record (keys interned as `.str` or integer keys).
            const n = obj.count();
            if (n == 0) return .{ .seq = &.{} };
            const ks = try a.alloc(Value, n);
            const vs = try a.alloc(Value, n);
            var idx: usize = 0;
            var it = obj.iterator();
            while (it.next()) |kv| : (idx += 1) {
                if (p.intern.map.get(kv.key_ptr.*)) |sid| {
                    ks[idx] = .{ .str = sid };
                } else if (model_ids.get(kv.key_ptr.*)) |mid| {
                    ks[idx] = .{ .model = mid };
                } else if (std.fmt.parseInt(i64, kv.key_ptr.*, 10)) |ik| {
                    ks[idx] = .{ .int = ik };
                } else |_| return null;
                vs[idx] = (try jsonToValue(p, model_ids, a, kv.value_ptr.*, null, false)) orelse return null;
            }
            return try makeSortedFunc(a, ks, vs);
        },
    }
}

pub fn writeKey(names: []const []const u8, w: *std.Io.Writer, k: Value) !void {
    switch (k) {
        .str, .model => |i| try rt.jsonStr(w, names[i]),
        .int => |x| try w.print("\"{d}\"", .{x}),
        else => {
            var aw: std.Io.Writer.Allocating = .init(std.heap.smp_allocator);
            defer aw.deinit();
            try V.format(k, names, &aw.writer);
            try rt.jsonStr(w, aw.written());
        },
    }
}

/// A spec value as JSON: sequences and sets are arrays, records and
/// functions objects, model values and strings JSON strings.
pub fn writeValueJson(names: []const []const u8, w: *std.Io.Writer, v: Value) !void {
    switch (v) {
        .boolean => |b| try w.writeAll(if (b) "true" else "false"),
        .int => |x| try w.print("{d}", .{x}),
        .str, .model => |i| try rt.jsonStr(w, names[i]),
        .set, .seq => |xs| {
            try w.writeByte('[');
            for (xs, 0..) |x, i| {
                if (i > 0) try w.writeByte(',');
                try writeValueJson(names, w, x);
            }
            try w.writeByte(']');
        },
        .func => |f| {
            if (isSeqFunc(f)) {
                try w.writeByte('[');
                for (f.vals, 0..) |x, i| {
                    if (i > 0) try w.writeByte(',');
                    try writeValueJson(names, w, x);
                }
                try w.writeByte(']');
                return;
            }
            try w.writeByte('{');
            for (f.keys, f.vals, 0..) |k, x, i| {
                if (i > 0) try w.writeByte(',');
                try writeKey(names, w, k);
                try w.writeByte(':');
                try writeValueJson(names, w, x);
            }
            try w.writeByte('}');
        },
    }
}

fn valueJson(e: *const Eng, v: Value) []const u8 {
    var aw: std.Io.Writer.Allocating = .init(e.a);
    writeValueJson(e.names, &aw.writer, v) catch {};
    return aw.written();
}

fn formatValue(e: *const Eng, v: Value) []const u8 {
    var aw: std.Io.Writer.Allocating = .init(e.a);
    V.format(v, e.names, &aw.writer) catch {};
    return aw.written();
}

// ------------------------------------------------------------------ loading

const ParsedEntry = union(enum) {
    obs: Obs,
    ignored,
    err: TraceError,
};

fn parseEntry(e: *Eng, line: usize, v: J, actions: []const []const u8) ParsedEntry {
    const a = e.a;
    if (v != .object) {
        return .{ .err = .{ .line = line, .msg = "an observation must be a JSON object such as {\"action\": \"Send\", \"state\": {\"sent\": 1}}" } };
    }
    const o = v.object;
    const aj = o.get("action");
    const sj = o.get("state");
    const has_a = aj != null and aj.? != .null;
    const has_s = sj != null and sj.? != .null;
    if (!has_a and !has_s) return .ignored;
    var ob = Obs{ .line = line, .raw = stringify(a, v) };
    if (has_a) {
        if (aj.? != .string) {
            return .{ .err = .{ .line = line, .msg = "\"action\" must be a string (the name of an action of the spec)" } };
        }
        const nm = aj.?.string;
        const known = for (actions) |x| {
            if (std.mem.eql(u8, x, nm)) break true;
        } else false;
        if (!known) {
            return .{ .err = .{ .line = line, .msg = std.fmt.allocPrint(a, "\"{s}\" is not an action of {s}. Its actions are: {s}.", .{ nm, e.p.m.name, std.mem.join(a, ", ", actions) catch "" }) catch "unknown action" } };
        }
        ob.action = nm;
        if (o.get("params")) |pj| if (pj != .null) {
            if (pj != .array and pj != .object) {
                return .{ .err = .{ .line = line, .msg = "\"params\" must be an array (in the order of the action's parameters) or an object (by parameter name)" } };
            }
            if (pj == .object) {
                for (pj.object.keys()) |k| {
                    var ok = false;
                    var plist: std.ArrayList([]const u8) = .empty;
                    for (e.p.m.defs) |d| if (std.mem.eql(u8, d.name, nm)) {
                        for (d.params) |pn| {
                            plist.append(a, pn) catch {};
                            if (std.mem.eql(u8, pn, k)) ok = true;
                        }
                        break;
                    };
                    if (!ok) {
                        return .{ .err = .{ .line = line, .msg = std.fmt.allocPrint(a, "\"{s}\" is not a parameter of action {s}. Its parameters are: {s}.", .{ k, nm, std.mem.join(a, ", ", plist.items) catch "" }) catch "unknown parameter" } };
                    }
                }
            }
            ob.params = pj;
        };
    } else if (o.get("params")) |pj| if (pj != .null and pj != .array and pj != .object) {
        return .{ .err = .{ .line = line, .msg = "\"params\" must be an array (in the order of the action's parameters) or an object (by parameter name)" } };
    };
    if (has_s) {
        if (sj.? != .object) {
            return .{ .err = .{ .line = line, .msg = "\"state\" must be a JSON object mapping variable names to values" } };
        }
        var sv: std.ArrayList(StVar) = .empty;
        var it = sj.?.object.iterator();
        while (it.next()) |kv| {
            const idx = for (e.p.m.variables, 0..) |vn, i| {
                if (std.mem.eql(u8, vn, kv.key_ptr.*)) break i;
            } else {
                const sorted = a.dupe([]const u8, e.p.m.variables) catch continue;
                std.mem.sort([]const u8, sorted, {}, strLess);
                return .{ .err = .{ .line = line, .msg = std.fmt.allocPrint(a, "\"{s}\" is not a variable of {s}. Its variables are: {s}.", .{ kv.key_ptr.*, e.p.m.name, std.mem.join(a, ", ", sorted) catch "" }) catch "unknown variable" } };
            };
            sv.append(a, .{ .idx = @intCast(idx), .val = kv.value_ptr.* }) catch {};
        }
        ob.state = sv.items;
    }
    return .{ .obs = ob };
}

fn loadTrace(e: *Eng, src: []const u8, actions: []const []const u8) Loaded {
    const a = e.a;
    var l = Loaded{};
    var entries: std.ArrayList(struct { line: usize, v: J }) = .empty;
    const trimmed = std.mem.trim(u8, src, " \t\r\n");
    if (trimmed.len == 0) {
        terr(&l, null, "the trace is empty");
        return l;
    }
    if (trimmed[0] == '[') {
        const parsed = std.json.parseFromSliceLeaky(J, a, trimmed, .{}) catch |er| {
            terr(&l, null, std.fmt.allocPrint(a, "not valid JSON: {s}", .{jsonErrText(er)}) catch "not valid JSON");
            return l;
        };
        if (parsed != .array) {
            terr(&l, null, "the trace must be JSON Lines or one JSON array");
            return l;
        }
        for (parsed.array.items, 1..) |x, i| entries.append(a, .{ .line = i, .v = x }) catch {};
    } else {
        var it = std.mem.splitScalar(u8, src, '\n');
        var ln: usize = 0;
        while (it.next()) |raw| {
            ln += 1;
            const t = std.mem.trim(u8, raw, " \t\r");
            if (t.len == 0) continue;
            const parsed = std.json.parseFromSliceLeaky(J, a, t, .{}) catch |er| {
                terr(&l, ln, std.fmt.allocPrint(a, "not valid JSON: {s}", .{jsonErrText(er)}) catch "not valid JSON");
                return l;
            };
            entries.append(a, .{ .line = ln, .v = parsed }) catch {};
        }
    }
    var obs: std.ArrayList(Obs) = .empty;
    for (entries.items) |en| {
        switch (parseEntry(e, en.line, en.v, actions)) {
            .obs => |ob| obs.append(a, ob) catch {},
            .ignored => l.ignored += 1,
            .err => |te| {
                l.err = te;
                return l;
            },
        }
    }
    if (obs.items.len == 0) {
        terr(&l, null, std.fmt.allocPrint(a, "the trace has no observations: none of its {d} entries has an \"action\" or a \"state\" key", .{entries.items.len}) catch "the trace has no observations");
        l.ignored = entries.items.len;
        return l;
    }
    l.obs = obs.items;
    return l;
}

fn strLess(_: void, x: []const u8, y: []const u8) bool {
    return std.mem.lessThan(u8, x, y);
}

fn jsonErrText(er: anyerror) []const u8 {
    return switch (er) {
        error.OutOfMemory => "out of memory",
        error.UnexpectedEndOfInput => "unexpected end of input",
        else => "invalid JSON value",
    };
}

// ------------------------------------------------------------------- output

const Report = struct {
    e: *Eng,
    w: *std.Io.Writer,
    json: bool,
    n_obs: usize,
    ignored: usize,

    fn head(r: Report, status: []const u8) !void {
        try r.w.print("{{\"status\":\"{s}\"", .{status});
    }

    fn tail(r: Report, matched: usize, cands: usize) !void {
        try r.w.print(",\"observations\":{d},\"ignored\":{d},\"matched\":{d},\"candidates\":{d}", .{ r.n_obs, r.ignored, matched, cands });
    }
};

fn writeBehavior(e: *Eng, w: *std.Io.Writer, node: u32, json: bool) !void {
    var path: std.ArrayList(u32) = .empty;
    var cur = node;
    while (cur != NONE) : (cur = e.nodes.items[cur].parent) try path.append(e.a, cur);
    std.mem.reverse(u32, path.items);
    if (json) {
        try w.writeAll(",\"vars\":[");
        for (e.p.m.variables, 0..) |vn, i| {
            if (i > 0) try w.writeByte(',');
            try rt.jsonStr(w, vn);
        }
        try w.writeAll("],\"behavior\":[");
        for (path.items, 0..) |ni, k| {
            const n = e.nodes.items[ni];
            if (k > 0) try w.writeByte(',');
            try w.print("{{\"line\":{d},\"action\":", .{n.line});
            if (n.parent == NONE) try w.writeAll("null") else try rt.jsonStr(w, e.root_label(n.label));
            try w.writeAll(",\"state\":{");
            for (n.vals, e.p.m.variables, 0..) |v, vn, i| {
                if (i > 0) try w.writeByte(',');
                try rt.jsonStr(w, vn);
                try w.writeByte(':');
                try e.writeVarJson(w, i, v);
            }
            try w.writeAll("},\"stateText\":{");
            for (n.vals, e.p.m.variables, 0..) |v, vn, i| {
                if (i > 0) try w.writeByte(',');
                try rt.jsonStr(w, vn);
                try w.writeByte(':');
                try rt.jsonStr(w, formatValue(e, v));
            }
            try w.writeAll("}}");
        }
        try w.writeByte(']');
        return;
    }
    for (path.items, 0..) |ni, k| {
        const n = e.nodes.items[ni];
        if (n.parent == NONE) try w.print("State {d}: <Initial predicate>\n", .{k + 1}) else {
            try w.print("State {d}: <", .{k + 1});
            try e.describe(w, n.label, n.args);
            try w.writeAll(">\n");
        }
        for (n.vals, e.p.m.variables) |v, vn| {
            try w.print("/\\ {s} = ", .{vn});
            try V.format(v, e.names, w);
            try w.writeByte('\n');
        }
        try w.writeByte('\n');
    }
    try w.writeAll("(State: trace line)  ");
    for (path.items, 0..) |ni, k| {
        if (k > 0) try w.writeAll(", ");
        try w.print("{d}: line {d}", .{ k + 1, e.nodes.items[ni].line });
    }
    try w.writeByte('\n');
}

/// The observed variables of a state as `a = 1, b = ...` or a JSON object.
fn writeObserved(e: *Eng, w: *std.Io.Writer, vals: []const Value, obs: *const Obs, json: bool) !void {
    if (json) {
        try w.writeByte('{');
        for (obs.state, 0..) |sv, i| {
            if (i > 0) try w.writeByte(',');
            try rt.jsonStr(w, e.p.m.variables[sv.idx]);
            try w.writeByte(':');
            try e.writeVarJson(w, sv.idx, vals[sv.idx]);
        }
        try w.writeByte('}');
        return;
    }
    for (obs.state, 0..) |sv, i| {
        if (i > 0) try w.writeAll(", ");
        try w.print("{s} = ", .{e.p.m.variables[sv.idx]});
        try e.writeVarJson(w, sv.idx, vals[sv.idx]);
    }
}

/// Adds `t` unless the list has it already.
fn addText(a: std.mem.Allocator, list: *std.ArrayList([]const u8), t: []const u8) !void {
    for (list.items) |x| if (std.mem.eql(u8, x, t)) return;
    try list.append(a, t);
}

fn writeJoined(w: *std.Io.Writer, list: []const []const u8) !void {
    for (list, 0..) |t, i| {
        if (i > 0) try w.writeByte(',');
        try w.writeAll(t);
    }
}

const Diff = struct { idx: u32, observed: J };

fn diffsOf(e: *Eng, vals: []const Value, obs: *const Obs) []const Diff {
    var out: std.ArrayList(Diff) = .empty;
    for (obs.state) |sv| if (!e.varMatches(sv.idx, vals[sv.idx], sv.val)) out.append(e.a, .{ .idx = sv.idx, .observed = sv.val }) catch {};
    return out.items;
}

const Scored = struct { step: Step, diffs: []const Diff, action_ok: bool, score: usize };

fn scoredLess(_: void, x: Scored, y: Scored) bool {
    return x.score < y.score;
}

const Hints = std.ArrayList([]const u8);

/// Everything the mismatch report says, for text and JSON.
fn reportMismatch(r: Report, k: usize, obs: *const Obs, from: []const u32, matched_line: ?usize, hints_in: Hints) !void {
    const e = r.e;
    const a = e.a;
    const w = r.w;
    const first = k == 0;
    // all steps from the previous candidates (or the initial states), unfiltered
    var steps: std.ArrayList(Step) = .empty;
    if (first and obs.action == null) {
        for (from) |n| try steps.append(a, .{ .label = E.init_label, .args = &.{}, .vals = e.nodes.items[n].vals, .from = n, .outside = false });
    } else {
        var lay = Layer{};
        for (from) |n| {
            var sink = Sink{ .e = e, .parent = n, .mode = .all, .obs = null, .init_mode = false, .line = obs.line, .seen = &lay.seen, .list = &lay.list, .steps = &steps, .limit = e.o.limit };
            try runAct(e, n, &sink);
        }
    }
    var scored: std.ArrayList(Scored) = .empty;
    var any_action = false;
    var any_params = false;
    var outside_match: usize = 0;
    for (steps.items) |st| {
        const aok = e.actionMatches(obs, st.label, st.args);
        if (obs.action) |nm| if (!st.outside and e.labelIs(st.label, nm)) {
            any_action = true;
            if (aok) any_params = true;
        };
        const d = diffsOf(e, st.vals, obs);
        if (st.outside and d.len == 0 and aok) {
            outside_match += 1;
            continue;
        }
        if (st.outside) continue;
        try scored.append(a, .{ .step = st, .diffs = d, .action_ok = aok, .score = d.len * 2 + @as(usize, if (aok) 0 else 1) });
    }
    std.mem.sort(Scored, scored.items, {}, scoredLess);

    var msg: []const u8 = undefined;
    const multi = from.len > 1;
    if (first and obs.action == null) {
        msg = "No initial state of the spec has the observed values.";
    } else if (obs.action) |nm| {
        if (!any_action) {
            msg = try std.fmt.allocPrint(a, "{s} cannot happen here: the spec does not allow it in {s}.", .{ nm, if (multi) "any state the trace may have reached" else "the state the trace has reached" });
        } else if (obs.params != null and !any_params) {
            var allowed: std.ArrayList(u8) = .empty;
            var seen_args: std.ArrayList([]const u8) = .empty;
            for (steps.items) |st| if (e.labelIs(st.label, nm)) {
                var aw: std.Io.Writer.Allocating = .init(a);
                try aw.writer.writeByte('(');
                for (st.args, 0..) |v, i| {
                    if (i > 0) try aw.writer.writeAll(", ");
                    try V.format(v, e.names, &aw.writer);
                }
                try aw.writer.writeByte(')');
                const txt = aw.written();
                const dup = for (seen_args.items) |x| {
                    if (std.mem.eql(u8, x, txt)) break true;
                } else false;
                if (!dup) {
                    try seen_args.append(a, txt);
                    if (allowed.items.len > 0) try allowed.appendSlice(a, ", ");
                    try allowed.appendSlice(a, txt);
                }
            };
            msg = try std.fmt.allocPrint(a, "{s} cannot happen here with these parameters; the spec allows it with {s}.", .{ nm, allowed.items });
        } else {
            msg = try std.fmt.allocPrint(a, "{s} can happen here, but it does not produce the observed values.", .{nm});
        }
    } else {
        msg = "No step the spec allows here produces the observed values.";
    }

    // hints
    var hints: Hints = .empty;
    for (hints_in.items) |h| try hints.append(a, h);
    if (outside_match > 0) {
        const cname = if (e.p.constraint_names.len > 0) e.p.constraint_names[0] else if (e.p.action_constraint_names.len > 0) e.p.action_constraint_names[0] else "";
        const kind = if (e.p.constraint_names.len > 0) "CONSTRAINT" else "ACTION_CONSTRAINT";
        try hints.append(a, try std.fmt.allocPrint(a, "{d} matching state{s} outside the model's bound {s} (a {s} in the configuration). Rerun with -noconstraints to follow the trace beyond it.", .{ outside_match, if (outside_match == 1) " is" else "s are", cname, kind }));
    }

    const cands = from.len;
    if (r.json) {
        try r.head("mismatch");
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, msg);
        try w.print(",\"line\":{d}", .{obs.line});
        try r.tail(k, cands);
        try w.print(",\"failed\":{{\"index\":{d},\"line\":{d},\"observation\":{s}}}", .{ k + 1, obs.line, obs.raw });
        if (matched_line) |ml| try w.print(",\"lastMatched\":{{\"index\":{d},\"line\":{d},\"candidates\":{d}}}", .{ k, ml, cands }) else try w.writeAll(",\"lastMatched\":null");
        try w.writeAll(",\"before\":[");
        if (!first) {
            // the states differ, but maybe only in variables the log leaves out
            var texts: std.ArrayList([]const u8) = .empty;
            for (from) |n| {
                if (texts.items.len >= 3) break;
                var aw: std.Io.Writer.Allocating = .init(a);
                try writeObserved(e, &aw.writer, e.nodes.items[n].vals, obs, true);
                try addText(a, &texts, aw.written());
            }
            try writeJoined(w, texts.items);
        }
        try w.writeAll("],\"nearest\":[");
        var near: std.ArrayList([]const u8) = .empty;
        for (scored.items) |sc| {
            if (near.items.len >= 3) break;
            var aw: std.Io.Writer.Allocating = .init(a);
            const ww = &aw.writer;
            try ww.writeAll("{\"action\":");
            if (sc.step.label == E.init_label) try ww.writeAll("null") else try rt.jsonStr(ww, e.describeAlloc(sc.step.label, sc.step.args));
            try ww.writeAll(",\"differs\":[");
            for (sc.diffs, 0..) |d, i| {
                if (i > 0) try ww.writeByte(',');
                try ww.writeAll("{\"var\":");
                try rt.jsonStr(ww, e.p.m.variables[d.idx]);
                try ww.print(",\"observed\":{s},\"expected\":", .{stringify(a, d.observed)});
                try e.writeVarJson(ww, d.idx, sc.step.vals[d.idx]);
                try ww.writeByte('}');
            }
            try ww.writeAll("]}");
            try addText(a, &near, aw.written());
        }
        try writeJoined(w, near.items);
        try w.writeAll("],\"enabled\":[");
        var shown2: usize = 0;
        var seen2: std.ArrayList([]const u8) = .empty;
        for (steps.items) |st| {
            if (st.outside or shown2 >= 20 or st.label == E.init_label) continue;
            var aw: std.Io.Writer.Allocating = .init(a);
            try e.describe(&aw.writer, st.label, st.args);
            const nm = aw.written();
            try aw.writer.writeByte('\x00');
            try writeObserved(e, &aw.writer, st.vals, obs, true);
            const key = aw.written();
            const dup = for (seen2.items) |x| {
                if (std.mem.eql(u8, x, key)) break true;
            } else false;
            if (dup) continue;
            try seen2.append(a, key);
            if (shown2 > 0) try w.writeByte(',');
            shown2 += 1;
            try w.writeAll("{\"action\":");
            try rt.jsonStr(w, nm);
            try w.writeAll(",\"produces\":");
            try writeObserved(e, w, st.vals, obs, true);
            try w.print(",\"matchesState\":{s}}}", .{if (diffsOf(e, st.vals, obs).len == 0) "true" else "false"});
        }
        try w.writeByte(']');
        if (hints.items.len > 0) {
            try w.writeAll(",\"hints\":[");
            for (hints.items, 0..) |h, i| {
                if (i > 0) try w.writeByte(',');
                try rt.jsonStr(w, h);
            }
            try w.writeByte(']');
        }
        try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        return;
    }

    try w.print("Error: Trace does not conform to {s}: line {d} (observation {d} of {d}) cannot be matched.\n\n", .{ e.p.m.name, obs.line, k + 1, r.n_obs });
    try w.print("  line {d}: {s}\n", .{ obs.line, obs.raw });
    if (matched_line) |ml| {
        try w.print("  last matched: line {d} ({d} spec state{s} consistent with the trace up to there)\n", .{ ml, cands, if (cands == 1) "" else "s" });
    } else try w.writeAll("  last matched: none\n");
    if (!first and obs.state.len > 0 and from.len > 0) {
        try w.writeAll("  before this step: ");
        try writeObserved(e, w, e.nodes.items[from[0]].vals, obs, false);
        if (from.len > 1) try w.print(" (one of {d} candidates)", .{from.len});
        try w.writeByte('\n');
    }
    try w.print("\n{s}\n", .{msg});
    if (scored.items.len > 0) {
        try w.writeAll(if (first and obs.action == null) "Closest initial state:\n" else "Closest step the spec allows:\n");
        var shown: usize = 0;
        var seen_txt: std.ArrayList([]const u8) = .empty;
        for (scored.items) |sc| {
            if (shown >= 3) break;
            var aw: std.Io.Writer.Allocating = .init(a);
            const ww = &aw.writer;
            try ww.writeAll("  ");
            try e.describe(ww, sc.step.label, sc.step.args);
            try ww.writeAll(": ");
            if (sc.diffs.len > 0) {
                for (sc.diffs, 0..) |d, i| {
                    if (i > 0) try ww.writeAll("; ");
                    try ww.print("{s} is ", .{e.p.m.variables[d.idx]});
                    try e.writeVarJson(ww, d.idx, sc.step.vals[d.idx]);
                    try ww.print(" in the spec, {s} in the trace", .{stringify(a, d.observed)});
                }
            } else if (!sc.action_ok) {
                try ww.writeAll("gives the observed values, but it is a different action");
            } else try ww.writeAll("gives the observed values");
            const line = aw.written();
            const dup = for (seen_txt.items) |x| {
                if (std.mem.eql(u8, x, line)) break true;
            } else false;
            if (dup) continue;
            try seen_txt.append(a, line);
            shown += 1;
            try w.print("{s}\n", .{line});
        }
    }
    if (!(first and obs.action == null)) {
        try w.writeAll(if (obs.state.len > 0) "Steps the spec allows here, and the observed variables after each:\n" else "Steps the spec allows here:\n");
        var shown: usize = 0;
        var seen_txt: std.ArrayList([]const u8) = .empty;
        for (steps.items) |st| {
            if (st.outside or shown >= 20) continue;
            var aw: std.Io.Writer.Allocating = .init(a);
            const ww = &aw.writer;
            try ww.writeAll("  ");
            try e.describe(ww, st.label, st.args);
            if (obs.state.len > 0) {
                try ww.writeAll("  ");
                try writeObserved(e, ww, st.vals, obs, false);
            }
            const line = aw.written();
            const dup = for (seen_txt.items) |x| {
                if (std.mem.eql(u8, x, line)) break true;
            } else false;
            if (dup) continue;
            try seen_txt.append(a, line);
            shown += 1;
            try w.print("{s}\n", .{line});
        }
    }
    for (hints.items) |h| try w.print("Hint: {s}\n", .{h});
}

fn traceErrorOut(r: Report, te: TraceError, ignored: usize) !void {
    if (r.json) {
        try r.head("trace-error");
        try r.w.writeAll(",\"message\":");
        try rt.jsonStr(r.w, te.msg);
        if (te.line) |l| try r.w.print(",\"line\":{d}", .{l});
        try r.w.print(",\"observations\":0,\"ignored\":{d},\"matched\":0,\"candidates\":0,\"lastMatched\":null,\"version\":\"{s}\",\"schema\":{d}}}\n", .{ ignored, rt.version, rt.schema });
    } else if (te.line) |l| {
        try r.w.print("Error: trace line {d}: {s}\n", .{ l, te.msg });
    } else try r.w.print("Error: {s}\n", .{te.msg});
}

fn limitOut(r: Report, k: usize, obs: *const Obs, matched_line: ?usize, prev: usize) !void {
    const msg = try std.fmt.allocPrint(r.e.a, "More than {d} spec states are consistent with the trace at line {d}; the check was stopped without a verdict.", .{ r.e.o.limit, obs.line });
    const hint = "Narrow the candidates: log more variables, name the action in each observation, or use a smaller -hidden. Or raise the limit with -limit N.";
    const w = r.w;
    if (r.json) {
        try r.head("limit");
        try w.writeAll(",\"message\":");
        try rt.jsonStr(w, msg);
        try r.tail(k, 0);
        try w.print(",\"failed\":{{\"index\":{d},\"line\":{d},\"observation\":{s}}}", .{ k + 1, obs.line, obs.raw });
        if (matched_line) |ml| try w.print(",\"lastMatched\":{{\"index\":{d},\"line\":{d},\"candidates\":{d}}}", .{ k, ml, prev }) else try w.writeAll(",\"lastMatched\":null");
        try w.writeAll(",\"hints\":[");
        try rt.jsonStr(w, hint);
        try w.print("],\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        return;
    }
    try w.print("Error: {s}\n", .{msg});
    if (matched_line) |ml| try w.print("  last matched: line {d} ({d} spec state{s} consistent with the trace up to there)\n", .{ ml, prev, if (prev == 1) "" else "s" });
    try w.print("Hint: {s}\n", .{hint});
}

// --------------------------------------------------------------------- run

fn exitWrite(io: std.Io, out: []const u8) void {
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    fw.interface.writeAll(out) catch {};
    fw.interface.flush() catch {};
}

fn actionNames(e: *Eng) ![]const []const u8 {
    var out: std.ArrayList([]const u8) = .empty;
    const labels = try E.coverageActions(e.p, e.a);
    for (labels) |l| {
        const nm = E.stepName(e.p, l, e.a);
        const dup = for (out.items) |x| {
            if (std.mem.eql(u8, x, nm)) break true;
        } else false;
        if (!dup) try out.append(e.a, nm);
    }
    if (out.items.len == 0) if (e.root) |r| {
        const dup = for (out.items) |x| {
            if (std.mem.eql(u8, x, r.name)) break true;
        } else false;
        if (!dup) try out.append(e.a, r.name);
    };
    std.mem.sort([]const u8, out.items, {}, strLess);
    return out.items;
}

/// Checks the trace; prints the verdict to stdout and returns the exit code.
pub fn run(a: std.mem.Allocator, io: std.Io, p: *const E.Program, o: Options) !u8 {
    const nvars = p.m.variables.len;
    var e = Eng{
        .a = a,
        .io = io,
        .p = p,
        .o = o,
        .nvars = nvars,
        .names = p.intern.names.items,
        .root = E.coverageRoot(p),
        .action_infos = try E.extractActions(p, a),
        .model_ids = try collectModelNames(p, a),
        .trail = try a.alloc(u32, nvars + 1),
        .same = try a.alloc(bool, nvars),
        .seen_fields = try a.alloc(bool, nvars),
    };
    @memset(e.seen_fields, false);
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    var r = Report{ .e = &e, .w = w, .json = o.json, .n_obs = 0, .ignored = 0 };
    const code = runInner(&e, &r, w) catch |er| blk: {
        if (er == error.EvalFailed) {
            const msg = if (e.err_msg.len > 0) e.err_msg else "evaluation error";
            if (o.json) {
                try w.writeAll("{\"status\":\"error\",\"message\":");
                try rt.jsonStr(w, msg);
                try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            } else try w.print("Error: line {d}: {s}\n", .{ e.err_line, msg });
            break :blk @as(u8, 255);
        }
        return er;
    };
    exitWrite(io, out.written());
    return code;
}

fn stepObs(
    e: *Eng,
    r: *const Report,
    w: *std.Io.Writer,
    ob: *const Obs,
    k: usize,
    frontier: *std.ArrayList(u32),
    matched_line: *?usize,
    notes: *std.ArrayList([]const u8),
) !?u8 {
    const a = e.a;
    const o = e.o;
    if (((k & 63) == 0 or frontier.items.len > 1024) and rt.overMaxMem(o.max_mem_bytes, 0)) {
        const rss = rt.currentRssBytes();
        const lim = o.max_mem_bytes orelse 0;
        var mbuf: [32]u8 = undefined;
        const lim_str = rt.formatMemBytes(&mbuf, lim);
        if (o.json) {
            try r.head("incomplete");
            try w.print(",\"reason\":\"maxmem\",\"peakRssBytes\":{d},\"maxMemBytes\":{d}", .{ rss, lim });
            try r.tail(k, frontier.items.len);
            try w.print(",\"hint\":\"Memory limit ({s}) reached. Narrow candidates by logging more variables/actions, or raise -maxmem.\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ lim_str, rt.version, rt.schema });
        } else {
            var pbuf: [32]u8 = undefined;
            try w.print("Conformance check stopped early (-maxmem {s} reached, RSS {s}) at line {d}.\n", .{ lim_str, rt.formatMemBytes(&pbuf, rss), ob.line });
        }
        return 98;
    }
    for (ob.state) |sv| {
        if (sv.idx < e.seen_fields.len) e.seen_fields[sv.idx] = true;
    }
    if (ob.action) |an| {
        try e.seen_actions.put(a, an, {});
    }
    const from = frontier.items;
    const as_state = k == 0 and ob.action == null;
    const next = advance(e, from, ob, o.hidden, as_state) catch |er| {
        if (er == error.Limit) {
            try limitOut(r.*, k, ob, matched_line.*, from.len);
            return 22;
        }
        return er;
    };
    if (next.items.len == 0) {
        var hints: Hints = .empty;
        // would unlogged steps explain it?
        var kk = o.hidden + 1;
        while (kk <= o.hidden + 3) : (kk += 1) {
            const probe = advance(e, from, ob, kk, as_state) catch break;
            if (probe.items.len > 0) {
                try hints.append(a, try std.fmt.allocPrint(a, "The observation can be matched if {d} step{s} went unlogged before it. If the log does not record every step, rerun with -hidden {d}.", .{ kk - o.hidden, if (kk - o.hidden == 1) "" else "s", kk }));
                break;
            }
        }
        try reportMismatch(r.*, k, ob, from, matched_line.*, hints);
        return 20;
    }
    frontier.* = next;
    matched_line.* = ob.line;
    // invariants on the candidates
    if (e.p.invariants.len > 0) {
        var bad: usize = 0;
        var first_bad: u32 = NONE;
        var bad_name: []const u8 = "";
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        for (frontier.items) |n| {
            _ = arena.reset(.retain_capacity);
            var ic = E.Ctx{ .p = e.p, .a = arena.allocator(), .cur = e.nodes.items[n].vals, .next = &.{}, .level = @intCast(k + 1) };
            for (e.p.invariants, e.p.invariant_names) |inv, name| {
                const ok = ic.evalBool(inv, null) catch |er| {
                    e.err_msg = try a.dupe(u8, ic.err_msg);
                    e.err_line = ic.err_line;
                    return er;
                };
                if (!ok) {
                    bad += 1;
                    if (first_bad == NONE) {
                        first_bad = n;
                        bad_name = name;
                    }
                    break;
                }
            }
        }
        if (bad == frontier.items.len) {
            const msg = try std.fmt.allocPrint(a, "Invariant {s} is violated by the recorded behaviour at line {d}.", .{ bad_name, ob.line });
            if (o.json) {
                try r.head("invariant");
                try w.writeAll(",\"name\":");
                try rt.jsonStr(w, bad_name);
                try w.writeAll(",\"message\":");
                try rt.jsonStr(w, msg);
                try w.print(",\"line\":{d}", .{ob.line});
                try r.tail(k + 1, frontier.items.len);
                try w.print(",\"lastMatched\":{{\"index\":{d},\"line\":{d},\"candidates\":{d}}}", .{ k + 1, ob.line, frontier.items.len });
                try writeBehavior(e, w, first_bad, true);
                try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            } else {
                try w.print("Error: {s}\nThe trace is a behaviour of the spec, so the spec itself allows this state and model checking finds it too: fix the model (or the invariant) first.\n\nThe behaviour up to this point is:\n", .{msg});
                try writeBehavior(e, w, first_bad, false);
            }
            return 12;
        }
        if (bad > 0 and notes.items.len < 5) {
            try notes.append(a, try std.fmt.allocPrint(a, "Invariant {s} is violated in {d} of the {d} spec states consistent with the trace at line {d}. The trace does not say which state the system was in; model-check the spec.", .{ bad_name, bad, frontier.items.len, ob.line }));
        }
    }
    // action properties ([][A]_v / `.tlz` `always_step:` laws) on transitions
    if (!as_state) if (e.o.live) |lv| if (lv.acts.len > 0) {
        var bad: usize = 0;
        var first_bad: u32 = NONE;
        var bad_name: []const u8 = "";
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        for (frontier.items) |n| {
            const parent = e.nodes.items[n].parent;
            if (parent == NONE) continue;
            _ = arena.reset(.retain_capacity);
            const sa = arena.allocator();
            const cur_vals = e.nodes.items[parent].vals;
            const next_vals = e.nodes.items[n].vals;
            if (try failingActionProp(e.p, lv, sa, cur_vals, next_vals, @intCast(k + 1), &e.err_msg, &e.err_line, a)) |pname| {
                bad += 1;
                if (first_bad == NONE) {
                    first_bad = n;
                    bad_name = pname;
                }
            }
        }
        if (bad == frontier.items.len and first_bad != NONE) {
            const msg = try std.fmt.allocPrint(a, "Action property {s} is violated by the recorded transition at line {d}.", .{ bad_name, ob.line });
            if (o.json) {
                try r.head("action-property");
                try w.writeAll(",\"name\":");
                try rt.jsonStr(w, bad_name);
                try w.writeAll(",\"message\":");
                try rt.jsonStr(w, msg);
                try w.print(",\"line\":{d}", .{ob.line});
                try r.tail(k + 1, frontier.items.len);
                try w.print(",\"lastMatched\":{{\"index\":{d},\"line\":{d},\"candidates\":{d}}}", .{ k + 1, ob.line, frontier.items.len });
                try writeBehavior(e, w, first_bad, true);
                try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            } else {
                try w.print("Error: {s}\n\nThe behaviour up to this point is:\n", .{msg});
                try writeBehavior(e, w, first_bad, false);
            }
            return 13;
        }
        if (bad > 0 and notes.items.len < 5) {
            try notes.append(a, try std.fmt.allocPrint(a, "Action property {s} is violated in {d} of the {d} transitions consistent with the trace at line {d}.", .{ bad_name, bad, frontier.items.len, ob.line }));
        }
    };
    // step-bounded deadline laws (`within(k): P ~> Q` / `within(k): eventually Q`, #91)
    if (e.o.live) |lv| if (hasWithinProps(lv)) {
        var bad: usize = 0;
        var first_bad: u32 = NONE;
        var bad_name: []const u8 = "";
        var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer arena.deinit();
        for (frontier.items) |n| {
            _ = arena.reset(.retain_capacity);
            const sa = arena.allocator();
            if (try checkNodeWithin(e, lv, sa, n)) |pname| {
                bad += 1;
                if (first_bad == NONE) {
                    first_bad = n;
                    bad_name = pname;
                }
            }
        }
        if (bad == frontier.items.len and first_bad != NONE) {
            const msg = try std.fmt.allocPrint(a, "Step-bounded deadline law {s} is violated at line {d}.", .{ bad_name, ob.line });
            if (o.json) {
                try r.head("action-property");
                try w.writeAll(",\"name\":");
                try rt.jsonStr(w, bad_name);
                try w.writeAll(",\"message\":");
                try rt.jsonStr(w, msg);
                try w.print(",\"line\":{d}", .{ob.line});
                try r.tail(k + 1, frontier.items.len);
                try w.print(",\"lastMatched\":{{\"index\":{d},\"line\":{d},\"candidates\":{d}}}", .{ k + 1, ob.line, frontier.items.len });
                try writeBehavior(e, w, first_bad, true);
                try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            } else {
                try w.print("Error: {s}\n\nThe behaviour up to this point is:\n", .{msg});
                try writeBehavior(e, w, first_bad, false);
            }
            return 13;
        }
    };
    return null;
}

pub fn hasWithinProps(lv: *const L.Live) bool {
    for (lv.props) |pr| {
        if (pr.kind == .within_leadsto or pr.kind == .within_eventually) return true;
    }
    return false;
}

/// Evaluates `WithinMonitor` along the recorded behavior ending at `node` in `tlz conform`.
fn checkNodeWithin(e: *const Eng, lv: *const L.Live, sa: std.mem.Allocator, node: u32) !?[]const u8 {
    var path: std.ArrayList(u32) = .empty;
    var cur = node;
    while (cur != NONE) {
        try path.append(sa, cur);
        cur = e.nodes.items[cur].parent;
    }
    std.mem.reverse(u32, path.items);
    var mon = try WithinMonitor.init(sa, lv);
    var prev: ?[]const Value = null;
    for (path.items, 0..) |idx, step_i| {
        const vals = e.nodes.items[idx].vals;
        if (try mon.observe(e.p, lv, sa, prev, vals, @intCast(step_i + 1))) |bad_name| {
            return bad_name;
        }
        prev = vals;
    }
    return null;
}

/// Updates compiler-managed past-time monitor booleans (`__tlz_hist_*`) on `cur`
/// for live Gate-2 checking (`tlz mbt`), even when the real app diverged from `model.tlz`.
pub fn updatePastMonitors(
    p: *const E.Program,
    sm_opt: ?*const tlz_lower.SurfaceMap,
    sa: std.mem.Allocator,
    prev: ?[]const Value,
    cur: []Value,
    level: u32,
) !void {
    const sm = sm_opt orelse return;
    if (sm.hist_monitors.len == 0) return;
    for (sm.hist_monitors) |hm| {
        const vi = for (p.m.variables, 0..) |vn, idx| {
            if (std.mem.eql(u8, vn, hm.var_name)) break idx;
        } else continue;
        const p_def = p.m.findDef(hm.p_op) orelse continue;
        const q_def = if (hm.q_op) |qn| p.m.findDef(qn) else null;

        var ic_cur = E.Ctx{ .p = p, .a = sa, .cur = cur, .next = &.{}, .level = level };
        if (hm.dom_op) |dop| {
            const d_def = p.m.findDef(dop) orelse continue;
            const dom_v = ic_cur.eval(d_def.body, null) catch continue;
            if (dom_v != .set) continue;
            const keys = dom_v.set;
            const vals = try sa.alloc(Value, keys.len);
            const prev_fn = if (prev) |pv| (if (pv[vi] == .func) pv[vi].func else null) else null;
            for (keys, 0..) |kv, ki| {
                var f_cur = E.Frame{ .b = .{ .val = kv }, .next = null };
                const env_cur: E.Env = &f_cur;
                if (prev == null) {
                    const bval: bool = switch (hm.kind) {
                        .once, .historically => ic_cur.evalBool(p_def.body, env_cur) catch false,
                        .since => if (q_def) |qd| (ic_cur.evalBool(qd.body, env_cur) catch false) else false,
                        .prev => false,
                    };
                    vals[ki] = .{ .boolean = bval };
                } else {
                    const pv = prev.?;
                    const prev_m: bool = if (prev_fn) |pf| (if (ki < pf.vals.len and pf.vals[ki] == .boolean) pf.vals[ki].boolean else false) else false;
                    const bval: bool = switch (hm.kind) {
                        .once => prev_m or (ic_cur.evalBool(p_def.body, env_cur) catch false),
                        .historically => prev_m and (ic_cur.evalBool(p_def.body, env_cur) catch false),
                        .since => blk: {
                            const q_now = if (q_def) |qd| (ic_cur.evalBool(qd.body, env_cur) catch false) else false;
                            const p_now = ic_cur.evalBool(p_def.body, env_cur) catch false;
                            break :blk q_now or (p_now and prev_m);
                        },
                        .prev => blk: {
                            var ic_prev = E.Ctx{ .p = p, .a = sa, .cur = pv, .next = &.{}, .level = level };
                            var f_prev = E.Frame{ .b = .{ .val = kv }, .next = null };
                            break :blk ic_prev.evalBool(p_def.body, &f_prev) catch false;
                        },
                    };
                    vals[ki] = .{ .boolean = bval };
                }
            }
            const fn_ptr = try sa.create(V.Func);
            fn_ptr.* = .{ .keys = keys, .vals = vals };
            cur[vi] = .{ .func = fn_ptr };
            continue;
        }
        if (prev == null) {
            const val: bool = switch (hm.kind) {
                .once, .historically => ic_cur.evalBool(p_def.body, null) catch false,
                .since => if (q_def) |qd| (ic_cur.evalBool(qd.body, null) catch false) else false,
                .prev => false,
            };
            cur[vi] = .{ .boolean = val };
        } else {
            const pv = prev.?;
            const prev_m = if (pv[vi] == .boolean) pv[vi].boolean else false;
            const val: bool = switch (hm.kind) {
                .once => prev_m or (ic_cur.evalBool(p_def.body, null) catch false),
                .historically => prev_m and (ic_cur.evalBool(p_def.body, null) catch false),
                .since => blk: {
                    const q_now = if (q_def) |qd| (ic_cur.evalBool(qd.body, null) catch false) else false;
                    const p_now = ic_cur.evalBool(p_def.body, null) catch false;
                    break :blk q_now or (p_now and prev_m);
                },
                .prev => blk: {
                    var ic_prev = E.Ctx{ .p = p, .a = sa, .cur = pv, .next = &.{}, .level = level };
                    break :blk ic_prev.evalBool(p_def.body, null) catch false;
                },
            };
            cur[vi] = .{ .boolean = val };
        }
    }
}

/// Live step-bounded deadline monitor (`within(k): P ~> Q` and `within(k): eventually Q`)
/// for `tlz conform` and `tlz mbt` (#91). Counts non-stuttering state transitions.
pub const WithinMonitor = struct {
    timers: []?u32 = &.{},

    pub fn init(a: std.mem.Allocator, lv: *const L.Live) !WithinMonitor {
        var cnt: usize = 0;
        for (lv.props) |pr| {
            if (pr.kind == .within_leadsto or pr.kind == .within_eventually) cnt += 1;
        }
        if (cnt == 0) return .{};
        const ts = try a.alloc(?u32, cnt);
        @memset(ts, null);
        return .{ .timers = ts };
    }

    pub fn reset(m: *WithinMonitor) void {
        @memset(m.timers, null);
    }

    pub fn observe(
        m: *WithinMonitor,
        p: *const E.Program,
        lv: *const L.Live,
        sa: std.mem.Allocator,
        prev: ?[]const Value,
        cur: []const Value,
        level: u32,
    ) !?[]const u8 {
        if (m.timers.len == 0) return null;
        var non_stutter = false;
        if (prev) |pv| {
            for (pv, cur) |a_v, b_v| {
                if (!V.eql(a_v, b_v)) {
                    non_stutter = true;
                    break;
                }
            }
        }
        var ic = E.Ctx{ .p = p, .a = sa, .cur = cur, .next = &.{}, .level = level };
        var slot: usize = 0;
        for (lv.props) |pr| {
            if (pr.kind != .within_leadsto and pr.kind != .within_eventually) continue;
            defer slot += 1;
            const q_pred = lv.preds[pr.q];
            const q_ok = ic.evalBool(q_pred.node, q_pred.env) catch false;
            if (prev == null) {
                if (pr.kind == .within_eventually) {
                    if (!q_ok) {
                        if (pr.bound == 0) return pr.name;
                        m.timers[slot] = 0;
                    }
                } else {
                    const p_pred = lv.preds[pr.p];
                    const p_ok = ic.evalBool(p_pred.node, p_pred.env) catch false;
                    if (p_ok and !q_ok) {
                        if (pr.bound == 0) return pr.name;
                        m.timers[slot] = 0;
                    }
                }
                continue;
            }
            if (!non_stutter) continue;
            if (m.timers[slot]) |t| {
                if (q_ok) {
                    m.timers[slot] = null;
                } else {
                    const next_t = t + 1;
                    if (next_t >= pr.bound) return pr.name;
                    m.timers[slot] = next_t;
                }
            }
            if (m.timers[slot] == null and pr.kind == .within_leadsto) {
                const p_pred = lv.preds[pr.p];
                const p_ok = ic.evalBool(p_pred.node, p_pred.env) catch false;
                if (p_ok and !q_ok) {
                    if (pr.bound == 0) return pr.name;
                    m.timers[slot] = 0;
                }
            }
        }
        return null;
    }
};

/// Checks all `[][A]_v` / `.tlz` `always_step:` action properties on a single transition `(cur, next)`.
/// Returns the first violated property's name, or `null` if all hold.
pub fn failingActionProp(
    p: *const E.Program,
    lv: *const L.Live,
    sa: std.mem.Allocator,
    cur_vals: []const Value,
    next_vals: []const Value,
    level: u32,
    err_msg_out: *[]const u8,
    err_line_out: *u32,
    err_alloc: std.mem.Allocator,
) !?[]const u8 {
    if (lv.acts.len == 0) return null;
    const next_opt = try sa.alloc(?Value, next_vals.len);
    for (next_vals, next_opt) |v, *dst| dst.* = v;
    var ac = E.Ctx{ .p = p, .a = sa, .cur = cur_vals, .next = next_opt, .level = level };
    for (lv.acts, 0..) |ap, k_idx| {
        if (ap.all_vars) {
            var same_state = true;
            for (cur_vals, next_vals) |cv, nv| {
                if (!V.eql(cv, nv)) {
                    same_state = false;
                    break;
                }
            }
            if (same_state) continue;
        } else {
            const unchanged = ac.subUnchanged(ap.sub, ap.env) catch |er| {
                if (er == error.EvalFailed) {
                    err_msg_out.* = err_alloc.dupe(u8, ac.err_msg) catch "";
                    err_line_out.* = ac.err_line;
                }
                return er;
            };
            if (unchanged) continue;
        }
        const ok = ac.evalBool(ap.a, ap.env) catch |er| {
            if (er == error.EvalFailed) {
                err_msg_out.* = err_alloc.dupe(u8, ac.err_msg) catch "";
                err_line_out.* = ac.err_line;
            }
            return er;
        };
        if (!ok) {
            const pname = for (lv.props) |pr| {
                if (pr.kind == .action_box and pr.act == k_idx) break pr.name;
            } else "action_property";
            return pname;
        }
    }
    return null;
}

const CovSummary = struct {
    actions_covered: usize = 0,
    actions_total: usize = 0,
    missing_actions: []const []const u8 = &.{},
    fields_covered: usize = 0,
    fields_total: usize = 0,
    missing_fields: []const []const u8 = &.{},
    witnesses_reached: usize = 0,
    witnesses_total: usize = 0,
    missing_witnesses: []const []const u8 = &.{},
};

fn computeCoverageSummary(e: *Eng, actions: []const []const u8, last_node: u32) !CovSummary {
    const a = e.a;
    // Walk the matched behavior from `last_node` back to root to record all executed
    // actions (including hidden/unlabelled steps) and collect all states for witness checks.
    var chain: std.ArrayList(u32) = .empty;
    var cur = last_node;
    while (cur != NONE) {
        try chain.append(a, cur);
        const nd = e.nodes.items[cur];
        if (nd.label != E.init_label) {
            const nm = e.root_label(nd.label);
            if (nm.len > 0) try e.seen_actions.put(a, nm, {});
        }
        cur = nd.parent;
    }

    // 1. Actions coverage
    var exp_actions: std.ArrayList([]const u8) = .empty;
    if (e.o.surface) |sm| {
        for (sm.action_names) |an| try exp_actions.append(a, an);
        for (sm.fault_names) |fnm| try exp_actions.append(a, fnm);
    }
    if (exp_actions.items.len == 0) {
        for (actions) |an| try exp_actions.append(a, an);
    }
    var miss_actions: std.ArrayList([]const u8) = .empty;
    var act_cov: usize = 0;
    for (exp_actions.items) |an| {
        if (e.seen_actions.contains(an)) {
            act_cov += 1;
        } else {
            try miss_actions.append(a, an);
        }
    }

    // 2. Fields coverage (observables if LAWS/model split exists, else all variables)
    var exp_fields: std.ArrayList([]const u8) = .empty;
    if (e.o.surface) |sm| {
        var has_obs = false;
        for (sm.vars) |sv| if (sv.kind == .observable) {
            has_obs = true;
            break;
        };
        for (sm.vars) |sv| {
            if (!has_obs or sv.kind == .observable) try exp_fields.append(a, sv.name);
        }
    }
    if (exp_fields.items.len == 0) {
        for (e.p.m.variables) |vn| try exp_fields.append(a, vn);
    }
    var miss_fields: std.ArrayList([]const u8) = .empty;
    var fld_cov: usize = 0;
    for (exp_fields.items) |fnm| {
        const vi = for (e.p.m.variables, 0..) |vn, idx| {
            if (std.mem.eql(u8, vn, fnm)) break idx;
        } else continue;
        if (vi < e.seen_fields.len and e.seen_fields[vi]) {
            fld_cov += 1;
        } else {
            try miss_fields.append(a, fnm);
        }
    }

    // 3. Witness reachability over matched behavior states
    var miss_witnesses: std.ArrayList([]const u8) = .empty;
    var wit_cov: usize = 0;
    var wit_total: usize = 0;
    if (e.o.surface) |sm| {
        wit_total = sm.witness_names.len;
        if (wit_total > 0) {
            var w_arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer w_arena.deinit();
            for (sm.witness_names) |wn| {
                const def_name = try std.fmt.allocPrint(a, "Witness_{s}", .{wn});
                const def = e.p.m.findDef(def_name);
                var reached = false;
                if (def) |d| {
                    var idx = chain.items.len;
                    while (idx > 0) {
                        idx -= 1;
                        _ = w_arena.reset(.retain_capacity);
                        var ic = E.Ctx{
                            .p = e.p,
                            .a = w_arena.allocator(),
                            .cur = e.nodes.items[chain.items[idx]].vals,
                            .next = &.{},
                            .level = @intCast(chain.items.len - idx),
                        };
                        if (ic.evalBool(d.body, null) catch false) {
                            reached = true;
                            break;
                        }
                    }
                }
                if (reached) {
                    wit_cov += 1;
                } else {
                    try miss_witnesses.append(a, wn);
                }
            }
        }
    }

    return .{
        .actions_covered = act_cov,
        .actions_total = exp_actions.items.len,
        .missing_actions = miss_actions.items,
        .fields_covered = fld_cov,
        .fields_total = exp_fields.items.len,
        .missing_fields = miss_fields.items,
        .witnesses_reached = wit_cov,
        .witnesses_total = wit_total,
        .missing_witnesses = miss_witnesses.items,
    };
}

fn writeStrListJson(w: *std.Io.Writer, items: []const []const u8) !void {
    try w.writeByte('[');
    for (items, 0..) |s, i| {
        if (i > 0) try w.writeByte(',');
        try rt.jsonStr(w, s);
    }
    try w.writeByte(']');
}

fn writeCovSummaryJson(w: *std.Io.Writer, cs: CovSummary) !void {
    try w.print(",\"coverage\":{{\"actionsCovered\":{d},\"actionsTotal\":{d},\"missingActions\":", .{ cs.actions_covered, cs.actions_total });
    try writeStrListJson(w, cs.missing_actions);
    try w.print(",\"fieldsCovered\":{d},\"fieldsTotal\":{d},\"missingFields\":", .{ cs.fields_covered, cs.fields_total });
    try writeStrListJson(w, cs.missing_fields);
    try w.print(",\"witnessesReached\":{d},\"witnessesTotal\":{d},\"missingWitnesses\":", .{ cs.witnesses_reached, cs.witnesses_total });
    try writeStrListJson(w, cs.missing_witnesses);
    try w.writeByte('}');
}

fn writeConforms(
    e: *Eng,
    r: *const Report,
    w: *std.Io.Writer,
    n_obs: usize,
    ignored: usize,
    frontier: []const u32,
    notes: []const []const u8,
    actions: []const []const u8,
) !u8 {
    const o = e.o;
    const cands = frontier.len;
    const cs = try computeCoverageSummary(e, actions, frontier[0]);
    const miss_act = o.require_all_actions and cs.missing_actions.len > 0;
    const miss_fld = o.require_all_fields and cs.missing_fields.len > 0;
    const miss_wit = o.require_witnesses and cs.missing_witnesses.len > 0;
    const gate_failed = miss_act or miss_fld or miss_wit;

    if (gate_failed) {
        var mbuf: std.Io.Writer.Allocating = .init(e.a);
        const mw = &mbuf.writer;
        try mw.writeAll("trace conforms, but coverage gate failed:");
        var parts: usize = 0;
        if (miss_act) {
            try mw.print("{s} {d}/{d} actions covered", .{ if (parts > 0) ";" else "", cs.actions_covered, cs.actions_total });
            parts += 1;
        }
        if (miss_fld) {
            try mw.print("{s} {d}/{d} fields covered", .{ if (parts > 0) ";" else "", cs.fields_covered, cs.fields_total });
            parts += 1;
        }
        if (miss_wit) {
            try mw.print("{s} {d}/{d} witnesses reached", .{ if (parts > 0) ";" else "", cs.witnesses_reached, cs.witnesses_total });
        }
        const msg = mbuf.written();
        if (o.json) {
            try r.head("audit-failed");
            try w.writeAll(",\"message\":");
            try rt.jsonStr(w, msg);
            try r.tail(n_obs, cands);
            try writeCovSummaryJson(w, cs);
            if (o.behavior) try writeBehavior(e, w, frontier[0], true);
            try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            return 15;
        }
        try w.print("Error: {s}\n", .{msg});
        if (miss_act) {
            try w.writeAll("  missing actions:");
            for (cs.missing_actions) |x| try w.print(" {s}", .{x});
            try w.writeByte('\n');
        }
        if (miss_fld) {
            try w.writeAll("  missing fields:");
            for (cs.missing_fields) |x| try w.print(" {s}", .{x});
            try w.writeByte('\n');
        }
        if (miss_wit) {
            try w.writeAll("  unreached witnesses:");
            for (cs.missing_witnesses) |x| try w.print(" {s}", .{x});
            try w.writeByte('\n');
        }
        return 15;
    }

    if (o.json) {
        try r.head("conforms");
        try r.tail(n_obs, cands);
        try writeCovSummaryJson(w, cs);
        if (notes.len > 0) {
            try w.writeAll(",\"notes\":[");
            for (notes, 0..) |n, i| {
                if (i > 0) try w.writeByte(',');
                try rt.jsonStr(w, n);
            }
            try w.writeByte(']');
        }
        if (o.behavior) try writeBehavior(e, w, frontier[0], true);
        try w.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
        return 0;
    }
    try w.print("Trace conforms: {d} observation{s} matched; the recorded run is a behaviour of {s}.\n", .{ n_obs, if (n_obs == 1) "" else "s", e.p.m.name });
    if (cands > 1) try w.print("{d} spec states are consistent with the whole trace.\n", .{cands});
    if (ignored > 0) try w.print("({d} trace entr{s} without an \"action\" or \"state\" key ignored.)\n", .{ ignored, if (ignored == 1) "y" else "ies" });
    for (notes) |n| try w.print("Note: {s}\n", .{n});
    if (o.behavior) {
        try w.writeAll("\nOne behaviour of the spec that matches the trace:\n");
        try writeBehavior(e, w, frontier[0], false);
    }
    return 0;
}

fn runStreamStdin(e: *Eng, r: *Report, w: *std.Io.Writer, actions: []const []const u8) !u8 {
    const a = e.a;
    const inbuf = try a.alloc(u8, 1 << 20);
    var in = std.Io.File.stdin().reader(e.io, inbuf);
    var frontier: std.ArrayList(u32) = .empty;
    var notes: std.ArrayList([]const u8) = .empty;
    var matched_line: ?usize = null;
    var ln: usize = 0;
    var k: usize = 0;
    var entries: usize = 0;
    while (true) {
        const raw = in.interface.takeDelimiter('\n') catch |er| {
            const msg = if (er == error.StreamTooLong)
                "trace line exceeds 1 MiB limit"
            else
                try std.fmt.allocPrint(a, "cannot read stdin ({s})", .{@errorName(er)});
            try traceErrorOut(r.*, .{ .line = ln + 1, .msg = msg }, r.ignored);
            return 21;
        } orelse break;
        ln += 1;
        const t = std.mem.trim(u8, raw, " \t\r");
        if (t.len == 0) continue;
        // If stdin starts with a JSON array, read the remainder and check via loadTrace.
        if (entries == 0 and t[0] == '[') {
            var rest: std.ArrayList(u8) = .empty;
            try rest.appendSlice(a, t);
            try rest.append(a, '\n');
            while (in.interface.takeDelimiter('\n') catch null) |more| {
                try rest.appendSlice(a, more);
                try rest.append(a, '\n');
            }
            return runFromSource(e, r, w, rest.items, actions);
        }
        const line_copy = try a.dupe(u8, t);
        const parsed = std.json.parseFromSliceLeaky(J, a, line_copy, .{}) catch |er| {
            const msg = std.fmt.allocPrint(a, "not valid JSON: {s}", .{jsonErrText(er)}) catch "not valid JSON";
            try traceErrorOut(r.*, .{ .line = ln, .msg = msg }, r.ignored);
            return 21;
        };
        entries += 1;
        switch (parseEntry(e, ln, parsed, actions)) {
            .ignored => r.ignored += 1,
            .err => |te| {
                try traceErrorOut(r.*, te, r.ignored);
                return 21;
            },
            .obs => |ob| {
                r.n_obs = k + 1;
                if (k == 0) frontier = try initNodes(e, ob.line);
                if (try stepObs(e, r, w, &ob, k, &frontier, &matched_line, &notes)) |rc| return rc;
                k += 1;
            },
        }
    }
    if (k == 0) {
        if (entries == 0) {
            try traceErrorOut(r.*, .{ .line = null, .msg = "the trace is empty" }, 0);
        } else {
            const msg = std.fmt.allocPrint(a, "the trace has no observations: none of its {d} entries has an \"action\" or a \"state\" key", .{entries}) catch "the trace has no observations";
            try traceErrorOut(r.*, .{ .line = null, .msg = msg }, entries);
        }
        return 21;
    }
    return writeConforms(e, r, w, k, r.ignored, frontier.items, notes.items, actions);
}

fn runFromSource(e: *Eng, r: *Report, w: *std.Io.Writer, src: []const u8, actions: []const []const u8) !u8 {
    const loaded = loadTrace(e, src, actions);
    r.ignored = loaded.ignored;
    if (loaded.err) |te| {
        try traceErrorOut(r.*, te, loaded.ignored);
        return 21;
    }
    const obs = loaded.obs;
    r.n_obs = obs.len;

    var frontier = try initNodes(e, obs[0].line);
    var notes: std.ArrayList([]const u8) = .empty;
    var matched_line: ?usize = null;
    for (obs, 0..) |*ob, k| {
        if (try stepObs(e, r, w, ob, k, &frontier, &matched_line, &notes)) |rc| return rc;
    }
    return writeConforms(e, r, w, obs.len, loaded.ignored, frontier.items, notes.items, actions);
}

fn runInner(e: *Eng, r: *Report, w: *std.Io.Writer) !u8 {
    const a = e.a;
    const o = e.o;
    const actions = try actionNames(e);
    if (std.mem.eql(u8, o.trace, "-")) return runStreamStdin(e, r, w, actions);
    const src = std.Io.Dir.cwd().readFileAlloc(e.io, o.trace, a, .limited(1 << 30)) catch |er| {
        const te = TraceError{ .line = null, .msg = try std.fmt.allocPrint(a, "cannot read the trace file {s} ({s})", .{ o.trace, @errorName(er) }) };
        try traceErrorOut(r.*, te, 0);
        return 21;
    };
    return runFromSource(e, r, w, src, actions);
}
