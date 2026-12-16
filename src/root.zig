//! tlz: embeddable TLA+ explicit-state model checker library.
//!
//! All state lives inside `Spec` / `eval.Program` (no process-global mutable
//! state), so multiple specifications can be parsed, checked, simulated, or
//! evaluated concurrently in the same process.

const std = @import("std");

pub const ast = @import("ast.zig");
pub const lexer = @import("lexer.zig");
pub const parser = @import("parser.zig");
pub const cfg = @import("cfg.zig");
pub const modules = @import("modules.zig");
pub const value = @import("value.zig");
pub const eval = @import("eval.zig");
pub const check = @import("check.zig");
pub const compile = @import("compile.zig");
pub const liveness = @import("liveness.zig");
pub const sim = @import("sim.zig");
pub const conform = @import("conform.zig");
pub const symmetry = @import("symmetry.zig");
pub const graph = @import("graph.zig");
pub const rt = @import("rt.zig");
pub const format = @import("format.zig");
pub const prep = @import("prep.zig");
pub const cache = @import("cache.zig");
pub const stdlib = @import("stdlib.zig");
pub const hint = @import("hint.zig");
pub const evalcmd = @import("evalcmd.zig");
pub const mcp = @import("mcp.zig");

pub const version = rt.version;
pub const schema = rt.schema;

pub const LoadOpts = struct {
    workers: usize = 1,
    no_deadlock: bool = false,
    simulate: bool = false,
    seed: ?u64 = null,
};

pub const CheckOpts = struct {
    workers: usize = 1,
    coverage: bool = false,
    budget: ?f64 = null,
    max_states: ?u64 = null,
    max_depth: ?u64 = null,
    deadline_ns: ?i96 = null,
    progress: ?check.Progress = null,
};

pub const SimOpts = struct {
    traces: u64 = 1000,
    max_depth: u64 = 100,
    seed: ?u64 = null,
    workers: usize = 1,
    deadline_ns: ?i96 = null,
    progress: ?check.Progress = null,
};

pub const LoadError = error{
    SetupFailed,
    AssumptionFailed,
    OutOfMemory,
};

/// A prepared TLA+ specification ready to model-check, simulate, or compile.
/// Owns all AST, constant, and runtime memory; call `deinit()` when done.
pub const Spec = struct {
    arena: std.heap.ArenaAllocator,
    prepared: *prep.Prep,

    /// Loads and prepares a TLA+ specification and its cfg from in-memory buffers.
    pub fn loadSource(
        backing: std.mem.Allocator,
        io: std.Io,
        tla_src: []const u8,
        cfg_src: []const u8,
        opts: LoadOpts,
    ) LoadError!Spec {
        var arena = std.heap.ArenaAllocator.init(backing);
        errdefer arena.deinit();
        const a = arena.allocator();
        const pr = try a.create(prep.Prep);
        const rep = format.Rep{ .a = a, .io = io, .json = false };
        const code = prep.prepareBuffers(a, io, .{
            .workers = opts.workers,
            .no_deadlock = opts.no_deadlock,
            .simulate = opts.simulate,
            .seed = opts.seed,
        }, rep, "<memory>.tla", "<memory>.cfg", tla_src, cfg_src, pr) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.SetupFailed,
        };
        if (code == 10) return error.AssumptionFailed;
        if (code != 0) return error.SetupFailed;
        return .{ .arena = arena, .prepared = pr };
    }

    /// Loads and prepares a TLA+ specification and its cfg from files on disk.
    pub fn loadFile(
        backing: std.mem.Allocator,
        io: std.Io,
        tla_path: []const u8,
        cfg_path: ?[]const u8,
        opts: LoadOpts,
    ) LoadError!Spec {
        var arena = std.heap.ArenaAllocator.init(backing);
        errdefer arena.deinit();
        const a = arena.allocator();
        const pr = try a.create(prep.Prep);
        const rep = format.Rep{ .a = a, .io = io, .json = false };
        const code = prep.prepare(a, io, .{
            .spec = tla_path,
            .cfg_path = cfg_path,
            .workers = opts.workers,
            .no_deadlock = opts.no_deadlock,
            .simulate = opts.simulate,
            .seed = opts.seed,
        }, rep, pr) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            else => return error.SetupFailed,
        };
        if (code == 10) return error.AssumptionFailed;
        if (code != 0) return error.SetupFailed;
        return .{ .arena = arena, .prepared = pr };
    }

    pub fn deinit(s: *Spec) void {
        s.prepared.deinit();
        s.arena.deinit();
    }

    pub fn program(s: *Spec) *eval.Program {
        return &s.prepared.p;
    }

    /// Runs explicit-state BFS model checking in the interpreter.
    pub fn runCheck(s: *Spec, io: std.Io, opts: CheckOpts) !check.Result {
        const pr = s.prepared;
        return check.run(&pr.p, .{
            .threads = opts.workers,
            .check_deadlock = pr.check_deadlock,
            .io = io,
            .budget_s = opts.budget,
            .live = if (pr.prop_nodes.len > 0) &pr.live else null,
            .coverage = opts.coverage,
            .max_states = opts.max_states,
            .max_depth = opts.max_depth,
            .deadline_ns = opts.deadline_ns,
            .progress = opts.progress,
        });
    }

    /// Runs random-behaviour simulation.
    pub fn runSimulate(s: *Spec, io: std.Io, opts: SimOpts) !sim.Result {
        const pr = s.prepared;
        const seed = opts.seed orelse blk: {
            var b: [8]u8 = undefined;
            io.random(&b);
            break :blk std.mem.readInt(u64, &b, .little) >> 11;
        };
        return sim.run(&pr.p, .{
            .num = opts.traces,
            .depth = opts.max_depth,
            .seed = seed,
            .check_deadlock = pr.check_deadlock,
            .io = io,
            .deadline_ns = opts.deadline_ns,
            .workers = opts.workers,
            .progress = opts.progress,
        }, s.arena.allocator());
    }

    /// Emits native Zig model-checker source and serialized constants blob, or
    /// null if the spec uses features not yet supported by the compiler.
    pub fn emitZig(s: *Spec, a: std.mem.Allocator, why: *[]const u8) ?cache.Emitted {
        return prep.emitZig(a, s.prepared, why);
    }

    /// Evaluates a zero-arity constant definition by name.
    pub fn evalDef(s: *Spec, a: std.mem.Allocator, name: []const u8) !value.Value {
        const p = &s.prepared.p;
        const d = p.m.findDef(name) orelse return error.DefinitionNotFound;
        var c = eval.Ctx{ .p = p, .a = a, .next = &.{} };
        return c.eval(d.body, null);
    }
};

// Pull in unit tests across all modules when running `zig build test`.
comptime {
    _ = graph;
    _ = hint;
    _ = symmetry;
    _ = lexer;
    _ = parser;
    _ = cfg;
    _ = value;
    _ = eval;
    _ = check;
    _ = compile;
    _ = liveness;
    _ = conform;
    _ = evalcmd;
    _ = mcp;
    _ = format;
    _ = cache;
    _ = prep;
}

test "Spec.loadSource + runCheck basic invariant pass and violation" {
    const io = std.testing.io;
    const ok_tla =
        \\---- MODULE Counter ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Init == x = 0
        \\Next == x' = IF x < 4 THEN x + 1 ELSE 0
        \\Inv == x <= 4
        \\====
    ;
    const ok_cfg =
        \\INIT Init
        \\NEXT Next
        \\INVARIANT Inv
    ;
    var sp = try Spec.loadSource(std.testing.allocator, io, ok_tla, ok_cfg, .{});
    defer sp.deinit();
    const res = try sp.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, res.outcome);
    try std.testing.expectEqual(@as(u64, 5), res.distinct);

    const bad_cfg =
        \\INIT Init
        \\NEXT Next
        \\INVARIANT Bad
    ;
    const bad_tla =
        \\---- MODULE BadCounter ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Init == x = 0
        \\Next == x' = x + 1
        \\Bad == x < 3
        \\====
    ;
    var bad = try Spec.loadSource(std.testing.allocator, io, bad_tla, bad_cfg, .{});
    defer bad.deinit();
    const bres = try bad.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.invariant, bres.outcome);
    try std.testing.expectEqualStrings("Bad", bres.bad_invariant);
    try std.testing.expectEqual(@as(usize, 4), bres.trace.?.len);
}

test "concurrent multi-spec checks have zero global state interference" {
    const io = std.testing.io;
    const Worker = struct {
        fn run(io_in: std.Io, limit: u64, ok_out: *bool) void {
            var buf: [512]u8 = undefined;
            const tla = std.fmt.bufPrint(&buf,
                \\---- MODULE M{d} ----
                \\EXTENDS Integers, TLC
                \\VARIABLE x
                \\Init == x = 0 /\ TLCSet(1, {d})
                \\Next == x' = IF x < {d} THEN x + 1 ELSE 0
                \\Inv == TLCGet(1) = {d} /\ x <= {d}
                \\====
            , .{ limit, limit, limit, limit, limit }) catch return;
            const c = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
            var sp = Spec.loadSource(std.heap.smp_allocator, io_in, tla, c, .{}) catch return;
            defer sp.deinit();
            const res = sp.runCheck(io_in, .{ .workers = 1 }) catch return;
            ok_out.* = (res.outcome == .ok and res.distinct == limit + 1);
        }
    };
    var oks: [4]bool = @splat(false);
    var threads: [4]std.Thread = undefined;
    for (&threads, 0..) |*t, i| {
        t.* = try std.Thread.spawn(.{}, Worker.run, .{ io, @as(u64, 10 + i * 5), &oks[i] });
    }
    for (threads) |t| t.join();
    for (oks) |o| try std.testing.expect(o);
}

test "eval: checked arithmetic, multi-def LET, recursive function domain check, stdlib" {
    const io = std.testing.io;
    const tla =
        \\---- MODULE EvalSuite ----
        \\EXTENDS Integers, Sequences, FiniteSets, Bags, Bitwise
        \\VARIABLE x
        \\MultiLet == LET a == 10 b == a + 5 c == b * 2 IN c
        \\RecFn == LET f[n \in 1..3] == IF n = 1 THEN 1 ELSE n * f[n - 1] IN f[3]
        \\BagOk == BagCardinality(SetToBag({1, 2}) (+) SetToBag({2})) = 3
        \\BitOk == (12 & 10) = 8 /\ (12 ^^ 10) = 6
        \\FinOk == IsFiniteSet({1, 2}) /\ ~IsFiniteSet(Nat)
        \\Init == x = 0
        \\Next == x' = x
        \\====
    ;
    var sp = try Spec.loadSource(std.testing.allocator, io, tla, "INIT Init\nNEXT Next\n", .{});
    defer sp.deinit();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try std.testing.expectEqual(@as(i64, 30), (try sp.evalDef(a, "MultiLet")).int);
    try std.testing.expectEqual(@as(i64, 6), (try sp.evalDef(a, "RecFn")).int);
    try std.testing.expect((try sp.evalDef(a, "BagOk")).boolean);
    try std.testing.expect((try sp.evalDef(a, "BitOk")).boolean);
    try std.testing.expect((try sp.evalDef(a, "FinOk")).boolean);

    // Division by zero & negative modulus must fail cleanly (EvalFailed)
    const err_tla =
        \\---- MODULE ArithErr ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Div0 == 1 \div 0
        \\ModNeg == 5 % -2
        \\RecOob == LET f[n \in 1..2] == f[0] IN f[1]
        \\Init == x = 0
        \\Next == x' = x
        \\====
    ;
    var esp = try Spec.loadSource(std.testing.allocator, io, err_tla, "INIT Init\nNEXT Next\n", .{});
    defer esp.deinit();
    try std.testing.expectError(error.EvalFailed, esp.evalDef(a, "Div0"));
    try std.testing.expectError(error.EvalFailed, esp.evalDef(a, "ModNeg"));
    try std.testing.expectError(error.EvalFailed, esp.evalDef(a, "RecOob"));
}

test "liveness, symmetry+view, simulation, and Zig code emission" {
    const io = std.testing.io;
    // Liveness: WF ensures x eventually reaches 2; without WF it fails
    const live_tla =
        \\---- MODULE Live ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Init == x = 0
        \\Next == x < 2 /\ x' = x + 1
        \\SpecFair == Init /\ [][Next]_x /\ WF_x(Next)
        \\SpecNoFair == Init /\ [][Next]_x
        \\Goal == <>(x = 2)
        \\====
    ;
    {
        var sp = try Spec.loadSource(std.testing.allocator, io, live_tla, "SPECIFICATION SpecFair\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n", .{});
        defer sp.deinit();
        const res = try sp.runCheck(io, .{ .workers = 1 });
        try std.testing.expectEqual(check.Outcome.ok, res.outcome);
    }
    {
        var sp = try Spec.loadSource(std.testing.allocator, io, live_tla, "SPECIFICATION SpecNoFair\nPROPERTY Goal\nCHECK_DEADLOCK FALSE\n", .{});
        defer sp.deinit();
        const res = try sp.runCheck(io, .{ .workers = 1 });
        try std.testing.expectEqual(check.Outcome.property, res.outcome);
    }

    // Symmetry + VIEW + emitZig + simulation
    const sym_tla =
        \\---- MODULE SymView ----
        \\EXTENDS Integers, TLC
        \\CONSTANT Nodes
        \\VARIABLES a, b
        \\Perms == Permutations(Nodes)
        \\V == a
        \\Init == a \in Nodes /\ b \in 0..1
        \\Next == a' \in Nodes /\ b' = 1 - b
        \\Inv == a \in Nodes /\ a /= "n1"
        \\====
    ;
    var sp = try Spec.loadSource(
        std.testing.allocator,
        io,
        sym_tla,
        "CONSTANTS Nodes = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Perms\nVIEW V\n",
        .{},
    );
    defer sp.deinit();
    const r1 = try sp.runCheck(io, .{ .workers = 1 });
    const r4 = try sp.runCheck(io, .{ .workers = 4 });
    try std.testing.expectEqual(check.Outcome.ok, r1.outcome);
    try std.testing.expectEqual(@as(u64, 1), r1.distinct);
    try std.testing.expectEqual(r1.distinct, r4.distinct);

    const sres = try sp.runSimulate(io, .{ .traces = 20, .max_depth = 5, .seed = 7 });
    try std.testing.expectEqual(sim.Outcome.ok, sres.outcome);

    var why: []const u8 = "";
    const em = sp.emitZig(sp.arena.allocator(), &why);
    try std.testing.expect(em != null);
    try std.testing.expect(em.?.code.len > 100);
}
