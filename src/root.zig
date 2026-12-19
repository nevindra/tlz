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
pub const guard_vm = @import("guard_vm.zig");
pub const vm = @import("vm.zig");
pub const check = @import("check.zig");
pub const compile = @import("compile.zig");
pub const liveness = @import("liveness.zig");
pub const sim = @import("sim.zig");
pub const conform = @import("conform.zig");
pub const symmetry = @import("symmetry.zig");
pub const reduce = @import("reduce.zig");
pub const graph = @import("graph.zig");
pub const rt = @import("rt.zig");
pub const format = @import("format.zig");
pub const prep = @import("prep.zig");
pub const cache = @import("cache.zig");
pub const stdlib = @import("stdlib.zig");
pub const hint = @import("hint.zig");
pub const evalcmd = @import("evalcmd.zig");
pub const mcp = @import("mcp.zig");
pub const daemon = @import("daemon.zig");
pub const guide = @import("guide.zig");
pub const tlz_parse = @import("tlz_parse.zig");
pub const tlz_type = @import("tlz_type.zig");
pub const tlz_lower = @import("tlz_lower.zig");
pub const lock = @import("lock.zig");
pub const audit = @import("audit.zig");
pub const mbt = @import("mbt.zig");
pub const shrink = @import("shrink.zig");
pub const testgen = @import("testgen.zig");
pub const diff = @import("diff.zig");
pub const toml = @import("toml.zig");
pub const agent_json = @import("agent_json.zig");
pub const propose = @import("propose.zig");
pub const summary_md = @import("summary_md.zig");
pub const codegen = @import("codegen.zig");

pub const version = rt.version;
pub const schema = rt.schema;

pub const LoadOpts = struct {
    workers: usize = 1,
    no_deadlock: bool = false,
    simulate: bool = false,
    seed: ?u64 = null,
    auto_symmetry: bool = false,
    auto_canonicalize: bool = false,
    por: bool = false,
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
            .auto_symmetry = opts.auto_symmetry,
            .auto_canonicalize = opts.auto_canonicalize,
            .por = opts.por,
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
            .auto_symmetry = opts.auto_symmetry,
            .auto_canonicalize = opts.auto_canonicalize,
            .por = opts.por,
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

test "issue #72: dead-variable canonicalization reduces states soundly" {
    const io = std.testing.io;
    // Protocol with stale payload when returning to IDLE:
    // Without canonicalization: 1 (init) + 5 (ACTIVE) + 5 (IDLE with stale payload 1..5) + ... = 11 distinct states
    // With -auto-canonicalize: payload is provably dead when phase = "IDLE" -> collapses all IDLE states into 1 -> 6 distinct states!
    const proto_tla =
        \\---- MODULE DeadProto ----
        \\EXTENDS Naturals
        \\VARIABLES phase, payload
        \\Init == phase = "IDLE" /\ payload = 0
        \\Start == phase = "IDLE" /\ \E x \in 1..5 : phase' = "ACTIVE" /\ payload' = x
        \\Finish == phase = "ACTIVE" /\ phase' = "IDLE" /\ UNCHANGED payload
        \\Next == Start \/ Finish
        \\Inv == (phase = "ACTIVE") => (payload \in 1..5)
        \\====
    ;
    const cfg_src = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    var sp_raw = try Spec.loadSource(std.testing.allocator, io, proto_tla, cfg_src, .{});
    defer sp_raw.deinit();
    const r_raw = try sp_raw.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, r_raw.outcome);
    try std.testing.expectEqual(@as(u64, 11), r_raw.distinct);

    var sp_can = try Spec.loadSource(std.testing.allocator, io, proto_tla, cfg_src, .{ .auto_canonicalize = true });
    defer sp_can.deinit();
    try std.testing.expectEqual(@as(usize, 1), sp_can.prepared.p.dead_rules.len);
    const r_can = try sp_can.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, r_can.outcome);
    try std.testing.expectEqual(@as(u64, 6), r_can.distinct);

    // Soundness negative 1: invariant reads payload when phase = "IDLE" -> MUST NOT canonicalize!
    const bad_inv_tla =
        \\---- MODULE DeadBadInv ----
        \\EXTENDS Naturals
        \\VARIABLES phase, payload
        \\Init == phase = "IDLE" /\ payload = 0
        \\Start == phase = "IDLE" /\ \E x \in 1..5 : phase' = "ACTIVE" /\ payload' = x
        \\Finish == phase = "ACTIVE" /\ phase' = "IDLE" /\ UNCHANGED payload
        \\Next == Start \/ Finish
        \\Inv == (phase = "IDLE") => (payload = 0)
        \\====
    ;
    var sp_bad = try Spec.loadSource(std.testing.allocator, io, bad_inv_tla, cfg_src, .{ .auto_canonicalize = true });
    defer sp_bad.deinit();
    try std.testing.expectEqual(@as(usize, 0), sp_bad.prepared.p.dead_rules.len);
    const r_bad = try sp_bad.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.invariant, r_bad.outcome);

    // Soundness negative 2: Start keeps payload UNCHANGED when leaving IDLE -> MUST NOT canonicalize!
    const leak_tla =
        \\---- MODULE DeadLeak ----
        \\EXTENDS Naturals
        \\VARIABLES phase, payload
        \\Init == phase = "IDLE" /\ payload = 0
        \\Start == phase = "IDLE" /\ phase' = "ACTIVE" /\ UNCHANGED payload
        \\Bump == phase = "ACTIVE" /\ payload < 2 /\ payload' = payload + 1 /\ UNCHANGED phase
        \\Finish == phase = "ACTIVE" /\ phase' = "IDLE" /\ UNCHANGED payload
        \\Next == Start \/ Bump \/ Finish
        \\Inv == (phase = "ACTIVE") => (payload < 2)
        \\====
    ;
    var sp_leak = try Spec.loadSource(std.testing.allocator, io, leak_tla, cfg_src, .{ .auto_canonicalize = true });
    defer sp_leak.deinit();
    try std.testing.expectEqual(@as(usize, 0), sp_leak.prepared.p.dead_rules.len);
    const r_leak = try sp_leak.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.invariant, r_leak.outcome);
}

test "issue #54: Partial Order Reduction (Sleep-Set + Ample-Set) soundness" {
    const io = std.testing.io;
    // 1. Sleep-Set on independent counters with visible invariant: preserves all distinct states
    //    and cuts generated transitions by >3x (4*4*4*4 = 256 states).
    const cnt_tla =
        \\---- MODULE PorCnt ----
        \\EXTENDS Naturals
        \\VARIABLES a, b, c, d
        \\Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0
        \\Next ==
        \\  \/ (a < 3 /\ a' = a + 1 /\ UNCHANGED <<b, c, d>>)
        \\  \/ (b < 3 /\ b' = b + 1 /\ UNCHANGED <<a, c, d>>)
        \\  \/ (c < 3 /\ c' = c + 1 /\ UNCHANGED <<a, b, d>>)
        \\  \/ (d < 3 /\ d' = d + 1 /\ UNCHANGED <<a, b, c>>)
        \\Inv == a + b + c + d <= 12
        \\====
    ;
    const cnt_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    var sp_plain = try Spec.loadSource(std.testing.allocator, io, cnt_tla, cnt_cfg, .{});
    defer sp_plain.deinit();
    const rp = try sp_plain.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, rp.outcome);
    try std.testing.expectEqual(@as(u64, 256), rp.distinct);

    var sp_por = try Spec.loadSource(std.testing.allocator, io, cnt_tla, cnt_cfg, .{ .por = true });
    defer sp_por.deinit();
    try std.testing.expect(sp_por.prepared.p.por != null);
    const rpor = try sp_por.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, rpor.outcome);
    try std.testing.expectEqual(@as(u64, 256), rpor.distinct);
    // Sleep-Set cuts generated transitions from 769 down to 256 (3.00x reduction!)
    try std.testing.expect(rpor.generated * 2 < rp.generated);

    // 2. Soundness negative: invariant violated ONLY on a specific interleaving (a=2 /\ b=0)
    //    MUST still be caught under -por!
    const bug_tla =
        \\---- MODULE PorBug ----
        \\EXTENDS Naturals
        \\VARIABLES a, b
        \\Init == a = 0 /\ b = 0
        \\Next ==
        \\  \/ (a < 3 /\ a' = a + 1 /\ UNCHANGED b)
        \\  \/ (b < 3 /\ b' = b + 1 /\ UNCHANGED a)
        \\Inv == ~(a = 2 /\ b = 0)
        \\====
    ;
    var sp_bug = try Spec.loadSource(std.testing.allocator, io, bug_tla, cnt_cfg, .{ .por = true });
    defer sp_bug.deinit();
    const rbug = try sp_bug.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.invariant, rbug.outcome);
    try std.testing.expect(rbug.trace != null and rbug.trace.?.len == 3);

    // 3. Ample-Set (C0-C3): invariant only observes `d`, so a/b/c are invisible -> dramatic state reduction!
    const amp_tla =
        \\---- MODULE PorAmple ----
        \\EXTENDS Naturals
        \\VARIABLES a, b, c, d
        \\Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0
        \\Next ==
        \\  \/ (a < 4 /\ a' = a + 1 /\ UNCHANGED <<b, c, d>>)
        \\  \/ (b < 4 /\ b' = b + 1 /\ UNCHANGED <<a, c, d>>)
        \\  \/ (c < 4 /\ c' = c + 1 /\ UNCHANGED <<a, b, d>>)
        \\  \/ (d < 4 /\ d' = d + 1 /\ UNCHANGED <<a, b, c>>)
        \\Inv == d <= 4
        \\====
    ;
    var sp_amp = try Spec.loadSource(std.testing.allocator, io, amp_tla, cnt_cfg, .{ .por = true });
    defer sp_amp.deinit();
    try std.testing.expect(sp_amp.prepared.p.por != null);
    try std.testing.expect(@popCount(sp_amp.prepared.p.por.?.ample_ok) == 3);
    const ramp = try sp_amp.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, ramp.outcome);
    // Without POR: 5^4 = 625 states. With Ample-Set: only 17 states!
    try std.testing.expect(ramp.distinct < 30);

    // 4. Deadlock detection under -por (must still detect terminal deadlock at a=2, b=2!)
    const dl_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK TRUE\n";
    const dl_tla =
        \\---- MODULE PorDeadlock ----
        \\EXTENDS Naturals
        \\VARIABLES a, b
        \\Init == a = 0 /\ b = 0
        \\Next ==
        \\  \/ (a < 2 /\ a' = a + 1 /\ UNCHANGED b)
        \\  \/ (b < 2 /\ b' = b + 1 /\ UNCHANGED a)
        \\Inv == a + b <= 4
        \\====
    ;
    var sp_dl = try Spec.loadSource(std.testing.allocator, io, dl_tla, dl_cfg, .{ .por = true });
    defer sp_dl.deinit();
    const rdl = try sp_dl.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.deadlock, rdl.outcome);
    try std.testing.expect(rdl.trace != null and rdl.trace.?.len == 5);
}

test "tlz v0.1 parse, typecheck, lower, and canonical lock hashing" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const src1 =
        \\# comment ignored by lock
        \\spec Counter:
        \\  const Max = 4
        \\  state:
        \\    x : 0..Max = 0
        \\  on inc:
        \\    when x < Max
        \\    x += 1
        \\  witness hits_max: x == Max
        \\  law bounded: x >= 0 and x <= Max
        \\  check small: Max = 4
        \\
    ;
    const src2_reformatted =
        \\spec Counter:
        \\  const Max = 4
        \\  state:
        \\    x : 0..Max = 0
        \\  on inc:
        \\    when x < Max
        \\    x += 1
        \\  witness hits_max:
        \\    x == Max
        \\  law bounded:
        \\    x >= 0 and x <= Max
        \\  check small: Max = 4
        \\
    ;
    const src3_weakened =
        \\spec Counter:
        \\  const Max = 4
        \\  state:
        \\    x : 0..Max = 0
        \\  on inc:
        \\    when x < Max
        \\    x += 1
        \\  witness hits_max: x == Max
        \\  law bounded: x >= 0 and x <= 999
        \\  check small: Max = 4
        \\
    ;

    var pd = tlz_parse.Diag{};
    const f1 = try tlz_parse.parse(a, src1, &pd);
    const f2 = try tlz_parse.parse(a, src2_reformatted, &pd);
    const f3 = try tlz_parse.parse(a, src3_weakened, &pd);

    const d1 = try lock.computeDigests(a, &f1, "Counter.tlz");
    const d2 = try lock.computeDigests(a, &f2, "Counter.tlz");
    const d3 = try lock.computeDigests(a, &f3, "Counter.tlz");

    // Whitespace & comments must produce identical canonical AST digests
    try std.testing.expectEqualStrings(&d1.laws[0].digest, &d2.laws[0].digest);
    try std.testing.expectEqualStrings(&d1.witnesses[0].digest, &d2.witnesses[0].digest);
    // Semantic weakening MUST change the law digest
    try std.testing.expect(!std.mem.eql(u8, &d1.laws[0].digest, &d3.laws[0].digest));

    // Typecheck & lower to standard TLA+ and check in interpreter
    var td = tlz_type.Diag{};
    const cs = try tlz_type.check(a, &f1, "Counter.tlz", null, null, &td);
    var ld = tlz_lower.Diag{};
    const lowered = try tlz_lower.lower(a, &cs, null, &ld);

    var threaded: std.Io.Threaded = .init(std.testing.allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();

    var sp = try Spec.loadSource(std.testing.allocator, io, lowered.tla_src, lowered.cfg_src, .{ .no_deadlock = true });
    defer sp.deinit();
    const res = try sp.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, res.outcome);
    try std.testing.expectEqual(@as(u64, 5), res.distinct);

    // Unbounded Nat on state variable must be rejected
    const bad_nat =
        \\spec Bad:
        \\  state:
        \\    x : Nat = 0
        \\  on inc:
        \\    x += 1
        \\
    ;
    const fbad = try tlz_parse.parse(a, bad_nat, &pd);
    try std.testing.expectError(error.TypeFailed, tlz_type.check(a, &fbad, "Bad.tlz", null, null, &td));
}

test "shrink unit tests" {
    _ = shrink;
}

test "extractActions and guided sim" {
    var threaded: std.Io.Threaded = .init(std.testing.allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();

    const tla =
        \\---- MODULE GuidedDeep ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Init == x = 0
        \\Step(d) == x' = IF x = d THEN x + 1 ELSE 0
        \\Next == \E d \in 0..6 : Step(d)
        \\Inv == x < 6
        \\====
    ;
    const cfg_src = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    var sp = try Spec.loadSource(std.testing.allocator, io, tla, cfg_src, .{ .no_deadlock = true });
    defer sp.deinit();

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const actions = try eval.extractActions(sp.program(), arena.allocator());
    try std.testing.expectEqual(@as(usize, 1), actions.len);
    try std.testing.expectEqualStrings("Step", actions[0].name);
    try std.testing.expect(actions[0].direct_ok);
    try std.testing.expectEqual(@as(usize, 1), actions[0].param_domains.len);

    // Coverage-guided sim should walk straight into the deep sequential invariant violation (x = 6).
    const res = try sim.run(sp.program(), .{
        .num = 200,
        .depth = 20,
        .seed = 1,
        .check_deadlock = false,
        .io = io,
        .workers = 1,
        .guided = true,
    }, arena.allocator());
    try std.testing.expectEqual(sim.Outcome.invariant, res.outcome);
    try std.testing.expectEqualStrings("Inv", res.name);
    try std.testing.expect(res.guided);
    try std.testing.expect(res.coverage_buckets > 0);
}

test "tlz business-logic quick fixes: map-lit strict-pack, for-alias, per-entity once, terminal" {
    var threaded: std.Io.Threaded = .init(std.testing.allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();

    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    // 1. Map literal packing + `for id, r in tbl:` alias mutation + per-entity quantified `once(...)`
    const rbac_src =
        \\spec MiniRbac:
        \\  const User = {:u1, :u2}
        \\  const Tenant = {:t1}
        \\  type Id = 1..2
        \\  type St = :pending | :done | :cancelled
        \\  type Item = { owner: User, status: St }
        \\  state:
        \\    t_of : Map[User, Tenant] = { :u1 => :t1, :u2 => :t1 }
        \\    items : Table[Id, Item] = {=>}
        \\    ready : Map[Id, Bool] = { id => false for id in Id }
        \\  on create(id in Id, u in User):
        \\    when id not in items
        \\    items[id] = { owner: u, status: :pending }
        \\  on mark_ready(id in Id):
        \\    when id in items and items[id].status == :pending and not ready[id]
        \\    ready[id] = true
        \\  on finish(id in Id):
        \\    when id in items and items[id].status == :pending and ready[id]
        \\    items[id].status = :done
        \\  on cancel_all(u in User):
        \\    when any it in items.values: it.owner == u and it.status == :pending
        \\    for id, r in items where r.owner == u and r.status == :pending:
        \\      r.status = :cancelled
        \\  law done_was_ready:
        \\    all id in items.keys:
        \\      items[id].status == :done implies once(id in items.keys and ready[id])
        \\  check default: User = {:u1, :u2}
        \\
    ;
    var pd: tlz_parse.Diag = .{};
    const f1 = try tlz_parse.parse(a, rbac_src, &pd);
    var td: tlz_type.Diag = .{};
    const cs1 = try tlz_type.check(a, &f1, "MiniRbac.tlz", null, null, &td);
    var ld: tlz_lower.Diag = .{};
    const low1 = try tlz_lower.lower(a, &cs1, null, &ld);

    var sp1 = try Spec.loadSource(std.testing.allocator, io, low1.tla_src, low1.cfg_src, .{ .no_deadlock = true });
    defer sp1.deinit();
    const res1 = try sp1.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, res1.outcome);
    try std.testing.expect(res1.distinct > 1);
    // Verify strict-pack succeeds (map literal + per-entity once monitor both pack cleanly)
    var c1 = try compile.Compiler.create(a, sp1.program());
    c1.strict_pack = true;
    _ = try compile.emit(&c1, false, "MiniRbac.tlz", "MiniRbac.cfg");

    // 2. `terminal:` allows valid terminal states without `-deadlock`, while still catching unexpected deadlocks
    const term_ok_src =
        \\spec TermOk:
        \\  state:
        \\    s : :init | :done = :init
        \\  on finish:
        \\    when s == :init
        \\    s = :done
        \\  terminal: s == :done
        \\
    ;
    const f2 = try tlz_parse.parse(a, term_ok_src, &pd);
    const cs2 = try tlz_type.check(a, &f2, "TermOk.tlz", null, null, &td);
    const low2 = try tlz_lower.lower(a, &cs2, null, &ld);
    var sp2 = try Spec.loadSource(std.testing.allocator, io, low2.tla_src, low2.cfg_src, .{ .no_deadlock = false });
    defer sp2.deinit();
    const res2 = try sp2.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.ok, res2.outcome);
    // Ensure `__tlz_terminal` is hidden from MBT/extractActions
    const acts2 = try eval.extractActions(sp2.program(), a);
    try std.testing.expectEqual(@as(usize, 1), acts2.len);
    try std.testing.expectEqualStrings("finish", acts2[0].name);

    const term_dead_src =
        \\spec TermDead:
        \\  state:
        \\    s : :init | :stuck | :done = :init
        \\  on fail:
        \\    when s == :init
        \\    s = :stuck
        \\  terminal: s == :done
        \\
    ;
    const f3 = try tlz_parse.parse(a, term_dead_src, &pd);
    const cs3 = try tlz_type.check(a, &f3, "TermDead.tlz", null, null, &td);
    const low3 = try tlz_lower.lower(a, &cs3, null, &ld);
    var sp3 = try Spec.loadSource(std.testing.allocator, io, low3.tla_src, low3.cfg_src, .{ .no_deadlock = false });
    defer sp3.deinit();
    const res3 = try sp3.runCheck(io, .{ .workers = 1 });
    try std.testing.expectEqual(check.Outcome.deadlock, res3.outcome);
}

test {
    _ = daemon;
    _ = toml;
    _ = agent_json;
    _ = propose;
    _ = summary_md;
    _ = codegen;
    _ = @import("vm_parity_test.zig");
}

test "check.collect_all returns 1 shortest counterexample per distinct violated invariant" {
    const io = std.testing.io;
    const tla =
        \\---- MODULE MultiViol ----
        \\EXTENDS Integers
        \\VARIABLE x
        \\Init == x = 0
        \\Inc == x < 5 /\ x' = x + 1
        \\Next == Inc
        \\InvEarly == x < 2
        \\InvLate == x < 4
        \\InvOk == x <= 5
        \\====
    ;
    const cfg_src = "INIT Init\nNEXT Next\nINVARIANT InvEarly\nINVARIANT InvLate\nINVARIANT InvOk\nCHECK_DEADLOCK FALSE\n";
    var sp = try Spec.loadSource(std.testing.allocator, io, tla, cfg_src, .{ .no_deadlock = true });
    defer sp.deinit();
    const res = try check.run(sp.program(), .{
        .threads = 1,
        .check_deadlock = false,
        .io = io,
        .collect_all = true,
        .max_violations = 16,
    });
    try std.testing.expectEqual(check.Outcome.invariant, res.outcome);
    try std.testing.expectEqualStrings("InvEarly", res.bad_invariant);
    try std.testing.expect(res.trace != null and res.trace.?.len == 3); // x=0,1,2
    try std.testing.expectEqual(@as(usize, 1), res.extra_violations.len);
    try std.testing.expectEqualStrings("InvLate", res.extra_violations[0].name);
    try std.testing.expect(res.extra_violations[0].trace != null and res.extra_violations[0].trace.?.len == 5); // x=0,1,2,3,4
}
