//! Differential soundness suite comparing `vm.zig` (packed-state register
//! bytecode VM) against `eval.zig` (AST interpreter, `no_vm = true`).
//!
//! Whenever `vm.compile` accepts a spec and `prog.run` finishes without
//! `error.VmBailout`, asserts exact parity on:
//!   - `outcome`
//!   - `distinct`
//!   - `generated`
//!   - `depth`
//!   - `bad_invariant`
//!   - counterexample `trace` length (for `.invariant` / `.deadlock`)

const std = @import("std");
const ast = @import("ast.zig");
const check = @import("check.zig");
const E = @import("eval.zig");
const format = @import("format.zig");
const prep = @import("prep.zig");
const tlz_lower = @import("tlz_lower.zig");
const tlz_parse = @import("tlz_parse.zig");
const tlz_type = @import("tlz_type.zig");
const vm = @import("vm.zig");

pub const ParityStats = struct {
    tested: usize = 0,
    vm_accepted: usize = 0,
    vm_compile_skip: usize = 0,
    vm_runtime_bailout: usize = 0,
};

fn loadTlaBuffers(
    a: std.mem.Allocator,
    io: std.Io,
    tla_src: []const u8,
    cfg_src: []const u8,
    label: []const u8,
    no_deadlock: bool,
) !?*prep.Prep {
    const pr = try a.create(prep.Prep);
    const rep = format.Rep{ .a = a, .io = io, .json = false };
    const code = prep.prepareBuffers(a, io, .{
        .workers = 1,
        .no_deadlock = no_deadlock,
    }, rep, label, "<memory>.cfg", tla_src, cfg_src, pr) catch return null;
    if (code != 0) return null;
    return pr;
}

fn loadTlaFile(
    a: std.mem.Allocator,
    io: std.Io,
    tla_path: []const u8,
    cfg_path: []const u8,
) !?*prep.Prep {
    const pr = try a.create(prep.Prep);
    const rep = format.Rep{ .a = a, .io = io, .json = false };
    const code = prep.prepare(a, io, .{
        .spec = tla_path,
        .cfg_path = cfg_path,
        .workers = 1,
    }, rep, pr) catch return null;
    if (code != 0) return null;
    return pr;
}

fn loadTlzSource(
    a: std.mem.Allocator,
    io: std.Io,
    src: []const u8,
    label: []const u8,
    profile: ?[]const u8,
    no_deadlock: bool,
) !*prep.Prep {
    var pdiag = tlz_parse.Diag{};
    const sf = try a.create(tlz_parse.File);
    sf.* = try tlz_parse.parse(a, src, &pdiag);
    var tdiag = tlz_type.Diag{};
    const cs = try tlz_type.check(a, sf, label, null, null, &tdiag);
    var ldiag = tlz_lower.Diag{};
    const low = try tlz_lower.lower(a, &cs, profile, &ldiag);
    const pr = (try loadTlaBuffers(a, io, low.tla_src, low.cfg_src, label, no_deadlock)) orelse return error.LoadFailed;
    return pr;
}

fn loadTlzFile(
    a: std.mem.Allocator,
    io: std.Io,
    spec_path: []const u8,
    profile: ?[]const u8,
    no_deadlock: bool,
) !*prep.Prep {
    const pr = try a.create(prep.Prep);
    const rep = format.Rep{ .a = a, .io = io, .json = false };
    const code = try prep.prepare(a, io, .{
        .spec = spec_path,
        .profile = profile,
        .workers = 1,
        .no_deadlock = no_deadlock,
    }, rep, pr);
    if (code != 0) return error.LoadFailed;
    return pr;
}

fn checkParityOne(
    label: []const u8,
    pr: *prep.Prep,
    io: std.Io,
    stats: *ParityStats,
    max_states: ?u64,
    strip_sym: bool,
) !void {
    stats.tested += 1;

    const saved_sym = pr.p.sym;
    if (strip_sym) pr.p.sym = .{};
    defer pr.p.sym = saved_sym;

    const saved_dead = pr.p.dead_rules;
    pr.p.dead_rules = &.{};
    defer pr.p.dead_rules = saved_dead;

    const saved_por = pr.p.por;
    pr.p.por = null;
    defer pr.p.por = saved_por;

    // Skip specs with view/symmetry when not stripped, since VM is disabled for those.
    if (pr.p.view != null or !pr.p.sym.isEmpty()) {
        stats.vm_compile_skip += 1;
        return;
    }

    const opts = check.Options{
        .threads = 1,
        .check_deadlock = pr.check_deadlock,
        .io = io,
        .live = null,
        .coverage = false,
        .max_states = max_states,
        .no_vm = true,
    };

    const prog = vm.compile(std.heap.page_allocator, &pr.p) orelse {
        stats.vm_compile_skip += 1;
        return;
    };
    defer prog.deinit();

    var vm_opts = opts;
    vm_opts.no_vm = false;
    const vres = prog.run(vm_opts) catch |e| switch (e) {
        error.VmBailout => {
            stats.vm_runtime_bailout += 1;
            return;
        },
        error.OutOfMemory => return error.OutOfMemory,
    };

    const ires = try check.run(&pr.p, opts);
    stats.vm_accepted += 1;

    if (vres.outcome != ires.outcome) {
        std.debug.print("VM PARITY FAIL [{s}]: outcome vm={s} interp={s} (distinct vm={d} interp={d}, bad_inv vm='{s}' interp='{s}')\n", .{
            label,
            @tagName(vres.outcome),
            @tagName(ires.outcome),
            vres.distinct,
            ires.distinct,
            vres.bad_invariant,
            ires.bad_invariant,
        });
        return error.VmOutcomeMismatch;
    }

    if (vres.outcome == .invariant or vres.outcome == .deadlock) {
        if (vres.outcome == .invariant and !std.mem.eql(u8, vres.bad_invariant, ires.bad_invariant)) {
            std.debug.print("VM PARITY FAIL [{s}]: bad_invariant vm='{s}' interp='{s}'\n", .{
                label, vres.bad_invariant, ires.bad_invariant,
            });
            return error.VmBadInvariantMismatch;
        }
        if (vres.bad_out != ires.bad_out) {
            std.debug.print("VM PARITY FAIL [{s}]: bad_out vm={} interp={}\n", .{
                label, vres.bad_out, ires.bad_out,
            });
            return error.VmBadOutMismatch;
        }
        if (vres.depth != ires.depth) {
            std.debug.print("VM PARITY FAIL [{s}]: outcome={s} depth vm={d} interp={d}\n", .{
                label, @tagName(vres.outcome), vres.depth, ires.depth,
            });
            return error.VmDepthMismatch;
        }
        if (vres.distinct != ires.distinct) {
            std.debug.print("VM PARITY FAIL [{s}]: outcome={s} distinct vm={d} interp={d}\n", .{
                label, @tagName(vres.outcome), vres.distinct, ires.distinct,
            });
            return error.VmCountMismatch;
        }
        // Shortest counterexample length MUST match in exact BFS.
        if (vres.trace != null and ires.trace != null) {
            if (vres.trace.?.len != ires.trace.?.len) {
                std.debug.print("VM PARITY FAIL [{s}]: trace len vm={d} interp={d}\n", .{
                    label, vres.trace.?.len, ires.trace.?.len,
                });
                return error.VmTraceLenMismatch;
            }
        }
        return;
    }

    if (vres.distinct != ires.distinct or vres.generated != ires.generated or vres.depth != ires.depth) {
        std.debug.print("VM PARITY FAIL [{s}]: outcome={s} distinct vm={d} interp={d}, generated vm={d} interp={d}, depth vm={d} interp={d}\n", .{
            label,
            @tagName(vres.outcome),
            vres.distinct,
            ires.distinct,
            vres.generated,
            ires.generated,
            vres.depth,
            ires.depth,
        });
        return error.VmCountMismatch;
    }
}

test "vm parity: synthetic .tlz feature corpus" {
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var stats = ParityStats{};

    const cases = [_]struct {
        name: []const u8,
        src: []const u8,
        no_deadlock: bool = true,
    }{
        .{
            .name = "Table_CRUD",
            .src =
            \\spec TableCrud:
            \\  type Id = 1..2
            \\  type Rec = { count: 0..2, active: Bool }
            \\  state:
            \\    items : Table[Id, Rec] = {=>}
            \\  on insert(id in Id):
            \\    when id not in items
            \\    items[id] = { count: 0, active: true }
            \\  on bump(id in Id):
            \\    when id in items and items[id].active and items[id].count < 2
            \\    items[id].count += 1
            \\  on toggle(id in Id):
            \\    when id in items
            \\    items[id].active = not items[id].active
            \\  on remove(id in Id):
            \\    when id in items
            \\    let _ = items.pop(id)
            \\  law count_bound:
            \\    all r in items.values: r.count <= 2
            \\
            ,
        },
        .{
            .name = "Seq_Queue",
            .src =
            \\spec SeqQueue:
            \\  type Item = 1..2
            \\  state:
            \\    q : Seq[Item, max: 3] = []
            \\    seen : 0..6 = 0
            \\  on push(x in Item):
            \\    when q.len < 3
            \\    q.push(x)
            \\  on pop_f:
            \\    when q.len > 0 and seen < 6
            \\    let _ = q.pop_front()
            \\    seen += 1
            \\  law len_ok: q.len <= 3
            \\
            ,
        },
        .{
            .name = "Set_Ops",
            .src =
            \\spec SetOps:
            \\  const El = {:a, :b, :c}
            \\  state:
            \\    s : Set[El] = {}
            \\    locked : Set[El] = {}
            \\  on add(e in El):
            \\    when e not in s
            \\    s << e
            \\  on lock(e in El):
            \\    when e in s and e not in locked
            \\    locked << e
            \\  law locked_subset:
            \\    all e in locked: e in s
            \\
            ,
        },
        .{
            .name = "Map_Lit_And_Sum",
            .src =
            \\spec MapOps:
            \\  const User = {:u1, :u2}
            \\  state:
            \\    bal : Map[User, 0..3] = { :u1 => 2, :u2 => 1 }
            \\  on send(src in User, dst in User):
            \\    when src != dst and bal[src] > 0 and bal[dst] < 3
            \\    bal[src] -= 1
            \\    bal[dst] += 1
            \\  law conserve:
            \\    sum(bal.values) == 3
            \\
            ,
        },
        .{
            .name = "Option_Match",
            .src =
            \\spec OptMatch:
            \\  type Slot = 1..2
            \\  state:
            \\    held : Option[Slot] = None
            \\    count : 0..2 = 0
            \\  on acquire(s in Slot):
            \\    match held:
            \\      case None:
            \\        held = Some(s)
            \\      case Some(v):
            \\        reject
            \\  on release:
            \\    match held:
            \\      case Some(v):
            \\        when count < 2
            \\        held = None
            \\        count += 1
            \\      case None:
            \\        reject
            \\  law count_ok: count <= 2
            \\
            ,
        },
        .{
            .name = "Once_Pass",
            .src =
            \\spec OncePass:
            \\  state:
            \\    armed : Bool = false
            \\    fired : Bool = false
            \\  on arm:
            \\    when not armed
            \\    armed = true
            \\  on fire:
            \\    when armed and not fired
            \\    fired = true
            \\  law fired_was_armed:
            \\    fired implies once(armed)
            \\
            ,
        },
        .{
            .name = "Once_Fail",
            .src =
            \\spec OnceFail:
            \\  state:
            \\    armed : Bool = false
            \\    fired : Bool = false
            \\  on arm:
            \\    when not armed
            \\    armed = true
            \\  on fire:
            \\    when not fired
            \\    fired = true
            \\  law fired_was_armed:
            \\    fired implies once(armed)
            \\
            ,
        },
        .{
            .name = "Terminal_Ok",
            .no_deadlock = false,
            .src =
            \\spec TermOk:
            \\  state:
            \\    st : :idle | :run | :done = :idle
            \\  on start:
            \\    when st == :idle
            \\    st = :run
            \\  on finish:
            \\    when st == :run
            \\    st = :done
            \\  terminal: st == :done
            \\
            ,
        },
        .{
            .name = "Terminal_Deadlock",
            .no_deadlock = false,
            .src =
            \\spec TermDead:
            \\  state:
            \\    st : :idle | :stuck | :done = :idle
            \\  on break_it:
            \\    when st == :idle
            \\    st = :stuck
            \\  terminal: st == :done
            \\
            ,
        },
        .{
            .name = "Inv_Violation",
            .src =
            \\spec InvViol:
            \\  state:
            \\    x : 0..5 = 0
            \\  on inc:
            \\    when x < 5
            \\    x += 1
            \\  law lt_three: x < 3
            \\
            ,
        },
        .{
            .name = "Deadlock_Detect",
            .no_deadlock = false,
            .src =
            \\spec DeadDetect:
            \\  state:
            \\    x : 0..2 = 0
            \\  on inc:
            \\    when x < 2
            \\    x += 1
            \\
            ,
        },
        .{
            .name = "Variant_And_Swap",
            .src =
            \\spec VarSwap:
            \\  type Res = Ok(v: 0..2) | :err
            \\  state:
            \\    a : 0..2 = 1
            \\    b : 0..2 = 2
            \\    r : Res = :err
            \\  on swap_it:
            \\    a, b = b, a
            \\  on set_ok(x in 0..2):
            \\    r = Ok(v: x)
            \\  on set_err:
            \\    r = :err
            \\  law sum_ok: a + b == 3
            \\
            ,
        },
        .{
            .name = "Record_Spread_And_ForWhere",
            .src =
            \\spec SpreadFor:
            \\  type Id = 1..2
            \\  type Item = { st: :open | :closed, n: 0..2 }
            \\  state:
            \\    tbl : Table[Id, Item] = {=>}
            \\  on add(id in Id):
            \\    when id not in tbl
            \\    tbl[id] = { st: :open, n: 0 }
            \\  on inc(id in Id):
            \\    when id in tbl and tbl[id].st == :open and tbl[id].n < 2
            \\    tbl[id] = { ...tbl[id], n: tbl[id].n + 1 }
            \\  on close_all:
            \\    when any it in tbl.values: it.st == :open
            \\    for id, r in tbl where r.st == :open:
            \\      r.st = :closed
            \\  law n_ok: all it in tbl.values: it.n <= 2
            \\
            ,
        },
    };

    for (cases) |tc| {
        const pr = try loadTlzSource(a, io, tc.src, tc.name, null, tc.no_deadlock);
        defer pr.deinit();
        try checkParityOne(tc.name, pr, io, &stats, null, false);
    }
    try std.testing.expect(stats.vm_accepted >= 1);
    std.debug.print("vm parity [synthetic .tlz]: tested={d} accepted={d} compile_skip={d} bailout={d}\n", .{
        stats.tested, stats.vm_accepted, stats.vm_compile_skip, stats.vm_runtime_bailout,
    });
}

test "vm parity: tests/tlz corpus specs" {
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var stats = ParityStats{};

    const file_cases = [_]struct {
        path: []const u8,
        profile: ?[]const u8,
        no_deadlock: bool,
        strip_sym: bool,
        max_states: ?u64 = null,
    }{
        .{ .path = "tests/tlz/TwoPhase.tlz", .profile = "small", .no_deadlock = true, .strip_sym = true },
        .{ .path = "tests/tlz/JobQueue.tlz", .profile = "small", .no_deadlock = true, .strip_sym = true },
        .{ .path = "tests/tlz/BatchCron.tlz", .profile = null, .no_deadlock = true, .strip_sym = false },
        .{ .path = "tests/tlz/market/model.tlz", .profile = "exhaustive", .no_deadlock = true, .strip_sym = true, .max_states = 25_000 },
    };

    for (file_cases) |fc| {
        const pr = loadTlzFile(a, io, fc.path, fc.profile, fc.no_deadlock) catch |e| {
            std.debug.print("skipping {s}: {s}\n", .{ fc.path, @errorName(e) });
            continue;
        };
        defer pr.deinit();
        try checkParityOne(fc.path, pr, io, &stats, fc.max_states, fc.strip_sym);
    }
    std.debug.print("vm parity [tests/tlz]: tested={d} accepted={d} compile_skip={d} bailout={d}\n", .{
        stats.tested, stats.vm_accepted, stats.vm_compile_skip, stats.vm_runtime_bailout,
    });
}

test "vm parity: tests/agent/*.tla safety specs" {
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var stats = ParityStats{};

    const cases = [_]struct {
        tla: []const u8,
        cfg: []const u8,
        strip_sym: bool = false,
        max_states: ?u64 = null,
    }{
        .{ .tla = "tests/agent/Cyc.tla", .cfg = "tests/agent/Cyc.cfg" },
        .{ .tla = "tests/agent/Det.tla", .cfg = "tests/agent/Det.cfg" },
        .{ .tla = "tests/agent/Det.tla", .cfg = "tests/agent/DetCon.cfg" },
        .{ .tla = "tests/agent/Det.tla", .cfg = "tests/agent/DetCov.cfg" },
        .{ .tla = "tests/agent/Det.tla", .cfg = "tests/agent/DetDead.cfg" },
        .{ .tla = "tests/agent/Det.tla", .cfg = "tests/agent/DetErr.cfg" },
        .{ .tla = "tests/agent/DetCut.tla", .cfg = "tests/agent/DetCut.cfg" },
        .{ .tla = "tests/agent/DetCut.tla", .cfg = "tests/agent/DetCutInv.cfg" },
        .{ .tla = "tests/agent/DetView.tla", .cfg = "tests/agent/DetView.cfg" },
        .{ .tla = "tests/agent/DetView.tla", .cfg = "tests/agent/DetViewInv.cfg" },
        .{ .tla = "tests/agent/EvalErr.tla", .cfg = "tests/agent/EvalErr.cfg" },
        .{ .tla = "tests/agent/Labels.tla", .cfg = "tests/agent/Labels.cfg" },
        .{ .tla = "tests/agent/Rec.tla", .cfg = "tests/agent/Rec.cfg" },
        .{ .tla = "tests/agent/Vals.tla", .cfg = "tests/agent/Vals.cfg" },
        .{ .tla = "tests/agent/Viol.tla", .cfg = "tests/agent/Viol.cfg" },
    };

    for (cases) |tc| {
        const pr = (try loadTlaFile(a, io, tc.tla, tc.cfg)) orelse continue;
        defer pr.deinit();
        try checkParityOne(tc.cfg, pr, io, &stats, tc.max_states, tc.strip_sym);
    }
    std.debug.print("vm parity [tests/agent]: tested={d} accepted={d} compile_skip={d} bailout={d}\n", .{
        stats.tested, stats.vm_accepted, stats.vm_compile_skip, stats.vm_runtime_bailout,
    });
}

test "vm parity: TLA+ edge cases and multi-worker" {
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var stats = ParityStats{};

    const cases = [_]struct {
        name: []const u8,
        tla: []const u8,
        cfg: []const u8,
        no_deadlock: bool = true,
    }{
        .{
            .name = "NegInt_Div_Mod",
            .tla =
            \\---- MODULE NegArith ----
            \\EXTENDS Integers
            \\VARIABLE x
            \\Init == x = -3
            \\Next == x < 4 /\ x' = x + 1
            \\Inv == (x \div 2) * 2 + (x % 2) = x /\ (x % 2) >= 0 /\ (x % 2) < 2
            \\====
            ,
            .cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        },
        .{
            .name = "Init_Inv_Fail",
            .tla =
            \\---- MODULE InitFail ----
            \\EXTENDS Integers
            \\VARIABLE x
            \\Init == x \in 0..2
            \\Next == x' = x
            \\Inv1 == x >= 0
            \\Inv2 == x < 2
            \\====
            ,
            .cfg = "INIT Init\nNEXT Next\nINVARIANT Inv1 Inv2\n",
        },
        .{
            .name = "Case_Let_Choose",
            .tla =
            \\---- MODULE CaseLetChoose ----
            \\EXTENDS Integers
            \\VARIABLES x, s
            \\Init == x = 0 /\ s = {1, 2, 3}
            \\Pick ==
            \\  LET m == CHOOSE v \in s : \A w \in s : v <= w
            \\  IN /\ s /= {}
            \\     /\ x' = CASE m = 1 -> x + 1 [] m = 2 -> x + 2 [] OTHER -> x + 3
            \\     /\ s' = s \ {m}
            \\Next == Pick
            \\Inv == x <= 6
            \\====
            ,
            .cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        },
        .{
            .name = "Constraint_Filter_Ok",
            .tla =
            \\---- MODULE ConFilterOk ----
            \\EXTENDS Integers
            \\VARIABLES a, b
            \\Init == a = 0 /\ b = 0
            \\Next == (a' = a + 1 /\ b' = b) \/ (a' = a /\ b' = b + 1)
            \\Con == a <= 3 /\ b <= 3 /\ a + b <= 4
            \\Inv == a + b <= 5
            \\====
            ,
            .cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\n",
        },
        .{
            .name = "Constraint_Filter",
            .tla =
            \\---- MODULE ConFilter ----
            \\EXTENDS Integers
            \\VARIABLES a, b
            \\Init == a = 0 /\ b = 0
            \\Next == (a' = a + 1 /\ b' = b) \/ (a' = a /\ b' = b + 1)
            \\Con == a <= 3 /\ b <= 3 /\ a + b <= 4
            \\Inv == a + b <= 4
            \\====
            ,
            .cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nINVARIANT Inv\n",
        },
        .{
            .name = "DomFn_Record_Except",
            .tla =
            \\---- MODULE DomFnRec ----
            \\EXTENDS Integers
            \\CONSTANT Nodes
            \\VARIABLE st
            \\Init == st = [n \in Nodes |-> [cnt |-> 0, ok |-> FALSE]]
            \\Step(n) ==
            \\  /\ st[n].cnt < 2
            \\  /\ st' = [st EXCEPT ![n].cnt = @ + 1, ![n].ok = (@ + 1 = 2)]
            \\Next == \E n \in Nodes : Step(n)
            \\Inv == \A n \in Nodes : st[n].ok <=> (st[n].cnt = 2)
            \\====
            ,
            .cfg = "CONSTANTS Nodes = {a, b, c}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        },
        .{
            .name = "Bitset_Card_Ops",
            .tla =
            \\---- MODULE BitOps ----
            \\EXTENDS Integers, FiniteSets
            \\CONSTANT Items
            \\VARIABLES a, b
            \\Init == a = {} /\ b = {}
            \\Next ==
            \\  \/ \E x \in Items : x \notin a /\ a' = a \cup {x} /\ UNCHANGED b
            \\  \/ \E x \in Items : x \in a /\ x \notin b /\ b' = b \cup {x} /\ UNCHANGED a
            \\  \/ \E x \in Items : x \in b /\ b' = b \ {x} /\ UNCHANGED a
            \\Inv == Cardinality(b) <= Cardinality(a) /\ Cardinality(a \cap b) = Cardinality(b) /\ Cardinality(b \ a) = 0
            \\====
            ,
            .cfg = "CONSTANTS Items = {i1, i2, i3, i4}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        },
        .{
            .name = "Bounded_Seq_Tail_Append",
            .tla =
            \\---- MODULE BSeq ----
            \\EXTENDS Integers, Sequences
            \\VARIABLE q
            \\Init == q = <<>>
            \\Next ==
            \\  \/ (Len(q) < 3 /\ \E v \in 1..2 : q' = Append(q, v))
            \\  \/ (Len(q) > 0 /\ q' = Tail(q))
            \\Inv == Len(q) <= 3 /\ (Len(q) > 0 => Head(q) \in 1..2)
            \\====
            ,
            .cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        },
        .{
            .name = "Action_Constraint",
            .tla =
            \\---- MODULE ActCon ----
            \\EXTENDS Integers
            \\VARIABLE x
            \\Init == x = 0
            \\Next == \E d \in 1..3 : x + d <= 5 /\ x' = x + d
            \\AC == x' - x <= 2
            \\Inv == x <= 5
            \\====
            ,
            .cfg = "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\nINVARIANT Inv\n",
        },
    };

    for (cases) |tc| {
        const pr = (try loadTlaBuffers(a, io, tc.tla, tc.cfg, tc.name, tc.no_deadlock)) orelse return error.LoadFailed;
        defer pr.deinit();
        try checkParityOne(tc.name, pr, io, &stats, null, false);
    }

    // Also test multi-worker VM (threads = 4) vs single-worker interpreter
    const mw_tla =
        \\---- MODULE MultiW ----
        \\EXTENDS Integers
        \\VARIABLES x, y
        \\Init == x = 0 /\ y = 0
        \\Next ==
        \\  \/ (x < 10 /\ x' = x + 1 /\ UNCHANGED y)
        \\  \/ (y < 10 /\ y' = y + 1 /\ UNCHANGED x)
        \\Inv == x + y <= 20
        \\====
    ;
    const mw_pr = (try loadTlaBuffers(a, io, mw_tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", "MultiW", true)) orelse return error.LoadFailed;
    defer mw_pr.deinit();
    if (vm.compile(std.heap.page_allocator, &mw_pr.p)) |prog| {
        defer prog.deinit();
        const vr = try prog.run(.{ .threads = 4, .check_deadlock = false, .io = io });
        const ir = try check.run(&mw_pr.p, .{ .threads = 1, .check_deadlock = false, .io = io, .no_vm = true });
        try std.testing.expectEqual(ir.outcome, vr.outcome);
        try std.testing.expectEqual(ir.distinct, vr.distinct);
        try std.testing.expectEqual(ir.generated, vr.generated);
        try std.testing.expectEqual(ir.depth, vr.depth);
    }

    // Test multi-worker VM catching an invariant violation
    const mw_bad_tla =
        \\---- MODULE MultiWBad ----
        \\EXTENDS Integers
        \\VARIABLES x, y
        \\Init == x = 0 /\ y = 0
        \\Next ==
        \\  \/ (x < 5 /\ x' = x + 1 /\ UNCHANGED y)
        \\  \/ (y < 5 /\ y' = y + 1 /\ UNCHANGED x)
        \\Inv == x + y < 7
        \\====
    ;
    const mwb_pr = (try loadTlaBuffers(a, io, mw_bad_tla, "INIT Init\nNEXT Next\nINVARIANT Inv\n", "MultiWBad", true)) orelse return error.LoadFailed;
    defer mwb_pr.deinit();
    if (vm.compile(std.heap.page_allocator, &mwb_pr.p)) |prog| {
        defer prog.deinit();
        const vr = try prog.run(.{ .threads = 4, .check_deadlock = false, .io = io });
        const ir = try check.run(&mwb_pr.p, .{ .threads = 1, .check_deadlock = false, .io = io, .no_vm = true });
        try std.testing.expectEqual(check.Outcome.invariant, vr.outcome);
        try std.testing.expectEqual(ir.outcome, vr.outcome);
        try std.testing.expectEqualStrings(ir.bad_invariant, vr.bad_invariant);
        try std.testing.expectEqual(ir.trace.?.len, vr.trace.?.len);
    }

    std.debug.print("vm parity [edge cases]: tested={d} accepted={d} compile_skip={d} bailout={d}\n", .{
        stats.tested, stats.vm_accepted, stats.vm_compile_skip, stats.vm_runtime_bailout,
    });
}
