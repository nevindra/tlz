//! tlz: explicit-state TLA+ model checker CLI.
//!
//! By default it runs hybrid: next to the interpreter, Zig builds a native
//! checker of the spec, which takes over if it is ready first, and is cached
//! (with -budget SECS, only once the interpreter used those up). Use `-interp` for interpreter-only or `-compiled` for compiled-only.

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
const evalcmd = @import("evalcmd.zig");
const sim = @import("sim.zig");
const hint = @import("hint.zig");
const mcp = @import("mcp.zig");
const daemon = @import("daemon.zig");
const format = @import("format.zig");
const prep = @import("prep.zig");
const cache = @import("cache.zig");
const lint = @import("lint.zig");
const guide = @import("guide.zig");
const tlz_parse = @import("tlz_parse.zig");
const tlz_type = @import("tlz_type.zig");
const lock = @import("lock.zig");
const audit = @import("audit.zig");
const mbt = @import("mbt.zig");
const viz = @import("viz.zig");
const testgen = @import("testgen.zig");
const diff = @import("diff.zig");
const toml = @import("toml.zig");
const agent_json = @import("agent_json.zig");
const propose = @import("propose.zig");
const summary_md = @import("summary_md.zig");
const codegen = @import("codegen.zig");

const Rep = format.Rep;
const Prep = prep.Prep;

const usage =
    \\Usage:
    \\  tlz <command> [options] [SPEC[.tlz|.tla]]
    \\
    \\Core Commands (7):
    \\  check [SPEC]   verify spec (default; auto-discovers tlz.toml / *.tlz)
    \\                   --static            pure static lint only (no BFS)
    \\                   --lock-status       read-only .tlz.lock verification
    \\                   --propose-law LAW   read-only candidate law diff vs LAWS.tlz
    \\                   --mutate            mutation audit + escaped traces
    \\                   --sim               coverage-guided / random simulation
    \\                   --verdict           strict CI gate (lock + strict-pack + witnesses + cross-check)
    \\                   --collect-all       1 shortest counterexample per violated law (max 16)
    \\                   --summary-md [F|-]  single-pass PR Markdown summary with scope warnings
    \\                   --watch             re-run check on file save
    \\                   --json=agent        Schema-3 batched AX verdict JSON
    \\  test SPEC      Gate 2 real-app verification:
    \\                   --cmd CMD | --http URL   active MBT + shrinking + :err_code checks
    \\                   --probe-disabled N       probe disabled actions (default auto)
    \\                   --no-probe-disabled      disable probing of disabled actions
    \\                   --strict-error-order     enforce top-to-bottom require error codes
    \\                   --export-repro LANG      export native test (vitest|pytest|go)
    \\                   --init-harness ts|py     scaffold thin Adapter harness
    \\                   --trace FILE|-           streaming passive conformance
    \\                   --gen DIR                export minimal coverage traces
    \\  build SPEC     generate typed artifacts:
    \\                   --lang ts|py [-out FILE] overwriteable *.tlz.gen.ts|py Adapter & laws
    \\                   --lang tla  [-out DIR]   TLC-compatible .tla + .cfg
    \\  lock LAWS.tlz  write .tlz.lock (human-only; no read-only sub-flags)
    \\  studio SPEC    live click-to-step web debugger (--html FILE for static HTML report)
    \\  diff OLD NEW   structural, coverage & --check-refinement diff
    \\  fmt SPEC.tlz   canonical 2-space formatter (-w write, --check verify)
    \\
    \\Utilities:
    \\  eval SPEC EXPR evaluate expr (--why-not, --find-path, --inspect-state, -state S)
    \\  guide          embedded syntax, patterns & agent guide (--tla|--mbt|--patterns)
    \\  mcp            warm in-process stdio MCP server
    \\  cache          manage compiled checker cache (path|size|list|clean)
    \\  daemon         warm local CLI daemon (start|stop|status)
    \\  version        print tlz version
    \\
    \\Common options (kebab-case + legacy TLC flags accepted):
    \\  --timeout SECS           stop after SECS seconds (default: 60; 0 disables; exit 98)
    \\  --max-mem SIZE|PCT       stop if RSS exceeds cap (default: 70% of RAM, at most 90% of
    \\                           what is free; 0 disables; exit 98)
    \\  --max-states N           stop after N distinct states (exit 98)
    \\  --max-depth N            stop at BFS depth N (exit 98)
    \\  --workers N|auto         worker threads (default: auto)
    \\  --no-deadlock            disable deadlock checking (legacy: -deadlock)
    \\  --no-config              ignore tlz.toml discovery
    \\  --profile NAME           select named `check NAME:` profile in .tlz
    \\  --compiled | --interp    force compiled Zig or interpreter/VM engine
    \\  --trace-diff             show changed variables only in traces
    \\  --dump-trace FMT FILE    export counterexample trace (itf|dot|mermaid)
    \\  --json[=stream|=agent]   structured JSON output (schema 2, or schema 3 for =agent)
    \\  -config FILE|-           cfg file (default: SPEC.cfg; '-' reads stdin)
    \\  -const K=V               override CONSTANT or K<-Def (repeatable; alias: -D)
    \\  -I DIR                   add module search path (repeatable; also TLA_LIBRARY)
    \\
    \\Exit codes:
    \\  0 ok   10 assumption   11 deadlock   12 invariant   13 liveness/refinement
    \\  14 law-tampered   15 audit-failed   20-23 conform/mbt   98 incomplete   150/151 setup-error
    \\
;

const sim_usage =
    \\Usage:
    \\  tlz sim [options] SPEC
    \\
    \\Randomly sample behaviours of SPEC and check invariants and deadlock.
    \\(Also accepted as TLC-compatible `tlz -simulate [num=N] -depth N SPEC`.)
    \\
    \\Options:
    \\  -num N                   number of random behaviours to simulate (default: 1000)
    \\  -depth N                 max steps per behaviour (default: 100)
    \\  -guided                  coverage-guided simulation with bounded corpus queue
    \\  -seed N                  PRNG seed for reproducible runs
    \\  -workers N | auto        worker threads (default: all cores)
    \\  -timeout SECS            stop after SECS seconds (exit 98)
    \\  -maxmem SIZE|PCT         stop if RSS exceeds SIZE or % of RAM (exit 98)
    \\  -deadlock                do not check for deadlock
    \\  -config FILE|-           cfg file (default: SPEC.cfg; '-' reads cfg from stdin)
    \\  -const NAME=VALUE        override CONSTANT or NAME<-Def from cfg (repeatable; alias: -D)
    \\  -inductive TYPE_INV      inductive mode: check Init => Inv and 1-step TYPE_INV /\ Inv /\ Next => Inv' (CTI)
    \\  -inv NAME                override INVARIANT from cfg (repeatable)
    \\  -I DIR                   add directory to module search path (repeatable; also TLA_LIBRARY)
    \\  -interp                  interpreter only (do not compile)
    \\  -compiled                compiled only (build or use cache)
    \\  -progress                report progress once a second
    \\  -json[=stream]           schema-2 JSON result (with =stream, emit NDJSON progress lines first)
    \\  -trace-diff              print only changed variables/fields in counterexample traces
    \\  -v                       show execution path
    \\
;

const conform_usage =
    \\Usage:
    \\  tlz conform -trace FILE|- [options] SPEC
    \\
    \\Check that a recorded run (JSON Lines) is a behaviour of SPEC.
    \\
    \\Options:
    \\  -trace FILE              JSON Lines log of observations, or '-' for streaming stdin (required)
    \\  -config FILE|-           cfg file (default: SPEC.cfg; '-' reads cfg from stdin)
    \\  -const NAME=VALUE        override a CONSTANT or NAME<-Def from cfg (repeatable; alias: -D)
    \\  -hidden N                allow up to N unobserved steps between entries (default: 0)
    \\  -stutter                 allow an observation to repeat the state
    \\  -behavior                include one matching behaviour in the output
    \\  -limit N                 stop if the candidate frontier exceeds N (default: 100000)
    \\  -noconstraints           ignore CONSTRAINT / ACTION_CONSTRAINT
    \\  -maxmem SIZE|PCT         stop if RSS exceeds SIZE or % of RAM (exit 98)
    \\  --require-all-actions    fail (exit 15) if any spec action was not observed
    \\  --require-all-fields     fail (exit 15) if any observable field was not logged
    \\  --require-witnesses      fail (exit 15) if any .tlz witness was not reached
    \\  -json                    print the result as one JSON object (schema 2)
    \\
    \\Exit codes:
    \\  0   the log conforms to the spec
    \\  12  the log conforms, but a state breaks an INVARIANT
    \\  13  the log conforms, but a step breaks an action property (`always_step`)
    \\  15  the log conforms, but a coverage gate (--require-all-*) was not met
    \\  20  an observation does not match the spec
    \\  21  the trace file could not be read or parsed
    \\  22  the candidate frontier exceeded -limit
    \\  23  evaluation error while checking an observation
    \\  98  stopped at -maxmem
    \\
;

const mbt_usage =
    \\Usage:
    \\  tlz mbt (--cmd CMD | --http URL) [options] SPEC[.tlz|.tla]
    \\
    \\Active Model-Based Testing: drives a real service through an NDJSON stdin/stdout
    \\or HTTP adapter, live dual-checking LAWS (invariants + always_step) and model
    \\conformance via O(1) direct action binding.
    \\
    \\Options:
    \\  --cmd CMD                shell command for NDJSON stdin/stdout test harness
    \\  --http URL               HTTP POST endpoint URL for JSON test harness
    \\  --runs N                 number of test episodes (default: 100)
    \\  --depth N                max steps per episode (default: 50)
    \\  --seed N                 base PRNG seed (default: 1)
    \\  --guided                 coverage-guided & witness-directed action scheduler
    \\  --shrink                 run causal-aware trace shrinker with flake detection
    \\  --replay FILE            replay a saved .tlz-repro/*.jsonl file deterministically
    \\  --repro-dir DIR          directory for saved reproducers (default: .tlz-repro)
    \\  --no-repro               do not save a reproducer file on failure
    \\  --require-lock           require valid .tlz.lock (exit 14 if missing or tampered)
    \\  --require-all-actions    fail (exit 15) if any spec action was never accepted
    \\  --require-all-fields     fail (exit 15) if any observable field was never returned
    \\  --require-witnesses      fail (exit 15) if any .tlz witness was never reached
    \\  -profile NAME            select named `check NAME:` profile in a .tlz spec
    \\  -config FILE|-           cfg file (default: SPEC.cfg)
    \\  -const NAME=VALUE        override CONSTANT from cfg (repeatable; alias: -D)
    \\  -timeout SECS            stop after SECS seconds (exit 98)
    \\  -maxmem SIZE|PCT         stop if RSS exceeds SIZE or % of RAM (exit 98)
    \\  -trace-diff              print only changed variables in counterexample traces
    \\  -dumpTrace FMT FILE      export failing trace (`itf`, `dot`, or `mermaid`)
    \\  -json                    print schema-2 JSON result
    \\  -v                       show per-action coverage summary
    \\
    \\Exit codes:
    \\  0    all MBT episodes passed
    \\  12   a safety `law` / INVARIANT was violated by the real app
    \\  13   an `always_step` / action property was violated by the real app
    \\  14   .tlz.lock missing (--require-lock) or tampered
    \\  15   coverage gate (--require-all-actions / --require-all-fields / --require-witnesses) failed
    \\  20   app transition diverged from model (non-conforming)
    \\  98   stopped at -timeout or -maxmem
    \\  255  harness or evaluation error
    \\
;

const testgen_usage =
    \\Usage:
    \\  tlz testgen [options] SPEC[.tla|.tlz]
    \\
    \\Generate a compact suite of test traces maximizing action or branch coverage,
    \\exported as JSON Lines (compatible with `tlz conform`) or Apalache ITF JSON.
    \\
    \\Options:
    \\  -coverage-target actions|branches  coverage objective (default: actions)
    \\  -maxtraces N                       maximum traces to export (default: 20)
    \\  -maxdepth N                        maximum BFS / walk depth (default: 30)
    \\  -maxstates N                       maximum states explored in BFS (default: 200000)
    \\  -seed N                            PRNG seed for tie-breaking & walks (default: 1)
    \\  -format jsonl|itf                  trace format (default: jsonl)
    \\  -out DIR                           directory to write trace files
    \\  -config FILE|-                     cfg file (default: SPEC.cfg)
    \\  -profile NAME                      select named `check NAME:` profile in .tlz
    \\  -const NAME=VALUE                  override CONSTANT from cfg (repeatable; alias: -D)
    \\  -I DIR                             add directory to module search path
    \\  -timeout SECS                      stop after SECS seconds
    \\  -maxmem SIZE|PCT                   stop if RSS exceeds SIZE or % of RAM
    \\  -json                              print schema-2 JSON result
    \\
;

const diff_usage =
    \\Usage:
    \\  tlz diff [options] OLD_SPEC NEW_SPEC
    \\
    \\Compare two versions of a TLA+ or .tlz specification: structural diff
    \\(constants, variables, invariants, actions), state-space & action-coverage diff,
    \\and optional refinement check (--check-refinement).
    \\
    \\Options:
    \\  --check-refinement       verify every initial state & non-stuttering step of NEW is allowed by OLD
    \\  -config FILE             cfg file applied to both specs (default: each spec's own .cfg)
    \\  -config-old FILE         cfg file for OLD_SPEC
    \\  -config-new FILE         cfg file for NEW_SPEC
    \\  -profile NAME            select named `check NAME:` profile in .tlz specs
    \\  -const NAME=VALUE        override CONSTANT from cfg (repeatable; alias: -D)
    \\  -I DIR                   add directory to module search path
    \\  -workers N | auto        worker threads
    \\  -deadlock                do not check for deadlock
    \\  -maxstates N             bound BFS exploration to N distinct states
    \\  -maxdepth N              bound BFS exploration to depth N
    \\  -timeout SECS            stop after SECS seconds (exit 98)
    \\  -maxmem SIZE|PCT         stop if RSS exceeds SIZE or % of RAM (exit 98)
    \\  -json                    print schema-2 JSON result
    \\
    \\Exit codes:
    \\  0   diff completed (and refinement holds if --check-refinement was given)
    \\  13  refinement violated (--check-refinement)
    \\  98  stopped at a bound (-timeout, -maxstates, -maxdepth, -maxmem)
    \\
;

const eval_usage =
    \\Usage:
    \\  tlz eval [-config FILE|-] [-const NAME=VALUE]... [-I DIR] [-state STATE] [--why-not] [-json] SPEC 'EXPR'
    \\
    \\Evaluate a TLA+ expression using SPEC's definitions and its cfg's constants.
    \\
    \\  Without -state: EXPR is a constant expression.
    \\  With -state:    EXPR is evaluated in that state (a state predicate, a value,
    \\                  or an action such as Next or Send("a"), whose successors are listed).
    \\  --why-not:      when an action has no successors, report the failing guard conjuncts.
    \\
    \\  STATE is either a TLA+ predicate (`x = 1 /\ y = <<>>`) or a JSON object:
    \\  a trace step from `tlz -json` (its "stateText", else "state"), or {"x": 1, ...}.
    \\
;

const Mode = enum { auto, interp, compiled };

const Opts = struct {
    workers: usize,
    cfg_path: ?[]const u8 = null,
    cfg_content: ?[]const u8 = null,
    const_overrides: []const []const u8 = &.{},
    spec: ?[]const u8 = null,
    emit_dir: ?[]const u8 = null,
    budget: ?f64 = null,
    json: bool = false,
    json_agent: bool = false,
    no_config: bool = false,
    no_deadlock: bool = false,
    collect_all: bool = false,
    static_mode: bool = false,
    watch_mode: bool = false,
    propose_law: ?[]const u8 = null,
    summary_md_out: ?[]const u8 = null,
    timeout_set: bool = false,
    max_mem_set: bool = false,
    workers_set: bool = false,
    max_states_set: bool = false,
    test_cmd: bool = false,
    init_harness_lang: ?codegen.Lang = null,
    test_gen_dir: ?[]const u8 = null,
    build_mode: bool = false,
    build_lang: ?[]const u8 = null,
    fmt_check: bool = false,
    eval_find_path: bool = false,
    eval_inspect_state: bool = false,
    mbt_probe_disabled: u32 = 0,
    mbt_no_probe_disabled: bool = false,
    mbt_strict_error_order: bool = false,
    mbt_export_repro: ?mbt.ExportReproLang = null,
    lock_status_hint: bool = false,
    lock_propose_hint: bool = false,
    studio_html_out: ?[]const u8 = null,
    mode: Mode = .auto,
    fast: bool = true,
    auto_symmetry: bool = false,
    auto_canonicalize: bool = false,
    por: bool = false,
    verbose: bool = false,
    coverage: bool = false,
    conform: bool = false,
    trace: ?[]const u8 = null,
    hidden: u32 = 0,
    stutter: bool = false,
    behavior: bool = false,
    limit: usize = 100000,
    noconstraints: bool = false,
    max_states: ?u64 = null,
    max_depth: ?u64 = null,
    timeout: ?f64 = null,
    deadline_ns: ?i96 = null,
    max_mem: ?[]const u8 = null,
    max_mem_bytes: ?u64 = null,
    no_vm: bool = false,
    require_all_actions: bool = false,
    require_all_fields: bool = false,
    require_witnesses: bool = false,
    progress: bool = false,
    eval_mode: bool = false,
    eval_expr: ?[]const u8 = null,
    eval_state: ?[]const u8 = null,
    why_not: bool = false,
    inspect: bool = false,
    lint_mode: bool = false,
    trace_diff: bool = false,
    dump_trace_fmt: ?[]const u8 = null,
    dump_trace_path: ?[]const u8 = null,
    simulate: bool = false,
    sim_cmd: bool = false,
    sim_guided: bool = false,
    sim_num: u64 = 1000,
    sim_depth: u64 = 100,
    seed: ?u64 = null,
    mbt_mode: bool = false,
    mbt_cmd: ?[]const u8 = null,
    mbt_http: ?[]const u8 = null,
    mbt_runs: u64 = 100,
    mbt_depth: u64 = 50,
    mbt_shrink: bool = false,
    mbt_replay: ?[]const u8 = null,
    mbt_repro_dir: []const u8 = ".tlz-repro",
    mbt_no_repro: bool = false,
    search_paths: []const []const u8 = &.{},
    profile: ?[]const u8 = null,
    require_lock: bool = false,
    strict_pack: bool = false,
    verdict: bool = false,
    no_witness: bool = false,
    emit_tla: bool = false,
    emit_tla_out: ?[]const u8 = null,
    audit_mode: bool = false,
    audit_mutate: bool = false,
    max_mutants: usize = 32,
    mutant_max_states: u64 = 100_000,
    mutant_timeout: f64 = 5.0,
    explain_mode: bool = false,
    viz_mode: bool = false,
    studio_mode: bool = false,
    studio_port: u16 = 7420,
    viz_repro: ?[]const u8 = null,
    lock_mode: bool = false,
    lock_status_mode: bool = false,
    fmt_mode: bool = false,
    fmt_write: bool = false,
    testgen_mode: bool = false,
    testgen_target: testgen.Target = .actions,
    testgen_max_traces: usize = 20,
    testgen_fmt: testgen.Format = .jsonl,
    diff_mode: bool = false,
    diff_check_refinement: bool = false,
    diff_cfg_old: ?[]const u8 = null,
    diff_cfg_new: ?[]const u8 = null,
    inductive_type: ?[]const u8 = null,
    inv_overrides: []const []const u8 = &.{},

    fn toPrep(o: *const Opts) prep.Opts {
        return .{
            .spec = o.spec,
            .cfg_path = o.cfg_path,
            .cfg_content = o.cfg_content,
            .const_overrides = o.const_overrides,
            .workers = o.workers,
            .no_deadlock = o.no_deadlock or o.inductive_type != null,
            .simulate = o.simulate,
            .seed = o.seed,
            .eval_mode = o.eval_mode,
            .eval_expr = o.eval_expr,
            .eval_state = o.eval_state,
            .search_paths = o.search_paths,
            .auto_symmetry = o.auto_symmetry,
            .auto_canonicalize = o.auto_canonicalize,
            .por = o.por,
            .profile = o.profile,
            .require_lock = o.require_lock,
            .strict_pack = o.strict_pack,
            .inductive_type = o.inductive_type,
            .inv_overrides = o.inv_overrides,
        };
    }
};

fn loadStdinCfg(a: std.mem.Allocator, io: std.Io, o: *Opts, rep: Rep) !?u8 {
    const cp = o.cfg_path orelse return null;
    if (!std.mem.eql(u8, cp, "-")) return null;
    if (o.conform and o.trace != null and std.mem.eql(u8, o.trace.?, "-")) {
        return rep.failAt("config", 151, .{ .hint = "pass a file path for either -config or -trace when streaming the other from stdin" }, "cannot read both -config and -trace from stdin", .{});
    }
    var inbuf: [16 * 1024]u8 = undefined;
    var stdin_r = std.Io.File.stdin().reader(io, &inbuf);
    o.cfg_content = stdin_r.interface.allocRemaining(a, .limited(1 << 22)) catch |e|
        return rep.failAt("config", 151, .{ .file = "<stdin>" }, "cannot read configuration from stdin ({s})", .{@errorName(e)});
    return null;
}

const InterpRunOpts = struct {
    budget: ?f64 = null,
    over: ?*bool = null,
    budget_stats: ?*check.Stats = null,
    path_note: ?[]const u8 = null,
    fallback_reason: ?[]const u8 = null,
    no_zig_budget: ?f64 = null,
    /// the compiled checker being built alongside
    build: ?*const cache.Background = null,
    skip_inductive_base: bool = false,
};

/// Base-case check for `-inductive`: verifies `Init => Inv` on every initial state
/// of `orig_init`. Returns `null` if base case holds, or an exit code if violated/errored.
fn checkInductiveBase(a: std.mem.Allocator, io: std.Io, o: *const Opts, pr: *Prep) !?u8 {
    if (!pr.inductive) return null;
    const orig_init = pr.orig_init orelse return null;
    const saved_init = pr.p.init;
    pr.p.init = orig_init;
    defer pr.p.init = saved_init;

    const t0 = std.Io.Timestamp.now(io, .awake);
    const res = check.run(&pr.p, .{
        .threads = o.workers,
        .check_deadlock = false,
        .io = io,
        .max_depth = 1,
        .max_states = o.max_states,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
    }) catch |e| {
        const rep = Rep{ .a = a, .io = io, .json = o.json };
        return rep.fail("semantic", 255, "{s}", .{@errorName(e)});
    };
    if (res.outcome == .ok or (res.outcome == .bound and res.bound == .maxdepth)) return null;

    const secs = format.secsSince(io, t0);
    const code = format.exitCode(res);
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    const w = &fw.interface;
    if (o.json) {
        try format.jsonResult(a, w, &pr.p, res, false, .{
            .path = "interp",
            .secs = secs,
            .spath = pr.spath,
            .inductive = true,
        });
    } else if (res.outcome == .invariant) {
        try w.print("Error: Inductive base case failed: Invariant {s} is violated by Init.\n", .{res.bad_invariant});
        if (res.trace) |tr| {
            try format.printTraceText(a, w, &pr.p, tr, res.trace_labels);
        } else if (res.bad_state) |bs| {
            for (bs, pr.p.m.variables) |v, name| {
                try w.print("/\\ {s} = ", .{name});
                try V.format(v, pr.p.intern.names.items, w);
                try w.writeByte('\n');
            }
        }
    } else if (res.outcome == .eval_error) {
        try w.print("Error: {s}\n", .{res.err_msg});
    } else {
        try w.print("Inductive base case check stopped early ({s}).\n", .{@tagName(res.bound)});
    }
    try w.flush();
    return code;
}

fn note(o: *const Opts, comptime fmt: []const u8, args: anytype) void {
    if (!o.json or o.verbose) std.debug.print("tlz: " ++ fmt ++ "\n", args);
}

fn runInterp(
    a: std.mem.Allocator,
    io: std.Io,
    o: *const Opts,
    pr: *Prep,
    ro: InterpRunOpts,
) !u8 {
    const t0 = std.Io.Timestamp.now(io, .awake);
    if (!ro.skip_inductive_base and pr.inductive) {
        if (try checkInductiveBase(a, io, o, pr)) |brc| return brc;
    }
    const p = &pr.p;
    const live: ?*const L.Live = if (pr.prop_nodes.len > 0) &pr.live else null;
    var eff_workers = o.workers;
    var sw_reason: ?[]const u8 = null;
    if (pr.order_dep_builtin) |bname| {
        if (eff_workers > 1) {
            eff_workers = 1;
            p.workers = 1;
            sw_reason = bname;
            if (ro.over == null) note(o, "{s} depends on exploration order; using 1 worker", .{bname});
        }
    }
    if (ro.over == null and !o.json) std.debug.print("tlz: checking {s} with {s} on {d} worker(s)\n", .{ pr.spath, pr.cpath, eff_workers });
    var pp = format.ProgressPrinter{ .io = io, .json = o.json, .t0 = t0 };
    const res = check.run(p, .{
        .threads = eff_workers,
        .check_deadlock = pr.check_deadlock,
        .io = io,
        .budget_s = ro.budget,
        .give_up = if (ro.build) |b| &b.ready else null,
        .live = live,
        .coverage = o.coverage,
        .max_states = o.max_states,
        .max_depth = if (pr.inductive) @as(u64, 2) else o.max_depth,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
        .no_vm = o.no_vm,
        .progress = if (o.progress) pp.hook() else null,
    }) catch |e| {
        const rep = Rep{ .a = a, .io = io, .json = o.json };
        return rep.fail("semantic", 255, "{s}", .{@errorName(e)});
    };
    if (res.outcome == .budget) if (ro.over) |f| {
        f.* = true;
        if (ro.budget_stats) |bs| bs.* = .{ .depth = res.depth, .generated = res.generated, .distinct = res.distinct, .queue = res.queue_left };
        return 99;
    };
    const secs = format.secsSince(io, t0);
    const ind_ok = pr.inductive and res.outcome == .bound and res.bound == .maxdepth;
    const is_cti = pr.inductive and res.outcome == .invariant and res.trace != null and res.trace.?.len >= 2;
    const code: u8 = if (ind_ok) 0 else format.exitCode(res);
    var fb_reason = ro.fallback_reason;
    if (fb_reason == null) if (ro.no_zig_budget) |nb| {
        if (secs >= nb * 0.95) {
            fb_reason = "zig-not-found";
            note(o, "zig not found in PATH: ran in interpreter only (install Zig to compile large specs)", .{});
        }
    };
    if (ro.build) |b| if (b.failed.load(.acquire)) {
        fb_reason = "zig-build-failed";
        if (b.err) |ze| note(o, "zig build failed ({s}): the interpreter went on", .{ze});
    };
    if (ro.path_note) |n| note(o, "{s}", .{n});
    if (o.dump_trace_fmt) |dfmt| if (o.dump_trace_path) |dpath| {
        const tr_opt: ?[]const []const V.Value = res.trace orelse if (res.bad_state) |b| blk: {
            const one = try a.alloc([]const V.Value, 1);
            one[0] = b;
            break :blk one;
        } else null;
        if (tr_opt) |tr| {
            format.dumpTraceFile(a, io, dfmt, dpath, p, tr, res.trace_labels, res.back_to) catch |e| {
                const rep = Rep{ .a = a, .io = io, .json = o.json };
                return rep.fail("config", 151, "cannot write {s} trace to {s}: {s}", .{ dfmt, dpath, @errorName(e) });
            };
        }
    };

    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    const w = &fw.interface;
    if (o.json) {
        try format.jsonResult(a, w, p, res, o.coverage, .{
            .path = "interp",
            .secs = secs,
            .spath = pr.spath,
            .single_worker_reason = sw_reason,
            .fallback_reason = fb_reason,
            .inductive = pr.inductive,
        });
        try w.flush();
        return code;
    }
    const module = &p.m;
    if (ind_ok) {
        try w.print("Inductive check completed. All 1-step transitions preserve the invariant.\n", .{});
    } else switch (res.outcome) {
        .ok => try w.print("Model checking completed. No error has been found.\n", .{}),
        .invariant, .deadlock => {
            if (res.outcome == .invariant) {
                if (is_cti) {
                    try w.print("Error: Inductive invariant {s} is violated (CTI).\n", .{res.bad_invariant});
                } else {
                    try w.print("Error: Invariant {s} is violated.\n", .{res.bad_invariant});
                }
            } else {
                try w.print("Error: Deadlock reached.\n", .{});
            }
            if (res.trace) |trace| {
                try w.print("Error: The behavior up to this point is:\n", .{});
                if (o.trace_diff) try format.printTraceDiff(a, w, p, trace, res.trace_labels) else try format.printTraceText(a, w, p, trace, res.trace_labels);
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
                .recoverable => try w.print("Error: Recoverability property {s} is violated (unrecoverable state reached).\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                .within_leadsto, .within_eventually => try w.print("Error: Step-bounded deadline property {s} is violated.\nError: The behavior up to this point is:\n\n", .{res.bad_invariant}),
                else => try w.print("Error: Temporal properties were violated.\nProperty {s} is violated.\n\nError: The following behavior constitutes a counter-example:\n\n", .{res.bad_invariant}),
            }
            if (o.trace_diff) {
                try format.printTraceDiff(a, w, p, res.trace.?, res.trace_labels);
            } else {
                for (res.trace.?, 0..) |st, k| {
                    try w.print("State {d}: {s}\n", .{ k + 1, if (k == 0) "<Initial predicate>" else "<Next>" });
                    for (st, module.variables) |v, name| {
                        try w.print("/\\ {s} = ", .{name});
                        try V.format(v, p.intern.names.items, w);
                        try w.print("\n", .{});
                    }
                    try w.print("\n", .{});
                }
            }
            if (res.back_to) |k| try w.print("Back to state {d}: <Next>\n\n", .{k + 1});
            if (res.stutter) try w.print("Stuttering\n\n", .{});
            if (res.jumped) try w.print("Note: {s}.\n\n", .{rt.jumped_note});
        },
        .budget, .bound => {
            if (res.outcome == .bound and res.bound == .maxmem) {
                var pbuf: [32]u8 = undefined;
                var mbuf: [32]u8 = undefined;
                try w.print("Search stopped early (-maxmem {s} reached, RSS {s}): no error was found in the states explored so far, but not every state was explored.\n", .{ rt.formatMemBytes(&mbuf, res.max_mem_bytes), rt.formatMemBytes(&pbuf, res.peak_rss_bytes) });
            } else {
                const why = switch (res.bound) {
                    .maxstates => "-maxstates reached",
                    .maxdepth => "-maxdepth reached",
                    .timeout => "-timeout reached",
                    .maxmem => "-maxmem reached",
                    .none => "over the -budget",
                };
                try w.print("Search stopped early ({s}): no error was found in the states explored so far, but not every state was explored.\n", .{why});
            }
        },
        .eval_error => {
            const fl = ast.fileLine(p.src_files, pr.spath, res.err_line);
            try w.print("Error: {s}:{d}: {s}\n", .{ fl.file, fl.line, res.err_msg });
            if (res.trace) |trace| {
                try w.print("Error: The error happened while expanding the last state of this behavior:\n", .{});
                if (o.trace_diff) try format.printTraceDiff(a, w, p, trace, res.trace_labels) else try format.printTraceText(a, w, p, trace, res.trace_labels);
            }
        },
    }
    if (o.coverage) {
        var never: std.ArrayList([]const u8) = .empty;
        const lines = try format.coverageReport(a, p, res, &never);
        try w.print("The coverage statistics (per action: distinct new states found, successors generated):\n", .{});
        for (lines) |l| try w.print("  <{s}>: {d} new, {d} generated\n", .{ l.name, l.distinct, l.generated });
        for (never.items) |nm| try w.print("Warning: action <{s}> was never enabled (it produced no successor state).\n", .{nm});
    }
    try w.print("{d} states generated, {d} distinct states found, {d} states left on queue.\n", .{ res.generated, res.distinct, res.queue_left });
    try w.print("The depth of the complete state graph search is {d}.\n", .{res.depth});
    const rate: f64 = if (secs > 0) @as(f64, @floatFromInt(res.generated)) / secs / 1e6 else 0;
    try w.print("Finished in {d:.2} s ({d:.1} M states/s).\n", .{ secs, rate });
    try w.flush();
    return code;
}

fn runSim(a: std.mem.Allocator, io: std.Io, o: *const Opts, pr: *Prep, fallback_reason: ?[]const u8) !u8 {
    const t0 = std.Io.Timestamp.now(io, .awake);
    if (pr.inductive) {
        if (try checkInductiveBase(a, io, o, pr)) |brc| return brc;
    }
    const p = &pr.p;
    const eff_depth: u64 = if (pr.inductive) 1 else o.sim_depth;
    const seed = o.seed orelse blk: {
        var b: [8]u8 = undefined;
        io.random(&b);
        break :blk std.mem.readInt(u64, &b, .little) >> 11;
    };
    var pp = format.ProgressPrinter{ .io = io, .json = o.json, .t0 = t0 };
    const res = try sim.run(p, .{
        .num = o.sim_num,
        .depth = eff_depth,
        .seed = seed,
        .check_deadlock = pr.check_deadlock,
        .io = io,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
        .workers = o.workers,
        .progress = if (o.progress) pp.hook() else null,
        .guided = o.sim_guided,
    }, a);
    const secs = format.secsSince(io, t0);
    const code: u8 = switch (res.outcome) {
        .ok => 0,
        .invariant => 12,
        .deadlock => 11,
        .eval_error => 255,
        .timeout, .maxmem => 98,
    };
    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    const w = &fw.interface;
    if (o.json) {
        const sim_is_cti = pr.inductive and res.outcome == .invariant and res.trace != null and res.trace.?.len >= 2;
        try w.writeAll("{\"status\":");
        try w.writeAll(switch (res.outcome) {
            .ok => "\"ok\"",
            .invariant => if (sim_is_cti) "\"cti\"" else if (res.trace != null and res.trace.?.len == 1) "\"invariant-init\"" else "\"invariant\"",
            .deadlock => "\"deadlock\"",
            .eval_error => "\"error\"",
            .timeout => "\"incomplete\",\"reason\":\"timeout\"",
            .maxmem => "\"incomplete\",\"reason\":\"maxmem\"",
        });
        if (res.outcome == .maxmem) {
            try w.print(",\"peakRssBytes\":{d},\"maxMemBytes\":{d}", .{ res.peak_rss_bytes, res.max_mem_bytes });
        }
        if (res.outcome == .invariant) {
            try w.writeAll(",\"name\":");
            try rt.jsonStr(w, res.name);
        }
        if (res.outcome == .eval_error) {
            const fl = ast.fileLine(p.src_files, pr.spath, res.err_line);
            try w.writeAll(",\"message\":");
            try rt.jsonStr(w, res.err_msg);
            try w.writeAll(",\"file\":");
            try rt.jsonStr(w, fl.file);
            if (res.err_line > 0) try w.print(",\"line\":{d}", .{fl.line});
        }
        try w.print(",\"mode\":\"simulate\",\"generated\":{d},\"distinct\":-1,\"queue\":-1,\"depth\":{d},\"traces\":{d},\"seed\":{d}", .{ res.generated, res.depth, res.traces, res.seed });
        if (res.guided) try w.print(",\"guided\":true,\"coverageBuckets\":{d}", .{res.coverage_buckets});
        if (res.outcome == .maxmem) {
            var mbuf: [32]u8 = undefined;
            try w.print(",\"hint\":\"Memory limit ({s}) reached. Try -reduce, narrower constants/bounds, or -maxstates.\"", .{rt.formatMemBytes(&mbuf, res.max_mem_bytes)});
        } else if (res.outcome == .ok or res.outcome == .timeout)
            try w.writeAll(",\"hint\":\"simulation samples random behaviours: no error in them is not a proof that the spec is correct. Run without -simulate (with -maxstates or -timeout if the state space is large) for a full check\"");
        if (pr.prop_nodes.len > 0) {
            try w.writeAll(",\"propertiesNotChecked\":[");
            for (pr.cfg.properties.items, 0..) |nm, k| {
                if (k > 0) try w.writeByte(',');
                try rt.jsonStr(w, nm);
            }
            try w.writeByte(']');
        }
        if (res.trace) |tr| try format.writeTrace(a, w, p, tr, res.labels);
        if (fallback_reason) |reason| {
            try w.writeAll(",\"fallbackReason\":");
            try rt.jsonStr(w, reason);
        }
        if (pr.inductive) try w.writeAll(",\"inductive\":true");
        try w.print(",\"path\":\"interp\",\"elapsed\":{d:.3}", .{secs});
        try format.jsonTail(w);
        try w.writeAll("}\n");
        try w.flush();
        return code;
    }
    if (res.guided) {
        try w.print("Running coverage-guided simulation with seed {d}: up to {d} behaviors of up to {d} steps ({d} coverage bucket(s)).\n", .{ res.seed, o.sim_num, o.sim_depth, res.coverage_buckets });
    } else {
        try w.print("Running random simulation with seed {d}: up to {d} behaviors of up to {d} steps.\n", .{ res.seed, o.sim_num, o.sim_depth });
    }
    if (pr.prop_nodes.len > 0) try w.print("Warning: PROPERTIES are not checked in simulation.\n", .{});
    switch (res.outcome) {
        .ok => try w.print("No error was found in {d} behaviors (this samples the state space; it is not a proof).\n", .{res.traces}),
        .timeout => try w.print("Stopped at -timeout after {d} behaviors: no error was found (not a proof).\n", .{res.traces}),
        .maxmem => {
            var mbuf: [32]u8 = undefined;
            try w.print("Stopped at -maxmem ({s}) after {d} behaviors: no error was found (not a proof).\n", .{ rt.formatMemBytes(&mbuf, res.max_mem_bytes), res.traces });
        },
        .invariant => if (pr.inductive)
            try w.print("Error: Inductive invariant {s} is violated (CTI).\nError: The counterexample to induction is:\n", .{res.name})
        else
            try w.print("Error: Invariant {s} is violated.\nError: The behavior up to this point is:\n", .{res.name}),
        .deadlock => try w.print("Error: Deadlock reached.\nError: The behavior up to this point is:\n", .{}),
        .eval_error => {
            const fl = ast.fileLine(p.src_files, pr.spath, res.err_line);
            try w.print("Error: {s}:{d}: {s}\n", .{ fl.file, fl.line, res.err_msg });
        },
    }
    if (res.trace) |tr| {
        if (o.trace_diff) try format.printTraceDiff(a, w, p, tr, res.labels) else try format.printTraceText(a, w, p, tr, res.labels);
    }
    try w.print("The number of states generated: {d}\nSimulation using seed {d}\nFinished in {d:.2} s.\n", .{ res.generated, res.seed, secs });
    try w.flush();
    return code;
}

fn hybrid(init: std.process.Init, o: *Opts) !u8 {
    const io = init.io;
    const t_run = std.Io.Timestamp.now(io, .awake);
    const rep = Rep{ .a = init.arena.allocator(), .io = io, .json = o.json };
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const cache_dir = try cache.cacheDir(a, io, init.environ_map);
    var fast_key: ?[32]u8 = null;
    const is_tlz = if (o.spec) |sp| std.mem.endsWith(u8, sp, ".tlz") else false;
    if (!is_tlz and !o.strict_pack and !o.require_lock and o.inductive_type == null and o.inv_overrides.len == 0) if (o.spec) |sp| {
        if (cache.lookupFastCache(a, io, cache_dir, sp, o.cfg_path, o.cfg_content, o.no_deadlock, o.auto_symmetry, o.auto_canonicalize, o.por, o.search_paths, o.const_overrides, &fast_key)) |hit| {
            note(o, "path=compiled (fast-cached)", .{});
            const sim_seed = o.seed orelse blk: {
                var sb: [8]u8 = undefined;
                io.random(&sb);
                break :blk std.mem.readInt(u64, &sb, .little) >> 11;
            };
            const rc = try cache.runBinary(a, io, .{
                .workers = o.workers,
                .json = o.json,
                .progress = o.progress,
                .fast = o.fast,
                .trace_diff = o.trace_diff,
                .simulate = o.simulate,
                .sim_guided = o.sim_guided,
                .sim_num = o.sim_num,
                .sim_depth = o.sim_depth,
                .sim_seed = sim_seed,
                .max_states = o.max_states,
                .max_depth = o.max_depth,
                .deadline_ns = o.deadline_ns,
                .max_mem_bytes = o.max_mem_bytes,
            }, hit.bin, hit.consts, hit.spath, hit.src_files);
            if (rc != 97) return rc;
            if (cache.takeSpill(a, io, hit.consts)) |at| cache.saveSpill(a, io, cache_dir, std.fs.path.basename(std.fs.path.dirname(hit.bin).?), at);
        }
    };

    const epr = try a.create(Prep);
    const pc = try prep.prepare(a, io, o.toPrep(), rep, epr);
    if (pc != 0) return pc;
    defer epr.deinit();
    if (epr.inductive) {
        if (try checkInductiveBase(a, io, o, epr)) |brc| return brc;
    }
    if (!o.no_witness and !o.simulate and !epr.inductive) {
        if (try checkWitnessGate(a, io, o, epr)) |wrc| return wrc;
    }
    if (epr.auto_sym_orbits > 0) note(o, "auto-symmetry: {d} orbit(s)", .{epr.auto_sym_orbits});
    logReductionNotes(o, epr);
    if (epr.p.init.data == .boolean and !epr.p.init.data.boolean) return runInterp(a, io, o, epr, .{});

    while (true) {
        if (try hybridRun(init, o, a, rep, epr, cache_dir, fast_key, t_run)) |rc| return rc;
    }
}

/// The part of `hybrid` after the front end. Null: the compiled spec met a value
/// its state layout does not hold. That is noted in the cache, so the next call
/// takes a wider layout.
fn hybridRun(init: std.process.Init, o: *Opts, a: std.mem.Allocator, rep: Rep, epr: *Prep, cache_dir: []const u8, fast_key: ?[32]u8, t_run: std.Io.Timestamp) !?u8 {
    const io = init.io;
    const mcpu = cache.targetMcpu(init.environ_map);
    var why: []const u8 = "";
    const settled = try prep.settle(a, io, epr, cache_dir, mcpu, &why);
    if (settled == null and why.len == 0) return try leaveCompiled(a, io, o, epr);
    if (settled == null) {
        if (o.strict_pack and epr.strict_pack_err) return rep.fail("semantic", 150, "{s}", .{why});
        if (o.mode == .compiled) return rep.fail("semantic", 150, "cannot compile {s}: {s}", .{ epr.spath, why });
        note(o, "path=interp (not compiled: {s})", .{why[0..@min(why.len, 120)]});
        if (o.simulate) return try runSim(a, io, o, epr, null);
        return try runInterp(a, io, o, epr, .{});
    }
    const e = settled.?.em;
    const hash = settled.?.hash;
    const cached_bin = try std.fmt.allocPrint(a, "{s}/{s}/spec", .{ cache_dir, hash });
    const cwd = std.Io.Dir.cwd();

    var bin: ?[]const u8 = null;
    var how: []const u8 = "path=compiled (cached)";
    var budget_stats: check.Stats = .{ .depth = 0, .generated = 0, .distinct = 0, .queue = 0 };
    if (cache.exists(io, cached_bin)) {
        bin = cached_bin;
    } else {
        if (!cache.zigInPath(a, io, init.environ_map)) {
            if (o.mode == .compiled) return rep.failAt("semantic", 150, .{
                .hint = "install Zig (https://ziglang.org/download/) in PATH, or rerun with -interp",
            }, "zig was not found in PATH; cannot build the compiled checker", .{});
            if (o.simulate) {
                note(o, "zig not found in PATH: running simulation in interpreter only (install Zig to compile large specs)", .{});
                return try runSim(a, io, o, epr, "zig-not-found");
            }
            return try runInterp(a, io, o, epr, .{ .no_zig_budget = o.budget orelse 2.0 });
        }
        var build_s: f64 = 0;
        var built_alongside = false;
        if (o.mode == .auto and !o.simulate) {
            var arena2 = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer arena2.deinit();
            const a2 = arena2.allocator();
            const ipr = try a2.create(Prep);
            const pc2 = try prep.prepare(a2, io, o.toPrep(), rep, ipr);
            if (pc2 != 0) return pc2;
            defer ipr.deinit();
            var over = false;
            // An explicit -budget runs one after the other: the interpreter for
            // that long, then the build.
            const bg: ?*cache.Background = if (o.budget != null) null else blk: {
                const b = try a.create(cache.Background);
                b.* = .{ .io = io, .cache_dir = cache_dir, .hash = hash, .em = e, .mcpu = mcpu, .deadline_ns = o.deadline_ns };
                b.start();
                break :blk b;
            };
            errdefer if (bg) |b| b.stop();
            const code = try runInterp(a2, io, o, ipr, .{
                .budget = o.budget,
                .over = &over,
                .budget_stats = &budget_stats,
                .path_note = "path=interp",
                .skip_inductive_base = true,
                .build = bg,
            });
            if (!over) {
                if (bg) |b| b.stop();
                return code;
            }
            if (bg) |b| {
                b.join();
                bin = b.bin;
                build_s = b.build_s;
                built_alongside = true;
            }
        }
        if (!built_alongside and !cache.haveZig(io)) {
            if (o.mode == .compiled) return rep.failAt("semantic", 150, .{
                .hint = "install Zig (https://ziglang.org/download/) in PATH, or rerun with -interp",
            }, "zig was not found in PATH; cannot build the compiled checker", .{});
            note(o, "zig not found in PATH: using the interpreter only (install Zig to compile large specs)", .{});
            if (o.simulate) return try runSim(a, io, o, epr, "zig-not-found");
            return try runInterp(a, io, o, epr, .{ .fallback_reason = "zig-not-found" });
        }
        const t0 = std.Io.Timestamp.now(io, .awake);
        cwd.createDirPath(io, cache_dir) catch {};
        var zig_err: ?[]const u8 = null;
        if (!built_alongside) {
            bin = try cache.buildBinary(a, io, cache_dir, hash, e, mcpu, o.deadline_ns, null, &zig_err);
            build_s = format.secsSince(io, t0);
        }
        if (bin == null and o.deadline_ns != null and std.Io.Timestamp.now(io, .awake).nanoseconds >= o.deadline_ns.?) {
            return cache.timedOutBuilding(rep, o.json, budget_stats, format.secsSince(io, t_run));
        }
        if (bin == null) {
            if (o.mode == .compiled) {
                if (zig_err) |ze| {
                    return rep.failAt("semantic", 150, .{
                        .hint = "run again with -interp, or read the generated code with --emit-zig",
                    }, "zig build-exe failed for {s}: {s}", .{ epr.spath, ze });
                }
                return rep.failAt("semantic", 150, .{
                    .hint = "run again with -interp, or read the generated code with --emit-zig",
                }, "zig build-exe failed for {s}", .{epr.spath});
            }
            if (zig_err) |ze| {
                note(o, "zig build failed ({s}): using the interpreter", .{ze});
            } else {
                note(o, "zig build failed: using the interpreter", .{});
            }
            var arena3 = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            defer arena3.deinit();
            const a3 = arena3.allocator();
            const ipr = try a3.create(Prep);
            const pc3 = try prep.prepare(a3, io, o.toPrep(), rep, ipr);
            if (pc3 != 0) return pc3;
            defer ipr.deinit();
            if (o.simulate) return try runSim(a3, io, o, ipr, "zig-build-failed");
            return try runInterp(a3, io, o, ipr, .{ .fallback_reason = "zig-build-failed" });
        }
        how = try std.fmt.allocPrint(a, "path={s}->compiled build={d:.2}s", .{ if (o.mode == .auto) "interp" else "compiled", build_s });
    }
    var sfx: [8]u8 = undefined;
    cache.randomSuffix(io, &sfx);
    cwd.createDirPath(io, cache_dir) catch {};
    const wd = try std.fmt.allocPrint(a, "{s}/run-{s}", .{ cache_dir, sfx });
    cwd.createDirPath(io, wd) catch return rep.fail("semantic", 255, "cannot create {s}", .{wd});
    defer cwd.deleteTree(io, wd) catch {};
    const cpath = try std.fmt.allocPrint(a, "{s}/consts.bin", .{wd});
    cwd.writeFile(io, .{ .sub_path = cpath, .data = e.blob }) catch return rep.fail("semantic", 255, "cannot write {s}", .{cpath});
    if (fast_key) |fk| cache.saveFastCache(a, io, cache_dir, fk, hash, e.blob, epr.p.src_files);
    note(o, "{s}", .{how});
    const sim_seed = o.seed orelse blk: {
        var sb: [8]u8 = undefined;
        io.random(&sb);
        break :blk std.mem.readInt(u64, &sb, .little) >> 11;
    };
    const rc = try cache.runBinary(a, io, .{
        .workers = o.workers,
        .json = o.json,
        .progress = o.progress,
        .fast = o.fast,
        .trace_diff = o.trace_diff,
        .simulate = o.simulate,
        .sim_guided = o.sim_guided,
        .sim_num = o.sim_num,
        .sim_depth = if (epr.inductive) 1 else o.sim_depth,
        .sim_seed = sim_seed,
        .max_states = o.max_states,
        .max_depth = if (epr.inductive) @as(u64, 2) else o.max_depth,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
        .inductive = epr.inductive,
    }, bin.?, cpath, epr.spath, epr.p.src_files);
    if (rc == 97) {
        const spill = cache.takeSpill(a, io, cpath) orelse return try leaveCompiled(a, io, o, epr);
        note(o, "a value does not fit in {s}: compiling with a wider layout", .{try settled.?.comp.spillText(spill)});
        settled.?.spilled(a, io, cache_dir, spill);
        // without the note (a cache that cannot be written) this would not end
        if (cache.readSpill(a, io, cache_dir, hash) == null) return try leaveCompiled(a, io, o, epr);
        return null;
    }
    return rc;
}

/// No layout of the compiled checker holds the spec's values.
fn leaveCompiled(a: std.mem.Allocator, io: std.Io, o: *Opts, epr: *Prep) !u8 {
    note(o, "path=interp (its values do not fit in a compiled layout)", .{});
    if (o.simulate) return runSim(a, io, o, epr, null);
    return runInterp(a, io, o, epr, .{ .skip_inductive_base = true });
}

const known_options = [_][]const u8{ "config", "config-old", "config-new", "profile", "const", "D", "workers", "deadlock", "no-deadlock", "json", "budget", "interp", "compiled", "deterministic", "reduce", "auto-symmetry", "auto-canonicalize", "por", "v", "coverage", "maxstates", "max-states", "maxdepth", "max-depth", "timeout", "maxmem", "max-mem", "progress", "version", "help", "trace", "hidden", "stutter", "behavior", "limit", "noconstraints", "require-all-actions", "require-all-fields", "require-witnesses", "emit-zig", "emit-tla", "out", "simulate", "sim", "guided", "num", "depth", "seed", "I", "dumpTrace", "dump-trace", "why-not", "find-path", "inspect-state", "trace-diff", "difftrace", "require-lock", "strict-pack", "verdict", "no-witness", "mutate", "max-mutants", "mutant-maxstates", "mutant-timeout", "w", "write", "check", "cmd", "http", "runs", "shrink", "replay", "repro-dir", "no-repro", "probe-disabled", "no-probe-disabled", "strict-error-order", "export-repro", "init-harness", "gen", "lang", "html", "port", "repro", "coverage-target", "maxtraces", "format", "check-refinement", "inductive", "inv", "no-daemon", "no-config", "collect-all", "static", "lock-status", "propose-law", "summary-md", "watch", "status", "propose" };
const ignored_with_value = [_][]const u8{ "fp", "metadir", "aril", "lncheck", "store", "checkpoint", "recover", "tool-dir" };
const ignored_flags = [_][]const u8{ "fast", "tool", "terse", "nowarning", "cleanup", "gzip", "continue", "noTE", "generateSpecTE", "colorize" };

fn applyReduceList(o: *Opts, list: []const u8) ?[]const u8 {
    if (list.len == 0) return "";
    var it = std.mem.splitScalar(u8, list, ',');
    while (it.next()) |raw| {
        const part = std.mem.trim(u8, raw, " \t");
        if (std.mem.eql(u8, part, "all")) {
            o.auto_symmetry = true;
            o.auto_canonicalize = true;
            o.por = true;
        } else if (std.mem.eql(u8, part, "none")) {
            o.auto_symmetry = false;
            o.auto_canonicalize = false;
            o.por = false;
        } else if (std.mem.eql(u8, part, "sym") or std.mem.eql(u8, part, "symmetry")) {
            o.auto_symmetry = true;
        } else if (std.mem.eql(u8, part, "dead") or std.mem.eql(u8, part, "canonicalize")) {
            o.auto_canonicalize = true;
        } else if (std.mem.eql(u8, part, "por")) {
            o.por = true;
        } else {
            return part;
        }
    }
    return null;
}

pub fn main(init: std.process.Init) !u8 {
    return realMain(init) catch |e| {
        const args = init.minimal.args.toSlice(init.arena.allocator()) catch return e;
        const json = for (args) |x| {
            if (std.mem.eql(u8, x, "-json") or std.mem.eql(u8, x, "--json") or std.mem.eql(u8, x, "-json=stream") or std.mem.eql(u8, x, "--json=stream") or std.mem.eql(u8, x, "-json=agent") or std.mem.eql(u8, x, "--json=agent")) break true;
        } else false;
        if (!json) return e;
        const rep = Rep{ .a = init.arena.allocator(), .io = init.io, .json = true };
        return rep.failAt("internal", 255, .{ .hint = "this is a bug in tlz; please report it with the spec" }, "internal error: {s}", .{@errorName(e)});
    };
}

fn warnDeprecatedAlias(io: std.Io, old_cmd: []const u8, replacement: []const u8) void {
    var eb: [256]u8 = undefined;
    var ew = std.Io.File.stderr().writerStreaming(io, &eb);
    ew.interface.print("tlz: deprecated alias '{s}' — use '{s}' instead.\n", .{ old_cmd, replacement }) catch return;
    ew.interface.flush() catch {};
}

fn argvHasNewFlag(argv: []const []const u8) bool {
    for (argv) |x| {
        if (std.mem.eql(u8, x, "test") or std.mem.eql(u8, x, "build")) return true;
        if (std.mem.eql(u8, x, "-json=agent") or std.mem.eql(u8, x, "--json=agent") or
            std.mem.eql(u8, x, "--static") or std.mem.eql(u8, x, "--lock-status") or
            std.mem.eql(u8, x, "--propose-law") or std.mem.eql(u8, x, "--mutate") or
            std.mem.eql(u8, x, "--sim") or std.mem.eql(u8, x, "--summary-md") or
            std.mem.eql(u8, x, "--watch") or std.mem.eql(u8, x, "--collect-all") or
            std.mem.eql(u8, x, "--no-config") or std.mem.eql(u8, x, "--find-path") or
            std.mem.eql(u8, x, "--inspect-state") or std.mem.eql(u8, x, "--no-deadlock") or
            std.mem.eql(u8, x, "--max-states") or std.mem.eql(u8, x, "--max-depth") or
            std.mem.eql(u8, x, "--max-mem") or std.mem.eql(u8, x, "--dump-trace") or
            std.mem.eql(u8, x, "-max-states") or std.mem.eql(u8, x, "-max-depth") or
            std.mem.eql(u8, x, "-max-mem") or std.mem.eql(u8, x, "-dump-trace"))
        {
            return true;
        }
    }
    return false;
}

fn realMain(init: std.process.Init) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const args = try init.minimal.args.toSlice(a);

    var o = Opts{ .workers = std.Thread.getCpuCount() catch 1 };
    var paths: std.ArrayList([]const u8) = .empty;
    var inc_paths: std.ArrayList([]const u8) = .empty;
    var const_overrides: std.ArrayList([]const u8) = .empty;
    var inv_overrides: std.ArrayList([]const u8) = .empty;
    if (init.environ_map.get("TLA_LIBRARY")) |lib_env| {
        var it = std.mem.splitScalar(u8, lib_env, ':');
        while (it.next()) |dir| if (dir.len > 0) try inc_paths.append(a, dir);
    }
    var i: usize = 1;
    if (i < args.len and std.mem.eql(u8, args[i], "check")) {
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "test")) {
        o.test_cmd = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "build")) {
        o.build_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "sim")) {
        warnDeprecatedAlias(io, "sim", "tlz check --sim");
        o.simulate = true;
        o.sim_cmd = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "conform")) {
        warnDeprecatedAlias(io, "conform", "tlz test --trace");
        o.conform = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "eval")) {
        o.eval_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "inspect")) {
        warnDeprecatedAlias(io, "inspect", "tlz eval --inspect-state");
        o.inspect = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "lint")) {
        warnDeprecatedAlias(io, "lint", "tlz check --static");
        o.lint_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "audit")) {
        warnDeprecatedAlias(io, "audit", "tlz check --mutate");
        o.audit_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "explain")) {
        warnDeprecatedAlias(io, "explain", "tlz check --summary-md -");
        o.explain_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "viz")) {
        warnDeprecatedAlias(io, "viz", "tlz studio --html FILE");
        o.viz_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "studio")) {
        o.studio_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "lock")) {
        o.lock_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "lock-status")) {
        warnDeprecatedAlias(io, "lock-status", "tlz check --lock-status");
        o.lock_status_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "fmt")) {
        o.fmt_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "mbt")) {
        warnDeprecatedAlias(io, "mbt", "tlz test --cmd/--http");
        o.mbt_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "testgen")) {
        warnDeprecatedAlias(io, "testgen", "tlz test --gen DIR");
        o.testgen_mode = true;
        i += 1;
    } else if (i < args.len and std.mem.eql(u8, args[i], "diff")) {
        o.diff_mode = true;
        i += 1;
    }
    var bad: ?[]const u8 = null;
    var bad_hint: ?[]const u8 = null;
    if (i == 1 and i < args.len and std.mem.eql(u8, args[i], "guide")) {
        var topic: guide.Topic = .tlz;
        var gjson = false;
        for (args[2..]) |gx| {
            if (std.mem.eql(u8, gx, "--tla") or std.mem.eql(u8, gx, "-tla")) topic = .tla else if (std.mem.eql(u8, gx, "--mbt") or std.mem.eql(u8, gx, "-mbt")) topic = .mbt else if (std.mem.eql(u8, gx, "--patterns") or std.mem.eql(u8, gx, "-patterns")) topic = .patterns else if (std.mem.eql(u8, gx, "--tlz") or std.mem.eql(u8, gx, "-tlz")) topic = .tlz else if (std.mem.eql(u8, gx, "-json") or std.mem.eql(u8, gx, "--json")) gjson = true;
        }
        return guide.run(io, topic, gjson);
    }
    if (i == 1 and i < args.len and std.mem.eql(u8, args[i], "mcp")) return mcp.run(io);
    if (i == 1 and i < args.len and std.mem.eql(u8, args[i], "daemon")) return daemon.runCmd(a, io, init.environ_map, args[2..]);
    if (i == 1 and i < args.len and std.mem.eql(u8, args[i], "cache")) return cache.runCmd(a, io, init.environ_map, args[2..]);
    if (args.len > 1 and !argvHasNewFlag(args[1..])) {
        if (daemon.tryClientRun(a, io, init.environ_map, args[1..])) |dr| {
            if (dr.stdout.len > 0) {
                var ob: [4096]u8 = undefined;
                var ow = std.Io.File.stdout().writerStreaming(io, &ob);
                try ow.interface.writeAll(dr.stdout);
                try ow.interface.flush();
            }
            if (dr.stderr.len > 0) {
                var eb: [4096]u8 = undefined;
                var ew = std.Io.File.stderr().writerStreaming(io, &eb);
                try ew.interface.writeAll(dr.stderr);
                try ew.interface.flush();
            }
            return dr.exit_code;
        }
    }
    if (i == 1 and i < args.len and std.mem.eql(u8, args[i], "version")) {
        var vb: [64]u8 = undefined;
        var fw = std.Io.File.stdout().writerStreaming(io, &vb);
        try fw.interface.print("tlz {s}\n", .{rt.version});
        try fw.interface.flush();
        return 0;
    }
    var end_opts = false;
    args: while (i < args.len) : (i += 1) {
        const x = args[i];
        if (!end_opts and std.mem.eql(u8, x, "--")) {
            end_opts = true;
            continue;
        }
        const looks_option = !end_opts and x.len >= 2 and x[0] == '-' and blk: {
            if (!o.eval_mode or o.spec == null or o.eval_expr != null) break :blk true;
            const nm = if (std.mem.startsWith(u8, x, "--")) x[2..] else x[1..];
            for (known_options) |k| if (std.mem.eql(u8, nm, k)) break :blk true;
            break :blk std.mem.eql(u8, nm, "state");
        };
        if (!looks_option) {
            if (o.eval_mode and o.spec != null) {
                o.eval_expr = x;
                continue;
            }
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
            o.workers_set = true;
        } else if (eq(u8, name, "no-config")) {
            o.no_config = true;
        } else if (eq(u8, name, "collect-all")) {
            o.collect_all = true;
        } else if (eq(u8, name, "static")) {
            o.static_mode = true;
            o.lint_mode = true;
        } else if (eq(u8, name, "lock-status")) {
            o.lock_status_mode = true;
        } else if (eq(u8, name, "watch")) {
            o.watch_mode = true;
        } else if (eq(u8, name, "propose-law")) {
            if (o.lock_mode) {
                o.lock_propose_hint = true;
            } else {
                i += 1;
                if (i >= args.len) {
                    bad = "--propose-law needs a law snippet (e.g. \"law non_neg: x >= 0\")";
                    break;
                }
                o.propose_law = args[i];
            }
        } else if (o.lock_mode and eq(u8, name, "status")) {
            o.lock_status_hint = true;
        } else if (o.lock_mode and eq(u8, name, "propose")) {
            o.lock_propose_hint = true;
        } else if (eq(u8, name, "summary-md")) {
            if (i + 1 < args.len and (eq(u8, args[i + 1], "-") or !std.mem.startsWith(u8, args[i + 1], "-"))) {
                // Only consume next arg as FILE if it doesn't look like the sole spec argument at end
                const next = args[i + 1];
                if (eq(u8, next, "-") or std.mem.endsWith(u8, next, ".md") or i + 2 < args.len) {
                    o.summary_md_out = next;
                    i += 1;
                } else {
                    o.summary_md_out = "-";
                }
            } else {
                o.summary_md_out = "-";
            }
        } else if (o.build_mode and eq(u8, name, "lang")) {
            i += 1;
            if (i >= args.len) {
                bad = "--lang needs ts, py, or tla";
                break;
            }
            o.build_lang = args[i];
            if (eq(u8, args[i], "tla")) o.emit_tla = true;
        } else if (o.test_cmd and eq(u8, name, "init-harness")) {
            i += 1;
            if (i >= args.len) {
                bad = "--init-harness needs ts or py";
                break;
            }
            if (eq(u8, args[i], "ts")) o.init_harness_lang = .ts else if (eq(u8, args[i], "py")) o.init_harness_lang = .py else {
                bad = "--init-harness must be 'ts' or 'py'";
                break;
            }
        } else if (o.test_cmd and eq(u8, name, "gen")) {
            i += 1;
            if (i >= args.len) {
                bad = "--gen needs an output directory";
                break;
            }
            o.testgen_mode = true;
            o.test_gen_dir = args[i];
            o.emit_tla_out = args[i];
        } else if (o.studio_mode and eq(u8, name, "html")) {
            i += 1;
            if (i >= args.len) {
                bad = "--html needs an output HTML file path (or '-')";
                break;
            }
            o.studio_html_out = args[i];
            o.emit_tla_out = args[i];
            o.viz_mode = true;
            o.studio_mode = false;
        } else if (o.fmt_mode and eq(u8, name, "check")) {
            o.fmt_check = true;
        } else if (o.eval_mode and eq(u8, name, "find-path")) {
            o.eval_find_path = true;
        } else if (o.eval_mode and eq(u8, name, "inspect-state")) {
            o.eval_inspect_state = true;
        } else if (eq(u8, name, "config")) {
            i += 1;
            if (i >= args.len) {
                bad = "-config needs a file (or '-' for stdin)";
                break;
            }
            o.cfg_path = args[i];
        } else if (eq(u8, name, "profile")) {
            i += 1;
            if (i >= args.len) {
                bad = "-profile needs a check profile name";
                break;
            }
            o.profile = args[i];
        } else if (eq(u8, name, "require-lock")) {
            o.require_lock = true;
        } else if (eq(u8, name, "strict-pack")) {
            o.strict_pack = true;
        } else if (eq(u8, name, "verdict")) {
            o.verdict = true;
        } else if (eq(u8, name, "no-witness")) {
            o.no_witness = true;
        } else if (eq(u8, name, "no-daemon")) {
            // handled before parsing via daemon.isArgvEligible
        } else if (eq(u8, name, "emit-tla")) {
            o.emit_tla = true;
        } else if (eq(u8, name, "out")) {
            i += 1;
            if (i >= args.len) {
                bad = "-out needs an output path";
                break;
            }
            o.emit_tla_out = args[i];
        } else if ((o.viz_mode or o.studio_mode) and eq(u8, name, "repro")) {
            i += 1;
            if (i >= args.len) {
                bad = "--repro needs a .jsonl file path";
                break;
            }
            o.viz_repro = args[i];
        } else if (o.studio_mode and eq(u8, name, "port")) {
            i += 1;
            if (i >= args.len) {
                bad = "--port needs a TCP port number";
                break;
            }
            o.studio_port = std.fmt.parseInt(u16, args[i], 10) catch {
                bad = "--port must be a valid port (1..65535)";
                break;
            };
        } else if (eq(u8, name, "mutate")) {
            o.audit_mutate = true;
        } else if (eq(u8, name, "max-mutants")) {
            i += 1;
            if (i >= args.len) {
                bad = "--max-mutants needs a number";
                break;
            }
            o.max_mutants = std.fmt.parseInt(usize, args[i], 10) catch {
                bad = "--max-mutants needs a number";
                break;
            };
        } else if (eq(u8, name, "mutant-maxstates")) {
            i += 1;
            if (i >= args.len) {
                bad = "--mutant-maxstates needs a number";
                break;
            }
            o.mutant_max_states = std.fmt.parseInt(u64, args[i], 10) catch {
                bad = "--mutant-maxstates needs a number";
                break;
            };
        } else if (eq(u8, name, "mutant-timeout")) {
            i += 1;
            if (i >= args.len) {
                bad = "--mutant-timeout needs seconds";
                break;
            }
            o.mutant_timeout = std.fmt.parseFloat(f64, args[i]) catch {
                bad = "--mutant-timeout needs seconds";
                break;
            };
        } else if (o.fmt_mode and (eq(u8, name, "w") or eq(u8, name, "write"))) {
            o.fmt_write = true;
        } else if (eq(u8, name, "const") or eq(u8, name, "D")) {
            i += 1;
            if (i >= args.len) {
                bad = try std.fmt.allocPrint(a, "-{s} needs NAME=VALUE or NAME<-Def", .{name});
                break;
            }
            try const_overrides.append(a, args[i]);
        } else if (eq(u8, name, "inductive")) {
            i += 1;
            if (i >= args.len) {
                bad = "-inductive needs a TypeOK predicate name";
                break;
            }
            o.inductive_type = args[i];
        } else if (eq(u8, name, "inv")) {
            i += 1;
            if (i >= args.len) {
                bad = "-inv needs an invariant operator name";
                break;
            }
            try inv_overrides.append(a, args[i]);
        } else if (eq(u8, name, "I")) {
            i += 1;
            if (i >= args.len) {
                bad = "-I needs a directory";
                break;
            }
            try inc_paths.append(a, args[i]);
        } else if (eq(u8, name, "dumpTrace") or eq(u8, name, "dump-trace")) {
            if (i + 2 >= args.len) {
                bad = "-dumpTrace needs a format (itf, dot, or mermaid) and an output file";
                break;
            }
            const df = args[i + 1];
            if (!eq(u8, df, "itf") and !eq(u8, df, "dot") and !eq(u8, df, "mermaid")) {
                bad = "-dumpTrace format must be 'itf', 'dot', or 'mermaid'";
                break;
            }
            o.dump_trace_fmt = df;
            o.dump_trace_path = args[i + 2];
            i += 2;
        } else if (eq(u8, name, "trace-diff") or eq(u8, name, "difftrace")) {
            o.trace_diff = true;
        } else if (eq(u8, name, "budget")) {
            i += 1;
            if (i >= args.len) {
                bad = "-budget needs seconds";
                break;
            }
            const bval = std.fmt.parseFloat(f64, args[i]) catch {
                bad = "-budget needs a number of seconds";
                break;
            };
            if (!std.math.isFinite(bval) or bval < 0 or bval >= 1e9) {
                bad = "-budget must be a non-negative finite number of seconds";
                break;
            }
            o.budget = bval;
        } else if (eq(u8, name, "maxmem") or eq(u8, name, "max-mem")) {
            i += 1;
            if (i >= args.len) {
                bad = "--max-mem needs a size (e.g. 4G, 512M, 70%, or 0 to disable)";
                break;
            }
            o.max_mem = args[i];
            o.max_mem_set = true;
        } else if ((o.conform or o.mbt_mode or o.test_cmd) and eq(u8, name, "require-all-actions")) {
            o.require_all_actions = true;
        } else if ((o.conform or o.mbt_mode or o.test_cmd) and eq(u8, name, "require-all-fields")) {
            o.require_all_fields = true;
        } else if ((o.conform or o.mbt_mode or o.test_cmd) and eq(u8, name, "require-witnesses")) {
            o.require_witnesses = true;
        } else if (eq(u8, name, "maxstates") or eq(u8, name, "max-states") or eq(u8, name, "maxdepth") or eq(u8, name, "max-depth") or eq(u8, name, "timeout")) {
            i += 1;
            if (i >= args.len) {
                bad = try std.fmt.allocPrint(a, "--{s} needs a value", .{name});
                break;
            }
            if (eq(u8, name, "timeout")) {
                const tval = std.fmt.parseFloat(f64, args[i]) catch {
                    bad = "--timeout needs a number of seconds";
                    break;
                };
                if (!std.math.isFinite(tval) or tval < 0 or tval >= 1e9) {
                    bad = "--timeout must be a non-negative finite number of seconds";
                    break;
                }
                o.timeout = tval;
                o.timeout_set = true;
            } else {
                const n = std.fmt.parseInt(u64, args[i], 10) catch {
                    bad = try std.fmt.allocPrint(a, "--{s} needs a number", .{name});
                    break;
                };
                if (eq(u8, name, "maxstates") or eq(u8, name, "max-states")) {
                    o.max_states = n;
                    o.max_states_set = true;
                } else {
                    o.max_depth = n;
                }
            }
        } else if (o.eval_mode and eq(u8, name, "why-not")) {
            o.why_not = true;
        } else if (o.eval_mode and eq(u8, name, "state")) {
            i += 1;
            if (i >= args.len) {
                bad = "-state needs a predicate or a JSON object";
                break;
            }
            o.eval_state = args[i];
        } else if (o.sim_cmd and eq(u8, name, "num")) {
            i += 1;
            if (i >= args.len) {
                bad = "-num needs a number";
                break;
            }
            o.sim_num = std.fmt.parseInt(u64, args[i], 10) catch {
                bad = "-num needs a non-negative number";
                break;
            };
        } else if (eq(u8, name, "simulate") or eq(u8, name, "sim")) {
            o.simulate = true;
            if (i + 1 < args.len and (std.mem.startsWith(u8, args[i + 1], "num=") or std.mem.startsWith(u8, args[i + 1], "file="))) {
                i += 1;
                var it = std.mem.splitScalar(u8, args[i], ',');
                while (it.next()) |part| if (std.mem.startsWith(u8, part, "num=")) {
                    o.sim_num = std.fmt.parseInt(u64, part[4..], 10) catch {
                        bad = "-simulate num=N needs a number";
                        break :args;
                    };
                };
            }
        } else if (eq(u8, name, "guided")) {
            o.sim_guided = true;
        } else if (o.diff_mode and eq(u8, name, "check-refinement")) {
            o.diff_check_refinement = true;
        } else if (o.diff_mode and eq(u8, name, "config-old")) {
            i += 1;
            if (i >= args.len) {
                bad = "-config-old needs a file";
                break;
            }
            o.diff_cfg_old = args[i];
        } else if (o.diff_mode and eq(u8, name, "config-new")) {
            i += 1;
            if (i >= args.len) {
                bad = "-config-new needs a file";
                break;
            }
            o.diff_cfg_new = args[i];
        } else if (o.testgen_mode and eq(u8, name, "coverage-target")) {
            i += 1;
            if (i >= args.len) {
                bad = "-coverage-target needs 'actions' or 'branches'";
                break;
            }
            if (eq(u8, args[i], "actions")) {
                o.testgen_target = .actions;
            } else if (eq(u8, args[i], "branches")) {
                o.testgen_target = .branches;
            } else {
                bad = "-coverage-target must be 'actions' or 'branches'";
                break;
            }
        } else if (o.testgen_mode and eq(u8, name, "maxtraces")) {
            i += 1;
            if (i >= args.len) {
                bad = "-maxtraces needs a number";
                break;
            }
            o.testgen_max_traces = std.fmt.parseInt(usize, args[i], 10) catch {
                bad = "-maxtraces needs a non-negative number";
                break;
            };
        } else if (o.testgen_mode and eq(u8, name, "format")) {
            i += 1;
            if (i >= args.len) {
                bad = "-format needs 'jsonl' or 'itf'";
                break;
            }
            if (eq(u8, args[i], "jsonl")) {
                o.testgen_fmt = .jsonl;
            } else if (eq(u8, args[i], "itf")) {
                o.testgen_fmt = .itf;
            } else {
                bad = "-format must be 'jsonl' or 'itf'";
                break;
            }
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "cmd")) {
            i += 1;
            if (i >= args.len) {
                bad = "--cmd needs a shell command";
                break;
            }
            o.mbt_cmd = args[i];
            o.mbt_mode = true;
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "http")) {
            i += 1;
            if (i >= args.len) {
                bad = "--http needs a URL";
                break;
            }
            o.mbt_http = args[i];
            o.mbt_mode = true;
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "runs")) {
            i += 1;
            if (i >= args.len) {
                bad = "--runs needs a number";
                break;
            }
            o.mbt_runs = std.fmt.parseInt(u64, args[i], 10) catch {
                bad = "--runs needs a non-negative number";
                break;
            };
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "shrink")) {
            o.mbt_shrink = true;
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "replay")) {
            i += 1;
            if (i >= args.len) {
                bad = "--replay needs a .jsonl file path";
                break;
            }
            o.mbt_replay = args[i];
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "repro-dir")) {
            i += 1;
            if (i >= args.len) {
                bad = "--repro-dir needs a directory path";
                break;
            }
            o.mbt_repro_dir = args[i];
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "no-repro")) {
            o.mbt_no_repro = true;
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "probe-disabled")) {
            i += 1;
            if (i >= args.len) {
                bad = "--probe-disabled needs a count N";
                break;
            }
            o.mbt_probe_disabled = std.fmt.parseInt(u32, args[i], 10) catch {
                bad = "--probe-disabled needs a non-negative integer";
                break;
            };
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "no-probe-disabled")) {
            o.mbt_no_probe_disabled = true;
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "strict-error-order")) {
            o.mbt_strict_error_order = true;
        } else if ((o.mbt_mode or o.test_cmd) and eq(u8, name, "export-repro")) {
            i += 1;
            if (i >= args.len) {
                bad = "--export-repro needs vitest, pytest, or go";
                break;
            }
            if (eq(u8, args[i], "vitest")) {
                o.mbt_export_repro = .vitest;
            } else if (eq(u8, args[i], "pytest")) {
                o.mbt_export_repro = .pytest;
            } else if (eq(u8, args[i], "go")) {
                o.mbt_export_repro = .go;
            } else {
                bad = "--export-repro must be 'vitest', 'pytest', or 'go'";
                break;
            }
        } else if (eq(u8, name, "depth")) {
            i += 1;
            if (i >= args.len) {
                bad = "-depth needs a number";
                break;
            }
            const dval = std.fmt.parseInt(u64, args[i], 10) catch {
                bad = "-depth needs a non-negative number";
                break;
            };
            o.sim_depth = dval;
            o.mbt_depth = dval;
        } else if (eq(u8, name, "seed")) {
            i += 1;
            if (i >= args.len) {
                bad = "-seed needs a number";
                break;
            }
            o.seed = std.fmt.parseInt(u64, args[i], 10) catch @bitCast(std.fmt.parseInt(i64, args[i], 10) catch {
                bad = "-seed needs a number";
                break;
            });
        } else if (eq(u8, name, "progress")) {
            o.progress = true;
        } else if (eq(u8, name, "json=stream")) {
            o.json = true;
            o.progress = true;
        } else if (eq(u8, name, "json=agent")) {
            o.json = true;
            o.json_agent = true;
        } else if (eq(u8, name, "version")) {
            var vb: [64]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &vb);
            try fw.interface.print("tlz {s}\n", .{rt.version});
            try fw.interface.flush();
            return 0;
        } else if (eq(u8, name, "emit-zig")) {
            i += 1;
            if (i >= args.len) {
                bad = "--emit-zig needs a directory";
                break;
            }
            o.emit_dir = args[i];
        } else if ((o.conform or o.test_cmd) and (eq(u8, name, "trace") or eq(u8, name, "hidden") or eq(u8, name, "limit"))) {
            i += 1;
            if (i >= args.len) {
                bad = try std.fmt.allocPrint(a, "-{s} needs a value", .{name});
                break;
            }
            if (eq(u8, name, "trace")) {
                o.trace = args[i];
                o.conform = true;
            } else if (eq(u8, name, "hidden")) {
                o.hidden = std.fmt.parseInt(u32, args[i], 10) catch {
                    bad = "-hidden needs a number";
                    break;
                };
            } else o.limit = std.fmt.parseInt(usize, args[i], 10) catch {
                bad = "-limit needs a number";
                break;
            };
        } else if ((o.conform or o.test_cmd) and eq(u8, name, "stutter")) {
            o.stutter = true;
        } else if ((o.conform or o.test_cmd) and eq(u8, name, "behavior")) {
            o.behavior = true;
        } else if ((o.conform or o.test_cmd) and eq(u8, name, "noconstraints")) {
            o.noconstraints = true;
        } else if (eq(u8, name, "json")) {
            o.json = true;
        } else if (eq(u8, name, "deadlock") or eq(u8, name, "no-deadlock")) {
            o.no_deadlock = true;
        } else if (eq(u8, name, "coverage")) {
            o.coverage = true;
            if (i + 1 < args.len) if (std.fmt.parseInt(u32, args[i + 1], 10)) |_| {
                i += 1;
            } else |_| {};
        } else if (eq(u8, name, "interp")) {
            o.mode = .interp;
        } else if (eq(u8, name, "compiled")) {
            o.mode = .compiled;
        } else if (eq(u8, name, "deterministic")) {
            o.fast = false;
        } else if (eq(u8, name, "reduce")) {
            o.auto_symmetry = true;
            o.auto_canonicalize = true;
            o.por = true;
        } else if (std.mem.startsWith(u8, name, "reduce=")) {
            if (applyReduceList(&o, name[7..])) |unk| {
                bad = try std.fmt.allocPrint(a, "unknown -reduce mode '{s}'", .{unk});
                bad_hint = "use -reduce (all), or -reduce=LIST with comma-separated values from: all, none, sym, dead, por";
                break;
            }
        } else if (eq(u8, name, "auto-symmetry")) {
            o.auto_symmetry = true;
        } else if (eq(u8, name, "auto-canonicalize")) {
            o.auto_canonicalize = true;
        } else if (eq(u8, name, "por")) {
            o.por = true;
        } else if (eq(u8, name, "v") or eq(u8, name, "verbose")) {
            o.verbose = true;
        } else if (eq(u8, name, "help") or eq(u8, name, "h")) {
            var hb: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &hb);
            try fw.interface.writeAll(if (o.conform) conform_usage else if (o.eval_mode) eval_usage else if (o.sim_cmd) sim_usage else if (o.mbt_mode) mbt_usage else if (o.testgen_mode) testgen_usage else if (o.diff_mode) diff_usage else usage);
            try fw.interface.flush();
            return 0;
        } else {
            for (ignored_with_value) |n| if (eq(u8, name, n)) {
                i += 1;
                continue :args;
            };
            for (ignored_flags) |n| if (eq(u8, name, n)) continue :args;
            bad = try std.fmt.allocPrint(a, "unknown option {s}", .{x});
            bad_hint = hint.didYouMean(a, name, &known_options);
            break;
        }
    }
    o.search_paths = inc_paths.items;
    o.const_overrides = const_overrides.items;
    o.inv_overrides = inv_overrides.items;
    const rep = Rep{ .a = a, .io = io, .json = o.json };
    if (bad) |msg| return rep.failAt("config", 151, .{ .hint = bad_hint orelse "see `tlz --help`" }, "{s}", .{msg});

    // Load anti-tamper tlz.toml unless --no-config was passed (no config needed for lock).
    var tcfg: toml.Config = .{};
    if (!o.no_config and !o.lock_mode) {
        var tdiag = toml.Diag{};
        tcfg = toml.load(a, io, ".", &tdiag) catch |e| switch (e) {
            error.SetupError => return rep.failAt("config", 150, .{
                .file = tdiag.file,
                .line = tdiag.line,
                .col = tdiag.col,
                .hint = tdiag.hint,
            }, "{s}", .{tdiag.msg}),
            error.OutOfMemory => return error.OutOfMemory,
        };
    }
    // Apply safe defaults (timeout = 60s, max_mem = 70%; explicit 0 disables).
    if (!o.timeout_set) o.timeout = tcfg.check.timeout;
    if (o.timeout) |t| {
        if (t > 0) o.deadline_ns = std.Io.Timestamp.now(io, .awake).nanoseconds + @as(i96, @intFromFloat(t * 1e9));
    }
    if (init.environ_map.get("TLZ_NO_VM")) |v| if (v.len > 0 and !std.mem.eql(u8, v, "0")) {
        o.no_vm = true;
    };
    if (!o.max_mem_set) {
        if (init.environ_map.get("TLZ_MAXMEM")) |em| {
            if (em.len > 0) o.max_mem = em;
        }
        if (o.max_mem == null) o.max_mem = tcfg.check.max_mem;
    }
    if (!o.workers_set) {
        switch (tcfg.check.workers) {
            .auto => {},
            .count => |cnt| o.workers = cnt,
        }
    }
    if (!o.max_states_set and tcfg.check.max_states != null) {
        o.max_states = tcfg.check.max_states;
    }
    if (o.max_mem) |ms| {
        if (std.mem.eql(u8, ms, "0")) {
            o.max_mem_bytes = null;
        } else {
            o.max_mem_bytes = rt.parseMemLimit(io, ms) catch |e| switch (e) {
                error.UnknownTotalMem => return rep.failAt("config", 151, .{ .hint = "specify an absolute byte size like --max-mem 4G or --max-mem 512M" }, "cannot resolve percentage --max-mem '{s}' on this platform", .{ms}),
                error.InvalidMemLimit => return rep.failAt("config", 151, .{ .hint = "use e.g. --max-mem 4G, --max-mem 512MiB, --max-mem 2048M, --max-mem 70%, or 0 to disable" }, "invalid --max-mem value '{s}'", .{ms}),
            };
        }
    }
    if (o.lock_mode) {
        if (o.lock_status_hint) {
            return rep.failAt("config", 151, .{ .hint = "use `tlz check --lock-status SPEC.tlz` (`tlz lock` is human-only and only writes .tlz.lock)" }, "`tlz lock` does not accept --status", .{});
        }
        if (o.lock_propose_hint) {
            return rep.failAt("config", 151, .{ .hint = "use `tlz check --propose-law \"law ...\" SPEC.tlz` (`tlz lock` is human-only and only writes .tlz.lock)" }, "`tlz lock` does not accept --propose/--propose-law", .{});
        }
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz lock LAWS.tlz" }, "no .tlz file given", .{});
        const spath = o.spec.?;
        const src = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 24)) catch
            return rep.failAt("semantic", 150, .{ .file = spath }, "Cannot read '{s}'.", .{spath});
        var pdiag = tlz_parse.Diag{};
        const parsed = tlz_parse.parse(a, src, &pdiag) catch
            return rep.failAt("parse", 150, .{ .file = spath, .line = pdiag.line, .col = pdiag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, pdiag.line, pdiag.col, pdiag.msg, pdiag.near });
        const wr = try lock.writeLockFile(a, io, spath, &parsed);
        var obuf: [4096]u8 = undefined;
        var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
        if (o.json) {
            try ofw.interface.writeAll("{\"status\":\"ok\",\"lockPath\":");
            try rt.jsonStr(&ofw.interface, wr.path);
            try ofw.interface.print(",\"laws\":{d},\"witnesses\":{d},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ wr.digests.laws.len, wr.digests.witnesses.len, rt.version, rt.schema });
        } else {
            try ofw.interface.print("Locked {s} -> {s} ({d} law(s), {d} witness(es))\n", .{ spath, wr.path, wr.digests.laws.len, wr.digests.witnesses.len });
        }
        try ofw.interface.flush();
        return 0;
    }
    if (o.lock_status_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz lock-status [--require-lock] [-json] Spec.tlz" }, "no .tlz file given", .{});
        var po = o.toPrep();
        po.skip_lock = true;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, po, rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        const cs = pr.tlz_checked orelse return rep.failAt("config", 151, .{}, "lock-status requires a .tlz file", .{});
        const st = try lock.verify(a, io, cs, o.require_lock);
        if (o.json) {
            try lock.printLockStatusJson(io, st);
        } else {
            var obuf: [1024]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            try ofw.interface.print("{s}: {s}\n", .{ st.lock_path, if (!st.locked) (if (st.ok) "unlocked" else st.reason orelse "missing") else if (st.ok) "ok" else st.reason orelse "tampered" });
            try ofw.interface.flush();
        }
        return if (st.ok) 0 else 14;
    }
    if (o.fmt_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz fmt [-w] Spec.tlz" }, "no .tlz file given", .{});
        const spath = o.spec.?;
        const src = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 24)) catch
            return rep.failAt("semantic", 150, .{ .file = spath }, "Cannot read '{s}'.", .{spath});
        var pdiag = tlz_parse.Diag{};
        const parsed = tlz_parse.parse(a, src, &pdiag) catch
            return rep.failAt("parse", 150, .{ .file = spath, .line = pdiag.line, .col = pdiag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, pdiag.line, pdiag.col, pdiag.msg, pdiag.near });
        const formatted = try tlz_parse.formatFile(a, &parsed);
        if (o.fmt_check) {
            const same = std.mem.eql(u8, src, formatted);
            if (!same and !o.json) {
                var eb: [512]u8 = undefined;
                var ew = std.Io.File.stderr().writerStreaming(io, &eb);
                try ew.interface.print("{s}: needs formatting (run `tlz fmt -w {s}`)\n", .{ spath, spath });
                try ew.interface.flush();
            } else if (o.json) {
                var obuf: [512]u8 = undefined;
                var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
                try ofw.interface.print("{{\"status\":\"{s}\",\"formatted\":{},\"file\":", .{ if (same) "ok" else "needs-format", same });
                try rt.jsonStr(&ofw.interface, spath);
                try ofw.interface.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
                try ofw.interface.flush();
            }
            return if (same) 0 else 1;
        }
        if (o.fmt_write) {
            try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = spath, .data = formatted });
        } else {
            var obuf: [16 * 1024]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            try ofw.interface.writeAll(formatted);
            try ofw.interface.flush();
        }
        return 0;
    }
    if (o.explain_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz explain [-profile NAME] [-json] Spec.tlz" }, "no .tlz file given", .{});
        var po = o.toPrep();
        po.skip_lock = true;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, po, rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        const cs = pr.tlz_checked orelse return rep.failAt("config", 151, .{}, "tlz explain requires a .tlz file", .{});
        const lst = try lock.verify(a, io, cs, false);
        return audit.runExplain(a, io, cs, pr, &pr.surface.?, lst, o.json);
    }
    if (o.viz_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz viz [-out report.html] [--mutate] [--repro FILE.jsonl] SPEC.tlz" }, "no spec file given", .{});
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        var po = o.toPrep();
        po.skip_lock = !o.require_lock;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, po, rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return viz.runViz(a, io, init.environ_map, pr, .{
            .out_path = o.emit_tla_out,
            .repro_path = o.viz_repro,
            .mutate = o.audit_mutate,
            .max_mutants = o.max_mutants,
            .max_states = o.max_states,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .json = o.json,
            .spec_path = o.spec.?,
        });
    }
    if (o.studio_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz studio [-port 7420] [-profile NAME] SPEC.tlz" }, "no spec file given", .{});
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        var po = o.toPrep();
        po.skip_lock = !o.require_lock;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, po, rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return viz.runStudio(a, io, init.environ_map, pr, .{
            .port = o.studio_port,
            .repro_path = o.viz_repro,
            .mutate = o.audit_mutate,
            .max_mutants = o.max_mutants,
            .max_states = o.max_states,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .spec_path = o.spec.?,
        });
    }
    if (o.audit_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz audit [--mutate] [-json] SPEC" }, "no spec file given", .{});
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return audit.runAudit(a, io, init.environ_map, pr, if (pr.surface) |*sm| sm else null, .{
            .mutate = o.audit_mutate,
            .max_mutants = o.max_mutants,
            .mutant_max_states = o.mutant_max_states,
            .mutant_timeout_s = o.mutant_timeout,
            .max_states = o.max_states,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .workers = o.workers,
            .interp_only = o.mode == .interp,
            .json = o.json,
        });
    }
    if (o.diff_mode) {
        if (paths.items.len < 2) {
            return rep.failAt("config", 2, .{ .hint = "tlz diff [--check-refinement] [-json] OldSpec.tla NewSpec.tla" }, "tlz diff requires two spec files (OLD NEW)", .{});
        }
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        var po_old = o.toPrep();
        po_old.spec = paths.items[0];
        po_old.cfg_path = o.diff_cfg_old orelse o.cfg_path;
        const pr_old = try a.create(Prep);
        const pc_old = try prep.prepare(a, io, po_old, rep, pr_old);
        if (pc_old != 0) return pc_old;
        defer pr_old.deinit();

        var po_new = o.toPrep();
        po_new.spec = paths.items[1];
        po_new.cfg_path = o.diff_cfg_new orelse o.cfg_path;
        const pr_new = try a.create(Prep);
        const pc_new = try prep.prepare(a, io, po_new, rep, pr_new);
        if (pc_new != 0) return pc_new;
        defer pr_new.deinit();

        return diff.run(a, io, &pr_old.p, &pr_new.p, .{
            .old_path = paths.items[0],
            .new_path = paths.items[1],
            .check_refinement = o.diff_check_refinement,
            .workers = o.workers,
            .check_deadlock_old = pr_old.check_deadlock,
            .check_deadlock_new = pr_new.check_deadlock,
            .max_states = o.max_states,
            .max_depth = o.max_depth,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .json = o.json,
        });
    }
    if (o.testgen_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz testgen [-coverage-target actions|branches] [-maxtraces N] [-maxdepth N] [-format jsonl|itf] [-out DIR] [-json] SPEC" }, "no spec file given", .{});
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return testgen.run(a, io, &pr.p, .{
            .coverage_target = o.testgen_target,
            .max_traces = o.testgen_max_traces,
            .max_depth = o.max_depth orelse 30,
            .max_states = o.max_states orelse 200_000,
            .seed = o.seed orelse 1,
            .fmt = o.testgen_fmt,
            .out_dir = o.emit_tla_out,
            .json = o.json,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
        });
    }
    if (o.init_harness_lang) |hlang| {
        return runInitHarness(a, io, &o, hlang, rep);
    }
    if (o.build_mode) {
        if (o.build_lang) |lang| {
            if (!std.mem.eql(u8, lang, "tla")) {
                return runBuild(a, io, &o, lang, rep);
            }
        } else if (!o.emit_tla) {
            return rep.failAt("config", 151, .{ .hint = "tlz build --lang ts|py|tla [-out FILE|DIR] SPEC.tlz" }, "tlz build requires --lang ts|py|tla", .{});
        }
    }
    if (o.propose_law) |law_text| {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz check --propose-law \"law ...\" SPEC.tlz" }, "no spec file given", .{});
        const report = try propose.verifyProposal(a, io, init.environ_map, o.spec.?, law_text, .{
            .profile = o.profile,
            .search_paths = o.search_paths,
            .max_states = o.max_states orelse 500_000,
            .timeout_s = if (o.timeout) |t| (if (t > 0) t else 0) else 30.0,
            .max_mem_bytes = o.max_mem_bytes,
            .check_mutants = true,
            .max_mutants = o.max_mutants,
            .mutant_max_states = o.mutant_max_states,
            .mutant_timeout_s = o.mutant_timeout,
            .workers = o.workers,
            .interp_only = o.mode == .interp,
            .no_deadlock = o.no_deadlock,
        });
        var obuf: [4096]u8 = undefined;
        var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
        if (o.json) {
            try propose.writeJson(&ofw.interface, report);
        } else {
            try propose.writeText(&ofw.interface, report);
        }
        try ofw.interface.flush();
        if (report.error_msg != null) return 150;
        return if (report.holds_on_model and report.witnesses_preserved) 0 else 15;
    }
    if (o.mbt_mode) {
        if (o.spec == null or (o.mbt_cmd == null and o.mbt_http == null)) {
            const msg = if (o.spec == null) "no spec file given" else "tlz test requires --cmd CMD or --http URL";
            if (o.json) return rep.failAt("config", 151, .{ .hint = "tlz test --cmd \"./harness\" [--runs N] [--depth N] [--shrink] SPEC.tlz" }, "{s}", .{msg});
            var buf: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &buf);
            try fw.interface.print("Error: {s}\n\n{s}", .{ msg, mbt_usage });
            try fw.interface.flush();
            return 151;
        }
        if (o.mbt_cmd != null and o.mbt_http != null) {
            return rep.failAt("config", 151, .{ .hint = "pass either --cmd or --http, not both" }, "cannot combine --cmd and --http", .{});
        }
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return mbt.run(a, io, pr, .{
            .cmd = o.mbt_cmd,
            .http_url = o.mbt_http,
            .runs = o.mbt_runs,
            .depth = o.mbt_depth,
            .seed = o.seed orelse 1,
            .guided = o.sim_guided,
            .do_shrink = o.mbt_shrink,
            .replay_path = o.mbt_replay,
            .repro_dir = o.mbt_repro_dir,
            .no_repro = o.mbt_no_repro,
            .json = o.json,
            .trace_diff = o.trace_diff,
            .dump_trace_fmt = o.dump_trace_fmt,
            .dump_trace_path = o.dump_trace_path,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .require_all_actions = o.require_all_actions,
            .require_all_fields = o.require_all_fields,
            .require_witnesses = o.require_witnesses,
            .probe_disabled = o.mbt_probe_disabled,
            .no_probe_disabled = o.mbt_no_probe_disabled,
            .strict_error_order = o.mbt_strict_error_order,
            .export_repro = o.mbt_export_repro,
            .verbose = o.verbose,
            .spec_path = o.spec.?,
        });
    }
    if (o.conform) {
        if (o.spec == null or o.trace == null) {
            if (o.json) return rep.failAt("config", 1, .{ .hint = "tlz conform -trace FILE SPEC" }, "Missing {s}.", .{if (o.trace == null) "trace file (-trace FILE)" else "spec file"});
            var buf: [4096]u8 = undefined;
            var fw = std.Io.File.stdout().writerStreaming(io, &buf);
            try fw.interface.print("Error: Missing {s}.\n\n{s}", .{ if (o.trace == null) "trace file (-trace FILE)" else "spec file", conform_usage });
            try fw.interface.flush();
            return 1;
        }
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return conform.run(a, io, &pr.p, .{
            .trace = o.trace.?,
            .hidden = o.hidden,
            .stutter = o.stutter,
            .behavior = o.behavior,
            .limit = o.limit,
            .noconstraints = o.noconstraints,
            .json = o.json,
            .live = &pr.live,
            .surface = if (pr.surface) |*sm| sm else null,
            .require_all_actions = o.require_all_actions,
            .require_all_fields = o.require_all_fields,
            .require_witnesses = o.require_witnesses,
            .max_mem_bytes = o.max_mem_bytes,
        });
    }
    if (o.eval_mode) {
        if (o.spec == null or (!o.eval_inspect_state and o.eval_expr == null)) {
            if (o.json) return rep.failAt("config", 2, .{ .hint = "tlz eval [-config FILE] [-state STATE] [--why-not|--find-path|--inspect-state] [-json] SPEC 'EXPR'" }, "tlz eval needs a spec and an expression", .{});
            std.debug.print("{s}", .{eval_usage});
            return 2;
        }
        if (o.eval_inspect_state and o.eval_expr == null) o.eval_expr = "TRUE";
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return evalcmd.run(a, io, &pr.p, .{
            .json = o.json,
            .expr_text = o.eval_expr.?,
            .has_state = o.eval_state != null,
            .why_not = o.why_not,
            .find_path = o.eval_find_path,
            .inspect_state = o.eval_inspect_state,
            .max_states = o.max_states,
            .max_depth = o.max_depth,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .spath = pr.spath,
        }, pr.line_base);
    }
    if (o.inspect) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz inspect [-config FILE] [-I DIR] [-json] SPEC" }, "no spec file given", .{});
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        const arg = o.spec.?;
        var base = arg;
        var spath = arg;
        if (std.mem.endsWith(u8, arg, ".tla")) {
            base = arg[0 .. arg.len - 4];
        } else {
            const t = try std.fmt.allocPrint(a, "{s}.tla", .{arg});
            if (cache.exists(io, t) or !cache.exists(io, arg)) spath = t;
        }
        const src = std.Io.Dir.cwd().readFileAlloc(io, spath, a, .limited(1 << 26)) catch
            return rep.failAt("semantic", 150, .{ .file = spath }, "Cannot find source file {s}.", .{spath});
        var diag: parser.Diag = .{};
        const m = parser.parse(a, src, &diag) catch
            return rep.failAt("parse", 150, .{ .file = spath, .line = diag.line, .col = diag.col }, "{s}:{d}:{d}: {s} (near '{s}')", .{ spath, diag.line, diag.col, diag.msg, diag.near });
        const cpath = o.cfg_path orelse try std.fmt.allocPrint(a, "{s}.cfg", .{base});
        var cfg_val: ?cfgp.Config = null;
        if (o.cfg_content) |csrc| {
            var cdiag: cfgp.Diag = .{};
            if (cfgp.parse(a, csrc, &cdiag)) |parsed| cfg_val = parsed else |_| {}
        } else if (std.Io.Dir.cwd().readFileAlloc(io, cpath, a, .limited(1 << 22))) |csrc| {
            var cdiag: cfgp.Diag = .{};
            if (cfgp.parse(a, csrc, &cdiag)) |parsed| cfg_val = parsed else |_| {}
        } else |_| {}
        if (o.const_overrides.len > 0) {
            if (cfg_val == null) cfg_val = .{};
            var odiag: cfgp.Diag = .{};
            cfgp.applyOverrides(a, &cfg_val.?, o.const_overrides, &odiag) catch
                return rep.failAt("config", 151, .{ .hint = "use -const NAME=VALUE or -const NAME<-Def" }, "-const: {s}", .{odiag.msg});
        }
        var dead_rules: []const @import("reduce.zig").DeadRule = &.{};
        var por_plan: ?@import("reduce.zig").PorPlan = null;
        if (cfg_val != null) {
            var po = o.toPrep();
            po.auto_canonicalize = true;
            po.por = true;
            const ipr = try a.create(Prep);
            // Quiet best-effort prepare so inspect reports dead-var / POR rules without failing on incomplete cfgs
            const silent_rep = Rep{ .a = a, .io = io, .json = false, .quiet = true };
            if (prep.prepare(a, io, po, silent_rep, ipr)) |prc| {
                if (prc == 0) {
                    dead_rules = ipr.p.dead_rules;
                    por_plan = ipr.p.por;
                    ipr.deinit();
                }
            } else |_| {}
        }
        var buf: [4096]u8 = undefined;
        var fw = std.Io.File.stdout().writerStreaming(io, &buf);
        try format.writeInspect(&fw.interface, &m, if (cfg_val) |*cv| cv else null, spath, o.json, dead_rules, por_plan);
        try fw.interface.flush();
        return 0;
    }
    if (o.lint_mode) {
        if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz lint [-config FILE] [-profile NAME] [-I DIR] [-json] SPEC" }, "no spec file given", .{});
        if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;
        return lint.run(a, io, .{ .spec = o.spec.?, .cfg_path = o.cfg_path, .cfg_content = o.cfg_content, .profile = o.profile, .const_overrides = o.const_overrides, .search_paths = o.search_paths, .json = o.json });
    }
    if (o.spec == null) {
        // Bare `tlz` / `tlz check`: auto-discover specs from tlz.toml or ./specs/ or cwd.
        if (!o.sim_cmd and !o.test_cmd and !o.build_mode) {
            const found = try discoverSpecs(a, io, &tcfg);
            if (found.len == 1) {
                o.spec = found[0];
                try paths.append(a, found[0]);
            } else if (found.len > 1) {
                var worst: u8 = 0;
                for (found) |sp| {
                    var sub = o;
                    sub.spec = sp;
                    const rc = try runSingleCheck(init, &sub, rep);
                    if (rc != 0 and worst == 0) worst = rc;
                }
                return worst;
            }
        }
    }
    if (o.spec == null) {
        if (o.json) return rep.failAt("config", 2, .{ .hint = if (o.sim_cmd) "tlz check --sim [options] SPEC" else "tlz [check] [options] SPEC (see tlz --help)" }, "no spec file given", .{});
        std.debug.print("{s}", .{if (o.sim_cmd) sim_usage else usage});
        return 2;
    }

    if (o.coverage or o.dump_trace_fmt != null) {
        if (o.mode == .compiled) {
            if (o.coverage) return rep.fail("config", 151, "-coverage needs the interpreter (it cannot be combined with -compiled)", .{});
            return rep.fail("config", 151, "-dumpTrace needs the interpreter (it cannot be combined with -compiled)", .{});
        }
        o.mode = .interp;
    }

    if (paths.items.len > 1) return rep.failAt("config", 151, .{ .hint = "pass one SPEC file" }, "unexpected extra spec argument '{s}'", .{paths.items[1]});
    if (try loadStdinCfg(a, io, &o, rep)) |rc| return rc;

    if (o.emit_tla) {
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        const tla_src = pr.lowered_tla orelse return rep.fail("config", 151, "--emit-tla requires a .tlz input file", .{});
        const cfg_src = pr.lowered_cfg orelse "";
        const mod_name = if (pr.tlz_checked) |cs| cs.name else std.fs.path.stem(pr.spath);
        if (o.emit_tla_out) |dir| {
            const cwd = std.Io.Dir.cwd();
            cwd.createDirPath(io, dir) catch return rep.fail("semantic", 150, "cannot create {s}", .{dir});
            const tp = try std.fmt.allocPrint(a, "{s}/{s}.tla", .{ dir, mod_name });
            const cp = try std.fmt.allocPrint(a, "{s}/{s}.cfg", .{ dir, mod_name });
            cwd.writeFile(io, .{ .sub_path = tp, .data = tla_src }) catch return rep.fail("semantic", 150, "cannot write {s}", .{tp});
            cwd.writeFile(io, .{ .sub_path = cp, .data = cfg_src }) catch return rep.fail("semantic", 150, "cannot write {s}", .{cp});
            var obuf: [1024]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            if (o.json) {
                try ofw.interface.writeAll("{\"status\":\"ok\",\"tla\":");
                try rt.jsonStr(&ofw.interface, tp);
                try ofw.interface.writeAll(",\"cfg\":");
                try rt.jsonStr(&ofw.interface, cp);
                try ofw.interface.print(",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rt.version, rt.schema });
            } else {
                try ofw.interface.print("Wrote {s} and {s}\n", .{ tp, cp });
            }
            try ofw.interface.flush();
        } else {
            var obuf: [16 * 1024]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            try ofw.interface.writeAll(tla_src);
            try ofw.interface.flush();
        }
        return 0;
    }

    if (o.emit_dir) |dir| {
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        if (prep.notCompilable(pr)) |w| return rep.fail("semantic", 150, "cannot compile {s}: {s}", .{ pr.spath, w });
        var comp = try compile.Compiler.create(a, &pr.p);
        if (pr.prop_nodes.len > 0) comp.live = &pr.live;
        const code = compile.emit(&comp, pr.check_deadlock, pr.spath, pr.cpath) catch |e| switch (e) {
            error.CompileFailed => {
                const fl = ast.fileLine(pr.p.src_files, pr.spath, comp.err_line);
                return rep.fail("semantic", 150, "{s}:{d}: {s}", .{ fl.file, fl.line, comp.err_msg });
            },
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

    if (o.watch_mode) {
        return runWatch(init, &o, rep);
    }
    if (o.json_agent) {
        return runAgentCheck(init, &o, rep);
    }
    if (o.audit_mutate and !o.audit_mode and !o.viz_mode and !o.studio_mode and !o.verdict) {
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return audit.runAudit(a, io, init.environ_map, pr, if (pr.surface) |*sm| sm else null, .{
            .mutate = true,
            .max_mutants = o.max_mutants,
            .mutant_max_states = o.mutant_max_states,
            .mutant_timeout_s = o.mutant_timeout,
            .max_states = o.max_states,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .workers = o.workers,
            .interp_only = o.mode == .interp,
            .json = o.json,
        });
    }
    if (o.summary_md_out != null or o.collect_all) {
        return runCheckWithSummary(init, &o, rep);
    }
    if (o.verdict) {
        return runVerdict(init, &o, rep);
    }
    if (o.simulate) {
        // Use compiled native simulation when explicitly requested (-compiled) or
        // when the requested step budget is large enough to amortize compilation.
        if (o.mode == .compiled or (o.mode == .auto and o.sim_num *| o.sim_depth >= 100_000)) {
            return hybrid(init, &o);
        }
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        return runSim(a, io, &o, pr, null);
    }
    if (o.mode == .interp) {
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        if (!o.no_witness) {
            if (try checkWitnessGate(a, io, &o, pr)) |wrc| return wrc;
        }
        if (pr.auto_sym_orbits > 0) note(&o, "auto-symmetry: {d} orbit(s)", .{pr.auto_sym_orbits});
        logReductionNotes(&o, pr);
        return runInterp(a, io, &o, pr, .{ .budget = o.budget });
    }
    return hybrid(init, &o);
}

fn runVerdict(init: std.process.Init, o: *Opts, rep: Rep) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const t0 = std.Io.Timestamp.now(io, .awake);

    if (o.no_witness) return rep.fail("config", 151, "--verdict cannot be combined with --no-witness", .{});
    if (o.simulate) return rep.fail("config", 151, "--verdict requires exhaustive checking, not simulation", .{});
    if (o.max_states != null or o.max_depth != null) return rep.fail("config", 151, "--verdict requires an unbounded exhaustive check (remove -maxstates / -maxdepth)", .{});

    const is_tlz = if (o.spec) |sp| std.mem.endsWith(u8, sp, ".tlz") else false;
    if (is_tlz) o.require_lock = true;
    o.strict_pack = true;
    o.no_witness = false;

    const pr = try a.create(Prep);
    const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
    if (pc != 0) {
        if (!o.json) std.debug.print("Verdict: SOME LAWS FAIL\n", .{});
        return pc;
    }
    defer pr.deinit();

    const sm: ?*const @import("tlz_lower.zig").SurfaceMap = if (pr.surface) |*s| s else null;

    // 1. Witness reachability gate
    const wts = try audit.checkWitnesses(a, io, pr, sm, null, o.deadline_ns, o.max_mem_bytes);
    for (wts) |wt| {
        if (wt.status != .reachable) {
            var obuf: [2048]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            if (o.json) {
                try ofw.interface.writeAll("{\"status\":\"audit-failed\",\"verdict\":\"SOME LAWS FAIL\",\"kind\":\"unreachable-witness\",\"witness\":");
                try rt.jsonStr(&ofw.interface, wt.name);
                try ofw.interface.print(",\"message\":\"witness '{s}' is not reachable (vacuous spec)\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ wt.name, rt.version, rt.schema });
            } else {
                try ofw.interface.print("Error: witness '{s}' is not reachable (vacuous spec)\nVerdict: SOME LAWS FAIL\n", .{wt.name});
            }
            try ofw.interface.flush();
            return 15;
        }
    }

    // 2. Full state-space verification + independent cross-check + dead-action gate
    const live: ?*const L.Live = if (pr.prop_nodes.len > 0) &pr.live else null;
    var why: []const u8 = "";
    const cache_dir = try cache.cacheDir(a, io, init.environ_map);
    const mcpu = cache.targetMcpu(init.environ_map);
    const settled = try prep.settle(a, io, pr, cache_dir, mcpu, &why);
    const em: ?cache.Emitted = if (settled) |s| s.em else null;
    if (em == null and pr.strict_pack_err) {
        if (!o.json) std.debug.print("Verdict: SOME LAWS FAIL\n", .{});
        return rep.fail("semantic", 150, "{s}", .{why});
    }

    var distinct: u64 = 0;
    var generated: u64 = 0;
    var depth: u64 = 0;
    var cross_checked = false;
    var used_compiled = false;
    var path_str: []const u8 = "interp";
    var dead_actions: [][]const u8 = &.{};

    const can_compile = em != null and o.mode != .interp and cache.zigInPath(a, io, init.environ_map);
    // em null without a reason: no compiled layout holds the spec's values
    if (o.mode == .compiled and !can_compile and (em != null or why.len > 0)) {
        if (!o.json) std.debug.print("Verdict: SOME LAWS FAIL\n", .{});
        if (em == null) return rep.fail("semantic", 150, "cannot compile {s}: {s}", .{ pr.spath, why });
        return rep.fail("semantic", 150, "zig was not found in PATH; cannot build compiled checker", .{});
    }

    if (can_compile) {
        const e = em.?;
        const hash = settled.?.hash;
        const cached_bin = try std.fmt.allocPrint(a, "{s}/{s}/spec", .{ cache_dir, hash });
        const cwd = std.Io.Dir.cwd();
        var bin: ?[]const u8 = if (cache.exists(io, cached_bin)) cached_bin else null;
        if (bin == null) {
            cwd.createDirPath(io, cache_dir) catch {};
            bin = try cache.buildBinary(a, io, cache_dir, hash, e, mcpu, o.deadline_ns, null, null);
        }
        if (bin) |bpath| {
            var sfx: [8]u8 = undefined;
            cache.randomSuffix(io, &sfx);
            const wd = try std.fmt.allocPrint(a, "{s}/verdict-{s}", .{ cache_dir, sfx });
            try cwd.createDirPath(io, wd);
            defer cwd.deleteTree(io, wd) catch {};
            const cpath = try std.fmt.allocPrint(a, "{s}/consts.bin", .{wd});
            try cwd.writeFile(io, .{ .sub_path = cpath, .data = e.blob });

            var argv: std.ArrayList([]const u8) = .empty;
            try argv.appendSlice(a, &.{
                bpath,
                "-workers",
                try std.fmt.allocPrint(a, "{d}", .{o.workers}),
                "-consts",
                cpath,
                "-file",
                pr.spath,
                "-json",
            });
            if (pr.p.src_files.len > 1) for (pr.p.src_files[1..]) |f| try argv.appendSlice(a, &.{ "-file", f.path });
            if (!o.fast) try argv.append(a, "-deterministic");
            if (o.deadline_ns) |dl| {
                const left = @max(0, dl - std.Io.Timestamp.now(io, .awake).nanoseconds);
                try argv.appendSlice(a, &.{ "-timeout", try std.fmt.allocPrint(a, "{d:.3}", .{@as(f64, @floatFromInt(left)) / 1e9}) });
            }
            if (o.max_mem_bytes) |mm| try argv.appendSlice(a, &.{ "-maxmem", try std.fmt.allocPrint(a, "{d}", .{mm}) });

            const rres = try std.process.run(a, io, .{ .argv = argv.items, .stdout_limit = .limited(8 << 20) });
            const rc: u8 = switch (rres.term) {
                .exited => |c| c,
                else => 255,
            };
            const trimmed = std.mem.trim(u8, rres.stdout, " \t\r\n");
            const last_line = if (std.mem.lastIndexOfScalar(u8, trimmed, '\n')) |nl| trimmed[nl + 1 ..] else trimmed;

            if (rc == 97) if (cache.takeSpill(a, io, cpath)) |at| settled.?.spilled(a, io, cache_dir, at);
            if (rc != 97) {
                if (rc != 0) {
                    var obuf: [4096]u8 = undefined;
                    var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
                    if (o.json) {
                        if (last_line.len >= 2 and last_line[0] == '{' and last_line[last_line.len - 1] == '}') {
                            try ofw.interface.writeAll(last_line[0 .. last_line.len - 1]);
                            try ofw.interface.writeAll(",\"verdict\":\"SOME LAWS FAIL\"}\n");
                        } else {
                            try ofw.interface.print("{{\"status\":\"error\",\"verdict\":\"SOME LAWS FAIL\",\"message\":\"compiled checker exited with code {d}\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ rc, rt.version, rt.schema });
                        }
                    } else {
                        try ofw.interface.print("Error: verification failed (exit {d})\n", .{rc});
                        if (last_line.len > 0) try ofw.interface.print("{s}\n", .{last_line});
                        try ofw.interface.writeAll("Verdict: SOME LAWS FAIL\n");
                    }
                    try ofw.interface.flush();
                    return rc;
                }

                // Parse compiled stats
                const parsed = std.json.parseFromSlice(std.json.Value, a, last_line, .{}) catch null;
                if (parsed) |pv| if (pv.value == .object) {
                    const obj = pv.value.object;
                    if (obj.get("distinct")) |dv| if (dv == .integer and dv.integer >= 0) {
                        distinct = @intCast(dv.integer);
                    };
                    if (obj.get("generated")) |gv| if (gv == .integer and gv.integer >= 0) {
                        generated = @intCast(gv.integer);
                    };
                    if (obj.get("depth")) |dpv| if (dpv == .integer and dpv.integer >= 0) {
                        depth = @intCast(dpv.integer);
                    };
                };
                used_compiled = true;
                path_str = "compiled";

                // Independent cross-check with interpreter on tractable state spaces
                const cross_limit: u64 = 50_000;
                if (distinct <= cross_limit and o.auto_symmetry == false and o.auto_canonicalize == false and o.por == false) {
                    const ires = try check.run(&pr.p, .{
                        .threads = 1,
                        .check_deadlock = pr.check_deadlock,
                        .io = io,
                        .live = live,
                        .coverage = true,
                        .deadline_ns = o.deadline_ns,
                        .max_mem_bytes = o.max_mem_bytes,
                    });
                    if (ires.outcome != .ok or ires.distinct != distinct or ires.generated != generated) {
                        var obuf: [2048]u8 = undefined;
                        var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
                        if (o.json) {
                            try ofw.interface.print(
                                "{{\"status\":\"error\",\"verdict\":\"SOME LAWS FAIL\",\"kind\":\"cross-check-mismatch\",\"message\":\"compiled ({d} distinct, {d} generated) disagreed with interpreter ({d} distinct, {d} generated, outcome={s})\",\"version\":\"{s}\",\"schema\":{d}}}\n",
                                .{ distinct, generated, ires.distinct, ires.generated, @tagName(ires.outcome), rt.version, rt.schema },
                            );
                        } else {
                            try ofw.interface.print(
                                "Error: independent cross-check mismatch! compiled=({d} distinct, {d} generated) vs interp=({d} distinct, {d} generated, outcome={s})\nVerdict: SOME LAWS FAIL\n",
                                .{ distinct, generated, ires.distinct, ires.generated, @tagName(ires.outcome) },
                            );
                        }
                        try ofw.interface.flush();
                        return 255;
                    }
                    cross_checked = true;
                    path_str = "compiled+interp";
                    const da = try audit.deadActionsFromCoverage(a, pr, sm, ires.cov);
                    dead_actions = da.dead;
                } else {
                    const da = try audit.checkDeadActions(a, io, pr, sm, cross_limit, o.deadline_ns, o.max_mem_bytes);
                    dead_actions = da.dead;
                }
            }
        }
    }

    if (!used_compiled) {
        const ires = try check.run(&pr.p, .{
            .threads = o.workers,
            .check_deadlock = pr.check_deadlock,
            .io = io,
            .live = live,
            .coverage = true,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
        });
        const code = format.exitCode(ires);
        if (code != 0) {
            const secs = format.secsSince(io, t0);
            var obuf: [4096]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            if (o.json) {
                var jbuf: std.Io.Writer.Allocating = .init(a);
                try format.jsonResult(a, &jbuf.writer, &pr.p, ires, false, .{ .path = "interp", .secs = secs, .spath = pr.spath });
                const line = std.mem.trimEnd(u8, jbuf.written(), " \t\r\n");
                if (line.len >= 2 and line[line.len - 1] == '}') {
                    try ofw.interface.writeAll(line[0 .. line.len - 1]);
                    try ofw.interface.writeAll(",\"verdict\":\"SOME LAWS FAIL\"}\n");
                } else {
                    try ofw.interface.writeAll(jbuf.written());
                }
            } else {
                try ofw.interface.print("Error: verification failed ({s})\nVerdict: SOME LAWS FAIL\n", .{@tagName(ires.outcome)});
            }
            try ofw.interface.flush();
            return code;
        }
        distinct = ires.distinct;
        generated = ires.generated;
        depth = ires.depth;
        path_str = "interp";
        const da = try audit.deadActionsFromCoverage(a, pr, sm, ires.cov);
        dead_actions = da.dead;
    }

    // 3. Dead-action gate
    if (dead_actions.len > 0) {
        var obuf: [2048]u8 = undefined;
        var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
        if (o.json) {
            try ofw.interface.writeAll("{\"status\":\"audit-failed\",\"verdict\":\"SOME LAWS FAIL\",\"kind\":\"dead-actions\",\"deadActions\":[");
            for (dead_actions, 0..) |dn, di| {
                if (di > 0) try ofw.interface.writeByte(',');
                try rt.jsonStr(&ofw.interface, dn);
            }
            try ofw.interface.print("],\"message\":\"{d} dead action(s) never fired\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ dead_actions.len, rt.version, rt.schema });
        } else {
            try ofw.interface.print("Error: {d} dead action(s) never fired:", .{dead_actions.len});
            for (dead_actions) |dn| try ofw.interface.print(" {s}", .{dn});
            try ofw.interface.writeAll("\nVerdict: SOME LAWS FAIL\n");
        }
        try ofw.interface.flush();
        return 15;
    }

    // 4. All gates passed!
    const secs = format.secsSince(io, t0);
    var obuf: [4096]u8 = undefined;
    var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
    const w = &ofw.interface;
    if (o.json) {
        try w.print(
            "{{\"status\":\"ok\",\"verdict\":\"ALL LAWS CHECK\",\"locked\":{},\"strictPack\":{},\"crossChecked\":{},\"witnessesChecked\":{d},\"deadActions\":[],\"path\":\"{s}\",\"generated\":{d},\"distinct\":{d},\"depth\":{d},\"elapsed\":{d:.4},\"version\":\"{s}\",\"schema\":{d}}}\n",
            .{ is_tlz, used_compiled, cross_checked, wts.len, path_str, generated, distinct, depth, secs, rt.version, rt.schema },
        );
    } else {
        try w.writeAll("Verdict: ALL LAWS CHECK\n");
        try w.print("  contract: {s}\n", .{if (is_tlz) "locked (.tlz.lock verified)" else "standalone (.tla)"});
        try w.print("  packing:  {s}\n", .{if (used_compiled) "strict-pack ok (compiled)" else "interp"});
        if (cross_checked) {
            try w.print("  cross:    compiled == interp ({d} distinct, {d} generated, depth {d})\n", .{ distinct, generated, depth });
        } else {
            try w.print("  search:   {s} ({d} distinct, {d} generated, depth {d})\n", .{ path_str, distinct, generated, depth });
        }
        try w.print("  witness:  {d}/{d} reachable\n", .{ wts.len, wts.len });
        try w.writeAll("  actions:  0 dead\n");
        try w.print("Finished in {d:.2}s.\n", .{secs});
    }
    try w.flush();
    return 0;
}

fn checkWitnessGate(a: std.mem.Allocator, io: std.Io, o: *const Opts, pr: *Prep) !?u8 {
    const sm = if (pr.surface) |*s| s else return null;
    if (sm.witness_names.len == 0) return null;
    const wts = try audit.checkWitnesses(a, io, pr, sm, o.max_states, o.deadline_ns, o.max_mem_bytes);
    for (wts) |wt| {
        if (wt.status == .unreachable_) {
            var obuf: [2048]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            if (o.json) {
                try ofw.interface.writeAll("{\"status\":\"audit-failed\",\"kind\":\"unreachable-witness\",\"witness\":");
                try rt.jsonStr(&ofw.interface, wt.name);
                try ofw.interface.print(",\"message\":\"witness '{s}' is unreachable (vacuous spec)\",\"version\":\"{s}\",\"schema\":{d}}}\n", .{ wt.name, rt.version, rt.schema });
            } else {
                try ofw.interface.print("Error: witness '{s}' is unreachable (vacuous spec; pass --no-witness to skip)\n", .{wt.name});
            }
            try ofw.interface.flush();
            return 15;
        }
    }
    return null;
}

fn logReductionNotes(o: *const Opts, pr: *const Prep) void {
    if (!o.verbose) return;
    if (pr.p.dead_rules.len > 0) {
        note(o, "auto-canonicalize: {d} rule(s)", .{pr.p.dead_rules.len});
        for (pr.p.dead_rules) |r| {
            note(o, "  dead-var: {s} when {s}", .{ pr.p.var_names[r.var_idx], r.guard_text });
        }
    }
    if (pr.p.por) |pp| {
        note(o, "por: {d} action(s), {d} independent pair(s), {d} ample-eligible", .{
            pp.actions.len,
            pp.indep_pairs,
            @popCount(pp.ample_ok),
        });
    }
}

fn collectTlzInDir(a: std.mem.Allocator, io: std.Io, dir_path: []const u8, out: *std.ArrayList([]const u8)) !void {
    const cwd = std.Io.Dir.cwd();
    var dir = cwd.openDir(io, dir_path, .{ .iterate = true }) catch return;
    defer dir.close(io);
    var it = dir.iterate();
    while (try it.next(io)) |ent| {
        if (ent.kind != .file) continue;
        if (!std.mem.endsWith(u8, ent.name, ".tlz")) continue;
        // Skip pure law contract files when auto-discovering runnable specs.
        if (std.mem.eql(u8, ent.name, "LAWS.tlz") or std.mem.endsWith(u8, ent.name, ".laws.tlz")) continue;
        const full = if (std.mem.eql(u8, dir_path, "."))
            try a.dupe(u8, ent.name)
        else
            try std.fmt.allocPrint(a, "{s}/{s}", .{ std.mem.trimEnd(u8, dir_path, "/"), ent.name });
        try out.append(a, full);
    }
}

fn discoverSpecs(a: std.mem.Allocator, io: std.Io, tcfg: *const toml.Config) ![]const []const u8 {
    var out: std.ArrayList([]const u8) = .empty;
    const cwd = std.Io.Dir.cwd();
    if (tcfg.spec.paths.len > 0) {
        for (tcfg.spec.paths) |p| {
            const st = cwd.statFile(io, p, .{}) catch continue;
            if (st.kind == .directory) {
                try collectTlzInDir(a, io, p, &out);
            } else if (st.kind == .file) {
                try out.append(a, p);
            }
        }
        std.mem.sort([]const u8, out.items, {}, struct {
            fn lt(_: void, x: []const u8, y: []const u8) bool {
                return std.mem.lessThan(u8, x, y);
            }
        }.lt);
        return out.items;
    }
    try collectTlzInDir(a, io, "specs", &out);
    if (out.items.len == 0) try collectTlzInDir(a, io, ".", &out);
    std.mem.sort([]const u8, out.items, {}, struct {
        fn lt(_: void, x: []const u8, y: []const u8) bool {
            return std.mem.lessThan(u8, x, y);
        }
    }.lt);
    return out.items;
}

fn runSingleCheck(init: std.process.Init, o: *Opts, rep: Rep) !u8 {
    if (o.json_agent) return runAgentCheck(init, o, rep);
    if (o.summary_md_out != null or o.collect_all) return runCheckWithSummary(init, o, rep);
    if (o.verdict) return runVerdict(init, o, rep);
    if (o.mode == .interp) {
        const a = init.arena.allocator();
        const io = init.io;
        const pr = try a.create(Prep);
        const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
        if (pc != 0) return pc;
        defer pr.deinit();
        if (!o.no_witness) {
            if (try checkWitnessGate(a, io, o, pr)) |wrc| return wrc;
        }
        return runInterp(a, io, o, pr, .{ .budget = o.budget });
    }
    return hybrid(init, o);
}

fn runBuild(a: std.mem.Allocator, io: std.Io, o: *const Opts, lang_str: []const u8, rep: Rep) !u8 {
    if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz build --lang ts|py|tla [-out FILE|DIR] SPEC.tlz" }, "no spec file given", .{});
    const lang: codegen.Lang = if (std.mem.eql(u8, lang_str, "ts"))
        .ts
    else if (std.mem.eql(u8, lang_str, "py"))
        .py
    else
        return rep.failAt("config", 151, .{ .hint = "supported languages: ts, py, tla" }, "unsupported --lang '{s}'", .{lang_str});

    var po = o.toPrep();
    po.skip_lock = !o.require_lock;
    const pr = try a.create(Prep);
    const pc = try prep.prepare(a, io, po, rep, pr);
    if (pc != 0) return pc;
    defer pr.deinit();

    const cs = pr.tlz_checked orelse return rep.failAt("config", 151, .{}, "tlz build --lang ts|py requires a .tlz file", .{});
    const sm = if (pr.surface) |*s| s else return rep.failAt("semantic", 150, .{}, "missing surface map for .tlz build", .{});
    const content = try codegen.emitBuild(a, cs, sm, lang);

    const ext = if (lang == .ts) "ts" else "py";
    const stem = std.fs.path.stem(o.spec.?);
    const out_path = o.emit_tla_out orelse try std.fmt.allocPrint(a, "{s}.tlz.gen.{s}", .{ stem, ext });
    if (std.mem.eql(u8, out_path, "-")) {
        var obuf: [16 * 1024]u8 = undefined;
        var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
        try ofw.interface.writeAll(content);
        try ofw.interface.flush();
        return 0;
    }
    const cwd = std.Io.Dir.cwd();
    if (std.fs.path.dirname(out_path)) |parent| {
        if (parent.len > 0) cwd.createDirPath(io, parent) catch {};
    }
    cwd.writeFile(io, .{ .sub_path = out_path, .data = content }) catch |e|
        return rep.fail("semantic", 150, "cannot write '{s}': {s}", .{ out_path, @errorName(e) });
    var obuf: [1024]u8 = undefined;
    var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
    if (o.json) {
        try ofw.interface.writeAll("{\"status\":\"ok\",\"lang\":");
        try rt.jsonStr(&ofw.interface, lang_str);
        try ofw.interface.writeAll(",\"out\":");
        try rt.jsonStr(&ofw.interface, out_path);
        try ofw.interface.print(",\"bytes\":{d},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ content.len, rt.version, rt.schema });
    } else {
        try ofw.interface.print("Wrote {s} ({d} bytes)\n", .{ out_path, content.len });
    }
    try ofw.interface.flush();
    return 0;
}

fn runInitHarness(a: std.mem.Allocator, io: std.Io, o: *const Opts, lang: codegen.Lang, rep: Rep) !u8 {
    if (o.spec == null) return rep.failAt("config", 2, .{ .hint = "tlz test --init-harness ts|py [-out FILE] SPEC.tlz" }, "no spec file given", .{});
    var po = o.toPrep();
    po.skip_lock = !o.require_lock;
    const pr = try a.create(Prep);
    const pc = try prep.prepare(a, io, po, rep, pr);
    if (pc != 0) return pc;
    defer pr.deinit();

    const cs = pr.tlz_checked orelse return rep.failAt("config", 151, .{}, "tlz test --init-harness requires a .tlz file", .{});
    const stem = std.fs.path.stem(o.spec.?);
    const ext = if (lang == .ts) "ts" else "py";
    const gen_import = if (lang == .ts)
        try std.fmt.allocPrint(a, "./{s}.tlz.gen", .{stem})
    else
        try std.fmt.allocPrint(a, "{s}_tlz_gen", .{stem});
    const content = try codegen.emitInitHarness(a, cs, lang, gen_import);
    const out_path = o.emit_tla_out orelse try std.fmt.allocPrint(a, "{s}.harness.{s}", .{ stem, ext });
    if (std.mem.eql(u8, out_path, "-")) {
        var obuf: [16 * 1024]u8 = undefined;
        var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
        try ofw.interface.writeAll(content);
        try ofw.interface.flush();
        return 0;
    }
    const cwd = std.Io.Dir.cwd();
    if (std.fs.path.dirname(out_path)) |parent| {
        if (parent.len > 0) cwd.createDirPath(io, parent) catch {};
    }
    cwd.writeFile(io, .{ .sub_path = out_path, .data = content }) catch |e|
        return rep.fail("semantic", 150, "cannot write '{s}': {s}", .{ out_path, @errorName(e) });
    var obuf: [1024]u8 = undefined;
    var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
    if (o.json) {
        try ofw.interface.writeAll("{\"status\":\"ok\",\"lang\":");
        try rt.jsonStr(&ofw.interface, ext);
        try ofw.interface.writeAll(",\"out\":");
        try rt.jsonStr(&ofw.interface, out_path);
        try ofw.interface.print(",\"bytes\":{d},\"version\":\"{s}\",\"schema\":{d}}}\n", .{ content.len, rt.version, rt.schema });
    } else {
        try ofw.interface.print("Wrote starter harness {s} ({d} bytes)\n", .{ out_path, content.len });
    }
    try ofw.interface.flush();
    return 0;
}

fn specMtimeSig(io: std.Io, spec_path: []const u8) u96 {
    const cwd = std.Io.Dir.cwd();
    var sig: u96 = 0;
    if (cwd.statFile(io, spec_path, .{})) |st| {
        sig ^= @bitCast(st.mtime.nanoseconds);
    } else |_| {}
    if (std.fs.path.dirname(spec_path)) |dir| {
        var buf: [512]u8 = undefined;
        if (std.fmt.bufPrint(&buf, "{s}/LAWS.tlz", .{dir})) |lp| {
            if (cwd.statFile(io, lp, .{})) |st| {
                const ns: u96 = @bitCast(st.mtime.nanoseconds);
                sig ^= std.math.rotl(u96, ns, 17);
            } else |_| {}
        } else |_| {}
    } else {
        if (cwd.statFile(io, "LAWS.tlz", .{})) |st| {
            const ns: u96 = @bitCast(st.mtime.nanoseconds);
            sig ^= std.math.rotl(u96, ns, 17);
        } else |_| {}
    }
    return sig;
}

fn runWatch(init: std.process.Init, o: *Opts, rep: Rep) !u8 {
    const io = init.io;
    const spath = o.spec.?;
    var last_sig: u96 = specMtimeSig(io, spath);
    var first = true;
    while (true) {
        if (first) {
            first = false;
        } else {
            io.sleep(std.Io.Duration.fromMilliseconds(250), .awake) catch break;
            const cur_sig = specMtimeSig(io, spath);
            if (cur_sig == last_sig) continue;
            last_sig = cur_sig;
            std.debug.print("\ntlz --watch: change detected, re-checking {s}...\n", .{spath});
        }
        var sub = o.*;
        sub.watch_mode = false;
        _ = runSingleCheck(init, &sub, rep) catch |e| {
            std.debug.print("tlz --watch: error: {s}\n", .{@errorName(e)});
        };
    }
    return 0;
}

fn isFaultName(sm: ?*const @import("tlz_lower.zig").SurfaceMap, name: []const u8) bool {
    const s = sm orelse return false;
    for (s.fault_names) |fnm| if (std.mem.eql(u8, fnm, name)) return true;
    return false;
}

fn findInvNode(p: *const E.Program, name: []const u8) ?*const ast.Node {
    for (p.invariants, p.invariant_names) |inv, inm| {
        if (std.mem.eql(u8, inm, name)) return inv;
    }
    return null;
}

fn runCheckWithSummary(init: std.process.Init, o: *Opts, rep: Rep) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const t0 = std.Io.Timestamp.now(io, .awake);
    const pr = try a.create(Prep);
    const pc = try prep.prepare(a, io, o.toPrep(), rep, pr);
    if (pc != 0) return pc;
    defer pr.deinit();

    const sm: ?*const @import("tlz_lower.zig").SurfaceMap = if (pr.surface) |*s| s else null;
    const live: ?*const L.Live = if (pr.prop_nodes.len > 0) &pr.live else null;
    const res = try check.run(&pr.p, .{
        .threads = o.workers,
        .check_deadlock = pr.check_deadlock,
        .io = io,
        .live = live,
        .coverage = o.summary_md_out != null or o.coverage,
        .max_states = o.max_states,
        .max_depth = o.max_depth,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
        .no_vm = o.no_vm,
        .collect_all = o.collect_all,
    });
    const secs = format.secsSince(io, t0);
    const code = format.exitCode(res);

    if (o.summary_md_out) |md_target| {
        var lock_state: summary_md.LockState = .unlocked;
        var lock_path: ?[]const u8 = null;
        var lock_reason: ?[]const u8 = null;
        var scope_consts: []const summary_md.ScopeConst = &.{};
        var spec_name: []const u8 = std.fs.path.stem(pr.spath);
        var follows: ?[]const u8 = null;
        var profile_name: ?[]const u8 = o.profile;
        if (pr.tlz_checked) |cs| {
            spec_name = cs.name;
            follows = cs.spec_file.follows;
            if (profile_name == null and cs.checks.len > 0) profile_name = cs.checks[0].name;
            scope_consts = try summary_md.collectProfileConsts(a, cs, o.profile);
            const lst = try lock.verify(a, io, cs, false);
            lock_path = lst.lock_path;
            lock_reason = lst.reason;
            lock_state = if (!lst.locked) .unlocked else if (lst.ok) .locked else .tampered;
        }

        // Collect law statuses from this single BFS pass
        var laws: std.ArrayList(summary_md.LawRow) = .empty;
        for (pr.p.invariant_names) |inm| {
            if (std.mem.eql(u8, inm, "TypeOK")) continue;
            var failed = (res.outcome == .invariant and std.mem.eql(u8, res.bad_invariant, inm));
            if (!failed) for (res.extra_violations) |ev| {
                if (std.mem.eql(u8, ev.name, inm)) {
                    failed = true;
                    break;
                }
            };
            try laws.append(a, .{
                .name = inm,
                .kind = "safety",
                .passed = !failed,
                .note = if (failed) "counterexample found" else null,
            });
        }
        if (live) |lv| {
            for (lv.props) |prp| {
                const failed = (res.outcome == .property and std.mem.eql(u8, res.bad_invariant, prp.name));
                try laws.append(a, .{
                    .name = prp.name,
                    .kind = "temporal",
                    .passed = !failed,
                    .note = if (failed) "violated" else null,
                });
            }
        }

        var wit_rows: std.ArrayList(summary_md.WitnessRow) = .empty;
        if (!o.no_witness and sm != null and sm.?.witness_names.len > 0) {
            const wts = try audit.checkWitnesses(a, io, pr, sm, o.max_states, o.deadline_ns, o.max_mem_bytes);
            for (wts) |wt| {
                try wit_rows.append(a, .{
                    .name = wt.name,
                    .status = switch (wt.status) {
                        .reachable => .reachable,
                        .unreachable_ => .unreachable_,
                        .inconclusive => .inconclusive,
                    },
                    .steps = wt.steps,
                });
            }
        }

        const da = try audit.deadActionsFromCoverage(a, pr, sm, res.cov);
        var act_rows: std.ArrayList(summary_md.ActionRow) = .empty;
        for (da.rows) |row| {
            try act_rows.append(a, .{
                .name = row.name,
                .is_fault = isFaultName(sm, row.name),
                .generated = row.generated,
                .distinct = row.distinct,
            });
        }

        const verdict_str: []const u8 = switch (res.outcome) {
            .ok => "ok",
            .invariant => "invariant",
            .deadlock => "deadlock",
            .property => "liveness",
            .bound, .budget => "incomplete",
            .eval_error => "error",
        };
        const inc_reason: ?[]const u8 = if (res.outcome == .bound) @tagName(res.bound) else if (res.outcome == .budget) "budget" else null;

        const md = try summary_md.renderAlloc(a, .{
            .spec_name = spec_name,
            .follows = follows,
            .profile_name = profile_name,
            .scope_consts = scope_consts,
            .lock_state = lock_state,
            .lock_path = lock_path,
            .lock_reason = lock_reason,
            .verdict = verdict_str,
            .incomplete_reason = inc_reason,
            .deadlock_check = pr.check_deadlock,
            .generated = res.generated,
            .distinct = res.distinct,
            .depth = res.depth,
            .elapsed_s = secs,
            .engine = if (o.no_vm) "interp" else "vm",
            .laws = laws.items,
            .witnesses = wit_rows.items,
            .actions = act_rows.items,
        });

        if (std.mem.eql(u8, md_target, "-")) {
            var obuf: [8192]u8 = undefined;
            var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
            try ofw.interface.writeAll(md);
            try ofw.interface.flush();
            return code;
        } else {
            std.Io.Dir.cwd().writeFile(io, .{ .sub_path = md_target, .data = md }) catch |e|
                return rep.fail("semantic", 150, "cannot write --summary-md '{s}': {s}", .{ md_target, @errorName(e) });
        }
    }

    var buf: [4096]u8 = undefined;
    var fw = std.Io.File.stdout().writerStreaming(io, &buf);
    const w = &fw.interface;
    if (o.json) {
        try format.jsonResult(a, w, &pr.p, res, o.coverage, .{ .path = if (o.no_vm) "interp" else "vm", .secs = secs, .spath = pr.spath });
    } else {
        switch (res.outcome) {
            .ok => try w.print("Model checking completed. No error has been found.\n", .{}),
            .invariant => {
                try w.print("Error: Invariant {s} is violated.\n", .{res.bad_invariant});
                if (res.trace) |tr| {
                    if (o.trace_diff) try format.printTraceDiff(a, w, &pr.p, tr, res.trace_labels) else try format.printTraceText(a, w, &pr.p, tr, res.trace_labels);
                }
                for (res.extra_violations) |ev| {
                    try w.print("\nError: Invariant {s} is also violated.\n", .{ev.name});
                    if (ev.trace) |etr| {
                        if (o.trace_diff) try format.printTraceDiff(a, w, &pr.p, etr, ev.labels) else try format.printTraceText(a, w, &pr.p, etr, ev.labels);
                    }
                }
            },
            .deadlock => {
                try w.print("Error: Deadlock reached.\n", .{});
                if (res.trace) |tr| {
                    if (o.trace_diff) try format.printTraceDiff(a, w, &pr.p, tr, res.trace_labels) else try format.printTraceText(a, w, &pr.p, tr, res.trace_labels);
                }
            },
            .property => try w.print("Error: Property {s} is violated.\n", .{res.bad_invariant}),
            .bound, .budget => try w.print("Search stopped early ({s}).\n", .{@tagName(res.bound)}),
            .eval_error => try w.print("Error: {s}\n", .{res.err_msg}),
        }
        try w.print("{d} states generated, {d} distinct states found, depth {d}, {d:.2} s.\n", .{ res.generated, res.distinct, res.depth, secs });
    }
    try w.flush();
    return code;
}

fn runAgentCheck(init: std.process.Init, o: *Opts, rep: Rep) !u8 {
    const a = init.arena.allocator();
    const io = init.io;
    const t0 = std.Io.Timestamp.now(io, .awake);

    var err_buf: std.Io.Writer.Allocating = .init(a);
    const silent_rep = Rep{ .a = a, .io = io, .json = false, .quiet = true, .err_w = &err_buf.writer };
    var po = o.toPrep();
    po.skip_lock = true; // inspect lock status ourselves so verdict reports lock="tampered" cleanly
    const pr = try a.create(Prep);
    const pc = try prep.prepare(a, io, po, silent_rep, pr);
    if (pc != 0) {
        const msg = std.mem.trim(u8, err_buf.written(), " \t\r\n");
        var out_buf: [4096]u8 = undefined;
        var ofw = std.Io.File.stdout().writerStreaming(io, &out_buf);
        try agent_json.writeVerdictJson(a, &ofw.interface, null, .{
            .status = "setup-error",
            .spec = o.spec,
            .error_message = if (msg.len > 0) msg else "failed to prepare spec",
            .grammar_hint = agent_json.lookupGrammarHint(msg),
            .elapsed_s = format.secsSince(io, t0),
        });
        try ofw.interface.flush();
        _ = rep;
        return pc;
    }
    defer pr.deinit();

    const sm: ?*const @import("tlz_lower.zig").SurfaceMap = if (pr.surface) |*s| s else null;

    // 1. Static lints (in-process on checked .tlz AST)
    var lint_items: std.ArrayList(agent_json.LintItem) = .empty;
    if (pr.tlz_checked) |cs| {
        var diags: std.ArrayList(lint.Diagnostic) = .empty;
        try lint.lintTlz(a, cs, &diags);
        for (diags.items) |d| {
            try lint_items.append(a, .{
                .severity = d.severity,
                .code = d.code,
                .file = d.file,
                .line = d.line,
                .col = d.col,
                .message = d.message,
                .suggested_patch = d.suggested_patch,
                .grammar_hint = if (agent_json.lookupGrammarHint(d.message)) |gh| gh.hint else null,
            });
        }
    }

    // 2. Lock status
    var lock_state: agent_json.LockState = .unlocked;
    if (pr.tlz_checked) |cs| {
        const lst = try lock.verify(a, io, cs, o.require_lock);
        lock_state = if (!lst.locked) (if (lst.ok) .unlocked else .tampered) else if (lst.ok) .ok else .tampered;
    }

    // 3. Exhaustive / bounded check with collect_all + coverage
    const live: ?*const L.Live = if (pr.prop_nodes.len > 0) &pr.live else null;
    const res = try check.run(&pr.p, .{
        .threads = 1,
        .check_deadlock = pr.check_deadlock,
        .io = io,
        .live = live,
        .coverage = true,
        .max_states = o.max_states,
        .max_depth = o.max_depth,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
        .no_vm = o.no_vm,
        .collect_all = true,
        .max_violations = 16,
    });

    // Build failed laws list with COI causal diff traces + evalBreakdown
    var failed_laws: std.ArrayList(agent_json.FailedLaw) = .empty;
    if (res.outcome == .invariant) {
        const steps0 = if (res.trace) |tr| try agent_json.fromCheckTrace(a, &pr.p, tr, res.trace_labels) else &.{};
        try failed_laws.append(a, .{
            .name = res.bad_invariant,
            .kind = "invariant",
            .steps = steps0,
            .inv_node = findInvNode(&pr.p, res.bad_invariant),
        });
        for (res.extra_violations) |ev| {
            const est = if (ev.trace) |etr| try agent_json.fromCheckTrace(a, &pr.p, etr, ev.labels) else &.{};
            try failed_laws.append(a, .{
                .name = ev.name,
                .kind = "invariant",
                .steps = est,
                .inv_node = findInvNode(&pr.p, ev.name),
            });
        }
    } else if (res.outcome == .deadlock) {
        const steps0 = if (res.trace) |tr| try agent_json.fromCheckTrace(a, &pr.p, tr, res.trace_labels) else &.{};
        try failed_laws.append(a, .{ .name = "no_deadlock", .kind = "deadlock", .steps = steps0 });
    } else if (res.outcome == .property) {
        const steps0 = if (res.trace) |tr| try agent_json.fromCheckTrace(a, &pr.p, tr, res.trace_labels) else &.{};
        try failed_laws.append(a, .{ .name = res.bad_invariant, .kind = "liveness", .steps = steps0 });
    }

    var laws_total: usize = 0;
    for (pr.p.invariant_names) |inm| if (!std.mem.eql(u8, inm, "TypeOK")) {
        laws_total += 1;
    };
    if (live) |lv| laws_total += lv.props.len;
    const laws_failed: usize = failed_laws.items.len;
    const laws_passed: usize = if (laws_total >= laws_failed) laws_total - laws_failed else 0;

    // 4. Witnesses
    var wit_items: std.ArrayList(agent_json.WitnessItem) = .empty;
    var wit_reached: usize = 0;
    if (!o.no_witness and sm != null and sm.?.witness_names.len > 0) {
        const wts = try audit.checkWitnesses(a, io, pr, sm, o.max_states, o.deadline_ns, o.max_mem_bytes);
        for (wts) |wt| {
            const reached = wt.status == .reachable;
            if (reached) wit_reached += 1;
            try wit_items.append(a, .{
                .name = wt.name,
                .reachable = reached,
                .steps = wt.steps,
            });
        }
    }

    // 5. Dead actions
    const da = try audit.deadActionsFromCoverage(a, pr, sm, res.cov);
    var dead_items: std.ArrayList(agent_json.DeadActionItem) = .empty;
    for (da.dead) |dn| {
        try dead_items.append(a, .{ .name = dn });
    }

    // 6. Redundant guards (dynamic BFS pass)
    var rg_items: std.ArrayList(agent_json.RedundantGuard) = .empty;
    const rgs = audit.findRedundantGuards(a, io, pr, sm, .{
        .max_states = o.max_states,
        .deadline_ns = o.deadline_ns,
        .max_mem_bytes = o.max_mem_bytes,
    }) catch &.{};
    for (rgs) |rg| {
        try rg_items.append(a, .{
            .action = rg.action,
            .guard = rg.expr,
            .line = rg.line,
            .profile = rg.profile orelse o.profile,
        });
    }

    // 7. Optional mutation audit (surviving mutants with escaped traces only)
    var mut_items: std.ArrayList(agent_json.MutantItem) = .empty;
    if (o.audit_mutate) {
        const mres = try audit.runMutate(a, io, init.environ_map, pr, .{
            .mutate = true,
            .max_mutants = o.max_mutants,
            .mutant_max_states = o.mutant_max_states,
            .mutant_timeout_s = o.mutant_timeout,
            .include_escaped_trace = true,
            .max_states = o.max_states,
            .deadline_ns = o.deadline_ns,
            .max_mem_bytes = o.max_mem_bytes,
            .workers = o.workers,
            .interp_only = o.mode == .interp,
        });
        for (mres.results) |mr| {
            if (mr.bucket != .survived) continue;
            var steps: []const agent_json.Step = &.{};
            if (mr.escaped_trace) |et| {
                const st_arr = try a.alloc(agent_json.Step, et.trace.len);
                for (et.trace, 0..) |sv, si| {
                    st_arr[si] = .{
                        .action = if (si == 0) null else if (si < et.actions.len and et.actions[si].len > 0) et.actions[si] else "<step>",
                        .state = sv,
                    };
                }
                steps = st_arr;
            }
            try mut_items.append(a, .{
                .id = mr.spec.id,
                .action = mr.spec.action,
                .line = mr.spec.line,
                .desc = mr.spec.desc,
                .steps = steps,
            });
        }
    }

    const gate = agent_json.GateChecklist{
        .lock = lock_state,
        .laws_passed = laws_passed,
        .laws_total = laws_total,
        .witnesses_reached = wit_reached,
        .witnesses_total = wit_items.items.len,
        .dead_actions = dead_items.items.len,
        .surviving_mutants = mut_items.items.len,
        .redundant_guards = rg_items.items.len,
    };

    const status_str: []const u8 = if (lock_state == .tampered)
        "law-tampered"
    else if (res.outcome == .bound or res.outcome == .budget)
        "incomplete"
    else if (res.outcome == .eval_error)
        "error"
    else if (gate.allPassed())
        "ok"
    else if (failed_laws.items.len > 0)
        "failed"
    else
        "audit-failed";

    const exit_code: u8 = if (lock_state == .tampered)
        14
    else if (res.outcome == .bound or res.outcome == .budget)
        98
    else if (res.outcome == .eval_error)
        255
    else if (res.outcome == .deadlock)
        11
    else if (res.outcome == .invariant)
        12
    else if (res.outcome == .property)
        13
    else if (gate.allPassed())
        0
    else
        15;

    const secs = format.secsSince(io, t0);
    var obuf: [8192]u8 = undefined;
    var ofw = std.Io.File.stdout().writerStreaming(io, &obuf);
    try agent_json.writeVerdictJson(a, &ofw.interface, &pr.p, .{
        .status = status_str,
        .spec = pr.spath,
        .profile = o.profile,
        .gate = gate,
        .engine = if (o.no_vm) "interp" else "vm",
        .distinct = res.distinct,
        .generated = res.generated,
        .depth = res.depth,
        .elapsed_s = secs,
        .lints = lint_items.items,
        .failed_laws = failed_laws.items,
        .dead_actions = dead_items.items,
        .witnesses = wit_items.items,
        .surviving_mutants = mut_items.items,
        .redundant_guards = rg_items.items,
        .error_message = if (res.outcome == .eval_error) res.err_msg else null,
    });
    try ofw.interface.flush();
    return exit_code;
}
