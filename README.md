<div align="center">

<img src="assets/logo.svg" width="220" alt="tlz">

**A blazing-fast, ultra-low-memory TLA+ model checker, written in Zig.**

Drop-in TLC compatibility. Instant interpreter for small specs. Native Zig AOT compilation for millions of states.<br>
Built from day one for both formal verification engineers and coding agents.

[Quick start](#quick-start) · [`.tlz` Language](#tlz-surface-language) · [Benchmarks](#benchmarks) · [Toolkit](#developer--agent-toolkit) · [Usage](#usage) · [What's supported](#whats-supported) · [Conformance](#conformance-checking)

</div>

---

```console
$ tlz check FixedCounters74.tla
124875001 states generated, 31640625 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 297.
Model checking completed. No error has been found.
Finished in 0.21s   (peak RSS: 14.6 MB)
```

## Why tlz

- **Instant on tiny specs, native speed on massive ones.** Small models finish in ~2 ms in the interpreter (no JVM startup). Larger models compile to typed, monomorphised Zig with a warm front-end cache (~2–6 ms startup overhead) and scale across every core.
- **Unmatched memory efficiency (lowest RAM on 13/13 benchmarks).** Auto-packed `State` structs (`u8`/`i8` bounded ints, 1-byte `EnumStr`, `u8`/`u16` `BitSet`, inline `DomFn`, fixed-mask records) + share-nothing 256-shard 10-way SIMD SwissTable `Visited` + lazy parent replay keep peak RAM **1.2×–54× lower** than `warpspec` and **4.6×–93× lower** than `everystate`.
- **Compiler-grade optimizations & sound reductions.** Partitioned-owner lock-free parallel BFS, batched `@prefetch`, delta invariants (skip invariants unaffected by unchanged variables), branchless BitSet quantifiers/filters, SIMD `@Vector` function quantifiers, and unified `-reduce` (orbit symmetry, dead-variable canonicalization, and Sleep-Set/Ample-Set Partial Order Reduction).
- **TLC-exact semantics & full liveness.** Matches TLC's generated/distinct/depth counts and exit codes. Compiles `[]P`, `[][A]_v`, `<>P`, `P ~> Q`, `[]<>P`, `<>[]P` under `WF`/`SF` fairness, plus general temporal formulas (GPVW Büchi product) in the interpreter.
- **Complete verification toolkit & `.tlz` surface language.** Optional typed, indentation-clean `.tlz` specs (with `LAWS.tlz` contract locking via `tlz lock` / `--require-lock`, strict CI `--verdict` gate, single-binary parameterized mutation auditing via `tlz audit --mutate`, deterministic `tlz explain`, `tlz guide [--patterns]`, `tlz fmt`, and lossless `--emit-tla` for TLC), plus active MBT (`tlz mbt`), static linting (`tlz lint`), `--why-not`, `-trace-diff`, Mermaid/ITF/DOT export, streaming conformance (`tlz conform -trace -`), and an 11-tool MCP server (`tlz mcp`).
- **One binary, zero JVM.** Only needs [Zig 0.17.1](https://ziglang.org/download/) in `PATH` when compiling big state spaces; runs standalone in interpreter mode without it.

## Quick start

```sh
curl -fsSL https://raw.githubusercontent.com/nevindra/tlz/main/install.sh | sh
```

Installs a single binary to `~/.local/bin` (Linux & macOS, x86_64 & arm64; override with `TLZ_INSTALL_DIR` or `TLZ_VERSION`). Or build from source with Zig 0.17.1:

```sh
git clone https://github.com/nevindra/tlz && cd tlz
zig build -Doptimize=ReleaseFast -Dstrip=true   # zig-out/bin/tlz
```

Run your first checks:

```sh
tlz guide [--patterns]                                  # embedded .tlz / .tla / MBT / business-patterns reference
tlz check MySpec.tla                                    # uses MySpec.cfg (or check a typed .tlz spec directly)
tlz check --verdict model.tlz                           # strict CI gate: lock + strict-pack + witnesses + dead-actions + cross-check
tlz audit --mutate model.tlz                            # dead-action, witness reachability, & single-binary mutation score
tlz -reduce MySpec.tla                                  # sound safety reductions (symmetry, dead-var, POR)
tlz sim -num 5000 -depth 200 MySpec.tla                 # parallel random simulation
tlz eval --why-not MySpec.tla 'Send(3)' -state 'x = 4'  # explain which guard conjuncts failed
tlz -json -timeout 60 MySpec.tla | tail -1              # bounded, schema-2 JSON for scripts & agents
```

## `.tlz` Surface Language

Alongside 100% TLC-compatible `.tla` + `.cfg`, `tlz` ships an optional typed, indentation-clean **`.tlz` v0.1** surface language ([RFC-0001](docs/rfcs/0001-tlz-language-and-dst.md)) designed for rapid human review, explicit finite state packing, and AI-assisted workflows (`AI drafts -> Human explains & locks LAWS -> tlz enforces`):

```ruby
spec TwoPhase:
  symmetric RM

  type RmState = :working | :prepared | :committed | :aborted
  type TmState = :init | :committed | :aborted
  type Msg     = Prepared(rm: RM) | :commit | :abort

  state:
    rm_state : Map[RM, RmState] = { r => :working for r in RM }
    tm_state : TmState          = :init
    msgs     : Set[Msg]         = {}

  fair weak tm_commit, tm_abort
  fair weak all r in RM: rm_prepare(r), rm_rcv_commit(r), rm_rcv_abort(r)

  on rm_prepare(r in RM):
    when rm_state[r] == :working
    rm_state[r] = :prepared
    msgs << Prepared(rm: r)

  on tm_commit:
    when tm_state == :init
    when all r in RM: Prepared(rm: r) in msgs
    tm_state = :committed
    msgs << :commit

  on tm_abort:
    when tm_state == :init
    tm_state = :aborted
    msgs << :abort

  on rm_rcv_commit(r in RM):
    when :commit in msgs and rm_state[r] != :committed
    rm_state[r] = :committed

  on rm_rcv_abort(r in RM):
    when :abort in msgs and rm_state[r] != :aborted
    rm_state[r] = :aborted

  witness can_commit:
    tm_state == :committed and all r in RM: rm_state[r] == :committed

  law consistent:
    no r1, r2 in RM: rm_state[r1] == :aborted and rm_state[r2] == :committed

  law all_decided:
    eventually all r in RM: rm_state[r] in {:committed, :aborted}

  check small: RM = {:r1, :r2, :r3}
  check large: RM = {:r1, :r2, :r3, :r4}
```

- **Zero lock-in:** `tlz --emit-tla -out dist/ TwoPhase.tlz` exports 100% standard TLC-compatible `.tla` + `.cfg` with identical distinct/generated state counts.
- **Human-locked contracts (`LAWS.tlz` + `model.tlz`):** split pure business invariants into `laws MyLaws:` and implement them in `spec MyModel follows MyLaws:`; run `tlz lock LAWS.tlz` to write `.tlz.lock` (canonical AST SHA-256) and enforce it in CI with `tlz check --require-lock model.tlz` (exit `14` on tamper or missing lock; `tlz_lock` is intentionally omitted from `tlz mcp`).
- **Guaranteed packed fast path:** explicit finite bounds + `Table[K, V]` symmetry-safe variant lowering + `--strict-pack` keep specs on `tlz`'s 200M states/s SIMD engine with zero heap boxing.
- Run `tlz guide` for the full version-locked `.tlz` syntax & workflow reference.

## Benchmarks

Measured on **AMD Ryzen 7 9700X** (8C/16T, Linux) + **NVIDIA RTX 4070 SUPER** (for `warpspec --gpu`), 16 CPU threads, warm median of 3 runs (`wait4` wall-clock & process-tree peak `ru_maxrss`; GPU RAM is host RAM only, excluding VRAM). Every unreduced checker produces identical distinct state counts.

| Benchmark (distinct states) | `tlz 0.6.0` (wall / RAM) | `tlz -reduce` | `warpspec 0.4.0` CPU JIT | `warpspec 0.4.0` GPU | `everystate 0.4.12` |
|---|---:|---:|---:|---:|---:|
| `TinyCounter` (625) | **2 ms / 14.6 MB** | — | 4 ms / 17.1 MB | 222 ms / 204.0 MB | 19 ms / 67.9 MB |
| `SymBench8` (165, `8!` perms) | **4 ms / 14.6 MB** | — | 636 ms / 72.6 MB | 17.00 s / 1,129 MB | >30 s T/O |
| `FixedCounters20` (194k) | **7 ms / 14.6 MB** | — | **7 ms** / 19.2 MB | 226 ms / 203.7 MB | 45 ms / 123.6 MB |
| `LamportMutex` (724k) | 79 ms / **16.7 MB** | — | **58 ms** / 47.2 MB | 434 ms / 269.3 MB | 418 ms / 383.4 MB |
| `PaxosCommit` (1.32M) | 241 ms / **40.4 MB** | *(CHOOSE)* | **86 ms** / 70.3 MB | 312 ms / 222.1 MB | 1.87 s / 923.7 MB |
| `EWD998_N3` (1.52M) | **76 ms / 25.7 MB** | — | 79 ms / 68.2 MB | 300 ms / 213.4 MB | 510 ms / 290.4 MB |
| `FixedCounters39` (2.56M) | **27 ms / 14.6 MB** | — | 130 ms / 111.1 MB | 411 ms / 217.9 MB | 213 ms / 282.2 MB |
| `MCKVS_Small` (3.41M) | 347 ms / **46.2 MB** | **145 ms / 18.7 MB** | 208 ms / 117.6 MB | 226 ms / 208.1 MB | 6.20 s / 477.5 MB |
| `SetHeavy14` (4.78M) | **97 ms / 41.0 MB** | **5 ms / 14.6 MB** | 136 ms / 52.4 MB | 222 ms / 205.7 MB | 1.98 s / 679.4 MB |
| `LamportMutex_c8` (2.76M) | 303 ms / **48.9 MB** | — | **165 ms** / 122.2 MB | 440 ms / 275.1 MB | 1.49 s / 816.5 MB |
| `SeqQueue7M` (7.50M) | **246 ms / 80.7 MB** | — | 276 ms / 211.8 MB | **234 ms** / 204.6 MB | 573 ms / 524.9 MB |
| `SeqQueue15M` (15.1M) | 581 ms / **151.9 MB** | — | 562 ms / 405.4 MB | **245 ms** / 205.1 MB | 1.25 s / 851.0 MB |
| `FixedCounters74` (31.6M) | **212 ms / 14.6 MB** | — | 1.06 s / 785.7 MB | 490 ms / 217.5 MB | 3.18 s / 1,361 MB |

**Key takeaways:**
- **Lowest RAM on all 13/13 benchmarks** — compact compiled `State` structs (`FixedCounters74`: **4 B**, `SetHeavy14`: **4 B**, `EWD998`: **15 B**, `MCKVS`: **15 B**, `PaxosCommit`: **48 B**) + 10-way SIMD `Visited` cut peak RAM by **1.2×–54×** vs `warpspec` CPU and **4.6×–93×** vs `everystate`.
- **Fastest CPU engine on 8/13 benchmarks (9/13 with `-reduce`)**, beating `warpspec` CPU JIT on `TinyCounter` (**2.0×**), `SymBench8` (**159×**), `EWD998_N3` (**1.04×** at 2.7× less RAM), `FixedCounters39` (**4.8×**), `SetHeavy14` (**1.4×** / **27×** with `-reduce`), `SeqQueue7M` (**1.1×**), `FixedCounters74` (**5.0×**), `MCKVS_Small` with `-reduce` (**1.4×** at 6.3× less RAM), and tying `FixedCounters20` (`7 ms`).
- **Beats `warpspec` GPU on 10/13 benchmarks (11/13 with `-reduce`)** without needing a discrete GPU (`MCKVS_Small` with `-reduce`: 145 ms vs 226 ms).
- **2.2×–20.4× faster than `everystate 0.4.12`** across the board (and up to **43×–396×** with `-reduce`; `everystate` times out >30 s on `SymBench8`), and **1.95× faster** across 112 public `tlaplus/Examples` models (**41.9 s** vs 81.9 s; median RAM **19.6 MB** vs 52.0 MB; see [benchmarks/](benchmarks/everystate/RESULTS.md)).

## Developer & Agent Toolkit

`tlz` goes beyond pass/fail checking with tools designed for rapid spec debugging and AI coding agents (see [AGENTS.md](AGENTS.md) for JSON schema 2 and agent workflows):

| Tool | What it does | Example |
|---|---|---|
| **Embedded guide** | Prints version-locked `.tlz`, `.tla`, MBT, or business-process pattern docs straight from the binary | `tlz guide --patterns` |
| **Strict verdict gate** | Enforces `.tlz.lock`, `--strict-pack`, witness reachability, zero dead actions, and compiled==interp cross-check (`ALL LAWS CHECK`) | `tlz check --verdict model.tlz` |
| **Contract lock** | Hashes `LAWS.tlz` canonical AST (`const`, `type`, `observable`, `law`, `witness`, `min_check`) into `.tlz.lock`; CI enforces via `--require-lock` (exit `14`) | `tlz lock LAWS.tlz` |
| **Law & mutation auditor** | Detects dead actions, unreachable `witness`es, and weak laws via single-binary parameterized `--mutate` (`killed` / `survived` / `eval-error` / `bound-hit`) | `tlz audit --mutate model.tlz` |
| **Deterministic explainer** | Summarizes observables, laws, witness reachability, lock status, and a Mermaid action graph without LLM hallucination | `tlz explain model.tlz` |
| **Strict packing check** | Fails fast (exit `150`) if any state variable drops off the packed SIMD fast path to `rt.Val` or heap allocation | `tlz check --strict-pack -compiled Spec.tlz` |
| **Canonical formatter & TLA+ export** | Formats `.tlz` with canonical 2-space style or exports standard TLC-compatible `.tla` + `.cfg` | `tlz fmt -w Spec.tlz` / `tlz --emit-tla -out dist/ Spec.tlz` |
| **Static linter** | Catches unprimed updates (`x = x + 1`), missing assignments, unused vars/consts/defs, and shadowed names before searching | `tlz lint -json Spec.tla` |
| **Guard debugger** | Pinpoints every guard conjunct that evaluated to `FALSE` with file, line, expression, and value | `tlz eval --why-not Spec.tla 'Act(1)' -state '…'` |
| **Spec inspector** | Lists constants, variables, operators, and cfg directives without running a search | `tlz inspect -json Spec.tla` |
| **Structural trace diffs** | Shows only changed variables (`+added`, `-removed`, changed fields/entries) in counterexamples | `tlz -trace-diff Spec.tla` |
| **Visual trace export** | Exports safety traces and liveness lassos to Apalache ITF, Graphviz DOT, or Mermaid diagrams | `tlz -dumpTrace mermaid out.mmd Spec.tla` |
| **Active MBT & shrinker** | Drives real Go/TS/Rust/Python/Zig services via NDJSON `--cmd` or `--http`, live dual-checking `LAWS` + $O(1)$ model transitions with causal shrinking & flake detection | `tlz mbt --cmd "./harness" --shrink model.tlz` |
| **Coverage-guided sim** | Compiled native simulation with L1 coverage bitmap + bounded corpus queue for deep bug finding in huge specs | `tlz sim -guided -num 50000 Spec.tlz` |
| **Streaming conformance** | Validates live JSON Lines logs from a real system against the spec ($O(1)$ direct action binding, `Table` SurfaceMap, `always_step`), fail-fast on `stdin` | `./app \| tlz conform -json -trace - Spec.tlz` |
| **Native MCP server** | Exposes 11 tools (`tlz_check`, `tlz_mbt`, `tlz_guide`, `tlz_audit`, `tlz_explain`, `tlz_lock_status`, `tlz_eval`, `tlz_simulate`, `tlz_conform`, `tlz_inspect`, `tlz_lint`) over stdio | `claude mcp add tlz -- tlz mcp` |

## Usage

```
tlz [check] [options] SPEC[.tla|.tlz]

  Core:
  -config FILE|-      configuration file (default: SPEC.cfg; '-' reads cfg from stdin)
  -profile NAME       select named `check NAME:` profile in a .tlz spec
  -const NAME=VALUE   override a CONSTANT or NAME<-Def from cfg (repeatable; alias: -D)
  -I DIR              add directory to module search path (repeatable; also TLA_LIBRARY)
  -workers N|auto     threads (default: one per core; interp stays 1-thread until >=256 frontier)
  -deadlock           do not check for deadlock
  -seed N             seed for RandomElement (repeatable runs)
  --require-lock      require valid .tlz.lock (exit 14 if missing or tampered)
  --strict-pack       fail compilation if any state variable falls back to heap / rt.Val
  --verdict           strict CI gate: lock + strict-pack + witnesses + dead-actions + cross-check
  --no-witness        skip witness reachability check during `tlz check`
  --emit-tla -out DIR export standard TLC-compatible .tla + .cfg from a .tlz spec

  Bounds & output:
  -maxstates N        stop after about N distinct states
  -maxdepth N         do not expand states deeper than N
  -timeout SECS       stop after SECS seconds, compiling included
  -maxmem SIZE|PCT    stop if RSS exceeds SIZE (e.g. 4G, 512M, 50%; env: TLZ_MAXMEM) (exit 98)
  -progress           report progress about once a second
  -json[=stream]      schema-2 JSON result (with =stream, emit NDJSON progress lines first)
  -trace-diff         show only changed variables and structural diffs in traces
  -dumpTrace FMT FILE export counterexample trace (`itf`, `dot`, or `mermaid`)
  -coverage           report states found per action and warn on disabled actions (interpreter)

  Engine & reduction:
  -reduce[=LIST]      sound safety reductions: all (default), or subset of sym,dead,por
  -interp             interpreter only
  -compiled           compiled only
  -deterministic      match 1-worker violation tie-breaking across -workers N
  -budget SECS        interpreter time before compiling (default 2)
  -v                  print execution path and active reductions

  Subcommands:
  tlz guide [--tla | --mbt | --patterns] [-json]        embedded syntax, patterns & agent guide
  tlz lock [-json] LAWS.tlz                             write .tlz.lock (human-only)
  tlz lock-status [--require-lock] [-json] SPEC.tlz     verify .tlz.lock status (read-only)
  tlz audit [--mutate] [options] SPEC                   dead-action, witness & single-bin mutation audit
  tlz explain [-profile NAME] [-json] SPEC.tlz          deterministic summary + Mermaid + witness traces
  tlz fmt [-w] SPEC.tlz                                 canonical 2-space .tlz formatter
  tlz sim [-guided] [-num N] [-depth N] [-seed N] SPEC  parallel random or coverage-guided simulation
  tlz mbt --cmd CMD|--http URL [--guided] [--shrink] SPEC active MBT against a real service (NDJSON/HTTP)
  tlz conform [options] -trace FILE|- SPEC              check a JSON Lines log (or stdin) against the spec
  tlz eval [options] [--why-not] SPEC 'EXPR'            evaluate an expression (in a state with -state)
  tlz inspect [-config FILE] [-I DIR] [-json] SPEC      inspect spec structure, cfg, and reductions
  tlz lint [-config FILE] [-I DIR] [-json] SPEC         static analysis for common TLA+ mistakes
  tlz cache [path | size | list | clean] [-json]        inspect or clean compiled-checker cache
  tlz mcp                                               start MCP server over stdio
  tlz version                                           print the version
```

Compiled binaries are cached in `$TLZ_CACHE` (default `~/.cache/tlz`).

### Choosing the right flags

| Scenario | Recommended command |
|---|---|
| Everyday check / unknown size | `tlz check Spec.tla` |
| Tiny spec / rapid edit loop | `tlz -interp Spec.tla` |
| Re-running a large cached spec (or fail-fast CI) | `tlz -compiled Spec.tla` |
| Parameter sweeps / planted-bug overrides | `tlz -const Guard=FALSE -const N=4 Spec.tla` |
| Parallel test suite (`t.Parallel()`, `pytest -n`) | `tlz -json -interp -workers 1 Spec.tla` |
| Sound safety state-space reduction (sym + dead + POR) | `tlz -reduce Spec.tla` (or `-reduce=sym,por`) |
| Bit-for-bit identical violation order (CI) | `tlz -deterministic Spec.tla` |
| Huge / unbounded state space | `tlz sim -num 20000 -depth 200 -seed 1 Spec.tla` |
| Coding agents / automation | `tlz -json -timeout 120 Spec.tla` |

### Migrating from TLC / everystate & CI

`tlz` works as a drop-in CLI, and unlocks extra wins when migrating a test harness or CI pipeline (see [AGENTS.md](AGENTS.md#migrating-from-tlc--everystate--running-test-suites-in-ci) for full details):

- **No temp `.cfg` files:** use repeatable `-const Name=Value` (`-D Name=Value`) or `-config -` (stdin) instead of regex-mutating `.cfg` copies.
- **No temp conformance logs:** pipe JSONL directly into `tlz conform -json -trace - Spec.tla`.
- **Parallel test runners:** pass `-workers 1` under `t.Parallel()` / `pytest -n` to avoid `N × N` thread oversubscription on medium specs.
- **CI with vs without Zig:** small specs run standalone with `-interp` (if `zig` is absent in default mode and a run exceeds `-budget`, `-json` emits `"fallbackReason":"zig-not-found"` without wasting `-budget`). For large specs, install Zig 0.17.1, cache `$TLZ_CACHE` (`tlz cache path`), and pass `-compiled` to fail fast if Zig is missing.

### Exit codes

Matches TLC, plus `98`/`99` for bounded runs:

| Code | Meaning |
|---:|---|
| `0` | No error found |
| `10` | `ASSUME` is false |
| `11` | Deadlock |
| `12` | Invariant violation |
| `13` | Liveness / action property violation |
| `14` | Law tampered (`.tlz.lock` missing under `--require-lock` or modified) |
| `15` | Audit / coverage gate failed (dead action, unreachable witness, surviving mutant, or unmet `--require-all-*` / `--require-witnesses`) |
| `98` | Incomplete: `-maxstates`, `-maxdepth`, `-timeout`, or `-maxmem` reached |
| `99` | Incomplete: `-interp -budget` exhausted |
| `150` / `151` | Spec / config error |
| `255` | Evaluation error |

## What's supported

- **Language:** Operators, `LET`, `IF`/`CASE`, `CHOOSE`, set comprehensions & maps, `^`, labels, records (including heterogeneous/variant record sets), functions & `EXCEPT`, `\X`, sequences & `\o`, user-defined infix operators, `RECURSIVE` ops/functions, bound tuples, higher-order operators (`LAMBDA`, `SelectSeq`, `Op <- Def`), `ENABLED` in invariants, `THEOREM` naming & subexpression selectors (`Inv!2`, `T!:`).
- **Modules:** `Naturals`, `Integers`, `Sequences`, `FiniteSets`, `TLC` (`:>`, `@@`, `Print`, `PrintT`, `Assert`, `ToString`, `Permutations`, `SortSeq`, `RandomElement`, `TLCGet`/`TLCSet`), plus pure-TLA+ CommunityModules (`FiniteSetsExt`, `Functions`, `SequencesExt`, `Bags`, `Bitwise`, `UndirectedGraphs`, `Folds`, `Json`, `SVG`, `TLCExt`), local `EXTENDS`, and named/unnamed `INSTANCE ... WITH` / `LOCAL`.
- **Config:** `INIT`/`NEXT`, `SPECIFICATION`, `INVARIANT(S)`, `PROPERTY/PROPERTIES`, `CHECK_DEADLOCK`, `CONSTANTS` (model values, `Def = val`, `N <- Def`, `[M]`), `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)` (also combined with `PROPERTY`), `SYMMETRY`, `VIEW`, `ALIAS`, `ASSUME`/`AXIOM`.
- **Temporal & Fairness:** `[]P`, `[][A]_v`, `<>P`, `P ~> Q`, `[]<>P`, `<>[]P` with `WF_v` / `SF_v` (compiled & interpreted); general temporal formulas and `WF`/`SF` inside properties via GPVW Büchi product (interpreter).
- **Not yet:** Java-backed CommunityModules (`IOUtils`, `CSV`), general temporal formulas in the compiled path. Untyped/heterogeneous variables that cannot be statically typed fall back cleanly to the interpreter.

## Conformance checking

`tlz conform` verifies that a JSON Lines execution log from a real system matches a valid behaviour of the TLA+ spec (checking invariants along the way):

```sh
tlz conform -trace run.jsonl Queue.tla
./run-tests --emit-jsonl | tlz conform -json -trace - Queue.tla   # streaming stdin, fail-fast
```

Each JSON line can omit any field (partial state observations are supported via frontier tracking):

```json
{"action": "Send", "params": ["m1"], "state": {"queue": ["m1"], "count": 0}}
```

| Option | Meaning |
|---|---|
| `-trace FILE\|-` | JSON Lines file, JSON array, or `-` to stream incrementally from `stdin` |
| `-hidden N` | Allow up to `N` unlogged spec steps before each observation |
| `-stutter` | Allow an observation without `action` to match an unchanged state |
| `-behavior` | Print one full-state spec behaviour matching the log |
| `-limit N` | Stop with exit `22` if candidate frontier exceeds `N` states (default `100000`) |
| `-noconstraints` | Ignore `CONSTRAINT` and `ACTION_CONSTRAINT` |
| `-maxmem SIZE\|PCT` | Stop cleanly (exit `98`) if RSS exceeds SIZE or `%` of RAM |
| `--require-all-actions` | Fail with exit `15` (`audit-failed`) if any spec action was not observed |
| `--require-all-fields` | Fail with exit `15` (`audit-failed`) if any observable field was never logged |
| `--require-witnesses` | Fail with exit `15` (`audit-failed`) if any `.tlz` `witness` was never reached |
| `-json` | Emit schema-2 JSON result (includes `coverage` summary) |

Exit codes: `0` conforms · `12` invariant violated · `13` action property (`always_step`) violated · `15` coverage gate failed · `20` non-conforming (reports closest & allowed steps) · `21` malformed log · `22` candidate limit reached · `23` evaluation error · `98` `-maxmem` reached.

## Roadmap

Planned work is tracked on [GitHub Issues](https://github.com/nevindra/tlz/issues):

- **Performance & scalability:** in-RAM LZ4/delta block-compressed frontier ([#71](https://github.com/nevindra/tlz/issues/71)), probabilistic Bloom mode ([#68](https://github.com/nevindra/tlz/issues/68)), on-the-fly liveness product ([#9](https://github.com/nevindra/tlz/issues/9), [#8](https://github.com/nevindra/tlz/issues/8))
- **Verification & testing:** Active Model-Based Testing (`tlz mbt`, direct-bound `conform.zig`, causal-aware shrinker — [RFC-0001 Phase 2](docs/rfcs/0001-tlz-language-and-dst.md)), compiled coverage-guided fuzzing ([#56](https://github.com/nevindra/tlz/issues/56)), model-based test generation (`tlz testgen`, [#49](https://github.com/nevindra/tlz/issues/49)), `tlz diff` & `tlz codegen` ([#59](https://github.com/nevindra/tlz/issues/59), [#58](https://github.com/nevindra/tlz/issues/58))
- **Language & ecosystem:** compiled tableau liveness ([#10](https://github.com/nevindra/tlz/issues/10)), C-ABI / `wasm32` target ([#55](https://github.com/nevindra/tlz/issues/55)), `.tlz` LSP & editor tooling

## Acknowledgements

TLA+ and TLC are the work of Leslie Lamport and the TLA+ community. `tlz` takes architectural inspiration from `warpspec`.

## License

[MIT](LICENSE)
