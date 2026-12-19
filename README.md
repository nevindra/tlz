<div align="center">

<img src="assets/logo.svg" width="200" alt="tlz">

**Verify your business logic before it ships — `.tlz` locked contracts, drift-proof Gate 2 testing, and a blazing-fast Zig/TLA+ engine.**

Human-locked `LAWS.tlz` · Clean typed `.tlz` specs · TS/Python Gate 2 adapters · 100% TLC-compatible TLA+ · Zero JVM · Built for engineers & coding agents.

[Why `.tlz`](#why-tlz) · [60-Second Tour](#60-second-tour) · [Getting Started](#getting-started) · [Benchmarks](#benchmarks) · [Agent Skills & MCP](#coding-agent-skills--mcp) · [Reference](#reference)

</div>

---

## 60-Second Tour

Review and lock your business invariants in **`LAWS.tlz`** (even if an AI helped draft them), let engineers or coding agents implement the state machine in **`model.tlz`**, verify every reachable state & business SLA in milliseconds, then drive your real TypeScript/Python/Go/Rust service against that exact locked contract:

```ruby
# escrow/LAWS.tlz — Human-approved & locked via `tlz lock` (AI cannot move the goalposts)
laws EscrowLaws:
  const InitCash = 10

  observable:
    buyer  : 0..InitCash
    escrow : 0..InitCash
    seller : 0..InitCash

  min_check: InitCash >= 5
  terminal:  buyer < 5 and escrow < 5

  law conservation: buyer + escrow + seller == InitCash
  law no_overdraft: buyer >= 0 and escrow >= 0 and seller >= 0
  witness paid_out: seller > 0
```

```ruby
# escrow/model.tlz — Engineer or AI-authored state machine
spec Escrow follows EscrowLaws:
  state:
    buyer  : 0..InitCash = InitCash
    escrow : 0..InitCash = 0
    seller : 0..InitCash = 0

  on fund:
    require buyer >= 5 else :insufficient_funds
    buyer  -= 5
    escrow += 5

  on release:
    require escrow >= 5 else :nothing_in_escrow
    escrow -= 5
    seller += 5

  on refund:
    require escrow >= 5 else :nothing_in_escrow
    escrow -= 5
    buyer  += 5

  check default: InitCash = 10
```

```sh
# 1. Human locks the contract (AST SHA-256 hash; strictly omitted from MCP)
tlz lock escrow/LAWS.tlz

# 2. Gate 1: Exhaustive BFS + strict packing + witnesses + dead actions + PR Markdown summary
tlz check --verdict --summary-md pr-review.md escrow/model.tlz
tlz check -json=agent --mutate escrow/model.tlz     # prove laws aren't vacuous (+ escaped traces)

# 3. Gate 2: Generate drift-proof TS/Python Adapter & drive your real service
tlz build --lang ts -out escrow.tlz.gen.ts escrow/model.tlz
tlz test --init-harness ts -out escrow.harness.ts escrow/model.tlz
tlz test --cmd "bun escrow.harness.ts" --guided --shrink --probe-disabled 2 --export-repro vitest escrow/model.tlz

# 4. Zero lock-in: export 100% standard TLC .tla + .cfg anytime
tlz build --lang tla -out dist/ escrow/model.tlz
```

## Why `.tlz`

- **Human-locked contracts for the AI coding era:** AI can help draft `LAWS.tlz`, but humans review and lock those ~20 lines with a tamper-evident `.tlz.lock` (AST-hashed, formatting-safe, `exit 14` on tamper or unapproved `constraint:`/`terminal:`) — so agents can't silently move the goalposts while fixing code. `tlz lock` is strictly human-only and omitted from `tlz mcp`; agents use read-only `tlz check --propose-law` to verify candidate law tightenings and hand humans a unified `git diff LAWS.tlz`.
- **Business-logic first, zero symbol soup:** Clean 2-space indentation, explicit finite bounds (`0..Max`, `Table[K, V]`, `Seq[T, max: N]`, `Option[T]`, `symmetric` actors), `require <cond> else :err_code` named guard errors, `terminal:` predicates (keeping deadlock checking ON for unexpected stuck states), past-time monitors (`once`/`historically`/`since`/`prev`, including per-entity `all id in tbl.keys: ... once(...)`), `within(k)` step-bounded deadlines, and `always recoverable(P)` (`AG EF`).
- **Mutation-audited laws + single-pass PR reviews:** `tlz check --mutate` proves your laws actually catch broken guards/updates and attaches minimal escaped traces to surviving mutants. `tlz check --verdict --summary-md -` emits a 2-minute PR review Markdown with an explicit bounded-scope warning banner, locked laws, witnesses, action coverage, and Mermaid graph in one BFS pass.
- **Drift-proof Gate 2 real-app testing:** `tlz build --lang ts|py` generates overwriteable `*.tlz.gen.ts|py` containing `State`/`ObservableState`, `ActionArgs`, `:err_code` `ErrorCode` unions, a typed `Adapter` interface + NDJSON runner, `IdBijection` (DB UUID ↔ finite model ID), `SplitBarrier` (for concurrent `start_*`/`finish_*` race testing), and pure-state `assertStateLaws`. `tlz test` probes disabled actions to verify real error codes, shrinks bugs causally, and exports standalone regression tests (`--export-repro vitest|pytest|go`).
- **Lean CLI & agent-native AX:** 7 core commands (`check`, `test`, `build`, `lock`, `studio`, `diff`, `fmt`), safe default bounds (`--timeout 60 --max-mem 70%`), anti-tamper `tlz.toml`, `<30 ms` `--watch` loop, Schema-3 `-json=agent` 1-turn batched verdicts (COI-sliced traces, `--collect-all`, `evalBreakdown`, redundant-guard detection, `grammarHint`), interactive `tlz eval --inspect-state`/`--find-path`/`--why-not`, live `tlz studio`, and a warm **6-tool** stdio MCP server (`tlz mcp`).
- **World-class Zig/TLA+ engine underneath:** Runs `.tlz` and drop-in `.tla` + `.cfg` specs on a zero-dependency packed-state bytecode VM + warm local daemon (`tlz daemon`), or AOT-compiles to monomorphised Zig (`--compiled`) with SIMD SwissTable hashing, exact TLC parity, full GPVW Büchi liveness, `-inductive TypeOK`, and sound `-reduce` (`sym,dead,por`).

## Getting Started

```sh
curl -fsSL https://raw.githubusercontent.com/nevindra/tlz/main/install.sh | sh
```

Installs a single binary to `~/.local/bin` (Linux & macOS, `x86_64` & `arm64`; or build from source with [Zig 0.17.1](https://ziglang.org/download/): `zig build -Doptimize=ReleaseFast -Dstrip=true`). **No JVM required** — Zig is optional too (specs run standalone on the packed bytecode VM / interpreter; Zig enables `--compiled` turbo AOT mode cached in `$TLZ_CACHE`).

### Guides

| Track | Guide | Best for |
|---|---|---|
| **`.tlz` & Locked Contracts** (`LAWS.tlz` + `model.tlz`) | [docs/getting-started-tlz.md](docs/getting-started-tlz.md) | Business-logic specs, `LAWS.tlz` lock, `require else :err_code`, `terminal:`, `--verdict`, `--mutate`, `--propose-law`, `--summary-md`, `tlz build`, `tlz test` |
| **Coding Agents & MCP** | [AGENTS.md](AGENTS.md) | Schema-3 `-json=agent`, exit codes, non-negotiable agent rules, and 6-tool `tlz mcp` server |
| **Classic TLA+ Model Checker** (`.tla` + `.cfg`) | [docs/getting-started-tla.md](docs/getting-started-tla.md) | Drop-in TLC workflow, `-const` sweeps, `-reduce`, `--why-not`, `--trace-diff`, `tlz check --sim`, `tlz test --trace` |

### Quick Taste

**`.tlz` (locked contracts + Gate 2 framework testing):**

```sh
tlz guide --patterns                                      # exact .tlz v0.1 syntax & blueprints
tlz check --static -json model.tlz                        # pure static lint (symmetry, literal-leak, tautologies)
tlz check -json=agent --mutate model.tlz                  # 1-turn Schema-3 verdict + surviving mutants
tlz check --watch model.tlz                               # <30 ms save-loop
tlz check --propose-law "law ..." model.tlz               # read-only candidate law -> unified git diff LAWS.tlz
tlz studio model.tlz                                      # live click-to-step web debugger (--html for report)
```

**Classic TLA+ (`.tla` + `.cfg`, 100% TLC-compatible):**

```sh
tlz check --static -json Spec.tla                         # pure static lint before BFS
tlz check -json -reduce Spec.tla                          # bounded check (--timeout 60 --max-mem 70%)
tlz check --trace-diff -const Guard=FALSE Spec.tla        # override constants without temp .cfg
tlz eval -json --inspect-state -state '…' Spec.tla        # all enabled & disabled actions + failing guards
tlz eval -json --find-path Spec.tla 'count = 3'           # shortest path from Init to predicate
```

### Coding Agent Skills & MCP

Ready-to-use Agent Skills live under [`skills/`](skills/) (compatible with Claude Code, Codex, Cursor, Antigravity, and `npx skills add nevindra/tlz`):

- **[`tlz-spec`](skills/tlz-spec/SKILL.md)** — `.tlz` authoring, contract-lock discipline (never touch `LAWS.tlz`/`.tlz.lock`), `-json=agent`, `--verdict`, `--mutate`, `--propose-law`, `--summary-md`, and `tlz build --lang tla`.
- **[`tlz-mbt`](skills/tlz-mbt/SKILL.md)** — Gate 2 drift-proof adapters (`tlz build --lang ts|py`, `tlz test --init-harness`), Active MBT (`--cmd`/`--http`, `--probe-disabled`, `--export-repro`, `--shrink`), and streaming conformance.
- **[`tlz-tla`](skills/tlz-tla/SKILL.md)** — TLA+ static lint, bounded check, `--why-not`/`--inspect-state`/`--find-path` debugging, `-const` sweeps, `-reduce`, and trace conformance.

Or connect the native **6-tool** warm stdio MCP server and embedded guides directly:

```sh
claude mcp add tlz -- tlz mcp     # 6 tools: tlz_verify, tlz_propose_law, tlz_test, tlz_debug, tlz_diff, tlz_guide
tlz guide                         # version-locked syntax & loop reference (--tla | --mbt | --patterns)
```

## Benchmarks

Underneath `.tlz` sits a native Zig explicit-state verification engine capable of searching hundreds of millions of states in fractions of a second:

```console
$ tlz check FixedCounters74.tla
124875001 states generated, 31640625 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 297.
Model checking completed. No error has been found.
Finished in 0.21s   (peak RSS: 14.6 MB)
```

Measured on **AMD Ryzen 7 9700X** (8C/16T, Linux `x86_64`) + **NVIDIA RTX 4070 SUPER** (for `warpspec --gpu`), 16 CPU threads, warm median of 3 runs (`wait4` wall-clock & process-tree peak `ru_maxrss`; 45 s timeout; GPU RAM is host RAM only). Every passing unreduced checker produces identical distinct state counts across 11 public TLA+ / Spock protocols (`tlaplus/Examples`, `warpspec/specs`, `spock/specs`).

| Benchmark (distinct states) | `tlz` (wall / RAM) | `tlz -reduce` | `warpspec 0.4.0` CPU | `warpspec 0.4.0` GPU | `spock 0.18.0` CPU¹ | `IronTLA 1.0.1`² | `everystate 0.4.12` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `TwoPhase3` (288) | 3.0 ms / **12.7 MB** | — | 6.6 ms / 17.6 MB | 327 ms / 206 MB | 3.6 ms / **12.7 MB** | **1.6 ms** / **12.7 MB** | 22.8 ms / 84.0 MB |
| `Bakery` (655k) | **23.5 ms / 26.0 MB** | — | 5.37 s / 580 MB | >45 s T/O | 143 ms / 238 MB | 3.22 s / 1,569 MB | 493 ms / 346 MB |
| `LamportMutex` (724k) | **46.0 ms / 24.4 MB** | — | 58.4 ms / 47.4 MB | 438 ms / 270 MB | 124 ms / 118 MB | FAIL (`exit 11`)³ | 453 ms / 393 MB |
| `TokenRing7` (824k, liveness) | **246 ms / 228 MB** | — | 773 ms / 301 MB | 2.39 s / 698 MB | 632 ms / 505 MB | 4.32 s / 457 MB | 880 ms / 2,562 MB |
| `bosco` (1.07M) | **140 ms / 50.5 MB** | — | 228 ms / 85.3 MB | 1.29 s / 498 MB | 1.53 s / 234 MB | >45 s T/O | 42.9 s / 435 MB |
| `PaxosCommit` (1.32M) | **83.3 ms / 43.2 MB** | — | 93.6 ms / 70.6 MB | 372 ms / 226 MB | 324 ms / 168 MB | 3.04 s / 563 MB | 2.04 s / 998 MB |
| `EWD998_N3` (1.52M) | **59.6 ms / 26.7 MB** | — | 94.0 ms / 68.5 MB | 342 ms / 214 MB | 405 ms / 223 MB | 838 ms / 383 MB | 555 ms / 293 MB |
| `LamportMutex_c8` (2.76M) | **159 ms / 66.4 MB** | — | 203 ms / 122 MB | 517 ms / 276 MB | 420 ms / 401 MB | FAIL (`exit 11`)³ | 1.51 s / 877 MB |
| `MCKVS_Small` (3.41M) | 217 ms / **46.6 MB** | **135 ms / 19.2 MB** | 253 ms / 117 MB | 309 ms / 208 MB | 903 ms / 445 MB | 4.49 s / 1,260 MB | 6.70 s / 486 MB |
| `TCommit14` (4.80M) | 101 ms / 63.4 MB | **3.6 ms / 12.6 MB** | 156 ms / 31.5 MB | 296 ms / 215 MB | 970 ms / 731 MB | 8.57 s / 1,509 MB | 17.5 s / 3,383 MB |
| `TwoPhase9` (10.34M) | 400 ms / 215 MB | **10.2 ms / 53.2 MB** | 705 ms / 411 MB | **286 ms** / 208 MB | 1.78 s / 1,381 MB | 8.14 s / 2,759 MB | 2.56 s / 1,133 MB |

<sub>¹ `spock 0.18.0` run with `--exact --no-cache --workers 16` on official `.spock` specs for 1:1 unreduced BFS parity (Spock's prebuilt Linux release is musl-linked and CPU-only). ² `IronTLA 1.0.1` prebuilt `x86_64-linux` release (runs its LLVM IR bytecode interpreter). ³ `IronTLA 1.0.1` reports a false deadlock (`exit 11`) on `LamportMutex` / `LamportMutex_c8`.</sub>

- **11/11 sweep over `warpspec 0.4.0` CPU, `spock 0.18.0` CPU, and `everystate 0.4.12`:** **1.12×–228× faster** than `warpspec` CPU, **1.2×–11.0× faster** than `spock` CPU (up to **269×** with `-reduce`), **14.1×–137× faster** than `IronTLA` on all 10 non-trivial models, and **3.6×–308× faster** than `everystate`.
- **10/11 over `warpspec 0.4.0` GPU (RTX 4070 SUPER) unreduced (11/11 with `-reduce`)** on CPU alone (`Bakery` **>1,900×**, `TokenRing7` **9.7×**, `LamportMutex` **9.5×**, `bosco` **9.2×**, `EWD998_N3` **5.7×**, `PaxosCommit` **4.5×**, `TCommit14` **2.9×**; `TwoPhase9` with `-reduce`: **10.2 ms** vs 286 ms).
- **Lowest peak RAM on 10/11 CPU runs:** **1.3×–22.3× lower** than `warpspec` CPU, **2.2×–11.5× lower** than `spock`, **2.0×–60.4× lower** than `IronTLA`, and **5.3×–53.4× lower** than `everystate`.
- **122-model `tlaplus/Examples` corpus (1 worker, `--interp`):** `tlz` passes **118/122** (`19.3 s`) vs `IronTLA 1.0.1`'s **116/122** (`26.5 s`). See [benchmarks/everystate/RESULTS.md](benchmarks/everystate/RESULTS.md) for historical corpus results.

## Reference

<details>
<summary><strong>7 core commands, utilities, exit codes &amp; language support</strong></summary>

### 7 Core Commands

| Command | Purpose |
|---|---|
| `tlz [check] [opts] [SPEC]` | Verify `.tlz` or `.tla` (defaults: `--timeout 60 --max-mem 70%`; auto-discovers `tlz.toml` / `*.tlz`). Flags: `--static`, `--watch`, `--mutate`, `--verdict`, `--sim`, `--collect-all`, `--summary-md [FILE\|-]`, `--propose-law LAW`, `--lock-status`, `-json=agent`, `--no-deadlock`, `--max-states`, `--max-depth`, `--workers`, `--interp` / `--compiled`, `-reduce[=sym,dead,por]`, `--trace-diff`, `--dump-trace FMT FILE`, `--require-lock`, `--strict-pack`, `-inductive TypeOK`, `-const K=V` |
| `tlz test [opts] SPEC` | Gate 2 real-app verification: `--cmd CMD` / `--http URL` (active MBT with `--guided`, `--shrink`, `--probe-disabled N`, `--no-probe-disabled`, `--strict-error-order`, `--export-repro vitest\|pytest\|go`, coverage gates), `--init-harness ts\|py`, `--trace FILE\|-` (passive conformance), `--gen DIR` (coverage trace export) |
| `tlz build --lang ts\|py\|tla [-out ...] SPEC` | Emit overwriteable `*.tlz.gen.ts\|py` (`State`, `ActionArgs`, `:err_code` union, `Adapter` runner, `IdBijection`, `SplitBarrier`, `assertStateLaws`) or TLC-compatible `.tla` + `.cfg` |
| `tlz lock LAWS.tlz` | Human-only contract writer (writes `.tlz.lock`; no read-only sub-flags) |
| `tlz studio [--html FILE] SPEC` | Live click-to-step web debugger, or single-file interactive HTML report |
| `tlz diff [--check-refinement] OLD NEW` | Structural, state-space, action-coverage diff and optional refinement check between two spec versions |
| `tlz fmt [-w\|--check] SPEC.tlz` | Canonical 2-space `.tlz` formatter (AST-hash safe with `.tlz.lock`) |

### Utilities

| Command | Purpose |
|---|---|
| `tlz eval [--why-not\|--find-path\|--inspect-state] SPEC ['EXPR']` | Evaluate expr, pinpoint failing guard conjuncts, inspect all enabled/disabled actions, or find shortest path to a predicate |
| `tlz guide [--tla\|--mbt\|--patterns]` | Version-locked embedded reference (`-json` supported) |
| `tlz mcp` | 6-tool warm stdio MCP server (`tlz_verify`, `tlz_propose_law`, `tlz_test`, `tlz_debug`, `tlz_diff`, `tlz_guide`) |
| `tlz cache [path\|size\|list\|clean]` | Manage `$TLZ_CACHE` (default `~/.cache/tlz`) |
| `tlz daemon start\|stop\|status [-idle SECS] [-json]` | Manage the warm local daemon (bypass with `--no-daemon` or `TLZ_NO_DAEMON=1`) |
| `tlz version` | Print `tlz` version |

Legacy subcommand aliases (`sim`, `mbt`, `conform`, `testgen`, `audit`, `explain`, `inspect`, `lint`, `viz`, `lock-status`) and TLC flags (`-deadlock`, `-maxstates`, etc.) are accepted with a 1-line deprecation warning on `stderr`.

### Exit codes

`0` ok · `10` `ASSUME` false · `11` deadlock · `12` invariant violated · `13` liveness / `always_step` / refinement violated · `14` `.tlz.lock` missing or tampered · `15` audit / mutation / coverage gate failed · `20`–`23` test / MBT divergence (`error-code-mismatch`) or log error · `98` bound reached (`--max-states`/`--max-depth`/`--timeout`/`--max-mem`) · `99` `--interp -budget` exhausted · `150`/`151` spec/config/compile setup error · `255` evaluation error.

### What's supported

- **`.tlz`:** Split `LAWS.tlz` + `model.tlz`, explicit finite types (`0..Max`, `Table[K, V]`, `Seq[T, max: N]`, `Option[T]`, `Set[T]`, `Map[K, V]`, `symmetric`, records, tagged variants), `require <cond> else :err_code`, `terminal:`, `with tbl[k] as alias:`, `for k, v in tbl where ...:`, `pick`, `either`, `fault`, `fair weak|strong`, past-time (`once`, `historically`, `since`, `prev` — scalar and per-entity quantified), `within(k)` deadlines, `always recoverable(P)` (`AG EF`), and lossless TLC export (`tlz build --lang tla`).
- **TLA+:** Operators, `LET`, `IF`/`CASE`, `CHOOSE`, set comprehensions/maps, `^`, labels, records & variant record sets, functions & `EXCEPT`, `\X`, sequences & `\o`, user-defined infix ops, `RECURSIVE`, bound tuples, higher-order ops (`LAMBDA`, `SelectSeq`, `Op <- Def`), `ENABLED` in invariants, `THEOREM` selectors (`Inv!2`, `T!:`).
- **Modules:** `Naturals`, `Integers`, `Sequences`, `FiniteSets`, `TLC`, pure-TLA+ CommunityModules (`FiniteSetsExt`, `Functions`, `SequencesExt`, `Bags`, `Bitwise`, `UndirectedGraphs`, `Folds`, `Json`, `SVG`, `TLCExt`), local `EXTENDS`, `INSTANCE ... WITH` / `LOCAL`.
- **Config & Temporal:** `INIT`/`NEXT`, `SPECIFICATION`, `INVARIANT(S)`, `PROPERTY/PROPERTIES`, `CHECK_DEADLOCK`, `CONSTANTS`, `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)`, `SYMMETRY`, `VIEW`, `ALIAS`, `ASSUME`/`AXIOM`, compiled & interpreted `[]P`/`[][A]_v`/`<>P`/`P ~> Q`/`[]<>P`/`<>[]P`, general GPVW Büchi tableau & `WF`/`SF` inside properties.
- **Not yet:** Java-backed CommunityModules (`IOUtils`, `CSV`).

</details>

## Acknowledgements & License

TLA+ and TLC are the work of Leslie Lamport and the TLA+ community. `tlz`'s engine takes architectural inspiration from `warpspec`, while `.tlz`'s syntax ergonomics, locked-contract workflow, and developer experience draw inspiration from [Quint](https://quint-lang.org), [Spock](https://spock.leostera.dev), and [Bend](https://github.com/bendlang/bend). Roadmap tracked on [GitHub Issues](https://github.com/nevindra/tlz/issues). Licensed under [MIT](LICENSE).
