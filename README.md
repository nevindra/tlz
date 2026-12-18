<div align="center">

<img src="assets/logo.svg" width="200" alt="tlz">

**A blazing-fast, ultra-low-memory TLA+ model checker & `.tlz` verification toolkit, written in Zig.**

Drop-in TLC compatibility · Instant interpreter · Native Zig AOT compilation · Built for engineers & coding agents.

[Features](#features) · [Benchmarks](#benchmarks) · [Getting Started](#getting-started) · [TLA+ Quickstart](#1-tla-model-checker-tla--cfg) · [`.tlz` Quickstart](#2-tlz-language--locked-contracts-lawstlz--modeltlz) · [Reference](#reference)

</div>

---

```console
$ tlz check FixedCounters74.tla
124875001 states generated, 31640625 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 297.
Model checking completed. No error has been found.
Finished in 0.21s   (peak RSS: 14.6 MB)
```

## Features

- **Native AOT speed, zero JVM:** Tiny specs finish in ~2 ms in the built-in interpreter; larger specs compile to monomorphised Zig (`$TLZ_CACHE`, ~2–6 ms warm startup) with auto-packed `State` structs (`u8`/`i8`, 1-byte `EnumStr`, `BitSet`, `WideBitSet`, `BoundedSeq`, `DomFn`), 256-shard 10-way SIMD SwissTable `Visited`, delta invariants, compile-time bitmask/quorum lowering, and lazy parent replay.
- **TLC-exact semantics + sound reductions:** Exact generated/distinct/depth parity with TLC, full liveness (`[]P`, `[][A]_v`, `<>P`, `P ~> Q`, `[]<>P`, `<>[]P` under `WF`/`SF` + general GPVW Büchi in interp), and unified `-reduce` (orbit symmetry, dead-variable canonicalization, Sleep-Set/Ample-Set POR).
- **`.tlz` surface language & human-locked contracts:** Optional typed, indentation-clean `.tlz` specs ([RFC-0001](docs/rfcs/0001-tlz-language-and-dst.md)) with split `LAWS.tlz` + `model.tlz`, tamper-evident `.tlz.lock` (`tlz lock` / `--require-lock`, exit `14`), strict CI gate (`--verdict`), single-binary mutation auditing (`tlz audit --mutate`), deterministic `tlz explain`, and lossless `--emit-tla` export to TLC.
- **End-to-end verification & interactive debugging:** Active Model-Based Testing (`tlz mbt --cmd|--http --guided --shrink`), streaming conformance (`tlz conform -trace -`), coverage-guided simulation (`tlz sim -guided`), static linter (`tlz lint`), guard debugger (`tlz eval --why-not`), structural `-trace-diff`, Mermaid/ITF/DOT export, single-file HTML reports (`tlz viz`), and live click-to-step web studio (`tlz studio`).
- **Agent-native by design:** Schema-2 `-json` (and `-json=stream`) on every subcommand, embedded version-locked `tlz guide [--tla|--mbt|--patterns]`, repeatable `-const K=V` overrides (no temp `.cfg` hacks), `-maxmem` RSS guard, and a native 11-tool stdio MCP server (`tlz mcp`).

## Benchmarks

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
- **122-model `tlaplus/Examples` corpus (1 worker, `-interp`):** `tlz` passes **118/122** (`19.3 s`) vs `IronTLA 1.0.1`'s **116/122** (`26.5 s`). See [benchmarks/everystate/RESULTS.md](benchmarks/everystate/RESULTS.md) for historical corpus results.

## Getting Started

### Install

```sh
curl -fsSL https://raw.githubusercontent.com/nevindra/tlz/main/install.sh | sh
```

Installs a single binary to `~/.local/bin` (Linux & macOS, `x86_64` & `arm64`; or build from source with [Zig 0.17.1](https://ziglang.org/download/): `zig build -Doptimize=ReleaseFast -Dstrip=true`). Zig is only needed for AOT-compiling large specs; small specs run standalone in interpreter mode.

**Connect coding agents (Claude Code / Codex / MCP clients):**

```sh
claude mcp add tlz -- tlz mcp     # exposes 11 read/check/audit/mbt tools over stdio
tlz guide                         # prints version-locked syntax & loop docs in 1 call
```

---

### 1. TLA+ Model Checker (`.tla` + `.cfg`)

Drop-in TLC workflow — write standard `Spec.tla` + `Spec.cfg`, then run the bounded agent loop:

```sh
# 1. Static check before searching (unprimed updates, missing vars, shadowed names)
tlz lint -json Spec.tla

# 2. Bounded model check (reads Spec.cfg; last stdout line is schema-2 JSON)
tlz check -json -timeout 120 -maxmem 4G Spec.tla

# 3. Override constants / flip guards without temp .cfg files
tlz check -json -const N=4 -const Guard=FALSE Spec.tla

# 4. Sound safety state-space reductions (orbit symmetry + dead-var + POR)
tlz check -json -reduce -timeout 120 Spec.tla

# 5. Debug a counterexample trace or disabled action
tlz -trace-diff Spec.tla
tlz eval -json --why-not Spec.tla 'Send("a")' -state 'x = 3 /\ q = <<>>'

# 6. Check real-system JSONL logs against the spec (streaming, fail-fast)
./run-tests --emit-jsonl | tlz conform -json -trace - Spec.tla
```

**Fast rules for scripts, CI & parallel runners:**
- Always pass `-timeout SECS` and `-maxmem SIZE|PCT` when exploring (hits exit `98` `"status":"incomplete"`, never hangs).
- Under `t.Parallel()` / `pytest -n`, pass `-interp -workers 1` for small specs to avoid `N × N` thread oversubscription.
- In CI with Zig 0.17.1, cache `$(tlz cache path)` and pass `-compiled` to fail fast (exit `150`, surfacing the first Zig compiler error line and a hint to retry with `-interp` or inspect `--emit-zig`).

---

### 2. `.tlz` Language & Locked Contracts (`LAWS.tlz` + `model.tlz`)

`.tlz` separates **human-owned business invariants** (`LAWS.tlz`, locked with SHA-256) from the **AI/engineer-drafted state machine** (`model.tlz`), and exports 100% standard TLC `.tla` + `.cfg` with zero lock-in:

```ruby
# LAWS.tlz — human-reviewed contract (locked via `tlz lock LAWS.tlz`)
laws EscrowLaws:
  const InitCash = 10
  observable:
    buyer  : 0..InitCash
    escrow : 0..InitCash
    seller : 0..InitCash
  law conservation:
    buyer + escrow + seller == InitCash
  witness paid_out:
    seller > 0
```

```ruby
# model.tlz — state machine implementing EscrowLaws
spec Escrow follows EscrowLaws:
  state:
    buyer  : 0..InitCash = InitCash
    escrow : 0..InitCash = 0
    seller : 0..InitCash = 0

  on fund:
    when buyer >= 5
    buyer  = buyer - 5
    escrow = escrow + 5

  on release:
    when escrow >= 5
    escrow = escrow - 5
    seller = seller + 5

  check default: InitCash = 10
```

**5-step Human + Agent workflow:**

```sh
# 1. Agent learns exact .tlz syntax & patterns in 1 call (zero hallucination)
tlz guide --patterns

# 2. Human reviews & locks LAWS.tlz (writes .tlz.lock; `tlz_lock` is intentionally omitted from MCP)
tlz lock LAWS.tlz

# 3. Strict CI verdict gate: lock + --strict-pack + witnesses + zero dead actions + interp==compiled cross-check
tlz check -json -deadlock --verdict model.tlz

# 4. Audit for vacuous laws via single-binary mutation testing (killed/survived score)
tlz audit -json -deadlock --mutate model.tlz

# 5. Drive a real service (Active MBT + causal shrinker), inspect visually, or export to TLC
tlz mbt -json --cmd "./harness" --guided --shrink --require-lock model.tlz
tlz explain model.tlz                  # deterministic summary + Mermaid graph + witness traces
tlz viz -out report.html model.tlz     # single-file interactive HTML report
tlz studio model.tlz                   # live click-to-step web studio on localhost:7420
tlz --emit-tla -out dist/ model.tlz    # 100% TLC-compatible .tla + .cfg
```

### Copy-Paste Agent Bootstrap Prompt

Drop this into `CLAUDE.md` / `AGENTS.md` / your system prompt (full agent spec in [AGENTS.md](AGENTS.md)):

```markdown
Use `tlz` for formal verification (run `tlz guide` or `tlz guide --tla` / `--mbt` / `--patterns` first):
- Always bound checks with `-json -timeout 120 -maxmem 4G` and read the last stdout line (schema 2).
- Never modify `LAWS.tlz` or `.tlz.lock`; verify `.tlz` models with `tlz check -json --verdict model.tlz` and `tlz audit -json --mutate model.tlz`.
- On failure, inspect `trace`, debug disabled actions with `tlz eval -json --why-not`, and re-check until exit `0`.
```

## Reference

<details>
<summary><strong>CLI flags, subcommands, exit codes &amp; TLA+ language support</strong></summary>

### Subcommands

| Command | Purpose |
|---|---|
| `tlz [check] [opts] SPEC` | Model check `.tla` or `.tlz` (`-config`, `-profile`, `-const K=V`, `-reduce[=sym,dead,por]`, `-interp`, `-compiled`, `-workers N`, `-deadlock`, `-deterministic`, `-timeout`, `-maxmem`, `-maxstates`, `-maxdepth`, `-json[=stream]`, `-trace-diff`, `-dumpTrace itf\|dot\|mermaid FILE`, `--require-lock`, `--strict-pack`, `--verdict`, `--emit-tla -out DIR`) |
| `tlz guide [--tla\|--mbt\|--patterns]` | Version-locked embedded reference (`-json` supported) |
| `tlz lock LAWS.tlz` / `tlz lock-status` | Write (human-only) or verify canonical AST `.tlz.lock` |
| `tlz audit [--mutate] SPEC` | Dead-action, witness reachability, and single-binary mutation audit |
| `tlz explain SPEC.tlz` | Deterministic summary, Mermaid action graph, and witness traces |
| `tlz fmt [-w] SPEC.tlz` | Canonical 2-space `.tlz` formatter (AST-hash safe with `.tlz.lock`) |
| `tlz sim [-guided] -num N -depth D SPEC` | Parallel random or L1 coverage-guided compiled simulation |
| `tlz mbt --cmd CMD\|--http URL SPEC` | Active MBT over NDJSON/HTTP with `--guided`, `--shrink`, `--require-lock`, `--require-all-*`, `--require-witnesses` |
| `tlz conform -trace FILE\|- SPEC` | Check JSONL trace (or live `stdin`) against spec (`-hidden`, `-stutter`, `-behavior`, `--require-all-*`, `--require-witnesses`) |
| `tlz eval [--why-not] SPEC 'EXPR'` | Evaluate expression/action in `-state` or pinpoint failing guard conjuncts |
| `tlz inspect` / `tlz lint` | Inspect structure/reductions or statically lint before BFS |
| `tlz viz` / `tlz studio` | Single-file interactive HTML report or live click-to-step web studio |
| `tlz cache [path\|size\|list\|clean]` | Manage `$TLZ_CACHE` (default `~/.cache/tlz`) |
| `tlz mcp` | 11-tool MCP server over stdio (`tlz_check`, `tlz_mbt`, `tlz_audit`, `tlz_explain`, `tlz_lock_status`, `tlz_guide`, `tlz_eval`, `tlz_simulate`, `tlz_conform`, `tlz_inspect`, `tlz_lint`) |

### Exit codes

`0` ok · `10` `ASSUME` false · `11` deadlock · `12` invariant violated · `13` liveness / `always_step` violated · `14` `.tlz.lock` missing or tampered · `15` audit / mutation / coverage gate failed · `20`–`23` conform / MBT divergence or log error · `98` bound reached (`-maxstates`/`-maxdepth`/`-timeout`/`-maxmem`) · `99` `-interp -budget` exhausted · `150`/`151` spec/config/compile setup error · `255` evaluation error.

### What's supported

- **TLA+:** Operators, `LET`, `IF`/`CASE`, `CHOOSE`, set comprehensions/maps, `^`, labels, records & variant record sets, functions & `EXCEPT`, `\X`, sequences & `\o`, user-defined infix ops, `RECURSIVE`, bound tuples, higher-order ops (`LAMBDA`, `SelectSeq`, `Op <- Def`), `ENABLED` in invariants, `THEOREM` selectors (`Inv!2`, `T!:`).
- **Modules:** `Naturals`, `Integers`, `Sequences`, `FiniteSets`, `TLC`, pure-TLA+ CommunityModules (`FiniteSetsExt`, `Functions`, `SequencesExt`, `Bags`, `Bitwise`, `UndirectedGraphs`, `Folds`, `Json`, `SVG`, `TLCExt`), local `EXTENDS`, `INSTANCE ... WITH` / `LOCAL`.
- **Config & Temporal:** `INIT`/`NEXT`, `SPECIFICATION`, `INVARIANT(S)`, `PROPERTY/PROPERTIES`, `CHECK_DEADLOCK`, `CONSTANTS`, `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)`, `SYMMETRY`, `VIEW`, `ALIAS`, `ASSUME`/`AXIOM`, compiled & interpreted `[]P`/`[][A]_v`/`<>P`/`P ~> Q`/`[]<>P`/`<>[]P` with `WF`/`SF`, general GPVW Büchi temporal formulas in interp.
- **Not yet:** Java-backed CommunityModules (`IOUtils`, `CSV`); general temporal formulas run in the interpreter.

</details>

## Acknowledgements & License

TLA+ and TLC are the work of Leslie Lamport and the TLA+ community. `tlz` takes architectural inspiration from `warpspec`. Roadmap tracked on [GitHub Issues](https://github.com/nevindra/tlz/issues). Licensed under [MIT](LICENSE).
