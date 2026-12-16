<div align="center">

<img src="assets/logo.svg" width="240" alt="tlz">

**A fast TLA+ model checker, written in Zig.**

Reads your `.tla` and `.cfg` files as they are, gives the same answers as TLC,<br>
and compiles your spec to native code when the state space gets big.

[Quick start](#quick-start) · [Benchmarks](#benchmarks) · [How it works](#how-it-works) · [Usage](#usage) · [What's supported](#whats-supported) · [Conformance](#conformance-checking) · [Roadmap](#roadmap)

</div>

---

```console
$ tlz check Spec.tla
92343485 states generated, 23937641 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 24.
Model checking completed. No error has been found.
Finished in 10.0s
```

## Why tlz

- **Fast where it counts.** Small specs finish in the interpreter before a JVM would have
  started. Big ones are compiled to typed, monomorphised Zig and run on every core.
- **Light on memory.** About 20 MB for a typical model: scratch memory is freed as the search
  goes.
- **Exactly TLC's answers.** The generated, distinct and depth counts match TLC state for state,
  and so do the exit codes. CI scripts written for TLC keep working.
- **Drop-in command line.** `tlz -workers 8 -config X.cfg X.tla` takes TLC's flags and ignores
  the ones it does not need.
- **Readable counterexamples.** The shortest trace for an invariant violation or a deadlock; for a
  liveness violation, a lasso (a prefix, then the loop that repeats forever).
- **Liveness included.** `PROPERTIES` with `[]`, `<>`, `~>`, `[]<>` and `<>[]` under `WF` and `SF`
  fairness, compiled; general temporal formulas in the interpreter.
- **Built for agents.** `-json` ends every run, errors included, with one result object. Traces
  name each step's action and the variables it changed. Setup errors come with a file, line,
  column and hint. Runs can be bounded (`-timeout`, `-maxstates`). `tlz eval` answers "why" in a
  given state, and `tlz mcp` serves it all as MCP tools. See [AGENTS.md](AGENTS.md).
- **One binary, no JVM.** You only need Zig installed if you want specs compiled.

## Quick start

```sh
curl -fsSL https://raw.githubusercontent.com/nevindra/tlz/main/install.sh | sh
```

This puts a single binary in `~/.local/bin` (Linux and macOS, x86_64 and arm64; set
`TLZ_INSTALL_DIR` for another place, `TLZ_VERSION` for an older release). To compile big state spaces to native code, tlz also needs
[Zig 0.17.1](https://ziglang.org/download/) in `PATH`; without it, everything runs in the
interpreter.

```sh
tlz check MySpec.tla                                # uses MySpec.cfg
tlz -config Other.cfg -workers 8 MySpec.tla
tlz -json MySpec.tla | tail -1                      # one JSON object on the last line
tlz -json -timeout 60 MySpec.tla                    # bounded: "incomplete" (exit 98) if time runs out
tlz eval MySpec.tla 'Inv' -state 'x = 4 /\ y = 0'   # evaluate in a state from a trace
tlz -simulate num=1000 -seed 1 MySpec.tla           # random behaviours, for big state spaces
```

From source, with Zig 0.17.1:

```sh
git clone https://github.com/nevindra/tlz && cd tlz
zig build --release=fast        # zig-out/bin/tlz
```

## Benchmarks

### Against warpspec 0.4.0 & everystate 0.4.12 (speed & peak RAM)

Measured on an AMD Ryzen 7 9700X (8 cores / 16 threads, Linux) + NVIDIA GeForce RTX 4070 SUPER
(for `warpspec --gpu`), 16 CPU threads, warm median of 3 runs (cached compiled binary for `tlz`).
Peak RAM is process-tree maximum RSS (`ru_maxrss` via `wait4`; for GPU runs this is host RAM only,
excluding VRAM).

**Wall-clock time (seconds, lower is better):**

| benchmark | distinct / generated | `tlz -fast` | `tlz -fast -auto-symmetry` | `warpspec` CPU JIT | `warpspec` GPU | `everystate 0.4.12` |
|---|---:|---:|---:|---:|---:|---:|
| `FixedCounters` (4×0..39) | 2.56M / 9.98M | **0.043 s** | — | 0.195 s | 0.460 s | 0.221 s |
| `SetHeavy14` | 4.78M / 89.3M | **0.092 s** | **0.014 s** (120 st, 0.006 s 1T) | 0.150 s | 0.285 s | 1.928 s |
| `PaxosCommit` | 1.32M / 16.4M | 0.319 s | *(skipped: `CHOOSE`)* | **0.088 s** | 0.368 s | 1.659 s |
| `MCKVS_Small` | 3.41M / 56.3M | 0.622 s | **0.293 s** (146k st) | 0.336 s | 0.298 s | 8.930 s |
| `EWD998_N3` | 1.52M / 11.2M | 0.159 s | — | **0.090 s** | 0.985 s | 0.748 s |
| `LamportMutex` | 724k / 2.73M | 0.139 s | — | **0.054 s** | 0.472 s | 0.418 s |
| `SymBench8` (`8!` perms) | 165 / 1,321 | **0.0054 s** | — | 0.719 s | 16.99 s | >30 s T/O |
| `SymBench10` (`10!` perms) | 286 / 2,861 | **0.0059 s** | — | ERR (>8!) | ERR (>8!) | >30 s T/O |
| `Simulate 20k×200` | 1.6M steps | **0.0058 s** | — | 0.0135 s | N/A | 0.389 s |

**Peak RAM (MB RSS, lower is better):**

| benchmark | `tlz -fast` | `tlz -fast -auto-symmetry` | `warpspec` CPU JIT | `warpspec` GPU (host) | `everystate 0.4.12` |
|---|---:|---:|---:|---:|---:|
| `FixedCounters` | **15.5 MB** | — | 108.4 MB | 209.5 MB | 275.6 MB |
| `SetHeavy14` | 54.4 MB | **23.1 MB** | 51.1 MB | 198.5 MB | 620.0 MB |
| `PaxosCommit` | 148.5 MB | — | **67.2 MB** | 214.5 MB | 981.6 MB |
| `MCKVS_Small` | 220.7 MB | **25.9 MB** | 114.9 MB | 205.2 MB | 475.4 MB |
| `EWD998_N3` | 104.8 MB | — | **65.2 MB** | 275.3 MB | 256.8 MB |
| `LamportMutex` | 56.1 MB | — | **43.5 MB** | 262.5 MB | 408.2 MB |
| `SymBench8` | **22.2 MB** | — | 71.0 MB | 1,124.6 MB | >25 s T/O |

Highlights:
- **vs `everystate 0.4.12`:** `tlz` is **3×–67× faster** and uses **2.2×–18× less RAM** across every benchmark (and handles `10!` symmetry in 6 ms where `everystate` times out at >30 s).
- **vs `warpspec 0.4.0`:** `tlz` beats `warpspec` CPU JIT on `FixedCounters` (4.5×), `SetHeavy14` (1.6× full / 10×+ with `-auto-symmetry`), `MCKVS_Small` with `-auto-symmetry`, `SymBench8` (133×), `SymBench10`, and `Simulate` (2.3×), and beats `warpspec` GPU on 6 of 7 benchmarks while using **1.4×–50× less host RAM**. On non-symmetric dynamic-state specs (`PaxosCommit`, `LamportMutex`, `EWD998`), `warpspec` CPU's Cranelift JIT still leads by ~1.7×–3.6×.

### Production specs (vs everystate 0.4.6)

17 specs and 217 configs from a private project (records, nested
functions, recursive operators, VIEW, SYMMETRY, liveness), on a Ryzen 7 9700X (8 cores, 16
threads, Linux), one config at a time with 12 workers. A model is a spec with all its configs;
its states are those of its largest config. The configs run compiled, except those the
interpreter finishes within its 2 s budget and 9 configs of Model A that use what the compiler
does not take yet; with the binary already built:

| model | configs | distinct states | tlz | everystate | speed-up |
|---|---:|---:|---:|---:|---:|
| Model A | 43 | 121,070,608 | **64 s** | 962 s | 15× |
| Model B | 20 | 39,171,761 | **25 s** | 130 s | 5.2× |
| Model C | 12 | 25,267,492 | **10 s** | 84 s | 8.6× |
| Model D | 36 | 6,004,023 | **10 s** | 48 s | 5.0× |
| Model E | 16 | 24,707,603 | **6 s** | 23 s | 4.0× |
| Model F | 13 | 7,688,745 | **5 s** | 181 s | 37× |
| Model G | 10 | 6,380,850 | **1 s** | 10 s | 7.1× |
| all 217 configs | | | **2.1 min** (6.9 min with an empty cache) | 24.0 min | 11× |

Model A's largest config, 121 million states: **25 s and 12.9 GB** in tlz, 393 s and 15.4 GB
in everystate.

Resources in the same runs. Peak memory is the largest of a model's configs; CPU time is the sum
over its configs, all threads counted:

| model | peak memory, tlz | peak memory, everystate | CPU time, tlz | CPU time, everystate |
|---|---:|---:|---:|---:|
| Model A | **12.9 GB** | 15.8 GB | **646 s** | 10,503 s |
| Model B | 13.0 GB | **10.2 GB** | **257 s** | 1,429 s |
| Model C | **3.2 GB** | 9.6 GB | **105 s** | 960 s |
| Model D | 1.7 GB | **1.4 GB** | **92 s** | 523 s |
| Model E | 6.3 GB | **4.1 GB** | **43 s** | 231 s |
| Model F | **3.1 GB** | 6.1 GB | **32 s** | 2,125 s |
| Model G | **0.8 GB** | 1.0 GB | **12 s** | 104 s |
| all 217 configs | | | **20 min** | 265 min |

tlz takes more memory than everystate on Models B, D and E, and less on the other four. It uses
13× less CPU time in all.

**tlaplus/Examples.** 122 models (exhaustive search, at most 5 s in TLC), one worker each, on a
4-core Linux machine. tlz runs 112 of them to the expected result; the others stop with an
error that says why (action composition `\cdot`, `IOEnv`, and PROPERTY together with CONSTRAINT,
which tlz now supports).
On the 112:

| | tlz | everystate |
|---|---:|---:|
| wall time, all 112 | **41.9 s** | 81.9 s |
| peak memory, median | **19.6 MB** | 52.0 MB |
| peak memory, largest | **123 MB** | 131 MB |

State counts and exit codes are the same in both tools. Per-model data and the script that
produces it are in [benchmarks/](benchmarks/everystate/RESULTS.md).

## How it works

```
               ┌──────────────┐  done in < 2 s?  ┌────────┐
 Spec.tla ───▶ │ interpreter  │ ───────────────▶ │ result │
 Spec.cfg      └──────┬───────┘                  └────────┘
                      │ no: state space is big        ▲
                      ▼                               │
               ┌──────────────┐   zig build-exe   ┌───┴─────────┐
               │ TLA+ → Zig   │ ────────────────▶ │ native      │
               │ compiler     │   (cached by      │ checker,    │
               └──────────────┘    code hash)     │ all cores   │
                                                  └─────────────┘
```

1. **The interpreter goes first.** Most configs are small. tlz gives the interpreter up to
   `-budget` seconds (2 by default), which is often enough to finish before a compiler would have.
2. **Big state spaces get compiled.** tlz infers a type for every variable and expression and
   generates Zig: records become structs, finite-domain sets become `u64` `BitSet` or multi-word
   `WideBitSet` (including variant record sets like `Message`), fixed-domain functions become inline
   `DomFn` arrays, and `x' = e` becomes a plain assignment. Constant subexpressions are hoisted out
   of the search.
3. **All configs of a spec share one binary (when shapes match).** Constants, the invariants to
   check and the deadlock setting are read at run time. The binary is cached by generated code hash,
   so a later run starts right away. A spec with `PROPERTIES` gets one binary for each set of
   properties and fairness conditions (they are compiled into it).
4. **Lock-free search with dense bitmaps & batched prefetch.** Compact fixed-state spaces (`<= 2^28`
   states) use a lock-free dense atomic bitmap (`DenseVisited`, up to 32 MiB in L3 cache) with zero
   hashing and automatic hash-table fallback on overflow or counterexample replay. Larger spaces use
   a lock-free 64-bit fingerprint table with 32-way batched `@prefetch` probing (`-fast`) and
   zero-copy fixed-state frontier shards. Symmetry uses `O(N log N)` partition-refinement
   canonicalization.
5. **Liveness rides along.** With `PROPERTIES`, the search records the state graph (each state's
   successors, which fairness actions step along each edge or are enabled, the truth of the
   property's state predicates), then looks for a fair violation with an SCC search. Each time
   the stored states have doubled, it also looks among the states already fully expanded, and
   stops at once on a violation.

The interpreter does not repeat work within a state. A definition without parameters, a call with
small arguments and `f[n]` of a recursive function are each evaluated once per state, unless they
read the next state. A constant too big to build ahead of the search is built the first time it
is needed. A quantifier, filter or `CHOOSE` over many values runs in scratch memory, freed as it
goes.

## Usage

```
tlz [check] [options] SPEC[.tla]

  -config FILE        configuration file (default: SPEC.cfg)
  -I DIR              add directory to module search path (repeatable; also TLA_LIBRARY)
  -workers N|auto     threads (default: one per core)
  -deadlock           do not check for deadlock
  -json               print one JSON result object instead of TLC-style text
  -json=stream        -json, with NDJSON progress events before the result
  -progress           report progress about once a second
  -maxstates N        stop after about N distinct states
  -maxdepth N         do not expand states deeper than N
  -timeout SECS       stop after SECS seconds, compiling included
  -dumpTrace FMT FILE export counterexample trace as Apalache ITF (`itf`) or Graphviz (`dot`)
  -simulate [num=N]   random simulation: N behaviours (default 1000), parallel across -workers
  -depth N            simulation: steps per behaviour (default 100)
  -seed N             simulation and RandomElement: the seed (the same seed repeats the run)
  -budget SECS        interpreter time before compiling (default 2)
  -interp             interpreter only
  -compiled           compiled only
  -fast               non-deterministic parallel BFS (batched prefetch, faster on many cores)
  -auto-symmetry      auto-detect symmetric model-value CONSTANT sets (sound for safety/deadlock)
  -v                  say which path was taken (and auto-symmetry orbits detected)
  -coverage           report states found per action and warn about actions never enabled
  -version            print the version

  tlz conform [options] -trace FILE SPEC   check a JSON Lines log against the spec
  tlz eval [options] SPEC 'EXPR'           evaluate an expression, in a state with -state
  tlz inspect [-config FILE] [-json] SPEC  inspect spec structure (constants, vars, defs, cfg)
  tlz cache [path | size | list | clean]   inspect or clean compiled-checker cache
  tlz mcp                                  MCP server (stdio): tlz_check, tlz_eval, tlz_simulate, tlz_conform, tlz_inspect
  tlz --parse Spec.tla...                  parse only
  tlz --emit-zig DIR Spec.tla              write the generated checker to DIR
```

[AGENTS.md](AGENTS.md) describes the JSON result format (schema 2), `tlz eval` and the MCP
server. Compiled binaries are cached in `$TLZ_CACHE`, or in `~/.cache/tlz` if that is not set.

### Which CLI flags should I use?

| scenario | recommended command | why |
|---|---|---|
| Everyday check / unknown size | `tlz check Spec.tla` | Hybrid mode: finishes small specs in milliseconds in the interpreter, compiles big ones automatically |
| Small spec / fast edit-check loop | `tlz -interp Spec.tla` | Skips Zig compilation overhead completely; repeatable timing |
| Large safety spec (1M–100M+ states) | `tlz -compiled -fast Spec.tla` | Skips 2 s interpreter budget; enables 32-way batched `@prefetch` probing and zero-copy frontier shards |
| Symmetric protocol (model-value `CONSTANTS`) | `tlz -fast -auto-symmetry Spec.tla` | Soundly detects symmetric constant sets (`Nodes`, `Key`, `Val`, `TxId`) for 10×–40,000× state & RAM reduction |
| Deterministic counterexample order (CI / diffing) | `tlz check Spec.tla` (no `-fast`) | Multi-worker keyed BFS guarantees the exact same first counterexample trace as 1 worker |
| Huge / unbounded state space | `tlz -simulate num=20000 -depth 200 -seed 1 Spec.tla` | Parallel random walks (automatically compiled for large step budgets) |
| Coding agents / scripts | `tlz -json -timeout 120 -fast Spec.tla` | Bounded run, schema-2 JSON on the last line of stdout |

### Exit codes

The same as TLC's, plus 98 and 99 for runs that stopped early.

| code | meaning |
|---:|---|
| 0 | no error found |
| 10 | an assumption is false |
| 11 | deadlock |
| 12 | safety violation (invariant) |
| 13 | liveness violation |
| 98 | incomplete: `-maxstates`, `-maxdepth` or `-timeout` reached, no error found so far |
| 99 | incomplete: over the `-budget` with `-interp` |
| 150 / 151 | spec / config error |
| 255 | evaluation error |

## What's supported

**Language**

- Operators, `LET`, `IF` and `CASE`, `CHOOSE`, set comprehension and set map, `^`, labels (`P0:: e`).
- Records (also records with different fields in one set, compiled too unless a field of theirs
  holds such a record again), functions and `EXCEPT`, `\X`, sequences and `\o`.
- User-defined infix operators (`a \prec b == ...`); recursive operators and functions
  (`RECURSIVE` declarations are accepted). A definition may be used before it is defined.
- Bound tuples: `\E <<a, b>> \in S`, `{<<a, b>> \in S : P}`.
- Operators as arguments (`ChooseOne(S, P(_))`, `LAMBDA x : e`, `SelectSeq`) and
  `CONSTANT Op(_, _)` set by `Op <- Def`, compiled too.
- `ENABLED` in invariants, compiled too.
- `THEOREM`, `LEMMA`, `USE` and proofs are skipped, as TLC does, but `THEOREM T == e` names `e`
  (`ASSUME T`). Subexpression selectors `Inv!2` (a conjunct) and `T!:`.

**Modules**

- Naturals, Integers, Sequences, FiniteSets, and TLC: `:>`, `@@`, `Print`, `PrintT`, `Assert`,
  `ToString`, `Permutations`, `SortSeq`, `RandomElement`, `TLCGet("level")`, `TLCGet("config")`,
  registers `TLCSet(i, v)` / `TLCGet(i)`.
- The CommunityModules written in plain TLA+: FiniteSetsExt, Functions, SequencesExt, Bags,
  Bitwise, UndirectedGraphs, Folds, Json, SVG, TLCExt (`src/stdlib.zig`, unless the spec ships its own file).
- Your own modules: `EXTENDS Spec` reads `Spec.tla` next to the spec. `INSTANCE`, named
  (`N == INSTANCE M WITH p <- e`, then `N!Op`) or not, and `LOCAL`.

**Config**

- `INIT`/`NEXT` or `SPECIFICATION`; `INVARIANT(S)`, `PROPERTY/PROPERTIES`, `CHECK_DEADLOCK`.
- `CONSTANTS`: model values; `Def = value`, which gives a definition a value (as
  `Faded = Faded` for `Faded == CHOOSE c : c \notin Color`); `N <- Def` substitutions, also for
  operators with parameters and for `Nat` or `Seq`; `N = [M] value`.
- `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)`, with TLC's semantics, also together with `PROPERTY`:
  a liveness property is checked on the states and steps inside the model, `[]P` and `[][A]_v` on
  every step taken. A property that holds then holds for the bounded model only: a behaviour that
  leaves the model is not checked further.
- `SYMMETRY` (one state per orbit of the group the permutations generate),
  `VIEW`, and `ALIAS` (accepted; traces stay plain states).
- `ASSUME` / `AXIOM` in the spec. A cfg without `INIT`/`NEXT` checks only those.

**Semantics.** TLC's rules for splitting an action into branches, so that the generated count
matches: `\/` and `\E` branch, `IF` and `CASE` pick one branch, and `P => Q` inside an action
branches on `P`.

**Temporal**

- `[]P`, `[][A]_v`, `<>P`, `P ~> Q`, `[]<>P`, `<>[]P` with `WF_v` and `SF_v` fairness, compiled too.
- Any other formula of state predicates (`ENABLED` too), actions (`[]<><<A>>_v`), `[]`,
  `<>`, `~>`, Boolean connectives, `IF` and `\A`/`\E` over constant sets, and `WF`/`SF` inside a
  property (refinement with fairness), in the interpreter. The automaton of the formula's
  negation (Gerth-Peled-Vardi-Wolper) is searched on its product with the state graph.
- For `WF`/`SF` over an action that cannot be enumerated (a substituted expression primed before
  its variables are assigned), `ENABLED` is "some successor is such a step". This can miss a step
  the spec never offers.

**Simulation.** `-simulate`, `-depth`, `-seed` (parallel across `-workers`; automatically compiled
to native code for large step budgets or with `-compiled`; checks invariants and deadlock, not `PROPERTIES`).

**Not yet.** CommunityModules that need Java (`IOUtils`, `CSV`, writing JSON or SVG files), action
composition `\cdot`, temporal properties in the compiled path beyond the patterns above. tlz reports
these as `kind: "unsupported"` where it can tell.

**Interpreter only.** The compiler gives every variable and expression one type. A spec without
such types still runs, in the interpreter: a place that holds a number or a string, `<<>>` where
tuples with fields of different types are kept, or a record that holds a record of the same kind.
`-compiled` names the line.

## Conformance checking

`tlz conform` checks that a run recorded from a real system is a behaviour of the spec. It uses
the interpreter only.

```sh
tlz conform -trace run.jsonl Queue.tla          # uses Queue.cfg
tlz conform -json -hidden 1 -trace run.jsonl -config Other.cfg Queue.tla
```

The log is JSON Lines, one observation per line (or one JSON array). Every key is optional and
other keys are ignored:

```json
{"action": "Send", "params": ["m1"], "state": {"queue": ["m1"], "count": 0}}
```

- `action` is the name of the operator that happened. Next may reach it through other operators: in
  `Next == Work` with `Work == \E i \in S : Add(i)`, the action is `Add`, as in a trace of the check. A
  step that Next takes without an operator is called `Next`. Leave `action` out to allow any action.
- `params` are the action's arguments, as an array or as an object by parameter name.
- `state` gives the values of some or all variables after the step. A variable left out is unconstrained.

The first observation is matched against the initial states. If it names an action, the initial
state is unlogged and the action is the first step. Every later observation must be a step of the
spec from one of the states that matched the one before. tlz keeps all of those states (the
frontier, without duplicates), so partial observations are fine. It also checks the invariants of
the cfg on the matched states.

JSON is matched against the spec's values. An array is a sequence or a set, an object is a record
or a function, a string is a string or a model value, and a number is an integer. A record or
function has to have exactly the keys of the object; `{"k": 1, "...": 0}` matches any record or
function that has at least the key `k`. A function on `1..n` can be an array or an object with the keys
`"1"` to `"n"`. The array for a set has each element once, in any order. A key that is not a string or a number, such as a tuple,
is written as its TLA+ text: `{"<<1, 2>>": "x"}`. This is how `tlz -json` writes it in a trace, so
the `state` of each trace step can be read back as an observation.

| option | meaning |
|---|---|
| `-hidden N` | up to N steps may have happened without being logged before each observation |
| `-stutter` | an observation without an action may also be a snapshot of an unchanged state |
| `-behavior` | print one full-state behaviour of the spec that matches the log |
| `-limit N` | stop with no verdict when more than N spec states are consistent with the log (default 100000) |
| `-noconstraints` | ignore `CONSTRAINT` and `ACTION_CONSTRAINT`; by default a state outside them is not allowed |
| `-json` | print one JSON result object |

| exit | meaning |
|---:|---|
| 0 | the log conforms |
| 20 | it does not: the first observation that no state can match is reported, with the closest steps and the steps the spec allows |
| 21 | the log is unreadable or malformed, or names an action or variable the spec does not have |
| 22 | more than `-limit` candidate states, so no verdict |
| 12 | the log is a behaviour of the spec but all its candidate states violate an invariant |
| 10, 150, 151, 255 | as for `tlz check` |

Invariants fail with 12 only when every candidate state at some observation violates one. If only
some do, the log conforms and a note says so. Invariants are not checked on states reached by
unlogged (`-hidden`) steps.

## Roadmap

Done:

- [x] Interpreter with TLC-exact counts
- [x] Compilation to native Zig, with a hybrid driver and a build cache
- [x] Counterexample traces, including liveness lassos
- [x] Liveness with weak and strong fairness, in the interpreter and the compiled path
- [x] TLC-compatible command line and `-json` output
- [x] `ASSUME`, `CONSTRAINT` / `ACTION_CONSTRAINT`, action coverage, and the TLC module
- [x] `tlz conform`, which checks JSON Lines logs from a running system against the spec
- [x] Agent-first interface: structured traces, bounded runs, located errors with hints, `tlz eval`, simulation, `tlz mcp`
- [x] `INSTANCE` (named and unnamed, `WITH`, `N!Op`), with refinement checked as an action property
- [x] `LAMBDA` and operators as arguments (interpreter and compiled path)
- [x] `PROPERTY` together with `CONSTRAINT` / `ACTION_CONSTRAINT`
- [x] `[][A]_v` action properties in the compiled path
- [x] General temporal properties and `WF`/`SF` inside properties (interpreter)
- [x] `SYMMETRY` and `VIEW` (interpreter and compiled path), `ALIAS` accepted
- [x] A profiled interpreter: per-state memo, scratch memory for big quantifiers
- [x] Release binaries and a one-line installer

Next:

- [ ] Action composition `\cdot`
- [ ] General temporal properties in the compiled path
- [ ] Distributed checking across machines

## Source layout

| file | what it does |
|---|---|
| `src/lexer.zig`, `src/parser.zig` | Pratt parser that tracks columns, so that `/\` and `\/` junction lists work |
| `src/ast.zig` | the syntax tree |
| `src/modules.zig`, `src/stdlib.zig` | `EXTENDS` and `INSTANCE`, flattened into one module; the CommunityModules written in TLA+ |
| `src/cfg.zig` | the `.cfg` reader |
| `src/eval.zig` | name resolution, the evaluator, TLC-style action enumeration |
| `src/value.zig` | canonical values, record shapes, structural hashing |
| `src/symmetry.zig` | `SYMMETRY`: the permutation group and each state's representative |
| `src/check.zig` | the interpreter's parallel BFS, invariants, traces and the liveness graph, with early liveness checks |
| `src/liveness.zig` | flattens `PROPERTIES` and the spec's `WF`/`SF` conjuncts into state predicates, fairness actions and properties; the tableau of other formulas |
| `src/graph.zig` | the state graph as plain data and the SCC search with fairness (Tarjan and Emerson–Lei); used by `check.zig` and, copied next to the generated code, by `rt.zig` |
| `src/compile.zig` | type inference and Zig code generation, including the state predicates and fairness actions of `PROPERTIES` |
| `src/rt.zig` | runtime for the generated checker, generic over the state type, including its liveness graph and early checks |
| `src/conform.zig` | `tlz conform`: trace conformance checking (interpreter only) |
| `src/evalcmd.zig` | `tlz eval`: an expression, an invariant in a state, or an action's successors |
| `src/sim.zig` | `-simulate`: random behaviours (interpreter only) |
| `src/mcp.zig` | `tlz mcp`: the MCP server, which runs tlz with `-json` for each tool call |
| `src/hint.zig` | "did you mean" suggestions |
| `src/main.zig` | command line, JSON output, hybrid driver |

## Acknowledgements

TLA+ and TLC are the work of Leslie Lamport and the TLA+ community. tlz takes ideas from
warpspec.

## License

[MIT](LICENSE)
