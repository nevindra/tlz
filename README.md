<div align="center">

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/logo-dark.svg">
  <img src="assets/logo.svg" width="220" alt="tlz">
</picture>

**A fast TLA+ model checker, written in Zig.**

Reads your `.tla` and `.cfg` files as they are, gives the same answers as TLC,<br>
and compiles your spec to native code when the state space gets big.

[Quick start](#quick-start) · [Benchmarks](#benchmarks) · [How it works](#how-it-works) · [What's supported](#whats-supported) · [Conformance](#conformance-checking) · [Roadmap](#roadmap)

</div>

---

```console
$ tlz check Spec.tla
92343485 states generated, 23937641 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 24.
Model checking completed. No error has been found.
Finished in 10.0s
```

The same model takes 36.5 s in everystate.

## Why tlz

- **Fast where it counts.** Small specs finish in the interpreter before a JVM would have started. Big ones get compiled to typed, monomorphised Zig and run on every core. On real specs, tlz runs **3–10× faster than everystate**.
- **Exactly TLC's answers.** The generated, distinct and depth counts match TLC state for state, and so do the exit codes. CI scripts written for TLC keep working.
- **Drop-in command line.** `tlz -workers 8 -config X.cfg X.tla` takes TLC's flags and ignores the ones it doesn't need.
- **Readable counterexamples.** For an invariant violation or a deadlock, tlz prints the shortest trace. For a liveness violation it prints a lasso, which is a prefix followed by the loop that repeats forever.
- **Liveness included.** `PROPERTIES` with `[]`, `<>`, `~>`, `[]<>` and `<>[]`, under `WF` and `SF` fairness.
- **Built for agents.** `-json` ends every run, errors included, with one result object. Traces
  name each step's action and the variables it changed. Setup errors come with a file, line,
  column and hint. Runs can be bounded (`-timeout`, `-maxstates`). `tlz eval` answers "why" in a
  given state, and `tlz mcp` serves it all as MCP tools. See [AGENTS.md](AGENTS.md).
- **One binary, no JVM.** You only need Zig installed if you want specs compiled.

## Quick start

```sh
git clone https://github.com/nevindra/tlz && cd tlz
zig build --release=fast        # Zig 0.17.1
export PATH="$PWD/zig-out/bin:$PATH"

tlz check MySpec.tla            # uses MySpec.cfg
tlz -config Other.cfg -workers 8 MySpec.tla
tlz -json MySpec.tla | tail -1  # one JSON object on the last line
tlz -json -timeout 60 MySpec.tla        # bounded: "incomplete" (exit 98) if time runs out
tlz eval MySpec.tla 'Inv' -state 'x = 4 /\ y = 0'   # evaluate in a state from a trace
tlz -simulate num=1000 -seed 1 MySpec.tla           # random behaviours, for big state spaces
```

## Benchmarks

These were measured on an M1 Pro with 8 cores. The test suite is a real-world one: 14 specs and 142 configs from a private production project. The specs use records, nested functions, recursive operators and liveness properties.

**Single models.** Times are run time, after the binary has been built.

| model | tlz | everystate 0.4.6 | speed-up |
|---|---:|---:|---:|
| Model A | **22.4 s** | 135.5 s | 6.0× |
| Model B | **10.0 s** | 36.5 s | 3.7× |
| Model C | **3.1 s** | 30.6 s | 9.9× |
| Model D | **4.8 s** | 20.9 s | 4.4× |
| Model C with a liveness property | **3.9 s** | 32.7 s | 8.4× |

**The whole suite.** All 142 configs, including the ones that are expected to fail.

| | wall time |
|---|---:|
| everystate | 393 s |
| tlz, empty cache (includes compiling the specs) | 246 s |
| tlz, warm cache | **79 s** |

All 142 configs exit with the same code as in everystate. Every passing config also has identical state counts.

Specs with `PROPERTIES` are compiled too. The compiled search records the state graph while it searches (each state's successors, which fairness actions step along each edge or are enabled, and the truth of the property's state predicates), then looks for a fair violation with the same SCC search as the interpreter. Each time the stored states have doubled it also looks among the states already fully expanded, and stops at once if it finds a violation. Model C with a liveness property (2.4 million states, the property holds) takes 3.9 s compiled against 9.4 s in the interpreter. The five configs of that spec that fail liveness stop after 0.1 to 0.8 s once their binary is built.

**Public models.** The models everystate's own README benchmarks, on a 4-core Linux machine:
wall time of the whole process, median of 3, with the binary already built. State counts are the
same in both tools. `benchmarks/everystate/run.py` reproduces this. *Each tool's default
workers: tlz 4, everystate 1 (single runs, not medians).

| model | distinct states | workers | tlz | everystate 0.4.6 | speed-up |
|---|---:|---:|---:|---:|---:|
| Commit | 282,251 | 1 | **0.94 s** | 4.75 s | 5.1× |
| Commit | | 4 | **0.37 s** | 2.06 s | 5.6× |
| Philosophers | 128,889 | 1 | **0.28 s** | 1.05 s | 3.8× |
| Philosophers | | 4 | **0.20 s** | 0.56 s | 2.8× |
| Queue | 44,044 | 4 | **0.05 s** | 0.19 s | 3.8× |
| MCBakery | 655,200 | 4 / 1* | **2.6 s** | 12.9 s | 5.0×* |
| MCLamportMutex | 724,274 | 4 / 1* | **1.3 s** | 18.1 s | 13.5×* |

Coverage is close: of the 122 tlaplus/Examples models everystate counts, tlz runs 112 to the
expected result (everystate: 119). The rest stop with an error that says why (PROPERTY together
with CONSTRAINT, action composition `\cdot`, `IOEnv`); none gives a wrong verdict or state count. The running scoreboard, with what is still missing and where
everystate is still faster, is [benchmarks/everystate/RESULTS.md](benchmarks/everystate/RESULTS.md).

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

1. **The interpreter goes first.** Most configs are small. tlz gives the interpreter up to `-budget` seconds (2 by default), which is often enough to finish before a compiler would have.
2. **Big state spaces get compiled.** tlz infers a type for every variable and expression and generates Zig code: records become structs, sets become sorted arrays, functions become typed maps, and `x' = e` becomes a plain assignment. Constant subexpressions are hoisted out of the search loop.
3. **All configs of a spec share one binary.** Constants, the invariants to check and the deadlock setting are read at run time. The binary is cached, so a later run of any config of that spec starts right away. A spec with `PROPERTIES` gets its own binary for each set of properties and fairness conditions (they are compiled into it), so configs that differ only in constants still share one.
4. **The search is lock-free.** A level-by-level breadth-first search runs over a lock-free table of 64-bit fingerprints, and each worker keeps its own arena. Parent pointers let tlz rebuild the shortest trace when it needs one.

## Usage

```
tlz [check] [options] SPEC[.tla]

  -config FILE        configuration file (default: SPEC.cfg)
  -workers N|auto     threads (default: one per core)
  -deadlock           do not check for deadlock
  -json               print one JSON result object instead of TLC-style text
  -json=stream        -json, with NDJSON progress events before the result
  -progress           report progress about once a second
  -maxstates N        stop after about N distinct states
  -maxdepth N         do not expand states deeper than N
  -timeout SECS       stop after SECS seconds, compiling included
  -simulate [num=N]   random simulation: N behaviours (default 1000)
  -depth N, -seed N   simulation: steps per behaviour (default 100), the random seed
  -budget SECS        interpreter time before compiling (default 2)
  -interp             interpreter only
  -compiled           compiled only
  -v                  say which path was taken
  -coverage           report states found per action and warn about actions never enabled
  -version            print the version

  tlz conform [options] -trace FILE SPEC   check a JSON Lines log against the spec
  tlz eval [options] SPEC 'EXPR'     evaluate an expression, in a state with -state
  tlz mcp                            MCP server (stdio): tlz_check, tlz_eval, tlz_simulate, tlz_conform
  tlz --parse Spec.tla...            parse only
  tlz --emit-zig DIR Spec.tla        write the generated checker to DIR
```

[AGENTS.md](AGENTS.md) describes the JSON result format (schema 2), `tlz eval` and the MCP server.

Compiled binaries are cached in `$TLZ_CACHE`, or in `~/.cache/tlz` if that is not set.

### Exit codes

These are the same as TLC's, plus 98 and 99 for runs that stopped early.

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

| | |
|---|---|
| **Language** | operators, LET, IF and CASE, CHOOSE, set comprehension and set map, records (also records with different fields in one set, compiled too), functions and EXCEPT, `\X`, sequences and `\o`, user-defined infix operators (`a \prec b == ...`), recursive operators and functions (`RECURSIVE` declarations are accepted), operators as arguments (`ChooseOne(S, P(_))`, `LAMBDA x : e`, `SelectSeq`) and `CONSTANT Op(_, _)` set by `Op <- Def` (interpreter), bound tuples (`\E <<a, b>> \in S`, `{<<a, b>> \in S : P}`), `^`, labels (`P0:: e`), `WF_<<x, y>>(A)`, `EXTENDS` of Naturals, Integers, Sequences, FiniteSets and TLC (`:>`, `@@`, `Print`, `PrintT`, `Assert`, `ToString`, `Permutations`, `SortSeq`, `RandomElement`, `TLCGet("level")`, `TLCGet("config")`, registers `TLCSet(i, v)` / `TLCGet(i)`), of the CommunityModules written in plain TLA+ (FiniteSetsExt, Functions, SequencesExt, Bags, Bitwise, UndirectedGraphs, Folds; `src/stdlib.zig`, unless the spec ships its own file), and of your own modules (`EXTENDS Spec` reads `Spec.tla` next to the spec); `INSTANCE` of your own modules, named (`N == INSTANCE M WITH p <- e`, then `N!Op`) or not, `LOCAL`; `ENABLED` in invariants (interpreter). `THEOREM`, `LEMMA`, `USE` and proofs are skipped, as TLC does, but `THEOREM T == e` names `e` (`ASSUME T`); subexpression selectors `Inv!2` (a conjunct) and `T!:` |
| **Config** | `INIT`/`NEXT`, `SPECIFICATION`, `CONSTANTS` (including model values; `Def = value` gives a definition a value, as `Faded = Faded` for `Faded == CHOOSE c : c \notin Color`; and `N <- Def` substitutions, also for operators with parameters and for `Nat` or `Seq`), `INVARIANT(S)`, `PROPERTY/PROPERTIES`, `CONSTRAINT(S)`, `ACTION_CONSTRAINT(S)`, `CHECK_DEADLOCK`, `SYMMETRY` (one state per orbit of the group the permutations generate, as everystate counts), `VIEW`, `ALIAS` (accepted; traces stay plain states), `N = [M] value`; `ASSUME` / `AXIOM` in the spec (a cfg without `INIT`/`NEXT` checks only them) |
| **Semantics** | TLC's rules for splitting an action into branches, so that the generated count matches: `\/` and `\E` branch, `IF` and `CASE` pick one branch, and `P => Q` inside an action branches on `P`. A definition may be used before it is defined. |
| **Temporal** | `[]P`, `<>P`, `P ~> Q`, `[]<>P`, `<>[]P`, with `WF_v` and `SF_v` fairness (compiled too); any other formula of state predicates (`ENABLED` too), actions (`[]<><<A>>_v`, `[][A]_v`), `[]`, `<>`, `~>`, boolean connectives, `IF`, `\A`/`\E` over constant sets, and `WF`/`SF` inside a property (refinement with fairness): the automaton of its negation (Gerth-Peled-Vardi-Wolper) searched on the product with the state graph, in the interpreter. For `WF`/`SF` over an action that cannot be enumerated (a substituted expression primed before its variables are assigned), `ENABLED` is "some successor is such a step", which can miss a step the spec never offers |
| **Simulation** | `-simulate`, `-depth`, `-seed` (interpreter; invariants and deadlock, not PROPERTIES) |
| **Not yet** | built-in operators as arguments (`F(<, S)`), CommunityModules that need Java (`IOUtils`, `CSV`, writing JSON or SVG files), action composition `\cdot`, PROPERTY together with CONSTRAINT, temporal properties in the compiled path beyond the patterns above (reported as `kind: "unsupported"` where tlz can tell) |

## Conformance checking

`tlz conform` checks that a run recorded from a real system is a behaviour of the spec. It takes the same
input and gives the same verdicts and exit codes as `everystate conform`. It uses the interpreter only.

```sh
tlz conform -trace run.jsonl Queue.tla          # uses Queue.cfg
tlz conform -json -hidden 1 -trace run.jsonl -config Other.cfg Queue.tla
```

The log is JSON Lines, one observation per line (or one JSON array). Every key is optional and other keys are ignored:

```json
{"action": "Send", "params": ["m1"], "state": {"queue": ["m1"], "count": 0}}
```

- `action` is the name of the operator that happened, as Next calls it. Leave it out to allow any action.
- `params` are the action's arguments, as an array or as an object by parameter name.
- `state` gives the values of some or all variables after the step. A variable left out is unconstrained.

The first observation is matched against the initial states. If it names an action, the initial state is unlogged
and the action is the first step. Every later observation must be a step of the spec from one of the states that
matched the one before. tlz keeps all of those states (the frontier, without duplicates), so partial observations
are fine. It also checks the invariants of the cfg on the matched states.

JSON is matched against the spec's values. An array is a sequence or a set, an object is a record or a function,
a string is a string or a model value, and a number is an integer. A record or function has to have exactly the
keys of the object. `{"k": 1, "...": 0}` matches any record or function that has at least the key `k`.
A key that is not a string or a number, such as a tuple, is written as its TLA+ text: `{"<<1, 2>>": "x"}`. This is
how `tlz -json` writes it in a trace, so the `state` of each trace step can be read back as an observation.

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

Invariants fail with 12 only when every candidate state at some observation violates one. If only some do, the
log conforms and a note says so. Invariants are not checked on states reached by unlogged (`-hidden`) steps.
`tests/conform/run.sh` runs a set of logs through both tools and compares the results.

## Roadmap

- [x] Interpreter with TLC-exact counts
- [x] Compilation to native Zig, with a hybrid driver and a build cache
- [x] Counterexample traces, including liveness lassos
- [x] Liveness with weak and strong fairness
- [x] TLC-compatible command line and `-json` output
- [x] `ASSUME`, `CONSTRAINT` / `ACTION_CONSTRAINT`, action coverage, and the TLC module (`:>`, `@@`, `Print`, `Assert`)
- [x] `tlz conform`, which checks JSON Lines logs from a running system against the spec
- [x] Liveness in the compiled path
- [x] Agent-first interface: structured traces, bounded runs, located errors with hints, `tlz eval`, simulation, `tlz mcp`
- [ ] `[][A]_v` action properties in the compiled path (the compiler refuses them and the interpreter checks them)
- [x] `INSTANCE` (named and unnamed, `WITH`, `N!Op`), with refinement checked as an action property
- [x] `LAMBDA` and operators as arguments (interpreter)
- [x] General temporal properties and `WF`/`SF` inside properties (interpreter)
- [ ] General temporal properties in the compiled path
- [x] `SYMMETRY` and `VIEW` (interpreter), `ALIAS` accepted
- [ ] Distributed checking across machines

## Source layout

| file | what it does |
|---|---|
| `src/lexer.zig`, `src/parser.zig` | Pratt parser that tracks columns, so that `/\` and `\/` junction lists work |
| `src/eval.zig` | name resolution, the evaluator, TLC-style action enumeration |
| `src/value.zig` | canonical values, record shapes, structural hashing |
| `src/check.zig` | the interpreter's parallel BFS, invariants, traces and the liveness graph, with early liveness checks |
| `src/liveness.zig` | flattens `PROPERTIES` and the spec's `WF`/`SF` conjuncts into state predicates, fairness actions and properties |
| `src/graph.zig` | the state graph as plain data, built from the workers' records, and the SCC search with fairness (Tarjan and Emerson–Lei); used by `check.zig` and, copied next to the generated code, by `rt.zig` |
| `src/compile.zig` | type inference and Zig code generation, including the state predicates and fairness actions of `PROPERTIES` |
| `src/rt.zig` | runtime for the generated checker, generic over the state type, including its liveness graph and early checks |
| `src/conform.zig` | `tlz conform`: trace conformance checking (interpreter only) |
| `src/evalcmd.zig` | `tlz eval`: an expression, an invariant in a state, or an action's successors |
| `src/sim.zig` | `-simulate`: random behaviours (interpreter only) |
| `src/mcp.zig` | `tlz mcp`: the MCP server, which runs tlz with `-json` for each tool call |
| `src/hint.zig` | "did you mean" suggestions |
| `src/main.zig` | command line, JSON output, hybrid driver |

## Acknowledgements

TLA+ and TLC are the work of Leslie Lamport and the TLA+ community. tlz is tested against everystate, and it takes ideas from warpspec.

## License

[MIT](LICENSE)
