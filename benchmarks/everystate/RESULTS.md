# tlz vs everystate: the scoreboard

The goal is to beat everystate on its own benchmarks: as many of its models run correctly, and
faster. This file is the running record; `results/` keeps the per-model data of each run, and
`run.py` reproduces it (see its docstring).

Setup of the latest run (2026-12-11): Linux, 4 cores; everystate 0.4.6; tlz 0.1.0 with the
general temporal checker (after commit 2328b83); tlaplus/Examples at `efba04f`. Per-model data:
`results/2026-12-11-corpus-temporal.json`.

## Coverage: the 122 tlaplus/Examples models everystate counts

Exhaustive-search models that take at most 5 s in TLC. Correct means the expected verdict, and
for a passing model the manifest's distinct-state count.

| | everystate | tlz |
|---|---:|---:|
| correct | **119** | 112 |
| wrong verdict or state count | 0 | 0 |
| stopped with an error | 3 | 10 |

Every model tlz runs, everystate runs too. The 10 tlz does not run yet:

| missing in tlz | models | everystate |
|---|---|---|
| `PROPERTY` together with `CONSTRAINT` | MCInnerSequential, MCAlternatingBit, AsyncTerminationDetection, MCtcp | correct |
| action composition `\cdot` (reported as `unsupported`) | MCCRDT, MCReplicatedLog | wrong too (an ASSUME fails) |
| `IOEnv` (IOUtils, needs the process environment) | TLC/TestGraphs | correct |
| parse errors in EWD998 (`+` in an operator definition) | EWD998ChanID, EWD998ChanTrace | correct / wrong |
| an action reads `pc'` before it is assigned | LockHS | correct |

## Speed

### everystate's README models

Whole process, binary already built, median of 3 unless marked.

| model | distinct | workers | tlz | everystate | |
|---|---:|---:|---:|---:|---:|
| Commit | 282,251 | 1 | **0.94 s** | 4.75 s | 5.1× |
| Commit | | 4 | **0.37 s** | 2.06 s | 5.6× |
| Philosophers | 128,889 | 1 | **0.28 s** | 1.05 s | 3.8× |
| Philosophers | | 4 | **0.20 s** | 0.56 s | 2.8× |
| Queue | 44,044 | 1 | **0.06 s** | 0.26 s | 4.4× |
| Queue | | 4 | **0.05 s** | 0.19 s | 3.8× |
| MCBakery | 655,200 | 4 / 1* | **2.6 s** | 12.9 s | 5.0×* |
| MCLamportMutex | 724,274 | 4 / 1* | **1.3 s** | 18.1 s | 13.5×* |
| bosco | 1,072,452 | 4 | **9.9 s** | > 400 s (timeout) | |
| Paxos, MCbtree | | | not yet run by tlz | | |

\* each tool's default workers (tlz 4, everystate 1), single runs: still to be measured
like for like.

### The corpus, one worker each

On the 112 models both run correctly: everystate 84.7 s in all, tlz 136.5 s with its binary
cache warm. tlz is faster on 84 of them, everystate on 28, all of which tlz runs in its
interpreter (many of the newly supported features, such as operator parameters, SYMMETRY and
the general temporal checker, are interpreter-only). The biggest gaps:

| model | tlz | everystate | why tlz interprets it |
|---|---:|---:|---|
| GameOfLife | 39.1 s | 18.2 s | the compiler takes the LET that unpacks `<<x, y>> \in S` for recursion |
| SimplifiedFastPaxos/Paxos | 16.3 s | 1.7 s | SYMMETRY |
| SlidingPuzzles | 13.9 s | 2.4 s | operator parameter `P(_)` / LAMBDA |
| LoopInvariance/MCBinarySearch | 10.8 s | 2.0 s | compilable, but the interpreter finishes before the build does (with `-budget 0` the build alone took over 15 s) |
| TransitiveClosure | 8.6 s | 0.7 s | everything is in ASSUMEs |
| echo/MCEcho | 3.5 s | 0.2 s | `PrintT` |
| PaxosHowToWinATuringAward/MCVoting | 3.2 s | 1.9 s | a `[][A]_v` property |
| acp/ACP_SB_TLC, ACP_NB_WRONG_TLC | 1.6 s, 1.4 s | 0.6 s, 0.3 s | as MCBinarySearch (build over 15 s) |
| sums_even, MCPaxos | 1.2 s, 0.8 s | 0.4 s, 0.1 s | ASSUMEs only; an action argument with a prime |

Two caveats on the 112. SpanTreeRandom draws its graph with `RandomElement`, as TLC does, so its
count depends on the seed (`-seed`; fixed by default, so a run repeats) and cannot match
everystate's; the manifest has no count for it. And for `WF`/`SF` inside a property over an
action tlz cannot enumerate (a substituted expression primed before its variables are
assigned, as in EWD840, product and AllocatorRefinement), `ENABLED` is taken as "some successor
in the graph is such a step": exact when the spec can take the abstract step it refines, weaker
otherwise (a missing step would then go unreported).

So the next thing to beat: everystate's interpreter is faster than tlz's on the specs tlz does
not compile. Two ways, both open: a faster interpreter (profiling these models), and compiling
more of what the interpreter alone handles today (operator parameters, SYMMETRY / VIEW, the
general temporal checker). A cold tlz also pays for `zig build-exe` (tens of seconds) on a spec
that needs compiling.

## History

| date | tlz correct of 122 | what changed |
|---|---:|---|
| 2026-12-11 | 13 | first run |
| 2026-12-11 | 41 | theorems skipped, `EXTENDS` of local modules, `<-`, `\o`, infix operators, variant records, partial fairness, functions on 1..n as sequences |
| 2026-12-11 | 51 | `RECURSIVE`, `^`, labels, `WF_<<..>>`, ASSUME-only cfgs, `Def = value` in the cfg, unused definitions not evaluated |
| 2026-12-11 | 69 | `INSTANCE` (named and unnamed, `WITH`, `N!Op`, refinement as an action property), `N <- [M] Def`, `ENABLED` in invariants, `_names` |
| 2026-12-11 | 76 | operators as parameters, `LAMBDA`, `CONSTANT Op(_)`, x' passed by name, bound tuples |
| 2026-12-11 | 82 | CommunityModules written in TLA+ (FiniteSetsExt, Functions, SequencesExt, Bags, Bitwise, ...), TLC registers |
| 2026-12-11 | 85 | named theorems, `Inv!2` selectors, lazy membership in defined sets |
| 2026-12-11 | 96 | `SYMMETRY`, `VIEW`, `ALIAS`, SVG, `N = [M] v` |
| 2026-12-11 | 112 | general temporal properties (tableau), `WF`/`SF` inside properties, `ENABLED` in properties, `[A]_v` in actions |
