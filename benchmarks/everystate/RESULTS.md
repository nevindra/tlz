# tlz vs everystate: the scoreboard

The goal is to beat everystate on its own benchmarks: as many of its models run correctly, and
faster. This file is the running record; `results/` keeps the per-model data of each run, and
`run.py` reproduces it (see its docstring).

Setup of the latest run (2026-12-11): Linux, 4 cores; everystate 0.4.6; tlz 0.1.0 with
`INSTANCE` (after commit 3e7fea4); tlaplus/Examples at `efba04f`. Per-model data:
`results/2026-12-11-corpus-instance.json`.

## Coverage: the 122 tlaplus/Examples models everystate counts

Exhaustive-search models that take at most 5 s in TLC. Correct means the expected verdict, and
for a passing model the manifest's distinct-state count.

| | everystate | tlz |
|---|---:|---:|
| correct | **119** | 69 |
| wrong verdict or state count | 0 | 0 |
| stopped with an error | 3 | 53 |

Every model tlz runs, everystate runs too. What the 50 models only everystate runs need, by count:

| missing in tlz | models |
|---|---:|
| temporal formulas the liveness checker does not take: mostly `WF`/`SF` inside a property (a refinement `M!Spec` that keeps the abstract fairness), and `[]<>` over actions | 12 |
| operators as parameters (`P(_)`, `CONSTANT Send(_, _, _, _)`) | ~9 |
| CommunityModules (`FiniteSetsExt`, `Functions`, `SequencesExt`, `Json`: `Min`, `Range`, `IsPrefix`, ...) | ~8 |
| `SYMMETRY`, `VIEW`, `ALIAS` | 8 |
| `LAMBDA` | 4 |
| `PROPERTY` with `CONSTRAINT` | 3 |
| other syntax (`_anim`-style fields, `**`, `\E <<a, b>> \in S`, bitwise `&`, `^^`) | ~6 |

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

On the 69 models both run correctly: everystate 35.6 s in all, tlz 38.0 s with its binary
cache warm (79.8 s cold, which includes building the binaries). tlz is faster on 54 of them,
everystate on 15, all of which tlz runs in its interpreter. The biggest gaps:

| model | tlz | everystate |
|---|---:|---:|
| LoopInvariance/MCBinarySearch | 10.46 s | 2.01 s |
| echo/MCEcho | 3.51 s | 0.21 s |
| PaxosHowToWinATuringAward/MCVoting | 3.16 s | 1.88 s |
| acp/ACP_SB_TLC | 1.59 s | 0.59 s |
| acp/ACP_NB_WRONG_TLC | 1.45 s | 0.27 s |
| CarTalkPuzzle Model_2 | 1.21 s | 0.37 s |
| PaxosHowToWinATuringAward/MCPaxosTiny | 1.76 s | 1.49 s |

So two things to beat: everystate's interpreter is faster than tlz's on small and medium specs
that tlz does not compile, and a cold tlz pays for `zig build-exe` (tens of seconds) on a spec
that needs compiling.

## History

| date | tlz correct of 122 | what changed |
|---|---:|---|
| 2026-12-11 | 13 | first run |
| 2026-12-11 | 41 | theorems skipped, `EXTENDS` of local modules, `<-`, `\o`, infix operators, variant records, partial fairness, functions on 1..n as sequences |
| 2026-12-11 | 51 | `RECURSIVE`, `^`, labels, `WF_<<..>>`, ASSUME-only cfgs, `Def = value` in the cfg, unused definitions not evaluated |
| 2026-12-11 | 69 | `INSTANCE` (named and unnamed, `WITH`, `N!Op`, refinement as an action property), `N <- [M] Def`, `ENABLED` in invariants, `_names` |
