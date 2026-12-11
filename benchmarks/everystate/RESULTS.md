# tlz vs everystate: the scoreboard

The goal is to beat everystate on its own benchmarks: as many of its models run correctly, and
faster. This file is the running record; `results/` keeps the per-model data of each run, and
`run.py` reproduces it (see its docstring).

Setup of the latest run (2026-12-11): Linux, 4 cores; everystate 0.4.6; tlz 0.1.0 with the
general temporal checker and the first profiling pass (after commit d9d9ba0); tlaplus/Examples at
`efba04f`. Per-model data: `results/2026-12-11-corpus-profiled.json` (before profiling:
`results/2026-12-11-corpus-temporal.json`).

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

On the 112 models both run correctly: everystate 84.7 s in all, tlz 45.4 s with its binary
cache warm (136.5 s before profiling), 87.5 s with an empty cache. tlz is faster on 102 of them.
What the profiling changed:

| model | before | now | everystate | what fixed it |
|---|---:|---:|---:|---|
| GameOfLife | 39.1 s | 13.8 s | 18.2 s | a definition without parameters (`sc`, a function on 36 cells) evaluated once per state |
| SimplifiedFastPaxos/Paxos | 16.3 s | 1.2 s | 1.7 s | SYMMETRY permutations as tables, no copy when nothing moves, a cache of reduced fingerprints |
| SlidingPuzzles | 13.9 s | 1.6 s | 2.4 s | no huge SUBSET built ahead of the search; LET values kept per instance |
| LoopInvariance/MCBinarySearch | 10.8 s | 2.0 s | 2.0 s | function sets generated in order (no sort); a constant too big to build ahead is built once, when needed |
| TransitiveClosure | 8.6 s | 0.7 s | 0.7 s | the same, and an ASSUME-only spec no longer goes to the compiler (it evaluated the ASSUMEs twice) |
| echo/MCEcho | 3.5 s | <0.1 s | 0.2 s | `f[n]` of a recursive function kept per state (`trcl[n-1]` was rebuilt exponentially often) |
| byzpaxos/VoteProof | 3.7 s | 1.5 s | 10.3 s | not profiled: it gained from the changes above |
| MCQuicksort | 5.6 s | 2.6 s | 5.3 s | the same |

The values kept per state are those that read nothing of the next state, so an action still
sees each branch; a call that prints or sets a TLC register is never kept.

everystate is still faster on 10 models, all interpreted and all under 1.2 s. The real gaps are
acp/ACP_SB_TLC (1.12 s vs 0.59 s), acp/ACP_NB_WRONG_TLC (0.47 vs 0.27) and sums_even (0.81 vs
0.42, an ASSUME over a million numbers): interpreter time, not start-up (tlz's floor is about
15 ms). These are the next to profile; the other seven are within 0.15 s.

Two caveats on the 112. SpanTreeRandom draws its graph with `RandomElement`, as TLC does, so its
count depends on the seed (`-seed`; fixed by default, so a run repeats) and cannot match
everystate's; the manifest has no count for it. And for `WF`/`SF` inside a property over an
action tlz cannot enumerate (a substituted expression primed before its variables are
assigned, as in EWD840, product and AllocatorRefinement), `ENABLED` is taken as "some successor
in the graph is such a step": exact when the spec can take the abstract step it refines, weaker
otherwise (a missing step would then go unreported).

A cold tlz also pays for `zig build-exe` (tens of seconds) on a spec that needs compiling: with
an empty cache the 112 take 87.5 s, about everystate's 84.7 s.

## Memory

Peak RSS of each model, one worker, tlz with its binary cache warm (for a compiled model, the
larger of tlz and the checker it runs). Per-model data: `results/2026-12-11-corpus-memory.json`
(with tlz's numbers before the memory work under `tlz_before`).

On the 112 models both run correctly (tlz after commit 0d21f5f):

| | everystate | tlz | tlz before the memory work |
|---|---:|---:|---:|
| median | 52.0 MB | 19.6 MB | 21.3 MB |
| sum | 5.9 GB | 2.7 GB | 4.4 GB |
| largest | 131 MB | 123 MB | 726 MB |

tlz uses less on 109 of them (geometric mean of tlz / everystate: 0.39). everystate never goes
below about 52 MB, even with no state; tlz starts at about 10 MB. The worst cases, and what
fixed them:

| model | everystate | tlz before | tlz now | fix |
|---|---:|---:|---:|---|
| LoopInvariance/MCBinarySearch | 131 MB | 726 MB | 123 MB | the filter building `SortedSeqs` (488k sequences) evaluates its predicate in scratch memory |
| sums_even | 52 MB | 358 MB | 70 MB | `\A x \in 0..1000000` in scratch memory; the ASSUME no longer evaluated twice |
| TransitiveClosure | 52 MB | 263 MB | 21 MB | ASSUMEs and constants evaluated in scratch memory, keeping only their values |
| GameOfLife | 52 MB | 221 MB | 69 MB | the visited table sized by the successors per state seen, not 16 per state |
| ewd426/TokenRing | 52 MB | 193 MB | 45 MB | `x \in [S -> T]` tested without building (and keeping) the set |
| CarTalkPuzzle Model_2 | 52 MB | 160 MB | 11 MB | as TransitiveClosure |

How: a quantifier, filter or CHOOSE over 64 values or more runs on a copy of the context with
its own memory, freed every 64 values (what it returns is a Boolean or one of the values). A LET
value of an enclosing scope first computed inside one is copied out to that scope's memory, so
it is still computed once. The visited table now grows whenever it is half full, at any time:
inserts pass a per-worker gate that the growing worker closes (before, a level that added more
than its reserve would have filled the table).

Three models still use more than in everystate: YoYoAllGraphs (77 MB vs 51), sums_even (70 vs
52; `0..1000000` is a set of a million values) and GameOfLife (69 vs 52).

Speed after this work: 41.9 s warm on the 112 (everystate 81.9 s in the same run), 85.6 s with
an empty cache; tlz faster on 104.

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
| 2026-12-11 | 112 | profiling: per-state memo of definitions, calls and recursive functions, faster SYMMETRY, lazy huge constants; corpus 136.5 s → 45.4 s warm (everystate 84.7 s) |
| 2026-12-11 | 112 | memory: scratch scopes, evaluation ahead of the search in scratch memory, a visited table that grows at any time; largest 726 MB → 123 MB (everystate 131 MB), sum 4.4 GB → 2.7 GB (5.9 GB) |
