# tlz for agents

tlz is built to be driven by programs, coding agents included. This page covers the loop, the
JSON it prints, and the exit codes. The README covers the rest.

## The loop

```sh
tlz guide                                        # version-locked .tlz / .tla / MBT syntax & loop guide
tlz lint -json Spec.tla                          # static check before searching
tlz check -json -timeout 120 Spec.tlz            # lint + lock check + witness check + BFS; read last line
tlz audit -json --mutate Spec.tlz                # dead-action, witness reachability, & single-bin mutation score
tlz mbt -json --cmd "./harness" --shrink Spec.tlz # Gate 2: active MBT against real service + causal shrinker
tlz explain -json Spec.tlz                       # deterministic summary + Mermaid graph + witness traces
tlz eval -json Spec.tla 'Inv' -state '…'         # ask why: evaluate in a state from the trace
tlz eval -json --why-not Spec.tla 'Act' -state '…' # pinpoint failing guard conjuncts
# fix the spec (or the code), check again
```

### Picking the best CLI flags

| task | recommended CLI | notes |
|---|---|---|
| Learn `.tlz` / `.tla` / MBT / patterns in 1 call | `tlz guide` / `--tla` / `--mbt` / `--patterns` | Embedded `@embedFile` reference, supports `-json` |
| Strict CI verdict gate (`ALL LAWS CHECK`) | `tlz check -json --verdict model.tlz` | Enforces `.tlz.lock` + sibling `LAWS.tlz`, `--strict-pack`, reachable witnesses, zero dead actions, and compiled==interp cross-check |
| Verify `.tlz` with locked `LAWS.tlz` in CI | `tlz check -json --require-lock --strict-pack model.tlz` | Exits `14` on missing/tampered `.tlz.lock`, missing `follows` next to `LAWS.tlz`, or unapproved `constraint:`; exits `150` on heap/`rt.Val` fallback |
| Select a `.tlz` `check NAME:` profile | `tlz check -json -profile large Spec.tlz` | Defaults to the first `check` block; still accepts `-const K=V` overrides |
| Audit for vacuous specs or weak laws | `tlz audit -json --mutate model.tlz` | Single-binary parameterized mutation sweep (`killed`, `survived`, `eval-error`, `bound-hit`) + dead actions + witnesses (exit `15` on failure) |
| Verify real service against locked spec | `tlz mbt -json --cmd "./harness" --guided --shrink --require-lock --require-all-actions --require-witnesses model.tlz` | Active MBT over NDJSON `--cmd` or `--http`: live dual-checks `LAWS` + $O(1)$ model transitions, coverage-guided & witness-directed scheduling, coverage gates (exit `15`), `divergence` diffs/`failedGuards` on exit `20`, causal shrinker, saves `.tlz-repro/*.jsonl` |
| Deep bug hunting in huge/unbounded specs | `tlz sim -json -guided -num 20000 -depth 200 -seed 1 Spec.tlz` | Compiled coverage-guided simulation with L1 coverage bitmap + bounded corpus queue; check `mode` and `coverageBuckets` |
| Export `.tlz` to standard TLC `.tla` + `.cfg` | `tlz --emit-tla -out dist/ Spec.tlz` | 100% TLC-compatible output with identical distinct/generated state counts |
| Format `.tlz` canonically (2-space) | `tlz fmt -w Spec.tlz` | Deterministic formatter; safe with `.tlz.lock` (AST-hashed) |
| Fast edit-check loop on small specs | `tlz -json -interp -timeout 30 Spec.tla` | Avoids Zig compile latency; ~1 ms / ~12 MB on tiny specs |
| Default safety check (unknown size) | `tlz -json -timeout 120 Spec.tla` | Hybrid: interprets if `< 2s`, else compiles with auto-packed compact `State` structs, 256-shard 64-byte quotiented visited table, batched `@prefetch`, delta invariants, and branchless BitSet/SIMD lowering |
| Re-running a large spec (cached binary) | `tlz -json -compiled -timeout 120 Spec.tla` | Skips 2 s interpreter warm-up and hits the warm front-end cache (~2–6 ms startup); fails fast if Zig is missing |
| Calibration / planted-bug / parameter sweeps | `tlz -json -const Guard=FALSE -const N=4 Spec.tla` | Repeatable `-const NAME=VALUE` (alias `-D`, or `NAME<-Def`) overrides `.cfg` without temp files; `-config -` reads cfg from stdin |
| Parallel test suite (`t.Parallel()`, `pytest -n`) | `tlz -json -interp -workers 1 -timeout 30 Spec.tla` | Avoids `N × N` thread oversubscription when the outer test runner already runs specs concurrently |
| Sound safety state-space reductions | `tlz -json -reduce -timeout 120 Spec.tla` | Enables all applicable sound safety reductions (`sym` orbit symmetry, `dead` variable canonicalization, `por` Sleep-Set/Ample-Set); select a subset with `-reduce=sym,dead,por` |
| Need exact 1-worker counterexample tie-breaking | `tlz -json -deterministic -timeout 120 Spec.tla` | Keyed multi-worker BFS matches 1-worker violation order identically |
| Huge / unbounded spec (bug hunting) | `tlz sim -json -num 20000 -depth 200 -seed 1 Spec.tla` | Parallel native simulation for large step budgets (TLC alias: `-simulate num=20000 -depth 200`); check `mode` and `propertiesNotChecked` |
| Inspect structure before editing | `tlz inspect -json Spec.tla` | Lists constants, variables, definitions, and cfg directives without searching |
| Catch common spec bugs before checking | `tlz lint -json Spec.tla` | Static check for unprimed updates (`x = x + 1`), missing assignments, unused declarations, and shadowed names |
| Debug why an action is disabled | `tlz eval -json --why-not Spec.tla 'Act' -state '…'` | Lists exact failing guard conjuncts with file, line, expression, and value |
| Human-readable counterexample diffs / diagrams | `tlz -trace-diff Spec.tla` / `tlz -dumpTrace mermaid out.mmd Spec.tla` | `-trace-diff` shows only changed fields/entries; `-dumpTrace` exports `itf`, `dot`, or `mermaid` (interpreter) |
| Manage compiled-checker cache | `tlz cache [path\|size\|list\|clean] -json` | Inspect or clear `$TLZ_CACHE` (default `~/.cache/tlz`) |

1. **Always bound the run.** A spec with an unbounded variable (a counter, a growing queue) never
   finishes. Pass `-timeout SECS`, `-maxmem SIZE|PCT` (e.g. `-maxmem 4G` or `50%`, or `TLZ_MAXMEM`), and `-maxstates N` or `-maxdepth N` while exploring. A run that
   hits a bound reports `"status":"incomplete"` (with `reason`: `maxstates`, `maxdepth`, `timeout`, or `maxmem` + `peakRssBytes`/`maxMemBytes`) and exits 98. That means no error was found in the
   states explored so far. It is not a proof.
2. **Read the last line of stdout.** With `-json`, every check, simulation, `tlz eval`,
   `tlz conform`, `tlz inspect`, `tlz lint`, and `tlz cache`, errors included, ends with exactly one schema-2
   JSON object on the last line. `-help` prints text only. With
   `-json=stream`, progress events come before it, one per line (`{"event":"progress",…}`).
3. **Branch on the exit code or `status`.** See the table below.
4. **For a violation, read `trace`.** Each step has the `action` that made it (`null` for the
   initial state), the variables it `changed`, the `state` as JSON values, and `stateText` as
   TLA+ text.
5. **Dig in with `tlz eval`.** Paste a trace step (or its `stateText`) as `-state`. You can
   evaluate an invariant or any expression there, or list the successors of an action.
6. **For a setup error, read `file`, `line`, `col` and `hint`.** `kind` says what is wrong:
   `parse`, `config`, `semantic`, or `unsupported`. `unsupported` means valid TLA+ that tlz does
   not handle yet, so do not keep "fixing" the syntax.

## Migrating from TLC / everystate & running test suites in CI

`tlz` accepts TLC/everystate flags as a drop-in, **but do not stop at swapping the binary name**
when migrating a spec harness (e.g., Go `go test` / `spectest.go`, pytest, or CI):

1. **Delete `.cfg` temp-file & regex mutation code.** For planted-bug / calibration / parameter-sweep
   matrices (flipping a guard `TRUE -> FALSE`, varying `N`), pass repeatable `-const NAME=VALUE`
   (or `-D NAME=VALUE`, or `-const Op<-AltOp`) directly on the CLI, or pipe a generated cfg via
   `-config -`. Later `-const` overrides earlier ones and replaces matching `.cfg` entries.
2. **Stream conformance logs over `stdin`.** Use `tlz conform -json -trace - Spec.tla` instead of
   writing temporary `.jsonl` files to disk; it validates incrementally and exits on the first
   mismatch (`20`) or invariant violation (`12`).
3. **Add `tlz lint -json` as a static gate.** Catches unprimed updates (`x = x + 1`), missing
   assignments, unused declarations, and shadowed names before BFS runs.
4. **Use schema 2 cleanly.** Both `tlz -json` and `tlz conform -json` emit schema-2 JSON with
   `version`, `schema: 2`, native JSON `state`, and TLA+ text `stateText` (including
   `behavior[].state` / `behavior[].stateText` in `tlz conform -behavior`). Read `version` from
   the JSON result (or cache `tlz version` once) instead of spawning `tlz version` per test.
5. **Avoid thread oversubscription in parallel test runners.**
   - In interpreter mode, `tlz` stays single-threaded automatically until a BFS level reaches
     `>= 256` states, then spawns `-workers` threads (default: all cores). Compiled mode spawns
     `-workers` threads up front.
   - When an outer test runner already runs specs concurrently (e.g., `t.Parallel()` in Go,
     `pytest -n`, `xargs -P`), pass `-workers 1` (or `max(1, cores / concurrency)`) so medium specs
     do not spawn `N × N` competing threads, and pass `-interp` for small specs to skip compilation
     checks.
6. **Be explicit about Zig in CI:**
   - **Quick / small specs (no Zig needed):** install the binary via `install.sh` and run with
     `-interp` (or default auto). If Zig is not in `PATH` in auto mode, `tlz` runs the interpreter
     once without wasting `-budget` and adds `"fallbackReason":"zig-not-found"` to `-json` if the
     run crosses `-budget`.
   - **Large / full specs (compiled mode):** install Zig 0.17.1, cache `$TLZ_CACHE` across CI runs
     (inspect with `tlz cache size` / `tlz cache path`), and pass `-compiled` if you want a missing
     Zig toolchain to fail fast (exit `150`) instead of silently running in the interpreter.

```yaml
# Example CI snippet: small specs (no Zig) vs large compiled specs (with Zig + cache)
- name: Install tlz
  run: curl -fsSL https://raw.githubusercontent.com/nevindra/tlz/main/install.sh | sh
- name: Lint & check quick specs (interp-only)
  run: |
    tlz lint -json Spec.tla
    tlz -json -interp -workers 1 -timeout 60 Spec.tla
# For large specs: install Zig 0.17.1, cache ~/.cache/tlz (TLZ_CACHE), and run with -compiled
```

## Results (`schema` 2)

Every result of a check, simulation, `tlz eval`, `tlz conform`, `tlz inspect`, `tlz lint`, or `tlz cache` has
`status`, `version` and `schema` (2). Results of a search also have `generated`,
`distinct`, `queue` and `depth`, the `path` taken (`interp` or `compiled`), and `elapsed` in
seconds (plus `singleWorkerReason` when `RandomElement` forces 1 worker for determinism, and
`fallbackReason` — e.g. `"zig-not-found"` or `"zig-build-failed"` — when `auto` mode stayed in
the interpreter past `-budget` because compilation was unavailable).

| status | exit | meaning | extra fields |
|---|---:|---|---|
| `ok` | 0 | no error in the whole state space; with `"mode":"simulate"`, only in the behaviours tried | `coverage` with `-coverage` |
| `invariant`, `invariant-init` | 12 | an invariant is violated | `name`, `trace` |
| `deadlock` | 11 | a state has no successor | `trace` |
| `liveness` | 13 | a temporal property is violated | `name`, `trace`, `loopTo` (the index the lasso loops back to, -1 if it ends stuttering), `hint` when a `VIEW` merged states that are not alike and the trace may not be a behaviour of the spec |
| `action-property` | 13 | a step breaks a `[][A]_v` property (a refinement `M!Spec`, say) | `name`, `trace` ending with that step |
| `law-tampered` | 14 | `.tlz.lock` missing under `--require-lock`, locked contract/law modified, or unapproved `constraint:` added | `lockPath`, `tampered`, `message` |
| `audit-failed` | 15 | dead action, unreachable `witness`, surviving mutant, or unmet `conform`/`mbt` coverage gate (`--require-all-actions` / `--require-all-fields` / `--require-witnesses`) | `deadActions`, `witnesses`, `mutation`, or `coverage` / `coverageSummary` |
| `error` | 255 | evaluation error (e.g. index out of range) | `message`, `file`, `line`, `trace` to the state being expanded, `hint` |
| `incomplete` | 98 | stopped at a bound, no error found so far | `reason`: `maxstates`, `maxdepth`, `timeout`, `maxmem` (`peakRssBytes`, `maxMemBytes`); `hint` |
| `incomplete` | 99 | `-interp -budget` ran out | `reason`: `budget` |
| `assumption` | 10 | an `ASSUME` is false | `message`, `file`, `line`, `col` |
| `setup-error` | 150 / 151 | the spec / cfg cannot be used (or `zig build-exe` failed under `-compiled`, including the first Zig compiler error line in `message`) | `kind`, `message`, `file`, `line`, `col`, `hint` |

A trace step looks like this:

```json
{"action": "Send", "changed": ["queue"],
 "state": {"queue": ["m1"], "count": 0},
 "stateText": {"queue": "<<\"m1\">>", "count": "0"}}
```

`state` uses the JSON encoding that `tlz conform` reads:

- a set or a sequence is an array;
- a record or a function is an object (a function on 1..n is an array; `tlz conform` also reads it as
  an object with the keys "1" to "n");
- a string or a model value is a string.

A function key that is not a string or a number, such as a tuple, is written as its TLA+ text:
`{"<<1, 2>>": "x"}`. JSON cannot tell a set from a sequence, or a string from a model value.
Where that matters, use `stateText`. Schema 1, before tlz 0.1.0, had TLA+ text under `state`; it
is now under `stateText`.

## Round trip with a real system

A `trace` turned into JSON Lines is a log that `tlz conform` accepts. Keep `action` and `state`
of each step, and drop `action` on the first:

```sh
tlz -json Spec.tla | tail -1 | jq -c '.trace[] | if .action then {action, state} else {state} end' | tlz conform -json -trace - Spec.tla
```

Pass `-trace -` to stream JSON Lines incrementally from `stdin` (or `-trace run.jsonl` to read a file); streaming mode checks each line as it arrives and exits immediately on the first non-conforming observation (`20`) or invariant violation (`12`).

Turned around, an agent that writes both the spec and the code can log the code's steps in the
same form, and use `tlz conform` to check that the code does what the spec says.

## tlz eval

```sh
tlz eval Spec.tla 'Cardinality(Nodes) * 2'                                   # a constant expression
tlz eval -json Spec.tla 'TypeOK' -state 'x = 3 /\ q = <<>>'                  # a predicate in a state
tlz eval -json Spec.tla 'Next' -state '{"stateText": {"x": "3", "q": "<<>>"}}' # an action's successors
tlz eval -json --why-not Spec.tla 'Send("a")' -state 'x = 3 /\ q = <<>>'       # failing guards when disabled
```

`-state` takes either a TLA+ predicate that fixes every variable, or a JSON object. The object
can be a trace step (its `stateText` is used, else its `state`) or a plain map from variables to
values. Each value is TLA+ text (a string) or JSON (a number, a Boolean, an array as a sequence,
or an object as a record).

For an action, the result lists each successor with its `action`, its `params` (the arguments of
the action operator), the variables it `changed`, and its `state`. `"enabled": false` means the
action cannot happen in that state. Pass `--why-not` to include `failedGuards` (each with `file`,
`line`, `expr`, and `value`) showing which guard conjuncts evaluated to `FALSE`.

## Simulation

`tlz sim -json -num 1000 -depth 100 -seed 7 Spec.tla` (or TLC-compatible `tlz -json -simulate num=1000 -depth 100 -seed 7 Spec.tla`) follows random behaviours and checks
invariants and deadlock on them. Use it to find bugs quickly in a state space too big to search.
`"mode":"simulate"` with `"status":"ok"` means no error in the behaviours tried. It is not a
proof, and PROPERTIES are not checked; they are listed under `propertiesNotChecked`. Simulation
exits 0 then, as TLC and everystate do, so a caller that only looks at the exit code cannot tell
a sampled run from a full check. Look at `mode`. The same `-seed` repeats the same run.

As in the full search, CONSTRAINT and ACTION_CONSTRAINT decide which steps a behaviour can take.
States outside the model are still checked against the invariants.

## MCP

`tlz mcp` is a Model Context Protocol server over stdio. It offers eleven tools, each of which runs
tlz with `-json` and returns its result object, both as text and as `structuredContent` (spec tools
support `constants` overrides and `.tlz` `profile` without editing `.cfg` files):

- `tlz_guide`: return the embedded version-locked reference guide (`topic`: `"tlz"`, `"tla"`, or `"mbt"`);
- `tlz_check`: bounded by `timeout` (120 s default) and optional `maxMem`; supports `.tla` and `.tlz`, `profile`, `constants`, `reduce` (`true` or `"sym,dead,por"`), `deterministic`, `requireLock`, `strictPack`, `noWitness`;
- `tlz_mbt`: active MBT against a real service (`cmd` or `http`, `runs`, `depth`, `seed`, `guided`, `shrink`, `replay`, `noRepro`, `requireLock`, `requireAllActions`, `requireAllFields`, `requireWitnesses`, `maxMem`, `profile`, `constants`);
- `tlz_audit`: dead-action coverage, witness reachability, and single-binary parameterized mutation testing (`mutate: true`, `maxMutants`, `mutantMaxStates`, `mutantTimeout`, `maxMem`, `requireLock`);
- `tlz_explain`: deterministic summary of `.tlz` observables, laws, witness reachability, lock status, and Mermaid graph;
- `tlz_lock_status`: read-only check of `.tlz.lock` (`tlz_lock` is intentionally omitted from MCP so only humans/CI can lock or update contracts);
- `tlz_eval`: supports `whyNot: true` for guard failure breakdown and `constants`;
- `tlz_simulate`: supports `guided: true`, `maxMem`, `profile`, and `constants`;
- `tlz_conform`: supports `constants`, `requireAllActions`, `requireAllFields`, `requireWitnesses`, `maxMem` ($O(1)$ direct binding, `Table` SurfaceMap, and `always_step` action laws);
- `tlz_inspect`: inspect spec constants, variables, definitions, and cfg directives;
- `tlz_lint`: static analysis for unprimed updates, missing assignments, unused declarations, and shadowed names.

`isError` is set only for setup errors, because a violation is a successful check. To register
it in Claude Code:

```sh
claude mcp add tlz -- tlz mcp
```

## Things that trip agents up

- `-deadlock` turns deadlock checking off. It does not turn it on.
- Hybrid mode (the default) may spend up to `-budget` seconds (default 2) in the interpreter, then
  build a native checker with `zig`. `-timeout` covers both. If `zig` is not in `PATH`, hybrid mode
  runs the interpreter once without wasting `-budget` and sets `"fallbackReason":"zig-not-found"` in
  `-json` when the run exceeds `-budget`. Use `-interp` for small specs (no compile overhead), and
  `-compiled` when repeatedly checking a large spec (or in CI when missing Zig should fail fast).
- Under parallel test runners (`t.Parallel()`, `pytest -n`), pass `-workers 1` so medium specs do
  not spawn `N × N` threads once a BFS level reaches 256 states.
- `-config -` reads the `.cfg` from `stdin` (cannot be combined with `tlz conform -trace -`).
  Prefer `-const NAME=VALUE` (or `-D NAME=VALUE`) over copying/mutating `.cfg` files.
- Fast parallel safety BFS is the default (exact counts on passing runs, valid shortest
  counterexamples on violations, ~50% lower RAM via lazy parent replay). Pass `-deterministic` only
  if you need bit-for-bit identical violation tie-breaking across `-workers N`.
- `-reduce` (or `-reduce=sym,dead,por`, legacy aliases `-auto-symmetry`, `-auto-canonicalize`,
  `-por`) is opt-in and 100% sound for safety/deadlock: `sym` detects symmetric model-value
  `CONSTANTS` orbits (skipping broken orbits or non-scalar `CHOOSE`), `dead` collapses variables
  provably never read before overwrite under a mode guard, and `por` applies Godefroid Sleep-Set +
  Peled C0–C3 Ample-Set reduction. All three auto-disable when `PROPERTIES` (or unsafe `VIEW`) are
  present; inspect detected rules via `tlz inspect` or `-v`.
- `-coverage` and `-dumpTrace` run in the interpreter and cannot be combined with `-compiled`.
- `-maxstates` is checked between chunks of states, so the count can go a little past N.
- An `error` trace ends at the state that was being expanded. The failing expression was
  evaluated on that state or on one of its successors.
- With `tlz eval -state`, a JSON array is read as a sequence. For a set, give the value as TLA+
  text (`stateText`).
- A property checked together with a `CONSTRAINT` or `ACTION_CONSTRAINT` holds for the bounded
  model only. A liveness property looks at the states and steps inside the model; `[]P` and
  `[][A]_v` look at every step taken, also one that leaves the model.
- General temporal properties (beyond `[]P`, `[][A]_v`, `<>P`, `P ~> Q`,
  `[]<>P`, `<>[]P`) and `WF`/`SF` inside a property run in the interpreter only. `EXTENDS` and
  `INSTANCE` of your own module read it from the spec's directory, and an error in it names that
  file. Theorems and proofs are skipped.
