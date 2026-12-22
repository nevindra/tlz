---
name: tlz-tla
description: Write, lint, model-check, debug, optimize, diff, and conformance-test TLA+ specifications (.tla and .cfg) using tlz. Use when working with .tla files, migrating TLC/everystate harnesses to tlz, debugging counterexample traces or disabled actions, running parameter sweeps, or checking JSONL logs against a TLA+ spec.
---

# `tlz` TLA+ Verification Skill

Drive `tlz` deterministically for `.tla` + `.cfg` verification. Run `tlz guide --tla` once if you need a flag or exit-code refresher.

## Core Loop

```sh
tlz check --static -json Spec.tla                            # 1. Pure static lint before BFS
tlz check -json=agent Spec.tla                               # 2. Schema-3 batched verdict (defaults: --timeout 60 --max-mem 70%)
tlz eval -json --inspect-state -state '<state>' Spec.tla     # 3. All enabled + disabled actions with failing guards in 1 call
tlz eval -json --why-not Spec.tla 'Act' -state '<state>'     # 4. Pinpoint failing guard conjuncts
tlz eval -json --find-path Spec.tla '<predicate>'            # 5. Shortest path from Init to predicate
tlz check --trace-diff Spec.tla                              # 6. Inspect compact counterexample diff
```

## Required Rules

1. **Respect bounds.** `check` / `test` default to `--timeout 60 --max-mem 70%` (pass `--max-states N` / `--max-depth N` if the spec may be unbounded). Exit `98` (`"status":"incomplete"`) means a bound was hit — it is **not** a proof.
2. **Parse only the last line of stdout under `-json` / `-json=agent`.** Every subcommand emits one JSON object on the final line (Schema 2 for `-json`; Schema 3 for `-json=agent` with delta-only transitions, COI-sliced initial states, static lints, and dead actions).
3. **Never copy or regex-mutate `.cfg` files.** Use repeatable `-const NAME=VALUE` (or `-D`, or `-const Op<-AltOp`) for parameter sweeps and planted-bug checks, or `-config -` for stdin cfg.
4. **Pick the right execution mode:**
   - Default runs (safety, `PROPERTIES`, `SYMMETRY`): zero-dependency packed-state bytecode VM with automatic fallback to the AST interpreter (`TLZ_NO_VM=1` forces AST interpreter).
   - Small specs / tight edit loop: `--interp` (~1–2 ms, no Zig required).
   - Large specs / repeated checks / CI with Zig 0.17.1: `--compiled` (fails fast with exit `150` and first Zig compiler error line if build fails).
   - Parallel test suites (`t.Parallel()`, `pytest -n`): `--interp --workers 1` to avoid `N × N` thread oversubscription.
   - Huge safety spaces: `-reduce` (or `-reduce=sym,dead,por`) for sound symmetry/dead-var/POR reductions.
   - Unbounded spaces: `tlz check --sim num=20000 --depth 200 --seed 1 --guided -json Spec.tla` (always verify `"mode":"simulate"` — exits `0` without proof and skips `PROPERTIES`).
5. **Watch common footguns:**
   - `--no-deadlock` (legacy `-deadlock`) turns deadlock checking **OFF** (deadlock checking is on by default).
   - Setup error `"kind":"unsupported"` means valid TLA+ that `tlz` does not support yet — do not loop "fixing" syntax.
   - In `tlz eval -state`, JSON arrays parse as sequences; pass `stateText` (TLA+ syntax) when distinguishing sets from sequences or strings from model values.

## Debugging Failures

- **Invariant / deadlock (`exit 12` / `11`):** inspect `trace` (use `changed` and `stateText`), or run `--trace-diff` / `--dump-trace mermaid out.mmd`.
- **Disabled action:** run `tlz eval -json --inspect-state -state '<state>' Spec.tla` or `--why-not Spec.tla 'Action(args)' -state '<state>'` to get exact `failedGuards` with file, line, expression, and value.
- **Evaluation error (`exit 255`):** `trace` ends at the state being expanded when the expression failed.
- **Liveness / action-property / refinement (`exit 13`):** inspect `loopTo` (`-1` = stuttering) and `hint` (if a `VIEW` merged distinct states).
- **MCP (`tlz mcp`):** use the 6-tool surface (`tlz_verify`, `tlz_propose_law`, `tlz_test`, `tlz_debug`, `tlz_diff`, `tlz_guide`).

## Trace Conformance & Test Generation (`tlz test`)

Stream real-system JSONL logs directly without temp files:

```sh
./run-service --emit-jsonl | tlz test -json --trace - Spec.tla
```

Exits immediately on the first mismatch (`20`) or invariant violation (`12`). Add `--require-all-actions` / `--require-all-fields` to enforce coverage (`exit 15` if unmet), or export minimal coverage traces with `tlz test -json --gen traces/ Spec.tla`.

<sub>Compatibility note: deprecated aliases `lint`, `sim`, `conform`, `testgen`, `inspect`, and `audit` still work with a stderr warning, but prefer `check`, `test`, and `eval`.</sub>
