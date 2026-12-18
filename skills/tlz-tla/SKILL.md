---
name: tlz-tla
description: Write, lint, model-check, debug, optimize, and conformance-test TLA+ specifications (.tla and .cfg) using tlz. Use when working with .tla files, migrating TLC/everystate harnesses to tlz, debugging counterexample traces or disabled actions, running parameter sweeps, or checking JSONL logs against a TLA+ spec.
---

# `tlz` TLA+ Verification Skill

Drive `tlz` deterministically for `.tla` + `.cfg` verification. Run `tlz guide --tla` once if you need a flag or exit-code refresher.

## Core Loop

```sh
tlz lint -json Spec.tla                                    # 1. Static check before BFS
tlz check -json -timeout 120 -maxmem 4G Spec.tla           # 2. Bounded model check; read last stdout line
tlz eval -json --why-not Spec.tla 'Act' -state '<state>'   # 3. Debug failing guard conjuncts
tlz check -trace-diff Spec.tla                             # 4. Inspect compact counterexample diff
```

## Required Rules

1. **Always bound exploratory runs.** Pass `-timeout SECS` and `-maxmem SIZE|PCT` (plus `-maxstates N` / `-maxdepth N` if the spec may be unbounded). Exit `98` (`"status":"incomplete"`) means a bound was hit — it is **not** a proof.
2. **Parse only the last line of stdout under `-json`.** Every subcommand emits one schema-2 JSON object (`status`, `version`, `schema: 2`, `trace`, `state`, `stateText`) on the final line.
3. **Never copy or regex-mutate `.cfg` files.** Use repeatable `-const NAME=VALUE` (or `-D`, or `-const Op<-AltOp`) for parameter sweeps and planted-bug checks, or `-config -` for stdin cfg.
4. **Pick the right execution mode:**
   - Small specs / tight edit loop: `-interp` (~1–2 ms, no Zig required).
   - Large specs / repeated checks / CI with Zig 0.17.1: `-compiled` (fails fast with exit `150` and first Zig compiler error line if build fails).
   - Parallel test suites (`t.Parallel()`, `pytest -n`): `-interp -workers 1` to avoid `N × N` thread oversubscription.
   - Huge safety spaces: `-reduce` (or `-reduce=sym,dead,por`) for sound symmetry/dead-var/POR reductions.
   - Unbounded spaces: `tlz sim -json -guided -num 20000 -depth 200 -seed 1 Spec.tla` (always verify `"mode":"simulate"` — exits `0` without proof and skips `PROPERTIES`).
5. **Watch common footguns:**
   - `-deadlock` turns deadlock checking **OFF** (deadlock checking is on by default).
   - Setup error `"kind":"unsupported"` means valid TLA+ that `tlz` does not support yet — do not loop "fixing" syntax.
   - In `tlz eval -state`, JSON arrays parse as sequences; pass `stateText` (TLA+ syntax) when distinguishing sets from sequences or strings from model values.

## Debugging Failures

- **Invariant / deadlock (`exit 12` / `11`):** inspect `trace` (use `changed` and `stateText`), or run `-trace-diff` / `-dumpTrace mermaid out.mmd`.
- **Disabled action:** run `tlz eval -json --why-not Spec.tla 'Action(args)' -state '<trace step JSON or TLA+ predicate>'` to get exact `failedGuards` with file, line, expression, and value.
- **Evaluation error (`exit 255`):** `trace` ends at the state being expanded when the expression failed.
- **Liveness / action-property (`exit 13`):** inspect `loopTo` (`-1` = stuttering) and `hint` (if a `VIEW` merged distinct states).

## Trace Conformance (`tlz conform`)

Stream real-system JSONL logs directly without temp files:

```sh
./run-service --emit-jsonl | tlz conform -json -trace - Spec.tla
```

Exits immediately on the first mismatch (`20`) or invariant violation (`12`). Add `--require-all-actions` / `--require-all-fields` to enforce coverage (`exit 15` if unmet).
