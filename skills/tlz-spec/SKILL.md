---
name: tlz-spec
description: Author, format, audit, and verify .tlz v0.1 specifications and split LAWS.tlz + model.tlz contracts with tlz. Use when creating or editing .tlz files, running -json=agent / --verdict / --mutate / --propose-law / --summary-md, checking .tlz.lock, generating typed adapters with tlz build, or exporting .tlz to TLC .tla/.cfg.
---

# `tlz` `.tlz` Specification & Locked-Contract Skill

Author and verify typed `.tlz` v0.1 models without syntax hallucinations or contract weakening.

## Step 0 — Load Version-Locked Syntax First

Before writing or editing `.tlz`, fetch the embedded syntax and blueprints directly from the installed binary:

```sh
tlz guide            # exact .tlz v0.1 grammar, types, operators, and actions
tlz guide --patterns # packed-fast-path blueprints (Escrow, RBAC, Outbox, Saga)
```

Never guess `.tlz` syntax from Python/Ruby/TLA+ memory.

## Hard Contract-Lock Rules

1. **NEVER modify `LAWS.tlz` or `.tlz.lock`, and NEVER run `tlz lock`**, unless the human user explicitly asks you to update the contract. (`tlz_lock` is strictly omitted from `tlz mcp`.)
2. When a sibling `LAWS.tlz` exists in the directory, `model.tlz` **must** declare `spec <Name> follows <LawsName>:` and must **not** add unapproved `constraint:` or `terminal:` clauses (`exit 14` `law-tampered`). Declare valid terminal states (`terminal: <predicate>`) inside `LAWS.tlz` (or standalone `spec`) so unexpected deadlocks stay caught.
3. To verify lock integrity read-only, run `tlz check --lock-status -json model.tlz` (or MCP `tlz_verify` with `lockStatusOnly: true`).
4. To test a candidate law without touching disk, run `tlz check --propose-law "law ..." -json model.tlz` (or MCP `tlz_propose_law`), which returns a verified unified `git diff LAWS.tlz` for human review.

## Verification Workflow

`tlz check` defaults to `--timeout 60 --max-mem 70%` and auto-discovers `tlz.toml` (only `[spec] paths` and `[check] timeout / max_mem / max_states / workers`; cannot disable deadlock, witnesses, lock, or `--strict-pack`; `--no-config` ignores).

```sh
tlz fmt -w model.tlz                                        # 1. Canonical 2-space formatting (AST-hash safe)
tlz check --static -json model.tlz                          # 2. Pure static lint (no BFS; symmetry, literal-leak, tautologies)
tlz check -json=agent model.tlz                             # 3. Schema-3 1-turn batched verdict (lints, lock, --collect-all, witnesses, dead actions)
tlz check -json=agent --mutate model.tlz                    # 4. Include surviving-only mutants with minimal escaped traces
tlz check --verdict --summary-md - model.tlz                # 5. Strict CI gate + single-pass PR review Markdown
tlz check --watch model.tlz                                 # Tight save-loop (<30ms)
```

- **Strict packing (`--strict-pack`, implied by `--verdict`):** fails with `exit 150` if any state variable falls back to heap `rt.Val`. Keep all domains finite: bounded ranges (`0..Max`), `Table[K, V]`, `Seq[T, max: N]`, `Option[T]`, `symmetric` actor sets, and `min_check:` bounds.
- **Terminating workflows:** declare valid terminal states with `terminal: <predicate>` in `LAWS.tlz` (or a standalone `spec`) so deadlock checking remains ON for unexpected stuck states. Only pass `--no-deadlock` (legacy `-deadlock`) when intentionally disabling deadlock checking altogether.
- **Named guard errors for Gate 2 MBT:** prefer `require <cond> else :err_code` over bare `when` so `tlz build` and `tlz test` can validate rejected error codes.
- **Vacuity & weak laws (`exit 15`):** if `tlz check --mutate` reports dead actions, unreachable `witness`es, or surviving mutants:
  - Fix unreachable guards or missing transitions in `model.tlz`.
  - If a mutant survives because `LAWS.tlz` is genuinely under-specified, **do not silently edit `LAWS.tlz`** — run `tlz check --propose-law "law ..." -json model.tlz` (or MCP `tlz_propose_law`) and present the unified diff to the human.
- **Debugging disabled actions & paths:** use `tlz eval -json --inspect-state -state '<state>' model.tlz`, `--why-not model.tlz 'Act' -state '<state>'`, or `--find-path model.tlz '<predicate>'` (MCP `tlz_debug`).
- **6-tool MCP surface (`tlz mcp`):** `tlz_verify`, `tlz_propose_law`, `tlz_test`, `tlz_debug`, `tlz_diff`, `tlz_guide`.

## Visualization, Typed Codegen & Zero Lock-In Export

- Live click-to-step browser debugger: `tlz studio model.tlz`
- Single-file HTML report: `tlz studio --html report.html [--mutate] model.tlz`
- Generate typed Adapter & laws (`*.tlz.gen.ts|py`): `tlz build --lang ts|py model.tlz`
- Export 100% TLC-compatible `.tla` + `.cfg`: `tlz build --lang tla -out dist/ model.tlz`
- Diff / refinement check: `tlz diff -json --check-refinement Old.tlz New.tlz`

<sub>Compatibility note: deprecated aliases `lint`, `audit`, `explain`, `viz`, and `lock-status` still work with a stderr warning, but prefer the 7 core commands (`check`, `test`, `build`, `lock`, `studio`, `diff`, `fmt`).</sub>
