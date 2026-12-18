---
name: tlz-spec
description: Author, format, audit, and verify .tlz v0.1 specifications and split LAWS.tlz + model.tlz contracts with tlz. Use when creating or editing .tlz files, checking contracts with --verdict, auditing laws with --mutate, explaining specs, or exporting .tlz to TLC .tla/.cfg.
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

1. **NEVER modify `LAWS.tlz` or `.tlz.lock`, and NEVER run `tlz lock`**, unless the human user explicitly asks you to update the contract.
2. When a sibling `LAWS.tlz` exists in the directory, `model.tlz` **must** declare `spec <Name> follows <LawsName>:` and must **not** add unapproved `constraint:` clauses (`exit 14` `law-tampered` under `--require-lock` / `--verdict`).
3. To verify lock integrity read-only, run `tlz lock-status model.tlz` (or MCP `tlz_lock_status`).

## Verification Workflow

```sh
tlz fmt -w model.tlz                                        # 1. Canonical 2-space formatting (AST-hash safe)
tlz lint -json model.tlz                                    # 2. Static check
tlz check -json -timeout 120 -maxmem 4G --verdict model.tlz # 3. Strict Gate 1 (add -deadlock for terminating workflows)
tlz audit -json --mutate model.tlz                          # 4. Dead actions, witnesses & single-binary mutation audit
tlz explain -json model.tlz                                 # 5. Summary, Mermaid graph & witness traces
```

- **Strict packing (`--strict-pack`, implied by `--verdict`):** fails with `exit 150` if any state variable falls back to heap `rt.Val`. Keep all domains finite: bounded ranges (`0..Max`), `Table[K, V]`, `Seq[T, max: N]`, `Option[T]`, `symmetric` actor sets, and `min_check:` bounds.
- **Terminating workflows:** if the model intentionally reaches a terminal state (e.g. settled escrow, completed saga), pass `-deadlock` to `check` and `audit`; otherwise keep deadlock checking on.
- **Vacuity & weak laws (`exit 15`):** if `tlz audit --mutate` reports dead actions, unreachable `witness`es, or surviving mutants:
  - Fix unreachable guards or missing transitions in `model.tlz`.
  - If a mutant survives because `LAWS.tlz` is genuinely under-specified, **report the surviving mutant to the user** and propose a law tightening — do not silently edit `LAWS.tlz`.

## Visualization & Zero Lock-In Export

- Single-file HTML report: `tlz viz -out report.html [--mutate] model.tlz`
- Live click-to-step browser debugger: `tlz studio model.tlz`
- Export 100% TLC-compatible `.tla` + `.cfg`: `tlz --emit-tla -out dist/ model.tlz`
