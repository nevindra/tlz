---
name: tlz-mbt
description: Wire and run Gate 2 typed adapters (tlz build), Active Model-Based Testing (tlz test --cmd/--http), coverage trace generation (tlz test --gen), and streaming trace conformance (tlz test --trace -) against real services (Go, TypeScript, Rust, Python, Zig) using locked .tlz or .tla specs. Use when building MBT harnesses, checking require :err_code errors, hunting concurrency bugs, shrinking counterexamples, exporting vitest/pytest/go repros, or replaying .tlz-repro files.
---

# `tlz` Active Model-Based Testing & Conformance Skill

Verify real service code against a locked `.tlz` or `.tla` model via `tlz test` (active MBT, passive trace conformance, or trace generation) and `tlz build` (typed adapter codegen).

## Step 0 — Read the Exact Protocol

Run once before writing a harness:

```sh
tlz guide --mbt
```

## 1. Scaffold a Drift-Proof Typed Adapter & Harness (`.tlz`)

For TypeScript or Python services, generate overwriteable contract types, `:err_code` unions, `assertStateLaws(state)`, and a typed `Adapter` runner, then scaffold a one-time thin harness:

```sh
tlz build --lang ts|py model.tlz             # emits *.tlz.gen.ts|py (overwrite on spec change)
tlz test --init-harness ts|py model.tlz      # scaffolds one-time *.harness.ts|py implementing Adapter
```

## 2. Building an Active MBT Harness

`tlz test` drives your system under test (SUT) over either:
- **`--cmd "<command>"`**: newline-delimited JSON (NDJSON) over stdin/stdout (flush every line!).
- **`--http "http://127.0.0.1:8080/mbt"`**: JSON `POST` requests to that endpoint with the same request/response bodies.

Protocol contract:
- `{"op":"reset","seed":482910}` → `{"ok":true,"state":{...}}`
- `{"op":"action","name":"<name>","args":{...}}` → `{"ok":true,"state":{...}}` or `{"ok":false,"rejected":true,"error":"<err_code>"}`

**Harness engineering rules:**
- Return **only** the `observable:` fields from the real SUT (DB rows, in-memory ledger, HTTP API state) — never mirror the spec's logic inside the harness. Keep the harness under human review / `CODEOWNERS` alongside `.tlz.lock`.
- Return the exact `:err_code` string for actions guarded by `require <cond> else :err_code`. By default `tlz test` checks **set-membership** against all currently-failing `require`s; pass `--strict-error-order` to enforce top-to-bottom order.
- Keep `reset` fast and hermetic (truncate tables / reset in-memory state) so `--runs 200+` finishes in seconds.
- For concurrent/race-condition specs (double-spend, check-then-act), split actions into `start_*` (spawn goroutine/Promise/task paused at a barrier) and `finish_*` (release barrier and read real state) as shown in `tlz guide --patterns`.
- Model retries, duplicate webhooks, and network drops with `fault` actions so `tlz test` injects them systematically.

## 3. Running Gate 2 Active MBT

```sh
tlz test -json \
  --cmd "./harness" \
  --runs 200 --depth 40 --seed 1 \
  --guided --shrink \
  --probe-disabled 2 --export-repro pytest \
  --require-lock --require-all-actions --require-witnesses \
  model.tlz
```

Defaults: `--timeout 60 --max-mem 70%`. Pass `--no-probe-disabled` to skip disabled-action probing.

Read the last line of stdout (Schema-2 JSON) and branch on exit code:
- **`0` (`ok`):** all runs matched the model, satisfied `LAWS`, and met coverage/witness gates.
- **`12` (`invariant`) / `13` (`action-property`):** SUT broke a `law`, `always_step`, or `within(k)` rule.
- **`14` (`law-tampered`):** `.tlz.lock` missing or tampered — stop and notify the user.
- **`15` (`audit-failed`):** coverage gate unmet (`--require-all-actions`, `--require-all-fields`, or `--require-witnesses`). Check `coverageSummary` and increase `--runs`/`--depth` or fix unreachable harness paths.
- **`20` (`non-conforming`):** SUT returned an observable state or rejected error code that does not match any valid model transition (`state-mismatch`, `app-rejected`, `guard-violated` with `failedGuards`, or `error-code-mismatch`). Inspect `divergence` and `reproFile`.
- **`98` (`incomplete`):** timeout or `--max-mem` hit.
- **`255` (`error`):** harness protocol / IO / JSON / eval error (check stderr and ensure stdout flushes every line).

## 4. Shrinking, Native Repro Export & Deterministic Replay

With `--shrink`, `tlz test` causally shrinks failing traces to the minimal reproducing sequence and writes `.tlz-repro/<timestamp>.jsonl`. Add `--export-repro vitest|pytest|go` to also emit a runnable regression test. After fixing the service bug, replay the exact failure before re-running full fuzzing:

```sh
tlz test -json --cmd "./harness" --replay .tlz-repro/<file>.jsonl model.tlz
```

## 5. Passive Streaming Conformance & Offline Trace Generation

Stream production/test NDJSON logs (`{"state":{...}}`, then `{"action":"...","state":{...}}`) directly to stdin:

```sh
./run-tests --emit-jsonl | tlz test -json --trace - --require-all-actions model.tlz
```

`tlz test --trace -` checks transitions in $O(1)$ per step, checks `always_step` laws, and fails fast on the first mismatch (`exit 20`) or invariant violation (`exit 12`).

To export a minimal suite of action- or branch-coverage traces (`jsonl` or `itf`) for existing test suites:

```sh
tlz test -json --gen traces/ --coverage-target actions --maxtraces 20 --max-depth 30 Spec.tla
```

In MCP (`tlz mcp`), use the unified `tlz_test` tool with `mode: "mbt" | "trace" | "gen"`.

<sub>Compatibility note: deprecated aliases `mbt`, `conform`, and `testgen` still work with a stderr warning, but prefer `tlz test`.</sub>
