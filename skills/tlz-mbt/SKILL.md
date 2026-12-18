---
name: tlz-mbt
description: Wire and run Gate 2 Active Model-Based Testing (tlz mbt) and streaming trace conformance (tlz conform) against real services (Go, TypeScript, Rust, Python, Zig) using locked .tlz or .tla specs. Use when building MBT harnesses, hunting concurrency bugs, shrinking counterexamples, or replaying .tlz-repro files.
---

# `tlz` Active Model-Based Testing & Conformance Skill

Verify real service code against a locked `.tlz` or `.tla` model via `tlz mbt` (active exploration) or `tlz conform` (passive trace validation).

## Step 0 — Read the Exact Protocol

Run once before writing a harness:

```sh
tlz guide --mbt
```

## 1. Building an Active MBT Harness

`tlz mbt` drives your system under test (SUT) over either:
- **`--cmd "<command>"`**: newline-delimited JSON (NDJSON) over stdin/stdout (flush every line!).
- **`--http "http://127.0.0.1:8080/mbt"`**: JSON `POST` requests to that endpoint with the same request/response bodies.

Protocol contract:
- `{"op":"reset","seed":482910}` → `{"ok":true,"state":{...}}`
- `{"op":"action","name":"<name>","args":{...}}` → `{"ok":true,"state":{...}}` or `{"ok":false,"rejected":true}`

**Harness engineering rules:**
- Return **only** the `observable:` fields from the real SUT (DB rows, in-memory ledger, HTTP API state) — never mirror the spec's logic inside the harness. Keep the harness under human review / `CODEOWNERS` alongside `.tlz.lock`.
- Keep `reset` fast and hermetic (truncate tables / reset in-memory state) so `--runs 200+` finishes in seconds.
- For concurrent/race-condition specs (double-spend, check-then-act), split actions into `start_*` (spawn goroutine/Promise/task paused at a barrier) and `finish_*` (release barrier and read real state) as shown in `tlz guide --patterns`.
- Model retries, duplicate webhooks, and network drops with `fault` actions so `tlz mbt` injects them systematically.

## 2. Running Gate 2 Active MBT

```sh
tlz mbt -json \
  --cmd "./harness" \
  --runs 200 --depth 40 --seed 1 \
  --guided --shrink \
  --require-lock --require-all-actions --require-witnesses \
  model.tlz
```

Read the last line of stdout (schema-2 JSON) and branch on exit code:
- **`0` (`ok`):** all runs matched the model, satisfied `LAWS`, and met coverage/witness gates.
- **`12` (`invariant`) / `13` (`action-property`):** SUT broke a `law` or `always_step` rule.
- **`14` (`law-tampered`):** `.tlz.lock` missing or tampered — stop and notify the user.
- **`15` (`audit-failed`):** coverage gate unmet (`--require-all-actions`, `--require-all-fields`, or `--require-witnesses`). Check `coverageSummary` and increase `--runs`/`--depth` or fix unreachable harness paths.
- **`20` (`non-conforming`):** SUT returned an observable state that does not match any valid model transition. Inspect `divergence` field diffs (`state-mismatch`, `app-rejected`, or `guard-violated` with `failedGuards`) and `reproFile`.
- **`98` (`incomplete`):** timeout or `-maxmem` hit.
- **`255` (`error`):** harness protocol / IO / JSON / eval error (check stderr and ensure stdout flushes every line).

## 3. Shrinking & Deterministic Replay

With `--shrink`, `tlz mbt` causally shrinks failing traces to the minimal reproducing sequence and writes `.tlz-repro/<timestamp>.jsonl`. After fixing the service bug, replay the exact failure before re-running full fuzzing:

```sh
tlz mbt -json --cmd "./harness" --replay .tlz-repro/<file>.jsonl model.tlz
```

## 4. Passive Streaming Conformance (`tlz conform`)

When you already have production/test execution logs rather than an interactive harness, stream NDJSON (`{"state":{...}}`, then `{"action":"...","state":{...}}`) directly to stdin:

```sh
./run-tests --emit-jsonl | tlz conform -json -trace - --require-all-actions model.tlz
```

`tlz conform` checks transitions in $O(1)$ per step, checks `always_step` laws, and fails fast on the first mismatch (`exit 20`) or invariant violation (`exit 12`).
