# tlz guide --mbt — Conformance & Active MBT Protocol

## Active Model-Based Testing (`tlz mbt`)
Drive any real service (Go, TypeScript, Rust, Python, Zig, …) via an NDJSON subprocess (`--cmd`) or HTTP endpoint (`--http`):
```sh
tlz mbt --cmd "./harness" --guided --runs 100 --depth 50 --shrink --require-lock --require-all-actions --require-witnesses model.tlz
tlz mbt --http http://127.0.0.1:8080/mbt --runs 50 --shrink model.tlz
tlz mbt --cmd "./harness" --replay .tlz-repro/no_over_refund_1.jsonl model.tlz
```
On every step, `tlz mbt` performs a **live dual-check**:
1. Evaluates all `law`s (state invariants, past-time monitors `once`/`historically`/`since`/`prev`, `always_step` transition laws, and `within(k)` step-bounded deadlines) directly on the app's returned `observable` state (SurfaceMap-aware for `Table[K, V]`).
2. Validates the transition `(prev, action, args) -> next` against the spec in $O(1)$ via direct parameterized action binding.

### NDJSON / HTTP Adapter Protocol (~40-line harness)
`tlz mbt` sends one JSON request (line on `stdin`, or HTTP `POST` body) and reads one JSON response:
```json
// tlz mbt -> app
{"op":"reset","seed":482910}
// app -> tlz mbt
{"ok":true,"state":{"wallet":{"b1":20,"b2":20},"orders":{}}}

// tlz mbt -> app
{"op":"action","name":"checkout","args":{"id":1,"b":"b1","m":"m1","s":"item_a","qty":1,"use_voucher":true}}
// app -> tlz mbt (accepted)
{"ok":true,"state":{"wallet":{"b1":15,"b2":20},"orders":{"1":{"buyer":"b1","merchant":"m1","sku":"item_a","qty":1,"paid":5,"refunded":0,"status":"reserved"}}}}
// app -> tlz mbt (rejected / guard failed)
{"ok":false,"rejected":true}
```
- Only `observable` state variables need to be returned (private `internal:` spec variables may be omitted).
- Keep the harness file under `CODEOWNERS` / human review alongside `.tlz.lock` so agents cannot fabricate observable states.
- Pass `--guided` to enable the coverage-guided & witness-directed scheduler (L1 `(action, state)` coverage bitmap + bounded witness prefix seeding to actively reach deep states and faults).
- Pass `--require-all-actions`, `--require-all-fields`, and/or `--require-witnesses` to enforce non-vacuous Gate 2 coverage (exits `15` / `"status":"audit-failed"` if unmet; JSON includes `coverageSummary`).
- Pass `--shrink` to run stability verification (flake detection) + causal-aware `ddmin` + numeric argument minimization.
- On exit `20` (`non-conforming`), `tlz mbt` automatically emits a structured `divergence` diagnostic (`state-mismatch` with per-variable `expected` vs `actual` diff, `app-rejected` with expected model state, or `guard-violated` with `failedGuards` file/line/expr).
- Exit codes: `0` ok · `12` invariant `law` violated · `13` `always_step` law violated · `14` lock tampered · `15` coverage gate failed · `20` non-conforming · `98` timeout / `-maxmem` · `255` harness/eval error.

## Streaming Passive Conformance (`tlz conform`)
Pipe JSON Lines observations from a real service into `tlz conform` (supports $O(1)$ direct binding when `action` + `params` are supplied, `.tlz` `Table[K, V]` SurfaceMap, and `always_step` laws):
```sh
./my-app | tlz conform -json -trace - model.tlz
```
Each line is an observation (`action` omitted on the initial state):
```json
{"state":{"balance":{"alice":50,"bob":50},"committed":[]}}
{"action":"request","params":{"id":1},"state":{"balance":{"alice":40,"bob":50},"committed":[]}}
{"action":"settle","params":{"id":1},"state":{"balance":{"alice":40,"bob":60},"committed":[1]}}
```
Options: `-hidden N` (unlogged steps), `-stutter`, `-behavior`, `-limit N`, `-noconstraints`, `-maxmem SIZE|PCT`, `--require-all-actions`, `--require-all-fields`, `--require-witnesses`.
Exit codes: `0` conforms · `12` invariant violated · `13` `always_step` violated · `15` coverage gate failed · `20` non-conforming · `21` malformed · `22` limit · `98` `-maxmem` · `255` eval error.

## Compiled Coverage-Guided Simulation (`tlz sim -guided`)
For huge or unbounded specs, run compiled native coverage-guided simulation with a bounded corpus queue:
```sh
tlz sim -guided -num 50000 -depth 200 -seed 1 Spec.tlz
```

## Offline Action-Coverage Trace Generation (`tlz testgen`)
Export a minimal suite of JSONL (`tlz conform`-compatible) or Apalache ITF traces covering all reachable actions or effect branches:
```sh
tlz testgen -json -coverage-target actions -maxtraces 20 -maxdepth 30 -out traces/ Spec.tlz
```
