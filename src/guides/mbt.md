# tlz guide --mbt — Gate 2 Codegen, Active MBT & Trace Conformance

## Drift-Proof Typed Adapter & Harness (`tlz build` + `tlz test --init-harness`)
Generate overwriteable contract types, `:err_code` unions, pure-state `assertStateLaws(state)`, and a typed `Adapter` runner loop:
```sh
tlz build --lang ts model.tlz                 # emits *.tlz.gen.ts (types, Adapter, runner, assertStateLaws)
tlz build --lang py model.tlz                 # emits *.tlz.gen.py
tlz build --lang tla -out dist/ model.tlz     # exports 100% TLC-compatible .tla + .cfg
tlz test --init-harness ts|py model.tlz       # scaffolds one-time thin *.harness.ts|py implementing Adapter
```
Temporal/step laws that cannot be evaluated on a single snapshot are listed explicitly inside the generated module and verified by `tlz test`.

## Active Model-Based Testing (`tlz test --cmd | --http`)
Drive any real service (Go, TypeScript, Rust, Python, Zig, …) via an NDJSON subprocess (`--cmd`) or HTTP endpoint (`--http`):
```sh
tlz test --cmd "./harness" --guided --runs 100 --depth 50 --shrink --require-lock --require-all-actions --require-witnesses model.tlz
tlz test --cmd "./harness" --probe-disabled 2 --export-repro pytest model.tlz
tlz test --http http://127.0.0.1:8080/mbt --runs 50 --shrink model.tlz
tlz test --cmd "./harness" --replay .tlz-repro/no_over_refund_1.jsonl model.tlz
```
On every step, `tlz test` performs a **live dual-check**:
1. Evaluates all `law`s (state invariants, past-time monitors `once`/`historically`/`since`/`prev`, `always_step` transition laws, and `within(k)` step-bounded deadlines) directly on the app's returned `observable` state (SurfaceMap-aware for `Table[K, V]`).
2. Validates the transition `(prev, action, args) -> next` against the spec in O(1) via direct parameterized action binding.
3. Validates rejected actions declared with `require <cond> else :err_code` (`error` field in response):
   - Default (set-membership): returned error code must match **any** currently-failing `require` (never a 5xx/unhandled crash).
   - `--strict-error-order`: enforce top-to-bottom `require` evaluation order.
   - `--probe-disabled N`: actively send disabled actions to verify rejection & error codes (`--no-probe-disabled` disables it).
4. With `--export-repro vitest|pytest|go`, exports any shrunk counterexample as a runnable regression test alongside `.tlz-repro/*.jsonl`.

### NDJSON / HTTP Adapter Protocol
`tlz test` sends one JSON request (line on `stdin`, or HTTP `POST` body) and reads one JSON response:
```json
// tlz test -> app
{"op":"reset","seed":482910}
// app -> tlz test
{"ok":true,"state":{"wallet":{"b1":20,"b2":20},"orders":{}}}

// tlz test -> app
{"op":"action","name":"checkout","args":{"id":1,"b":"b1","m":"m1","s":"item_a","qty":1,"use_voucher":true}}
// app -> tlz test (accepted)
{"ok":true,"state":{"wallet":{"b1":15,"b2":20},"orders":{"1":{"buyer":"b1","merchant":"m1","sku":"item_a","qty":1,"paid":5,"refunded":0,"status":"reserved"}}}}
// app -> tlz test (rejected / require failed)
{"ok":false,"rejected":true,"error":"insufficient_funds"}
```
- Only `observable` state variables need to be returned (private `internal:` spec variables may be omitted).
- Keep the harness file under `CODEOWNERS` / human review alongside `.tlz.lock` so agents cannot fabricate observable states.
- Pass `--guided` for coverage-guided & witness-directed scheduling; `--shrink` for flake detection + causal `ddmin` + numeric minimization.
- Coverage gates: `--require-all-actions`, `--require-all-fields`, `--require-witnesses` (exit `15` / `"status":"audit-failed"` if unmet).
- Exit codes: `0` ok · `12` invariant `law` violated · `13` `always_step` violated · `14` lock tampered · `15` coverage gate failed · `20` non-conforming / `error-code-mismatch` · `98` timeout / `--max-mem` · `255` harness/eval error.

## Streaming Passive Conformance (`tlz test --trace FILE|-`)
Pipe JSON Lines observations from a real service into `tlz test --trace -` (legacy alias: `tlz conform`):
```sh
./my-app | tlz test -json --trace - model.tlz
```
Each line is an observation (`action` omitted on the initial state):
```json
{"state":{"balance":{"alice":50,"bob":50},"committed":[]}}
{"action":"request","params":{"id":1},"state":{"balance":{"alice":40,"bob":50},"committed":[]}}
{"action":"settle","params":{"id":1},"state":{"balance":{"alice":40,"bob":60},"committed":[1]}}
```
Options: `--hidden N`, `--stutter`, `--behavior`, `--limit N`, `--noconstraints`, `--max-mem SIZE|PCT`, `--require-all-actions`, `--require-all-fields`, `--require-witnesses`.

## Coverage-Guided Simulation (`tlz check --sim --guided`)
For huge or unbounded specs, run coverage-guided simulation with a bounded corpus queue:
```sh
tlz check --sim --guided -depth 200 -seed 1 Spec.tlz
```

## Offline Action-Coverage Trace Generation (`tlz test --gen DIR`)
Export a minimal suite of JSONL (`tlz test --trace`-compatible) or Apalache ITF traces covering reachable actions or effect branches (legacy alias: `tlz testgen`):
```sh
tlz test -json --gen traces/ --coverage-target actions --maxtraces 20 --max-depth 30 Spec.tlz
```
