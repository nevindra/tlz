# Getting Started with `.tlz` (Typed Specs, Locked Contracts & Framework Gate 2)

`.tlz` is an optional, indentation-clean, strongly typed surface language that compiles straight into `tlz`'s native packed bytecode VM & SIMD verifier — and exports **100% standard TLC `.tla` + `.cfg`** (`tlz build --lang tla`) with zero lock-in.

Its core design separates **human-owned business invariants** (`LAWS.tlz`, locked with an AST SHA-256 hash) from the **engineer- or AI-authored state machine** (`model.tlz`), then tests your real service against that locked spec with drift-proof generated adapters (`tlz build`) and Active Model-Based Testing (`tlz test`).

> **Using classic `.tla` + `.cfg` directly?** See [Getting Started with TLA+](getting-started-tla.md).
> **Using a coding agent?** Install the [`tlz-spec`](../skills/tlz-spec/SKILL.md) and [`tlz-mbt`](../skills/tlz-mbt/SKILL.md) skills, or run `tlz guide` and `tlz guide --patterns`.

---

## 1. Learn Exact `.tlz` Syntax in One Call

Before writing or letting an agent write `.tlz`, pull the embedded version-locked reference directly from the binary:

```sh
tlz guide              # exact .tlz v0.1 grammar, types, operators, and actions
tlz guide --patterns   # copy-ready blueprints (Escrow, RBAC, Outbox, Saga, Split-Action MBT)
tlz guide --mbt        # Active MBT (`tlz test`) & generated Adapter workflow
```

---

## 2. Single-File Quickstart (`Counter.tlz`)

Start with one file to learn the feedback loop. `.tlz` uses **2-space indentation**, `==` / `!=` / `and` / `or` / `not`, and explicit finite types so `tlz` packs states into flat bytes:

```ruby
spec Counter:
  const Max = 3

  state:
    n : 0..Max = 0

  on inc:
    require n < Max else :at_max
    n += 1

  on reset:
    require n > 0 else :already_zero
    n = 0

  witness reached_max: n == Max
  law in_bounds: n >= 0 and n <= Max

  check small: Max = 3
  check large: Max = 10
```

Run format, static lint, fast check, watch loop, and mutation audit:

```sh
tlz fmt -w Counter.tlz                           # canonical 2-space formatting
tlz check --static -json Counter.tlz             # pure static lint (no BFS)
tlz check -json=agent Counter.tlz                # Schema-3 1-turn batched verdict (defaults: --timeout 60 --max-mem 70%)
tlz check -profile large Counter.tlz             # select another check profile
tlz check --watch Counter.tlz                    # <30ms save-loop
tlz check -json=agent --mutate Counter.tlz       # include surviving-only mutants with minimal escaped traces
```

---

## 3. Production Pattern: Split `LAWS.tlz` + `model.tlz`

When collaborating with a coding agent (or enforcing invariants across a team), split the specification into two files in the same directory:

1. **`LAWS.tlz` (Human-owned):** defines `observable:` state, business `law`s, reachability `witness`es, valid `terminal:` states, and minimum check bounds (`min_check:`). Locked with `tlz lock LAWS.tlz`.
2. **`model.tlz` (Engineer/Agent-owned):** implements the state machine with `spec ... follows ...:`. Any sibling `model.tlz` in a directory with `LAWS.tlz` **must** declare `follows` under `--require-lock` / `--verdict` (otherwise `exit 14`), and may not add unapproved `constraint:` or `terminal:` clauses.

Create a directory `escrow/` with both files:

### `escrow/LAWS.tlz`

```ruby
laws EscrowLaws:
  const InitCash = 10

  observable:
    buyer  : 0..InitCash
    escrow : 0..InitCash
    seller : 0..InitCash

  min_check: InitCash >= 5

  terminal: buyer < 5 and escrow < 5

  law conservation:
    buyer + escrow + seller == InitCash

  law no_overdraft:
    buyer >= 0 and escrow >= 0 and seller >= 0

  witness paid_out:
    seller > 0

  witness refunded:
    buyer == InitCash and escrow == 0 and seller == 0
```

### `escrow/model.tlz`

```ruby
spec Escrow follows EscrowLaws:
  state:
    buyer  : 0..InitCash = InitCash
    escrow : 0..InitCash = 0
    seller : 0..InitCash = 0

  on fund:
    require buyer >= 5 else :insufficient_funds
    buyer  -= 5
    escrow += 5

  on release:
    require escrow >= 5 else :nothing_in_escrow
    escrow -= 5
    seller += 5

  on refund:
    require escrow >= 5 else :nothing_in_escrow
    escrow -= 5
    buyer  += 5

  check default: InitCash = 10
```

> **Why `terminal:` instead of `--no-deadlock`?** Declaring `terminal: buyer < 5 and escrow < 5` in `LAWS.tlz` lets valid settled states stop while **keeping deadlock detection ON** for any unexpected stuck state!

---

## 4. The Verification Gate & Human PR Review

### Step 1 — Human Locks the Contract

Only a human (or CI setup) runs `tlz lock`. Notice that `tlz lock` is 100% mutating/human-only and strictly omitted from `tlz mcp` (so agent permission hooks stay a single `deny "tlz lock *"` rule).

```sh
tlz lock escrow/LAWS.tlz                  # writes escrow/.tlz.lock (AST-hashed; formatting-safe)
tlz check --lock-status escrow/model.tlz  # read-only verification against the locked contract
```

If anyone edits a law, deletes a witness, or adds an unapproved `constraint:` or `terminal:` in `model.tlz`, `tlz` fails immediately with exit code `14` (`law-tampered`).

### Step 2 — Strict CI Gate + Single-Pass PR Review (`--verdict` + `--summary-md`)

Run the full Gate 1 pipeline and emit a 2-minute PR-ready Markdown review (including an explicit **bounded-scope warning banner**, locked laws table, witnesses, action coverage, and Mermaid graph) in **one BFS pass**:

```sh
tlz check --verdict --summary-md pr-review.md escrow/model.tlz
```

A passing run prints `ALL LAWS CHECK` with exit code `0`.

### Step 3 — Mutation Audit & Hypothetical Law Proposals (`--mutate` & `--propose-law`)

Prove your laws are actually strong (not vacuous) with single-binary mutation testing — every surviving mutant includes a **minimal escaped trace** showing the extra behavior it allowed that `LAWS.tlz` missed:

```sh
tlz check -json=agent --mutate escrow/model.tlz
```

When a mutant survives because `LAWS.tlz` is under-specified, agents or engineers can test a candidate law **read-only in memory** without touching `LAWS.tlz` or `.tlz.lock`, producing a verified unified **`git diff LAWS.tlz`** for human approval:

```sh
tlz check --propose-law "law seller_bounded: seller <= InitCash" escrow/model.tlz
```

### Step 4 — Visual Debugger, Reports & Zero Lock-In TLC Export

```sh
# Live click-to-step web studio on http://localhost:7420
tlz studio escrow/model.tlz

# Single-file interactive HTML report
tlz studio --html escrow-report.html escrow/model.tlz

# Export 100% TLC-compatible .tla + .cfg with identical state counts
tlz build --lang tla -out dist/ escrow/model.tlz
```

---

## 5. Gate 2: Drift-Proof Framework Testing (`tlz build` + `tlz test`)

Once the spec passes Gate 1, verify your **real TypeScript, Python, Go, or Rust service** against the locked spec with zero silent harness drift:

### Step 1 — Generate Overwriteable Adapter & Pure-State Law Validators (`tlz build`)

```sh
tlz build --lang py -out escrow.tlz.gen.py escrow/model.tlz   # or --lang ts
tlz test --init-harness py -out escrow.harness.py escrow/model.tlz
```

- `escrow.tlz.gen.py` (or `.ts`) is overwriteable on every spec change and contains:
  - Strongly typed `State` / `ObservableState`, `ActionArgs`, and `:err_code` `ErrorCode` union.
  - Typed `Adapter` interface + built-in NDJSON stdio runner loop (`run_mbt_harness` / `runMbtHarness`).
  - `IdBijection` (maps real DB UUIDs ↔ finite model IDs `1..N`) and `SplitBarrier` (for concurrent `start_*`/`finish_*` race testing!).
  - Pure-state `assert_state_laws(state)` (explicitly listing any `SKIPPED_TEMPORAL_LAWS` verified by `tlz test`).
- `escrow.harness.py` (or `.ts`) is your thin one-time file implementing `Adapter` (driving FastAPI `TestClient`, Hono `app.request()`, etc. in-process). Whenever `model.tlz` changes, re-running `tlz build` triggers immediate TS/mypy type errors on any out-of-sync handler.

### Step 2 — Run Active MBT, Error-Code Probing & Export Native Regression Tests

```sh
tlz test -json \
  --cmd "python3 escrow.harness.py" \
  --runs 100 --depth 20 --seed 1 \
  --guided --shrink \
  --probe-disabled 2 \
  --export-repro pytest \
  --require-lock --require-all-actions --require-witnesses \
  escrow/model.tlz
```

- **Error-code validation:** actions with `require <cond> else :err_code` are probed automatically (`--probe-disabled`). Rejected responses (`{"ok":false,"rejected":true,"error":"insufficient_funds"}`) are checked by set-membership against all currently failing `require` guards (pass `--strict-error-order` for top-to-bottom order); mismatches fail with `error-code-mismatch` (`exit 20`).
- **Native repro export:** on any failure, `tlz test` shrinks the counterexample, writes `.tlz-repro/<law>_<seed>.jsonl`, AND exports a ready-to-run regression test (`--export-repro vitest|pytest|go`) directly beside it.
- **Deterministic replay:**

```sh
tlz test -json --cmd "python3 escrow.harness.py" --replay .tlz-repro/<file>.jsonl escrow/model.tlz
```

---

## 6. Project Config (`tlz.toml`) & Staying on the Packed Fast Path (`--strict-pack`)

Drop an optional `tlz.toml` at your repo root so bare `tlz` auto-discovers specs and defaults:

```toml
[spec]
paths = ["specs/"]

[check]
timeout = 60
max_mem = "70%"
max_states = 5_000_000
workers = "auto"
```

> `tlz.toml` intentionally has **no keys** to disable deadlock, witnesses, lock checks, or `--strict-pack`; unknown keys fail fast with `exit 150`.

Keep specs fast and compact under `--strict-pack` (implied by `--verdict`) by:

- Using **bounded integer ranges** (`0..Max`) instead of unbounded `Int`.
- Using **`Table[K, V]`** for sparse keyed entities (orders, locks, sessions).
- Using **`Seq[T, max: N]`** with an explicit upper bound for queues/logs.
- Declaring interchangeable actor domains as **`symmetric Buyer`** (detected automatically by `tlz check --static`!).
- Writing **`min_check:`** in `LAWS.tlz` so nobody shrinks a `check` profile to a trivial 1-actor domain.

---

## Next Steps

- **Coding agent skills:** [`skills/tlz-spec/SKILL.md`](../skills/tlz-spec/SKILL.md) and [`skills/tlz-mbt/SKILL.md`](../skills/tlz-mbt/SKILL.md)
- **RFCs:** [RFC-0001](rfcs/0001-tlz-language-and-dst.md) and [RFC-0002](rfcs/0002-tlz-app-adoption-and-ax.md)
- **Agent contract & exit codes:** [AGENTS.md](../AGENTS.md)
