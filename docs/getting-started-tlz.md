# Getting Started with `.tlz` (Typed Specs & Locked Contracts)

`.tlz` is an optional, indentation-clean, strongly typed surface language that compiles straight into `tlz`'s native packed verifier — and exports **100% standard TLC `.tla` + `.cfg`** with zero lock-in.

Its core design separates **human-owned business invariants** (`LAWS.tlz`, locked with an AST SHA-256 hash) from the **engineer- or AI-authored state machine** (`model.tlz`), then tests the real service against that locked spec with Active Model-Based Testing (`tlz mbt`).

> **Using classic `.tla` + `.cfg` directly?** See [Getting Started with TLA+](getting-started-tla.md).
> **Using a coding agent?** Install the [`tlz-spec`](../skills/tlz-spec/SKILL.md) and [`tlz-mbt`](../skills/tlz-mbt/SKILL.md) skills, or run `tlz guide` and `tlz guide --patterns`.

---

## 1. Learn Exact `.tlz` Syntax in One Call

Before writing or letting an agent write `.tlz`, pull the embedded version-locked reference directly from the binary:

```sh
tlz guide              # exact .tlz v0.1 grammar, types, operators, and actions
tlz guide --patterns   # copy-ready blueprints (Escrow, RBAC, Outbox, Saga, Split-Action MBT)
tlz guide --mbt        # Active MBT (--cmd / --http) harness protocol
```

---

## 2. Single-File Quickstart (`Counter.tlz`)

Start with one file to learn the feedback loop. `.tlz` uses **2-space indentation**, `==` / `!=` / `and` / `or` / `not`, and explicit finite types so `tlz` auto-packs states into compact structs:

```ruby
spec Counter:
  const Max = 3

  state:
    n : 0..Max = 0

  on inc:
    when n < Max
    n += 1

  on reset:
    when n > 0
    n = 0

  witness reached_max: n == Max
  law in_bounds: n >= 0 and n <= Max

  check small: Max = 3
  check large: Max = 10
```

Run format, lint, check, and audit:

```sh
tlz fmt -w Counter.tlz                      # canonical 2-space formatting
tlz lint -json Counter.tlz                  # static checks before BFS
tlz check -json Counter.tlz                 # checks first profile (`small`)
tlz check -json -profile large Counter.tlz  # select another check profile
tlz audit -json --mutate Counter.tlz        # dead actions, witnesses, and mutation score
```

---

## 3. Production Pattern: Split `LAWS.tlz` + `model.tlz`

When collaborating with a coding agent (or enforcing invariants across a team), split the specification into two files in the same directory:

1. **`LAWS.tlz` (Human-owned):** defines `observable:` state, business `law`s, reachability `witness`es, and minimum check bounds (`min_check:`). Locked with `tlz lock LAWS.tlz`.
2. **`model.tlz` (Engineer/Agent-owned):** implements the state machine with `spec ... follows ...:`. Any sibling `model.tlz` in a directory with `LAWS.tlz` **must** declare `follows` under `--require-lock` / `--verdict` (otherwise `exit 14`).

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
    when buyer >= 5
    buyer  -= 5
    escrow += 5

  on release:
    when escrow >= 5
    escrow -= 5
    seller += 5

  on refund:
    when escrow >= 5
    escrow -= 5
    buyer  += 5

  check default: InitCash = 10
```

---

## 4. The 5-Step Verification Gate

### Step 1 — Human Locks the Contract

Only a human (or CI setup) runs `tlz lock`. Notice that `tlz_lock` is intentionally **not** exposed via `tlz mcp` so coding agents cannot silently weaken laws.

```sh
tlz lock escrow/LAWS.tlz         # writes escrow/.tlz.lock (AST-hashed; formatting-safe)
tlz lock-status escrow/model.tlz # read-only verification against the locked contract
```

If anyone edits a law, deletes a witness, or adds an unapproved `constraint:`, `tlz` immediately fails with exit code `14` (`law-tampered`).

### Step 2 — Strict CI Verdict (`--verdict`)

`--verdict` runs the full Gate 1 pipeline in one command: `.tlz.lock` verification, `--strict-pack` (no heap/`rt.Val` fallback), witness reachability, zero dead actions, and compiled == interpreter state-count cross-check.

```sh
# Use -deadlock because Escrow intentionally terminates once buyer == 0 and escrow == 0
tlz check -json -deadlock --verdict escrow/model.tlz
```

A passing run prints `ALL LAWS CHECK` (and `"verdict":"ALL LAWS CHECK"` in JSON) with exit code `0`.

### Step 3 — Mutation Audit (`--mutate`)

Prove your laws are actually strong (not vacuous) with single-binary parameterized mutation testing:

```sh
tlz audit -json -deadlock --mutate escrow/model.tlz
```

Each mutant perturbs a guard or assignment and checks whether a `law` kills it (`killed`, `survived`, `eval-error`, `bound-hit`). Surviving mutants exit `15` (`audit-failed`) so you can tighten `LAWS.tlz` or drop redundant branches.

### Step 4 — Explain, Visualize, and Step Interactively

```sh
# Deterministic text/JSON summary + Mermaid action graph + witness traces
tlz explain escrow/model.tlz

# Single-file interactive HTML report (embed mutation results with --mutate)
tlz viz -out escrow-report.html escrow/model.tlz

# Live click-to-step web studio on http://localhost:7420
tlz studio escrow/model.tlz
```

### Step 5 — Export to Standard TLC (Zero Lock-In)

Need to run TLC or share with a TLA+ team? Emit standard `.tla` + `.cfg` with identical distinct/generated state counts:

```sh
tlz --emit-tla -out dist/ escrow/model.tlz
```

---

## 5. Gate 2: Active Model-Based Testing (`tlz mbt`)

Once the spec passes Gate 1, drive your **real Go / TypeScript / Rust / Python / Zig service** directly against the locked spec.

`tlz mbt` speaks newline-delimited JSON (NDJSON) over stdin/stdout (`--cmd`) or HTTP `POST` (`--http http://127.0.0.1:8080/mbt`):

| Request from `tlz mbt` | Required response from your harness |
|---|---|
| `{"op":"reset","seed":482910}` | `{"ok":true,"state":{...}}` |
| `{"op":"action","name":"fund","args":{}}` | `{"ok":true,"state":{...}}` (or `{"ok":false,"rejected":true}`) |

Minimal Python harness (`harness.py`) for `escrow/model.tlz`:

```python
#!/usr/bin/env python3
import json, sys

state = {"buyer": 10, "escrow": 0, "seller": 0}

for line in sys.stdin:
    req = json.loads(line)
    op = req["op"]
    if op == "reset":
        state = {"buyer": 10, "escrow": 0, "seller": 0}
        print(json.dumps({"ok": True, "state": state}), flush=True)
    elif op == "action":
        name = req["name"]
        if name == "fund" and state["buyer"] >= 5:
            state["buyer"] -= 5
            state["escrow"] += 5
        elif name == "release" and state["escrow"] >= 5:
            state["escrow"] -= 5
            state["seller"] += 5
        elif name == "refund" and state["escrow"] >= 5:
            state["escrow"] -= 5
            state["buyer"] += 5
        else:
            print(json.dumps({"ok": False, "rejected": True}), flush=True)
            continue
        print(json.dumps({"ok": True, "state": state}), flush=True)
```

Run Active MBT with coverage-guided exploration, causal shrinking, lock verification, and coverage gates:

```sh
tlz mbt -json \
  --cmd "python3 harness.py" \
  --runs 100 --depth 20 --seed 1 \
  --guided --shrink \
  --require-lock --require-all-actions --require-witnesses \
  escrow/model.tlz
```

- On a bug in your service, `tlz mbt` exits `20` (divergence) or `12` (law violation), prints the exact `divergence` field diff / `failedGuards`, shrinks the trace to the minimal repro, and saves `.tlz-repro/*.jsonl`.
- Replay a saved repro deterministically after fixing your code:

```sh
tlz mbt -json --cmd "python3 harness.py" --replay .tlz-repro/<file>.jsonl escrow/model.tlz
```

---

## 6. Staying on the Packed SIMD Fast Path (`--strict-pack`)

`--verdict` enables `--strict-pack` (exits `150` if any state variable falls back to heap `rt.Val`). Keep specs fast and compact by:

- Using **bounded integer ranges** (`0..Max`) instead of unbounded `Int`.
- Using **`Table[K, V]`** for sparse keyed entities (orders, locks, sessions) instead of nested maps.
- Using **`Seq[T, max: N]`** with an explicit upper bound for queues/logs.
- Declaring interchangeable actor domains as **`symmetric Buyer`** so `-reduce` collapses symmetric orbits automatically.
- Writing **`min_check:`** in `LAWS.tlz` so nobody shrinks a `check` profile to a trivial 1-actor domain.

---

## Next Steps

- **Coding agent skills:** [`skills/tlz-spec/SKILL.md`](../skills/tlz-spec/SKILL.md) and [`skills/tlz-mbt/SKILL.md`](../skills/tlz-mbt/SKILL.md)
- **Full `.tlz` language design:** [RFC-0001](rfcs/0001-tlz-language-and-dst.md)
- **Agent contract & exit codes:** [AGENTS.md](../AGENTS.md)
