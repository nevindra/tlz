# tlz guide — Lean .tlz v0.1 Reference & Agent Verification Loop

## 7 Core Commands (+ Utilities)
```sh
tlz check model.tlz                        # default verify (vm.zig fast path; --timeout 60 --max-mem 70%)
tlz check --static model.tlz               # pure static lint (no BFS; symmetry, literal-leak, tautologies)
tlz check --watch model.tlz                # <30ms save-loop
tlz check -json=agent model.tlz            # Schema-3 1-turn batched AX verdict
tlz check --collect-all model.tlz          # at most 1 shortest counterexample per violated law (max 16)
tlz check --mutate model.tlz               # dead actions, witnesses, mutation audit + escaped traces
tlz check --verdict model.tlz              # strict CI gate: lock + strict-pack + witnesses + cross-check
tlz check --summary-md - model.tlz         # single-pass PR Markdown summary with bounded-scope warnings
tlz check --propose-law "law ..." m.tlz    # read-only candidate law check -> verified git diff LAWS.tlz
tlz check --lock-status model.tlz          # read-only .tlz.lock verification
tlz test --cmd "./harness" --shrink m.tlz  # Gate 2 active MBT (--http, --trace FILE|-, --gen DIR)
tlz test --init-harness ts|py model.tlz    # scaffold thin one-time Adapter harness
tlz build --lang ts|py|tla model.tlz       # generate typed *.tlz.gen.ts|py or TLC .tla + .cfg
tlz lock LAWS.tlz                          # human-only: write .tlz.lock (no read-only sub-flags)
tlz studio model.tlz                       # live web debugger (--html report.html for static report)
tlz diff --check-refinement old.tlz new.tlz
tlz fmt -w model.tlz                       # canonical 2-space formatting (--check to verify)
```
Utilities: `tlz eval` (`--why-not`, `--find-path`, `--inspect-state`), `tlz guide`, `tlz mcp` (6-tool warm server), `tlz cache`, `tlz daemon`, `tlz version`.

Config (`tlz.toml`, auto-discovered; `--no-config` ignores): only `[spec] paths` and `[check] timeout / max_mem / max_states / workers` (cannot disable deadlock, witnesses, lock, or strict-pack; bound hits always exit `98`).

## Syntax Rules (Zero Ambiguity)
- Indentation: 2 spaces, every block header ends with `:` (no `{}` or `end` clutter).
- Collections (never mix):
  - Set: `{:a, :b}`, empty `{}`
  - Seq: `[1, 2, 3]`, empty `[]`
  - Map / Table: `{ :a => 1, :b => 2 }`, empty `{=>}`
  - Record: `{ id: 1, status: :paid }`
  - Tuple: `(a, b)`
- Expressions:
  - Conditional expression: `if cond then a else b` (no colons!)
  - Filter keyword: always `where` (`{ x for x in S where P }`, `sum(o.qty for o in orders.values where P)`)
  - Set union: `union({a, b})` (union of a set of sets) or `union(expr for x in S where P)` (comprehension)
  - Map iteration: always explicit `.keys` or `.values` (`sum(wallet.values)`)
  - Atomic enum tags: `:working`, `:paid` (leading colon, no space)
  - Data variants: `TitleCase(field: val)` (e.g. `Prepared(rm: r)`)
  - Pure return type: `pure f(x: Int) -> Bool:` (`->` is ONLY for return types; `: Type` is for `pure`/`step` params)
  - Implication: `a implies b` (`=>` is ONLY for maps/tables; `match` arms use `case Pat:`)
  - Floor integer division: `//`
  - Quantifiers: `all x in S: P`, `any x in S: P`, `no x in S: P`
  - Record spread: `{ ...r, field: new_val }`
  - `Option[T]` values: `None` (NOT `:none`) and `Some(val)`; pattern match with `case Some(x):` / `case None:`
  - `Seq` is **1-indexed** (`q[1]..q[q.len]`, matching TLA+): `.len`, `.push(x)`, `.pop_front()`, `.pop_back()`, `.slice(lo, hi)` (both `let x = q.pop_front()` and standalone `q.pop_front()` / `q.pop_back()` are supported)
- Actions (`on` / `fault`):
  - Parameterized actions bind from domains with `in`, NOT `: Type`: `on add(i in Id, k in Kind):` (also `i, j in Id`).
  - Named guard errors for Gate 2 MBT: `require <cond> else :err_code` (lowers identically to `when` in BFS/TLA+; MBT checks rejected codes via set-membership by default, or top-to-bottom under `--strict-error-order`).
  - Statements execute sequentially inside a branch (swap with `a, b = b, a`).
  - Branching (`if`/`match`/`either`) must be in tail position (no trailing statements after a branch).
  - Unmodified state variables are automatically `UNCHANGED` per leaf path.
  - Every leaf path must assign a variable, write `noop` (stuttering), or write `reject` (disabled).
  - `when` / `require` guards may interleave with `let`, never after a state mutation.
  - `with tbl[k] as alias:` gives a scoped mutable alias to `tbl[k]` (no stale snapshots).
  - `for k, v in tbl where cond:` updates `tbl[k]` key-independently.
  - `step helper(x: T):` reusable private mutation helper (no `when` guards inside).
  - `pick x in S [where cond]` internal non-deterministic choice (hidden from trace args).
- Fairness (top-level inside `spec`):
  - `fair weak act1, act2` — existential action fairness
  - `fair weak all id in OrderId: expire(id)` — per-instance fairness
- Temporal & Past-Time Laws (`law` blocks & `LAWS.tlz`):
  - Past-time monitors (auto-packed booleans or per-entity maps inside quantifiers, TLC-compatible `tlz build --lang tla`, live in `tlz test`): `once(P)`, `historically(P)`, `since(P, Q)`, `prev(P)`
  - Branching-time recoverability (`AG EF P`, O(|V|+|E|), 0 extra state bytes): `always recoverable(P)`
  - Step-bounded deadlines (counts non-stuttering steps, O(k|E|), live in `tlz test`): `within(k): P ~> Q` and `within(k): eventually Q`
  - Valid terminal states (keeps deadlock detection ON for unexpected stuck states): `terminal: <predicate>` (declare in `LAWS.tlz` or standalone `spec`)

## Explicit Finite Types (Packed Fast Path)
State/observable variables MUST have explicit finite bounds (use constants bound by `check` profiles):
- `Bool`, `lo..hi` (e.g. `0..MaxCash`), `:a | :b`, `symmetric Ident`
- Guard minimum model sizes on `symmetric` sets or constants with `min_check:` (lowers to `ASSUME`):
  - `min_check: Id.len >= 3` (or multi-line `min_check:` block)
- `{ k1: T1, k2: T2 }`, `Tag(k: T) | :empty`, `Option[T]` (`Some(val)` / `None`)
- `Set[T]` (`BitSet` <= 64 / `WideBitSet` <= 512)
- `Map[K, V]` (inline `DomFn`)
- `Table[K, V]` (sparse partial map; `k in tbl`, `tbl.delete(k)`, `tbl.keys`, `tbl.values`, reset `tbl = {=>}`; symmetry-safe packed variant `DomFn`)
- `Seq[T, max: N]` (inline packed `BoundedSeq`, 1-indexed `q[1]..q[q.len]`)

## Minimal Example
```ruby
spec Counter:
  const Max = 5
  state:
    x : 0..Max = 0
  on inc:
    require x < Max else :at_max
    x += 1
  on reset:
    require x > 0 else :already_zero
    x = 0
  witness reaches_max: x == Max
  law in_bounds: x >= 0 and x <= Max
  check small: Max = 5
```

## Split Contract Pattern (`LAWS.tlz` + `model.tlz`)
- `laws MyLaws:` declares `const`, `symmetric`, `type`, `observable:`, `law`, `witness`, and `min_check:`.
- `spec MyModel follows MyLaws:` declares `internal:`, `state:`, `fair`, `on`, `fault`, `step`, and `check`.
- `tlz lock LAWS.tlz` writes `.tlz.lock` (human-only); any sibling `spec` next to `LAWS.tlz` MUST declare `follows <LawsName>`, and `constraint:` in `model.tlz` is rejected whenever `.tlz.lock` is present (exit `14`).
- Use `tlz check -json=agent model.tlz` (Schema 3) for 1-turn agent verdicts, or `tlz check --verdict model.tlz` for strict CI gating.
- Use `tlz guide --patterns` for Escrow, RBAC, Outbox, Saga, and split-action MBT blueprints.
