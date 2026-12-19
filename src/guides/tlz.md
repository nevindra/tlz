# tlz guide — Lean .tlz v0.1 Reference & Agent Verification Loop

## Quick Loop (AI drafts, Human reviews & locks, tlz enforces)
```sh
tlz lint model.tlz                         # static parse, finite-bound, resolution & unused/shadow check
tlz explain LAWS.tlz                       # deterministic summary + Mermaid graph + witness traces
tlz audit --mutate model.tlz               # dead-action, witness reachability, & single-binary mutation score
tlz lock LAWS.tlz                          # human-only: write .tlz.lock (canonical AST SHA-256)
tlz check --verdict model.tlz              # strict CI gate: lock + strict-pack + witnesses + dead-actions + cross-check
tlz --emit-tla -out dist/ model.tlz        # export 100% TLC-compatible .tla + .cfg
tlz fmt model.tlz                          # canonical 2-space formatting
```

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
  - Statements execute sequentially inside a branch (swap with `a, b = b, a`).
  - Branching (`if`/`match`/`either`) must be in tail position (no trailing statements after a branch).
  - Unmodified state variables are automatically `UNCHANGED` per leaf path.
  - Every leaf path must assign a variable, write `noop` (stuttering), or write `reject` (disabled).
  - `when` guards may interleave with `let`, never after a state mutation.
  - `with tbl[k] as alias:` gives a scoped mutable alias to `tbl[k]` (no stale snapshots).
  - `for k, v in tbl where cond:` updates `tbl[k]` key-independently.
  - `step helper(x: T):` reusable private mutation helper (no `when` guards inside).
  - `pick x in S [where cond]` internal non-deterministic choice (hidden from trace args).
- Fairness (top-level inside `spec`):
  - `fair weak act1, act2` — existential action fairness
  - `fair weak all id in OrderId: expire(id)` — per-instance fairness
- Temporal & Past-Time Laws (`law` blocks & `LAWS.tlz`):
  - Past-time monitors (auto-packed booleans or per-entity maps inside quantifiers, TLC-compatible `--emit-tla`, live in `conform`/`mbt`): `once(P)`, `historically(P)`, `since(P, Q)`, `prev(P)`
  - Branching-time recoverability (`AG EF P`, $O(|V|+|E|)$, 0 extra state bytes): `always recoverable(P)`
  - Step-bounded deadlines (counts non-stuttering steps, $O(k|E|)$, live in `conform`/`mbt`): `within(k): P ~> Q` and `within(k): eventually Q`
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
    when x < Max
    x += 1
  on reset:
    when x > 0
    x = 0
  witness reaches_max: x == Max
  law in_bounds: x >= 0 and x <= Max
  check small: Max = 5
```

## Split Contract Pattern (`LAWS.tlz` + `model.tlz`)
- `laws MyLaws:` declares `const`, `symmetric`, `type`, `observable:`, `law`, `witness`, and `min_check:`.
- `spec MyModel follows MyLaws:` declares `internal:`, `state:`, `fair`, `on`, `fault`, `step`, and `check`.
- `tlz lock LAWS.tlz` writes `.tlz.lock`; any sibling `spec` next to `LAWS.tlz` MUST declare `follows <LawsName>`, and `constraint:` in `model.tlz` is rejected whenever `.tlz.lock` is present (exit `14`).
- Run `tlz check --verdict model.tlz` for the full CI verdict (`ALL LAWS CHECK` / `SOME LAWS FAIL`).
- Run `tlz guide --patterns` for copy-ready Escrow, RBAC, Outbox, Saga, and split-action MBT blueprints.
- Use `-json` on any command for schema-2 JSON on the last line of stdout.
