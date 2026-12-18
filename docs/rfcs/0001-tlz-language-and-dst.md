# RFC-0001: Lean `.tlz` Surface Language, Single-Binary Law Auditing & Active MBT

- **Status:** Ready for Implementation (v4 — finalized after 3 adversarial passes)
- **Target:** `v0.7.0` (Lean `.tlz` v0.1 + `tlz guide` + `lock`/`audit` + Active MBT + Shrinker + Compiled Guided Sim)
- **Related Issues:** #61 (`.tlz` surface syntax), #56 (guided simulation)

---

## 1. Motivation & Vision

`tlz` (`v0.6.0`) already delivers a zero-JVM, drop-in TLC-compatible TLA+ model checker reaching **214M states/s** with auto-packed `State` structs, 256-shard SIMD SwissTable `Visited`, share-nothing partitioned-owner BFS, sound `-reduce` (`sym`, `dead`, `por`), liveness checking, and passive conformance (`tlz conform`).

Two real problems remain—especially in AI-assisted engineering workflows:

1. **Human reviewability & explicit compiler boundaries:**
   - AI coding agents can write TLA+, but humans struggle to audit `UNCHANGED` lists, untyped string-tagged records, and split `.tla`/`.cfg` files quickly. Meanwhile, TLA+'s lack of explicit finite types forces `compile.zig` into heuristic inference and silent `t_any` fallbacks.
2. **Weak/vacuous laws & the spec-to-code gap:**
   - When AI drafts both the spec and the implementation, passing checks means nothing if the agent weakens an invariant, narrows model bounds, writes a vacuous spec, or diverges from the spec in the real Go/Rust/TS/Zig codebase.

### Core Workflow: *Simple Loop, Hard Gates*

Borrowing what works best from `bendlang/bend` (`bend guide`, pure human-reviewed `LAWS`, explicit declaration bounds) while doubling down on what `tlz` does that theorem provers cannot (zero manual proofs, 214M st/s automated counterexamples, mechanical mutation auditing, and live verification of existing Go/Rust/TS/Zig code):

```text
1. Agent learns exact syntax in 1 call:     `tlz guide`
2. Agent drafts pure LAWS.tlz + model.tlz
3. Human reviews summary & audits laws:     `tlz explain LAWS.tlz` / `tlz audit --mutate model.tlz`
4. Human locks full contract (CI-enforced): `tlz lock LAWS.tlz`  ──▶ writes .tlz.lock
5. Single default check loop (Gate 1):      `tlz check --require-lock model.tlz`
6. Live code verification (Gate 2):         `tlz mbt --cmd "./harness" --shrink model.tlz`
```

`.tla` + `.cfg` remains **100% first-class and unaffected**. `.tlz` v0.1 is a lean, strictly bounded surface language that lowers cleanly into `tlz`'s existing `ast.zig` / `compile.zig` core and exports **100% TLC-compatible `.tla` + `.cfg`** via `--emit-tla`.

### Explicit Non-Goals (Cut to Prevent Scope Creep)
- **No explicit-state `-inductive` mode:** enumerating type-inhabiting states for `Law(s) /\ Next(s,s') => Law(s')` is combinatorially impossible without an SMT solver.
- **No `tlz lsp`, `wasm32` playground, `tlz testgen`, or `tlz diff` in this RFC:** deferred to future RFCs after `.tlz` v0.1 and Active MBT prove themselves in real projects.
- **No claim of full virtual-clock kernel/scheduler DST:** Gate 2 is honestly scoped as **Active Model-Based Testing (Active MBT) & Conformance Fuzzing** (supporting synchronous actions, injected faults, and explicit `start_*`/`finish_*` split-action concurrency).

---

## 2. System Architecture & Codebase Integration

`.tlz` plugs directly into `tlz`'s existing pipeline (`src/ast.zig`, `src/prep.zig`, `src/compile.zig`, `src/rt.zig`, `src/reduce.zig`, `src/symmetry.zig`, `src/conform.zig`, `src/mcp.zig`) without inventing a second runtime or breaking interpreter/compiler parity.

```text
  ┌──────────────────┐         ┌──────────────────────────────────────┐
  │  Spec.tla + .cfg │         │  Spec.tlz / LAWS.tlz (+ .tlz.lock)   │
  └────────┬─────────┘         └──────────────────┬───────────────────┘
           │ lexer.zig + parser.zig               │ [NEW] tlz_parse.zig (indent lexer + parser)
           │ + cfg.zig                            │ [NEW] tlz_type.zig  (explicit finite bounds + RW)
           │                                      │ [NEW] tlz_lower.zig (tail-branch SSA, auto-UNCHANGED)
           ▼                                      ▼
  ┌───────────────────────────────────────────────────────────────────┐
  │  Shared Core: ast.zig + TypeHints + prep.zig + compile.zig        │
  │  (--strict-pack warns/errors on any t_any / heap fallback)        │
  └───────────────┬────────────────────────────────┬──────────────────┘
                  │                                │
                  ▼                                ▼
  ┌───────────────────────────────┐  ┌────────────────────────────────┐
  │ GATE 1: CHECK & AUDIT (v0.7)  │  │ GATE 2: ACTIVE MBT (v0.7)      │
  ├───────────────────────────────┤  ├────────────────────────────────┤
  │ • tlz check (lint + lock +    │  │ • conform.zig: direct action + │
  │   witness + 200M st/s verify) │  │   args binding (no full Next!) │
  │ • [NEW] lock.zig (full contract│ │ • [NEW] mbt.zig (NDJSON/HTTP   │
  │   AST hash + --require-lock)  │  │   driver, faults, replay)      │
  │ • [NEW] audit.zig (single-bin │  │ • [NEW] shrink.zig (causal     │
  │   parameterized --mutate +    │  │   ddmin + flake detection)     │
  │   witness + tlz explain)      │  │ • rt.zig: compiled -guided sim │
  │ • [NEW] guide.zig (@embedFile)│  │                                │
  └───────────────────────────────┘  └────────────────────────────────┘
```

### New Modules

| File | Phase | Responsibility |
|---|---:|---|
| `src/guide.zig` | `v0.7.0` | Embeds version-locked `.tla` / `.tlz` / MBT reference docs via `@embedFile` (`tlz guide`). |
| `src/tlz_parse.zig` | `v0.7.0` | Indentation-aware lexer (`INDENT`/`DEDENT` + continuation rules) and LL(1) recursive-descent parser for `.tlz`. |
| `src/tlz_type.zig` | `v0.7.0` | Static type checker enforcing explicit finite bounds at declaration boundaries, exact RW masks, and `TypeHints`. |
| `src/tlz_lower.zig` | `v0.7.0` | Lossless lowering to standard `ast.Module` + `cfg.Config` (100% TLC-compatible `--emit-tla`) and bidirectional **`SurfaceMap`** (surface var/variant ↔ lowered AST encoding for `trace`, `-trace-diff`, `eval`, `conform`, and `mbt`). |
| `src/lock.zig` | `v0.7.0` | Canonical AST SHA-256 hashing of the full verification contract (`LAWS` + `const` + `type` + `min_check`) and `--require-lock` enforcement. |
| `src/audit.zig` | `v0.7.0` | Dead-action coverage, witness reachability, **single-binary parameterized mutation testing**, and deterministic `tlz explain`. |
| `src/mbt.zig` | `v0.7.0` | Active MBT driver (NDJSON stdio / HTTP), model-guided action & fault scheduler, live dual-check via direct-bound `conform.zig`. |
| `src/shrink.zig` | `v0.7.0` | Causal-aware `ddmin` counterexample minimizer with non-determinism flake detection. |

---

## 3. Lean `.tlz` v0.1 Language Specification

### 3.1 Strict Syntax & Zero-Ambiguity Rules

1. **Indentation + `:` blocks:** Canonical 2-space indentation; every block header ends with `:`. No `{}` or `end` structural clutter.
2. **One unambiguous syntax per collection (never mixed):**
   - `Set` literal: `{:a, :b}`, empty `{}`
   - `Seq` literal: `[1, 2, 3]`, empty `[]`
   - `Map` / `Table` literal: `{ :a => 1, :b => 2 }`, empty `{=>}`
   - `Record` literal: `{ id: 1, status: :paid }`
   - `Tuple` literal: `(a, b)`
3. **Unambiguous expression forms:**
   - **No inline `if c: a else: b`:** conditional expressions use `if cond then a else b` (zero colons!). Statement branches use `if cond:\n  ...`.
   - **One filter keyword:** always `where` in both comprehensions (`{ o.qty for o in orders.values where o.status == :paid }`) and bulk loops (`for id, o in orders where ...:`).
   - **Explicit map iteration:** always `.keys` or `.values` (e.g. `sum(wallet.values)`, never implicit `sum(wallet)`).
   - **Atomic symbols vs data variants:** `:ident` (no space) is strictly an atomic enum tag (`:working`, `:paid`); data-carrying variants are `TitleCase(...)` (`VoteReq(term: t, cand: c)`).
   - **`->` reserved exclusively for pure function return types:** `pure f(x: Int) -> Bool:`. Maps always use `Map[K, V]` or `Table[K, V]`.
4. **Multi-line continuation:**
   - Inside `(...)`, `[...]`, `{...}`, newlines and indentation are ignored.
   - Outside brackets, a line starting with or following a line ending in a binary operator (`and`, `or`, `implies`, `+`, `-`, `|`, `~>`) continues the expression.

### 3.2 Explicit Finite Bounds & Honest Lowering to Existing `compile.zig`

To guarantee `compile.zig` stays on the packed SIMD fast path **and** interpreter/compiled semantics match 100% without inventing divergent runtime types:

- **Explicit finite bounds are required on every `state` / `observable` declaration.** Unbounded `Nat`/`Int` is allowed in `pure` expressions and intermediate `let` values, **not** as a raw `state` variable type (use parametric finite ranges like `0..MaxCash` whose constants are supplied by `check` profiles).
- **`--strict-pack` (new flag in `compile.zig`):** warns (or fails in CI) if any state slot falls back to boxed `t_any` / heap allocation.

| `.tlz` Type | Lowering to `ast.zig` / `compile.zig` (Zero New Runtime Types!) | Packed Representation Today |
|---|---|---|
| `Bool` | `BOOLEAN` | `bool` |
| `lo..hi` | `lo..hi` (with optional `TypeOK` invariant check) | `u8`/`i8`/`u16`/`i16`/`i32` |
| `:a \| :b \| :c` | `{"a", "b", "c"}` | 1-byte `EnumStr` (`u8`) |
| `symmetric Ident` | Model-value `CONSTANT` + `SYMMETRY` | `u8` + `O(N log N)` orbit symmetry |
| `{ k1: T1, k2: T2 }` | `[k1: T1, k2: T2]` | Fixed-mask packed Zig struct |
| `Tag(k: T) \| :empty` | Tagged record `[tag: "Tag", k: T]` / `[tag: "empty"]` | Compact variant record (`__has` mask) |
| `Set[T]` | `SUBSET T` | `BitSet` (`<= 64`) or `WideBitSet` (`<= 512`) |
| `Map[K, V]` | `[K -> V]` | Inline `DomFn` array (SIMD-accelerated) |
| `Table[K, V]` | Single function `tbl \in [K -> {[__present |-> FALSE]} \cup {[__present |-> TRUE, __val |-> v] : v \in V}]` (both arms are `.rec`, so `compile.zig`'s `variantJoin` packs into a zero-heap `__has`-masked variant inside `DomFn`; `.delete(k)` resets to `[__present |-> FALSE]`) | Inline `DomFn` of packed variant records (0 heap alloc, symmetry-safe, `--strict-pack` clean, 100% TLC-valid!) |
| `Seq[T, max: N]` | Bounded sequence (`Len(s) <= N`, element domain `T`) | Packed seq / `TypeOK` bound |

### 3.3 Action Lowering Rules (Guaranteeing Zero Blowup & 100% TLC-Compatible `--emit-tla`)

1. **Sequential mutations in straight-line blocks:** `x = x + 1` followed by `y = x` lowers to SSA `LET` bindings (`LET x_1 == x + 1 IN x' = x_1 /\ y' = x_1`). Simultaneous swaps use `a, b = b, a`.
2. **Branching in tail position (v0.1 rule):** `if`/`else`, `match`/`case`, and `either`/`or` blocks inside `on`/`fault` must be in **tail position** (no trailing statements after a branching block). This eliminates exponential continuation duplication and avoids emitting `\cdot`, keeping `--emit-tla` **100% runnable on TLC**. Shared pre-branch computations use `let` + `if c then a else b`.
3. **Per-branch auto-`UNCHANGED`:** Every state variable not assigned along a leaf branch is automatically emitted as `UNCHANGED`.
4. **Explicit `noop` vs `reject`:** Every leaf path through an action/fault must either assign at least one state variable, write `noop` (explicit enabled stuttering step), or write `reject` (disabled branch). An empty body with only `when` is a compile error; a single-arm tail `if` is allowed when state mutations precede it.
5. **Strict `for k, v in tbl where cond:`:** Allowed strictly for key-independent updates to `tbl[k]` (lowers 1-to-1 to `[k \in DOMAIN tbl |-> IF tbl[k].__present /\ cond THEN [__present |-> TRUE, __val |-> [tbl[k].__val EXCEPT ...]] ELSE tbl[k]]`). Mutating unrelated scalar accumulators inside `for` is disallowed in v0.1.
6. **`step` helpers:** Reusable mutation helpers with no internal `when` guards; inlined cleanly at call sites.
7. **`with tbl[k] as alias:`:** Scoped mutable alias lowered directly to `tbl[k].__val.field`, preventing stale-snapshot bugs.
8. **Explicit existential vs per-instance fairness:** Declared at `spec` level so `model.tlz` supplies fairness for abstract temporal `law`s defined in `LAWS.tlz`:
   - `fair weak act` / `fair strong act` — action-level existential fairness (`WF_vars(\E ... : act(...))`).
   - `fair weak all x in Dom: act(x)` — per-instance fairness (`\A x \in Dom: WF_vars(act(x))`), required when liveness must hold for *each* entity individually (e.g. every `OrderId`).
9. **Multiplicity-preserving `sum(...)` lowering (never deduplicate via image sets):** Because TLA+ sets collapse equal values (`{wallet[b] : b \in Buyer}` collapses `{30, 30}` to `{30}`), `sum(m.values)`, `sum(expr for v in tbl.values [where cond])`, `sum(expr for x in set [where cond])`, and `sum(expr for x in seq [where cond])` **always** lower to a key/index/element-indexed recursive fold over `DOMAIN m`, `{k \in DOMAIN tbl : tbl[k].__present /\ cond}`, `S`, or `1..Len(seq)`—never via a deduplicated value set.
10. **Bidirectional `SurfaceMap`:** `tlz_lower.zig` attaches a `SurfaceMap` to `Prep` mapping lowered encodings (`[__present |-> FALSE]` / `[__present |-> TRUE, __val |-> v]` in `Table[K, V]`, `[tag: ...]` variants) back to clean `.tlz` surface syntax for counterexample `trace`, `-trace-diff`, `tlz eval -state`, `tlz conform`, and `tlz mbt` JSON.

### 3.4 Pure `LAWS.tlz` vs Implementation `model.tlz` (Reference Example)

Notice how `LAWS.tlz` stays **purely behavioral** (no leaking internal fields like `ttl` or `voucher_used`, avoiding human re-approval fatigue on refactors) and every rule in Section 3.1–3.3 holds with zero violations:

```ruby
# LAWS.tlz — Pure business contract (Human-reviewed & locked via `tlz lock`)
laws MarketplaceLaws:
  symmetric Buyer
  const Merchant  = {:m1, :m2}
  const Sku       = {:item_a}
  const InitCash  = 30
  const InitStock = 2
  const MaxCash   = 60

  type OrderId = 1..3
  type Status  = :reserved | :paid | :fulfilled | :refunded | :expired
  type OrderView = {
    buyer:    Buyer,
    merchant: Merchant,
    sku:      Sku,
    qty:      1..2,
    paid:     0..MaxCash,
    refunded: 0..MaxCash,
    status:   Status
  }

  observable:
    wallet   : Map[Buyer, 0..MaxCash]
    merchant : Map[Merchant, 0..MaxCash]
    platform : 0..MaxCash
    escrow   : 0..MaxCash
    stock    : Map[Sku, 0..InitStock]
    orders   : Table[OrderId, OrderView]

  law money_conservation:
    sum(wallet.values) + sum(merchant.values) + escrow + platform == Buyer.len * InitCash

  law stock_conservation:
    all s in Sku:
      let held = sum(o.qty for o in orders.values where o.sku == s and o.status in {:reserved, :paid, :fulfilled})
      stock[s] + held == InitStock

  law no_over_refund:
    all o in orders.values: o.refunded <= o.paid

  law no_stuck_orders:
    all id in OrderId:
      (id in orders and orders[id].status == :reserved) ~> (id not in orders or orders[id].status != :reserved)

  witness can_fulfill:
    any o in orders.values: o.status == :fulfilled

  # Minimum verification floor locked inside .tlz.lock (prevents toy-bound cheating)
  min_check:
    Buyer.len >= 2 and InitStock >= 2
```

```ruby
# model.tlz — AI-editable implementation model
spec Marketplace follows MarketplaceLaws:
  const UnitPrice = 10
  const FeePct    = 10

  # Private implementation state (can be refactored without re-unlocking LAWS.tlz)
  internal:
    order_ttl    : Map[OrderId, 0..2] = { id => 0 for id in OrderId }
    voucher_used : Map[Buyer, 0..1]   = { b => 0 for b in Buyer }

  state:
    wallet   = { b => InitCash for b in Buyer }
    merchant = { m => 0 for m in Merchant }
    platform = 0
    escrow   = 0
    stock    = { s => InitStock for s in Sku }
    orders   = {=>}

  fair weak all id in OrderId: expire_order(id), payment_webhook(id)

  on checkout(id in OrderId, b in Buyer, m in Merchant, s in Sku, qty in 1..2, use_voucher in Bool):
    when id not in orders
    when stock[s] >= qty
    when not use_voucher or voucher_used[b] == 0
    let gross    = qty * UnitPrice
    let discount = if use_voucher then min(5, gross) else 0
    let payable  = gross - discount
    when wallet[b] >= payable

    stock[s]      -= qty
    wallet[b]     -= payable
    escrow        += payable
    voucher_used[b] = if use_voucher then 1 else voucher_used[b]
    order_ttl[id]  = 2
    orders[id]     = {
      buyer: b, merchant: m, sku: s, qty: qty,
      paid: payable, refunded: 0, status: :reserved
    }

  on expire_order(id in OrderId):
    when id in orders
    with orders[id] as o:
      when o.status == :reserved
      if order_ttl[id] > 0:
        order_ttl[id] -= 1
      else:
        stock[o.sku]    += o.qty
        escrow          -= o.paid
        wallet[o.buyer] += o.paid
        o.status         = :expired
        o.paid           = 0

  on payment_webhook(id in OrderId):
    when id in orders
    match orders[id].status:
      case :reserved: orders[id].status = :paid
      case :expired:  noop
      case _:         reject

  on fulfill(id in OrderId, actor in Merchant):
    when id in orders
    with orders[id] as o:
      when actor == o.merchant and o.status == :paid
      let remaining = o.paid - o.refunded
      let fee       = (remaining * FeePct) // 100
      let net       = remaining - fee
      escrow          -= remaining
      platform        += fee
      merchant[actor] += net
      o.status         = :fulfilled

  on partial_refund(id in OrderId, actor in Merchant, amt in 1..20):
    when id in orders
    with orders[id] as o:
      when actor == o.merchant and o.status == :paid
      when o.refunded + amt <= o.paid
      escrow          -= amt
      wallet[o.buyer] += amt
      o.refunded      += amt
      if o.refunded == o.paid:
        stock[o.sku] += o.qty
        o.status      = :refunded

  fault duplicate_webhook(id in OrderId):
    when id in orders and orders[id].status in {:paid, :fulfilled, :expired}
    noop

  check exhaustive: Buyer = {:b1, :b2}, InitCash = 30, MaxCash = 60, UnitPrice = 10, InitStock = 2
  check mbt:        Buyer = {:b1, :b2, :b3, :b4}, InitCash = 100000, MaxCash = 400000, UnitPrice = 15000, InitStock = 50
```

### 3.5 Grammar Summary (EBNF)

```ebnf
file         := { import_decl } ( laws_block | spec_block )
laws_block   := "laws" IDENT ":" INDENT { law_member } DEDENT
spec_block   := "spec" IDENT [ "follows" IDENT ] ":" INDENT { spec_member } DEDENT

law_member   := const_decl | sym_decl | type_decl | pure_decl
              | "observable" ":" block_fields
              | law_decl | witness_decl | min_check_decl

spec_member  := law_member
              | ("state" | "internal") ":" block_state
              | action_decl | fault_decl | step_decl | fair_decl
              | "constraint" ":" expr_or_block
              | "view" ":" expr_or_block
              | check_decl

fair_decl    := "fair" [ "weak" | "strong" ] ( IDENT { "," IDENT } | "all" param_bind_list ":" call_list )
action_decl  := ("on" | "fault") IDENT [ "(" param_bind_list ")" ] ":" stmt_block
step_decl    := "step" IDENT [ "(" typed_param_list ")" ] ":" stmt_block
pure_decl    := "pure" IDENT [ "(" typed_param_list ")" ] "->" type ":" expr_or_block
law_decl     := "law" IDENT ":" ( expr | INDENT [ "always_step" ":" ] expr DEDENT )
witness_decl := "witness" IDENT ":" expr_or_block
min_check    := "min_check" ":" expr_or_block
check_decl   := "check" IDENT ":" assign_list_or_block

# Expressions include: `if expr then expr else expr`, `{ expr for x in expr [where expr] }`,
# `sum(expr for x in expr [where expr])`, `all|any|no x in expr: expr`, `{ ...r, k: v }`
# Statements require branching (`if`/`match`/`either`) in tail position and no `when` after mutations.
```

---

## 4. Built-In Agent Onboarding (`tlz guide`) & Single-Command Loop

### 4.1 `tlz guide` (Fixing the LLM Prior Problem)
Inspired by `bend guide`, `tlz` embeds concise, version-locked reference guides directly in the binary via `@embedFile`:
- `tlz guide` — `.tlz` syntax, type table, lowering rules, and agent verification loop (~150 lines, fits cleanly in one tool call).
- `tlz guide --tla` — `.tla` best practices, `--strict-pack`, `-reduce`, and `-const`.
- `tlz guide --mbt` — Active MBT NDJSON/HTTP adapter protocol & examples.

### 4.2 Collapsed Default Loop (`tlz check`)
Instead of forcing 8 separate commands on every iteration, `tlz check Spec.tlz` runs the opinionated happy path in **one invocation** and returns **one schema-2 JSON object**:
1. Parse + static lint + type/bounds check (plus `--strict-pack` diagnostics if enabled)
2. Lock verification (automatic if `.tlz.lock` exists; mandatory if `--require-lock` is set)
3. Fast witness reachability check (optional `--no-witness` to skip)
4. Exhaustive model check (`compile.zig` + `rt.zig` 200M st/s engine)

Deeper workflows (`tlz audit --mutate`, `tlz explain`, `tlz mbt`, `tlz sim -guided`) remain dedicated subcommands.

---

## 5. Real Anti-Cheating Layer (`tlz lock` & Single-Binary `tlz audit`)

### 5.1 Hardened Contract Lock (`tlz lock` + `--require-lock`)
To eliminate lock-bypass loopholes:
- **What is hashed:** canonical AST SHA-256 digests of the **entire contract boundary** in `LAWS.tlz`: `const` defaults, `symmetric` sets, `type` definitions, `observable` fields, `law`s, `witness`es, and `min_check` bounds.
- **Anti-narrowing enforcement:** When a spec `follows` a locked `laws` file, `tlz` validates `min_check` against the active `check` profile and rejects unapproved `constraint:` additions when `--require-lock` is passed (unless the constraint itself is declared in `LAWS.tlz`).
- **CI enforcement & trust boundary:** CI pipelines pass **`--require-lock`** (`tlz check --require-lock model.tlz`). Deleting `.tlz.lock` fails immediately with `"status": "law-tampered"` (exit **`14`**). In addition, `tlz mcp` exposes only read-only `tlz_lock_status`, never `tlz_lock`. Note: `.tlz.lock` protects the spec contract; for Gate 2 (`tlz mbt`), the thin app harness file must also be protected via `CODEOWNERS`/human review so an agent cannot return fabricated `observable` states.

### 5.2 Single-Binary Parameterized Mutation Auditing (`tlz audit --mutate`)
A naive mutator that triggers `zig build-exe` per mutant would waste minutes on cache misses. Instead:
- **`compile.zig` emits ONE parameterized checker binary** containing a runtime `mutant_id: u32` parameter (`0` = baseline, `1..K` = mutants generated from `model.tlz` by dropping individual `when` guards, flipping comparison operators, or skipping individual state updates).
- `tlz audit --mutate` compiles **once**, then executes all `K` mutants across worker threads in milliseconds (bounded by per-mutant `--mutant-maxstates` / `--mutant-timeout`).
- **Safe mutant execution:** Because mutations invalidate static read/write masks, `--mutate` disables `-reduce=dead,por` (retaining sound `sym` only), and executes arithmetic/packed-int bounds checks via checked operations returning `error.EvalFailed` (`eval-error` bucket) rather than triggering Zig integer-underflow safety panics that would abort the shared mutant binary.
- **Honest outcome classification (4 distinct buckets):**
  - `killed` — a `law` failed cleanly (counts toward mutation score!)
  - `survived` — check completed with no `law` failure (**weak/missing law!** reported with file, line, and mutation)
  - `eval-error` — mutant crashed at runtime (e.g. out-of-range index; reported separately, NOT counted as a clean law kill)
  - `bound-hit` — mutant exploded state space past `--mutant-maxstates` (inconclusive; reported separately)
- Combined with **dead-action coverage** (`generated == 0`) and **witness reachability**, `tlz audit` gives a mechanical defense against vacuous specs and weak laws.

### 5.3 Deterministic Review Summary (`tlz explain`)
Generates a zero-hallucination review summary straight from the AST:
- Table of `observable` fields, `law`s, `witness`es, and `min_check` bounds.
- Mermaid state-transition graph of all `on`/`fault` transitions.
- Concrete minimal witness traces proving happy paths are reachable before the human runs `tlz lock`.

---

## 6. Gate 2 (`v0.7.0`): Active MBT (`tlz mbt`), Shrinker & Compiled Guided Sim

### 6.1 Prerequisite Fix: Direct Action+Args Binding in `src/conform.zig`
Currently, `src/conform.zig` enumerates **all successors of `Next`** in the interpreter on every step before filtering by action name. On realistic `check mbt:` bounds (`amt in 1..15000`), full `Next` enumeration grinds to a halt.
- **Fix:** Add direct parameterized action invocation in `eval.zig`/`conform.zig` that binds incoming `args` directly to the action's parameter list and evaluates only that action's body—reducing per-step cost from $O(|\text{Next}|)$ to $O(1)$.

### 6.2 Active MBT Protocol (`tlz mbt`)
Drives a real Go, Rust, TypeScript, Zig, or Python service through a thin NDJSON `stdin`/`stdout` (or `--http`) test harness:

```json
// tlz mbt -> app
{"op":"reset","seed":482910}
// app -> tlz mbt
{"ok":true,"state":{"wallet":{"b1":30,"b2":30},"merchant":{"m1":0,"m2":0},"platform":0,"escrow":0,"stock":{"item_a":2},"orders":{}}}

// tlz mbt -> app
{"op":"action","name":"checkout","args":{"id":1,"b":"b1","m":"m1","s":"item_a","qty":1,"use_voucher":true}}
// app -> tlz mbt
{"ok":true,"state":{...}}
```

- **Live Dual-Check:** Every step evaluates all `law`s directly on the app's returned `observable` state AND validates the transition against `model.tlz` via direct-bound `conform.zig`.
- **Modeling Concurrency Honestly:** Overlapping requests can be tested by modeling split `start_checkout` / `finish_checkout` actions in the spec and letting the harness run in-flight requests concurrently or via controlled barriers, without overpromising kernel-level virtual-clock DST.
- **Seeded Replay:** Any failure saves `.tlz-repro/<law>_<seed>.jsonl` and prints the exact replay command.

### 6.3 Causal-Aware Trace Shrinker (`src/shrink.zig`)
Rather than blind chunk-deletion `ddmin` (which breaks stateful traces whenever an entity-creating step is dropped):
1. Replays candidate shortened traces from `reset(seed)`, **skipping steps whose preconditions are no longer satisfied** (or pruning by entity-ID dependency slices).
2. Verifies replay stability first (re-runs the failing trace once before shrinking); if the app itself is non-deterministic/flaky, reports `"flaky": true` instead of emitting a bogus shrunk trace.
3. Minimizes both step count and numeric argument magnitudes, exporting JSON, `-trace-diff`, and Mermaid output.

### 6.4 Compiled Coverage-Guided Simulation (`rt.zig`)
Moves `-guided` simulation directly into the **compiled native runtime (`src/rt.zig`)** (not interpreter-only `src/sim.zig`) to preserve 50–100× throughput:
- Tracks a compact coverage bitmap over `(action_id, branch_id, quantized_state_bucket)` where quantized buckets capture structural transitions (empty/non-empty sets, zero/boundary ints, enum/status tuples).
- Maintains a bounded corpus queue with energy scheduling so large/unbounded specs reach deep bug states fast.

---

## 7. CLI, Exit Codes & MCP Surface

```sh
tlz guide [--tla|--mbt]                                 # embedded reference for humans & agents
tlz check [-profile NAME] [--require-lock] [--strict-pack] Spec.tlz
tlz lock LAWS.tlz                                       # create/update .tlz.lock (human-only)
tlz audit [--mutate] [--mutant-maxstates N] Spec.tlz    # dead-action, witness, & single-bin mutation
tlz explain Spec.tlz                                    # deterministic summary + Mermaid + witness traces
tlz --emit-tla -out dist/ Spec.tlz                      # export 100% TLC-compatible .tla + .cfg
tlz fmt Spec.tlz                                        # canonical 2-space formatter
tlz mbt --cmd "./harness" [--runs N] [--shrink] Spec.tlz# active MBT against real code
tlz sim -guided -num 50000 Spec.tlz                     # compiled coverage-guided simulation
```

### Exit Codes (Schema 2 JSON)

| Exit | JSON `status` | Meaning |
|---:|---|---|
| `0` | `ok` | All checks / audits / MBT runs passed |
| `11` | `deadlock` | Deadlock detected |
| `12` | `invariant` | Safety `law` or `INVARIANT` violated |
| `13` | `liveness` / `action-property` | Temporal `law` or `always_step` violated |
| `14` | `law-tampered` | Missing (`--require-lock`) or mismatched `.tlz.lock`, or `min_check` / forbidden `constraint` violation |
| `15` | `audit-failed` | Dead action, unreachable witness, or surviving mutants below threshold |
| `20` | `non-conforming` | Real app transition diverged from model during `conform` or `mbt` |
| `98` | `incomplete` | Hit `-timeout` / `-maxstates` / `-maxdepth` bound |
| `150`/`151` | `setup-error` | Parse, type, `--strict-pack`, or config error |

### MCP Tools (`src/mcp.zig`)
- Added: `tlz_guide`, `tlz_audit`, `tlz_explain`, `tlz_lock_status`, and `tlz_mbt`.
- Explicitly omitted: `tlz_lock` (human/CI-only).

---

## 8. Phased Delivery Plan

### Phase 1 (`v0.7.0`) — `tlz guide`, Lean `.tlz` v0.1, `--strict-pack`, `lock` & Single-Binary `audit`
- [x] `src/guide.zig`: `tlz guide` (`@embedFile` docs for `.tlz`, `.tla`, and JSON loop) + MCP `tlz_guide`.
- [x] `--strict-pack` diagnostics in `src/compile.zig`.
- [x] `src/tlz_parse.zig`: 2-space indentation lexer + LL(1) `.tlz` v0.1 parser with precise file/line/col errors.
- [x] `src/tlz_type.zig`: explicit finite-bound type checker, exact RW masks, and `TypeHints`.
- [x] `src/tlz_lower.zig`: tail-branch SSA lowering to `ast.Module` + `cfg.Config` (`Table` -> packed `[__present |-> FALSE] | [__present |-> TRUE, __val |-> v]` `DomFn`, key-indexed multiplicity-preserving `sum(...)`, bidirectional `SurfaceMap`, per-branch auto-`UNCHANGED`, existential & per-instance `fair`, `check` profiles) + 100% TLC-compatible `--emit-tla` + `tlz fmt`.
- [x] `src/lock.zig`: full-contract `.tlz.lock` + `--require-lock` (exit `14`).
- [x] `src/audit.zig`: dead-action coverage, witness reachability, **single-binary parameterized `--mutate`** with 4-way outcome classification, and deterministic `tlz explain`.
- [x] Integrate single-command `tlz check` loop (lint → lock → witness → verify) + end-to-end test suite (Escrow, Raft, Marketplace, SaaS Billing, RBAC, JobQueue) verifying `.tlz` == `--emit-tla` state counts identically.

### Phase 2 (`v0.7.0`) — Active MBT (`tlz mbt`), Causal Shrinker & Compiled Guided Sim
- [x] Direct parameterized action+args binding in `src/eval.zig` & `src/conform.zig` ($O(1)$ per step, eliminating full `Next` enumeration) + `SurfaceMap` `Table[K, V]` & `always_step` support.
- [x] `src/mbt.zig`: NDJSON stdio & HTTP adapter protocol, model-guided action/fault scheduler, live dual-check (`law` + `conform`), seeded deterministic replay.
- [x] `src/shrink.zig`: causal-aware `ddmin` shrinker with non-determinism flake detection.
- [x] Compiled `-guided` simulation inside `src/rt.zig` (and interpreter parity in `src/sim.zig`).
- [x] End-to-end real-service demos & comprehensive Phase 2 test suite (`tests/mbt/`).
