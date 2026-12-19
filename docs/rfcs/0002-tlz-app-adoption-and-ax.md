# RFC-0002: `.tlz` App Adoption, Agent AX & Lean CLI/MCP Consolidation

- **Status:** Implemented
- **Extends:** [RFC-0001](0001-tlz-language-and-dst.md)
- **Baseline:** `tlz` @ `87f7cc6` (includes P0 quick fixes: `terminal:`, per-entity `once(...)`, packed map literals, clean `--mutate`, business-law-first MBT diagnostics)

---

## 1. Empirical Background: `.tlz` vs. Bend 2 vs. Spock 0.18

Before designing this RFC, we implemented and ran **5 real-world business-logic workloads** live across `.tlz` (`zig-out/bin/tlz` @ `2bf5819`/`87f7cc6`), Bend 2 (`v2.0.41`), and Spock (`v0.18.0` + `Z3 5.5.0`) on Linux x86_64:

1. **Escrow Ledger (`escrow`)** — Multi-actor wallets, partial refunds, platform fees, conservation, monotonicity, anti-tamper lock.
2. **Multi-Tenant RBAC (`rbac`)** — Tenant isolation, separation of duties, revocation TOCTOU, per-entity `once(...)` audit history.
3. **Concurrent Checkout (`checkout`)** — Split-action TOCTOU double-spend (`start_checkout` / `finish_checkout`) driven live against **real buggy vs. fixed Python services**.
4. **Webhook + Booking Saga (`saga`)** — Duplicate webhook idempotency, partial-failure compensation, `once`, `within(2)` deadline, `AG EF` recoverability, `~>` liveness + fairness.
5. **Rate Limiter Scaling (`ratelimit`)** — Token bucket scaling (`Cap=5` → `50` → `1000` → `∞`) & inductive invariants.

### Measured Benchmark Matrix

| Case | **`.tlz`** | **Bend 2 (`2.0.41`)** | **Spock (`0.18.0` + `Z3 5.5`)** |
|---|---|---|---|
| **1. Escrow Ledger** | **small:** 1,089 dist / 2,113 gen (`6ms` interp)<br>**medium:** 116,305 dist / 339,985 gen (`273ms` interp / **`13ms` compiled**)<br>`--require-lock`: exit `14` (`law-tampered`)<br>`--mutate`: 14 clean mutants (`44.4%`) | **Unbounded `Nat` (single-actor):** `ALL PROOFS CHECK` in **`67ms`**<br>LOC: `73` app + `11` LAWS + **`272` PROOF** (**3.7x**)<br>Compiled to `escrow.mjs` & ran in Node (`1,000,000` balance); 1-line fee bug blocked in `60ms`<br>`--verdict` requires Lean `v4.34.0` installed | **multi small:** 545 dist (`<10ms`)<br>**multi medium:** 21,617 dist / 66,121 gen (`10ms`, COI+POR+sym)<br>**Unbounded `Nat` (`prove`):** **23/23 obligations in `20ms` (0 proof lines)**<br>`spock lint` caught **undeclared `Merchant` symmetry** + **exact redundant guard `o.refunded + amt <= o.amount` (line 56:17)** |
| **2. Multi-Tenant RBAC** | 900 dist / 2,489 gen (**`2ms` compiled** / `41ms` interp, `--strict-pack` clean with map literals, `for`-alias, and per-entity `once(id ...)`) | **Impractical with `Base.Map`:** `Map` is a bit-level Patricia trie over `String` (`List<Char>`) with **0 algebraic lemmas**. | **Finite (all tenant assignments):** 26,608 dist / 77,456 gen (**`20ms`**), checked `tenant_isolation`, `separation_of_duties`, and `once(...)`. |
| **3. Concurrent Checkout (Live Code)** | **BFS:** 59 dist / 111 gen (`1ms`)<br>**`tlz mbt` buggy Python:** caught 4-step race (`stock=-1, sold=3`) in **`11.2ms`**, reported `no_oversell` + saved repro JSONL<br>**`tlz mbt` fixed Python:** 50 runs / 306 steps in **`15.2ms`**, 100% action/field/witness coverage | **Unbounded `Nat` (2 hardcoded slots):** `ALL PROOFS CHECK` in **`67ms`** (`83` app + `7` LAWS + `163` PROOF = **2.0x**)<br>Cannot test existing Python/Go/TS code; must rewrite core in Bend. | **BFS:** 59 dist (`<10ms`)<br>**Unbounded `prove`:** **30/30 obligations in `40ms`**<br>**`spock test` (`mode=drive`):** fixed Python 30 runs (`1,452/s`, `30ms`), buggy caught in 3 runs + printed replay CLI<br>**`spock x types`:** emitted strict TS trace types |
| **4. Webhook + Saga** | **All 6 laws in 1 spec, 1 pass** (`terminal:`, `once`, `within(2)`, `AG EF`, `~>`, `fair weak`): 7 dist / 11 gen in **`3ms`**, deadlock detection stays ON | Safety over finite `List<Cmd>` replay only; **cannot express** fairness, `eventually`, `within(2)`, `AG EF`, or find counterexamples automatically. | **Safety + `once` + `possibly` + `terminal`:** 7 dist (`<10ms`). **Forced into 3 separate models** because Spock rejects mixing `once` or `within(2)` with `fairness`. |
| **5. Rate Limiter Scaling** | **large (`Cap=50, Max=200`):** 1,642,401 dist / 6,343,467 gen (**`11ms` compiled** / `262ms` interp — **12.7x faster than Spock**)<br>**huge (`Cap=1000`):** BFS hits `-maxstates 500k` (`81ms`); `sim -interp -guided`: 434k states in `75ms`<br>Cold Zig compile: ~4–6s | **Unbounded `Nat` (`capacity_bound`):** `ALL PROOFS CHECK` in **`62ms`** (`58` app + `9` LAWS + `90` PROOF) | **large:** 1,642,401 dist / 6,343,467 gen (**`140ms`** Cranelift JIT, cold compile ~20ms)<br>**Unbounded `prove` (ALL `Cap`, `Refill`, `Cost`):** **16/16 obligations in `10ms`** (proved BOTH `capacity_bound` and `budget_bound` via 1-line `inductive = [...]`) |

### What `.tlz` Already Wins On (Core Moat)
1. **AI Anti-Tamper Trust Boundary:** `LAWS.tlz` + AST-hashed `.tlz.lock` + `tlz_lock` excluded from MCP + `constraint:`/`terminal:` blocked under lock + `--mutate`.
2. **Single-Pass Temporal Business SLAs:** `once` + `within(k)` + `always recoverable(P)` + `~>` + `fair weak` + `terminal:` all checked in 1 spec & 3ms.
3. **Raw Compiled BFS Throughput:** `11ms` for 6.34M generated states (~576M gen/s).

### The Real Friction Walls Today
1. **3-Engine Soundness & Latency Risk:** `tlz` currently carries three execution engines (`eval.zig`, WIP `vm.zig`, `compile.zig`+`rt.zig`). Without differential fuzzing across all three, engine divergence is a soundness hazard; and without a rock-solid `vm.zig`, developers pay ~4–6s cold Zig compiles on larger specs.
2. **CLI & Flag Sprawl:** 20 top-level commands with overlapping responsibilities (`check`/`sim`/`lint`/`audit`/`explain`/`inspect`, `mbt`/`conform`/`testgen`, `studio`/`viz`/`explain`, `lock`/`lock-status`), mixed flag styles (`-maxstates`, `-trace-diff`, `-dumpTrace`, `--require-lock`), and footguns (`-deadlock` disables deadlock checking; missing default bounds).
3. **Agent Experience (AX) Turn & Token Waste:** Agents burn 5–6 commands (`fmt` → `lint` → `check` → `audit` → `eval --why-not` → `mbt`) and 5–15x excess tokens (full `state` + `stateText` + unchanged variables + killed mutants) with no single-call batched verdict.
4. **Human PR Review Gap:** Busy engineers need a 2-minute PR summary of an AI-authored spec with explicit **bounded-scope warnings** front and center, produced in the same CI pass as `--verdict`.
5. **Framework Gate 2 Boilerplate:** Real apps live on SQL/ORMs (`SELECT ... FOR UPDATE`, UUIDs, in-process `TestClient` / `Hono app.request()` / `httptest`), not raw whole-world snapshots; teams need drift-proof generated adapter interfaces, error-code checks, and native repro tests (`vitest` / `pytest` / `go test`).

---

## 2. Explicit Non-Goals & Cuts (Avoiding Sprawl)

The following ideas were explicitly evaluated and **cut or deferred** to keep `.tlz` lean, sound, and maintainable:

- **No declarative HTTP `target` DSL inside `.tlz`:** Hardcoding URLs/paths/headers into `.tlz` pollutes behavioral specs, breaks on Day 2 (JWTs, UUID↔finite-ID bijection, nested payloads, split-action concurrency barriers), and is slower/riskier than in-process framework test clients (`TestClient`, `app.request()`, `httptest`). Replaced by generated typed adapter interfaces (`tlz build`) + thin starter harness (`tlz test --init-harness`).
- **No `@impl "path#symbol"` anchors inside `.tlz`:** Symbol strings rot on the first refactor and mislead agents more than ripgrep (`<50ms`). Optional non-normative traceability belongs in app source comments (`// tlz:action ...`), not the spec.
- **No `progressScore` float or stateful `tlz_try_patch` in MCP:** Scalar scores invite Goodhart's Law reward-hacking by LLMs; replace with crisp boolean/counted gate checklists. Stateful in-memory patches risk disk/editor desync; `<30ms` `vm.zig` makes edit-on-disk + `tlz check` just as fast.
- **No multi-language transition/ledger-delta codegen:** Inferring entity-scoped DB deltas from arbitrary multi-entity atomic `.tlz` actions is brittle. Scope `tlz build` to **types + `:err_code` unions + `Adapter` harness runner + pure-state `assertStateLaws(state)` + `--lang tla`**.
- **No AI "Security Packs" / opinionated domain presets:** Keep `tlz` focused on composable primitives.
- **Defer `--smt` (Z3/cvc5):** Translating `sum(m.values)`, `Table`, `Seq`, and comprehensions into decidable SMT-LIB2 without frequent `unknown`s is a large separate compiler project; defer until Phases 1–3 are rock-solid and adoption proves unbounded arithmetic is the primary bottleneck.

---

## 3. CLI Consolidation: 20 Commands → 7 Core Commands

### Flag Standards, `tlz.toml` Schema & Anti-Tamper Boundary
- **Safe default bounds:** Every `check` / `test` defaults to `--timeout 60 --max-mem 70%` (overridable via CLI or `tlz.toml`), eliminating unbounded hangs/OOMs. Hitting any bound always exits `98` (`incomplete`), never `0`.
- **Consistent `--kebab-case` flags & footgun fix:** Standardize on `--no-deadlock` (replacing `-deadlock`), `--max-states`, `--max-depth`, `--max-mem`, `--trace-diff`, `--dump-trace`.
- **Backwards compatibility:** Keep old subcommand names (`sim`, `mbt`, `conform`, `testgen`, `audit`, `lint`, `viz`, `explain`, `inspect`, `lock-status`) and legacy TLC flags (`-deadlock`, `-maxstates`, etc.) as **hidden deprecated aliases** printing a 1-line warning to **`stderr`** (never `stdout`, preserving `-json`) for 1 release cycle.
- **Minimal `tlz.toml` schema (auto-discovered from cwd up to Git root; `--no-config` ignores it):**
  ```toml
  [spec]
  paths = ["specs/"]          # default discovery paths for bare `tlz`

  [check]
  timeout = 60                # seconds (default: 60)
  max_mem = "70%"             # RSS cap (default: 70%)
  max_states = 5_000_000      # optional exploration budget (bound hit -> exit 98!)
  workers = "auto"            # default: auto
  ```
- **Hard `tlz.toml` anti-tamper rule:** `tlz.toml` **intentionally has NO keys** to disable deadlock checking, witnesses, lock verification, or `--strict-pack`, and cannot override `profile` or `min_check:`. Under `--verdict` / `--require-lock`, any unknown key in `tlz.toml` is a setup error (`exit 150`), and a bound hit (`max_states` / `timeout`) always fails CI (`exit 98`), preventing AI agents from weakening checks via `tlz.toml`.

### 7 Core Commands (+ 4 Utilities)

| Core Command | Absorbs / Replaces | Role |
|---|---|---|
| **`tlz [check]`** *(default)* | `check`, `lint`, `audit`, `sim`, `inspect`, `explain`, `lock-status` | Zero-config spec verification (`tlz.toml` or `*.tlz`), auto-lock status, fast `vm.zig` default (`--compiled` for turbo multi-million-state BFS).<br>Flags:<br>• `--static` — pure static lint only (no BFS).<br>• `--watch` — `<30ms` save-loop.<br>• `--mutate` — mutation audit + surviving-mutant escaped traces.<br>• `--verdict` — strict CI gate (lock + strict-pack + witnesses + dead-actions + cross-check).<br>• `--sim` — guided simulation.<br>• `--collect-all` — collect **at most 1 shortest counterexample per distinct violated law** (capped at 16 laws; never enumerates all violating states).<br>• `--summary-md [FILE\|-]` — emit 2-minute PR-ready Markdown summary with explicit **scope warnings** in the same single BFS pass (no second run in CI!).<br>• `--propose-law "law ..."` — read-only hypothetical verifier against locked `LAWS.tlz` outputting a verified unified **`git diff LAWS.tlz`**.<br>• `-json=agent` — 1-turn batched AX verdict. |
| **`tlz test`** | `mbt`, `conform`, `testgen` | Gate 2 real-app verification:<br>• `--cmd CMD` / `--http URL` — Active MBT + shrinking + `:err_code` validation + `--export-repro vitest\|pytest\|go`.<br>• `--init-harness ts\|py` — create thin one-time user harness implementing the generated `Adapter` interface from `tlz build`.<br>• `--trace FILE\|-` — streaming passive conformance (ex-`conform`).<br>• `--gen DIR` — export coverage traces (ex-`testgen`). |
| **`tlz build`** | `--emit-tla` + typed contract & harness interface codegen | • `--lang ts\|py` *(Go in follow-up)* — generates overwriteable `*.tlz.gen.ts\|py` containing: strongly typed `State`, `ActionArgs`, `:err_code` union, typed `Adapter` interface + NDJSON runner loop + ID-bijection & split-action concurrency barrier helpers, and pure-state `assertStateLaws(state)` (explicitly listing any skipped temporal/step laws checked by `tlz test`).<br>• `--lang tla -out DIR` — 100% TLC-compatible `.tla` + `.cfg`. |
| **`tlz lock`** | `lock` *(100% mutating, human-only)* | **Strictly human-only contract writer** (`tlz lock LAWS.tlz` → writes `.tlz.lock`). **No read-only sub-flags** (`--status` and `--propose-law` live under `tlz check`), so agent permission policies stay a single black-and-white rule: **`deny "tlz lock *"`** (and `tlz_lock` stays excluded from MCP). |
| **`tlz studio`** | `studio`, `viz` | Purely visual/interactive exploration:<br>• `tlz studio model.tlz` — live click-to-step web debugger.<br>• `--html report.html` — single-file interactive HTML report (ex-`viz`). |
| **`tlz diff`** | `diff` | Structural, coverage, and `--check-refinement` diff between spec versions. |
| **`tlz fmt`** | `fmt` + mechanical `lint --fix` | Canonical 2-space formatter (`-w`, `--check`) and safe mechanical auto-fixes (`--fix`). |

**Utilities:** `tlz eval` (`--why-not`, `--find-path`), `tlz guide`, `tlz mcp` (warm in-process MCP), `tlz cache`, `tlz version`.

---

## 4. CLI-First Agent AX & Thin Warm MCP (12 Tools → 5–6 Tools)

Every batched AX capability lives in the **CLI engine first** (serving Bash-based agents & CI identically). `tlz mcp` becomes a **thin, warm in-process dispatcher** over the exact same Zig functions (caching parsed ASTs, lowered `Program`s, and `vm.zig` bytecode by content hash for **5–20ms** calls, with zero CLI/MCP drift):

| MCP Tool | Backed By | Purpose |
|---|---|---|
| **`tlz_verify`** | `tlz check -json=agent` | 1-turn batched verdict: static lints + `suggestedPatch` + 3-line `grammarHint`, lock status, `--collect-all` failed laws (1 shortest causal-sliced diff trace per law + sub-expression `eval` breakdown), unreachable witnesses + dead actions with **auto-`whyNot`**, dynamic `redundant-guard` notes, surviving-only mutants with minimal escaped trace, and a crisp **gate checklist** (`lock`, `laws`, `witnesses`, `deadActions`, `survivingMutants`). |
| **`tlz_propose_law`** | `tlz check --propose-law` | Read-only hypothetical verifier for locked `LAWS.tlz`: proves candidate law holds on `model.tlz`, preserves all witnesses, and kills surviving mutant(s) → returns a unified `git diff LAWS.tlz` for human review & `tlz lock`. |
| **`tlz_test`** | `tlz test -json` | Runs Active MBT (`--cmd`/`--http`), passive `--trace` conformance, or `--gen` trace export, returning expected vs. actual `:err_code` and optional native repro test path. |
| **`tlz_debug`** | `tlz eval -json` | `inspect_state` (all enabled + disabled actions with failing guard conjuncts in 1 call), `find_path(predicate)` (ad-hoc shortest reachability), and `eval(expr)`. |
| **`tlz_guide`** | `tlz guide -json` | Version-locked syntax & pattern reference. |

*(Optional 6th tool: `tlz_diff` for refinement checks between spec versions.)*

---

## 5. Final Execution Roadmap (3 Focused Phases)

### Phase 1 — Sound Fast Core, Clean CLI & Honest Diagnostics
1. **Differential-fuzz & stabilize `src/vm.zig`:** Verify 100% state-count & verdict parity across `vm.zig == eval.zig == compile.zig` over the entire `.tlz`/TLA+ test corpus. Promote `vm.zig` as the default `<30ms` engine (`--compiled` for turbo multi-million-state BFS).
2. **CLI Consolidation & Safety Defaults:** Collapse 20 → 7 core commands with hidden `stderr`-warning aliases, safe defaults (`--timeout 60 --max-mem 70%`), `--no-deadlock` + `--kebab-case` flags, strict anti-tamper `tlz.toml` discovery, and `tlz check --watch`.
3. **Static + Dynamic Guard Diagnostics:**
   - **Pure static (`tlz check --static`):** `symmetry-undeclared`, `symmetric-literal-leak` (explicit `:sym` inside a `symmetric` set spec), and type-bound tautologies (e.g., `x >= 0` on `0..10`).
   - **Dynamic BFS pass (near-zero overhead, exact per profile):** `redundant-guard` tracking per guard conjunct whether it ever *independently* blocked a transition when all sibling guards held — explicitly labeled *"never independently blocked under profile `<name>`"*.

### Phase 2 — CLI-First Agent AX & Single-Pass PR Review
1. **Batched `-json=agent` & `--collect-all`:** At most 1 shortest counterexample per distinct violated law (capped at 16), causal COI-sliced initial states, delta-only transitions, sub-expression `eval` breakdown on failure, auto-`whyNot` on unreachable witnesses & dead actions, surviving-only mutants with minimal escaped traces, contextual 3-line `grammarHint` + `suggestedPatch`, and boolean/counted gate checklist.
2. **Warm In-Process `tlz mcp`:** Collapse 12 → 5–6 tools backed directly by the CLI engine with content-hashed in-memory AST/VM caching.
3. **Human Sign-Off Workflow:** `tlz check --propose-law` (verified unified `git diff LAWS.tlz`) + `tlz check --summary-md` (2-minute PR review Markdown with explicit bounded-scope warnings, generated in the same single CI BFS pass).

### Phase 3 — Drift-Proof Framework Gate 2 (Zero Spec Bloat)
1. **Named Guard Errors (`require <cond> else :err_code`):** Lowered identically to `when` in TLA+/BFS (zero TLC lock-in); MBT validates rejected responses using **set-membership default** (returned error code matches *any* currently-failing `require`, never a 5xx/unhandled crash; strict top-to-bottom ordering opt-in; explicit interaction rules when mixed with `when`).
2. **Drift-Proof Generated Adapter Interface (`tlz build`) + Thin User Harness (`tlz test --init-harness`):**
   - `tlz build --lang ts|py` *(Go follow-up)* emits overwriteable `*.tlz.gen.ts|py`: `State`, `ActionArgs`, `:err_code` union, typed `Adapter` interface + NDJSON runner loop + ID-bijection & split-action concurrency barrier helpers, and pure-state `assertStateLaws(state)` (explicitly listing skipped temporal/step laws verified by `tlz test`).
   - `tlz test --init-harness ts|py` creates a thin one-time `*.harness.ts|py` implementing `Adapter` so spec changes trigger immediate TS/mypy compile errors instead of silent harness drift.
3. **Native Unit Test Repro Export (`--export-repro vitest|pytest|go`):** Exports any shrunk MBT counterexample as a runnable regression test file alongside `.tlz-repro/*.jsonl`.
