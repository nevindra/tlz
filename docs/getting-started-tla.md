# Getting Started with `tlz` (TLA+ Model Checker)

`tlz` is a drop-in, TLC-compatible TLA+ model checker written in Zig. Tiny specs run in ~2 ms in the built-in interpreter; larger specs automatically compile to native Zig with auto-packed states, SIMD SwissTable hashing, and low peak RAM.

> **Looking for the typed `.tlz` language & human-locked contracts?** See [Getting Started with `.tlz`](getting-started-tlz.md).
> **Using a coding agent?** Install the [`tlz-tla`](../skills/tlz-tla/SKILL.md) skill or run `tlz guide --tla`.

---

## 1. Install

```sh
curl -fsSL https://raw.githubusercontent.com/nevindra/tlz/main/install.sh | sh
```

- Installs `tlz` to `~/.local/bin` (Linux & macOS, `x86_64` & `arm64`).
- **No JVM required.** [Zig 0.17.1](https://ziglang.org/download/) is optional: without it, `tlz` runs standalone in interpreter mode; with it, `tlz` AOT-compiles larger specs and caches binaries in `$TLZ_CACHE` (`~/.cache/tlz`).

Verify your install:

```sh
tlz version
```

---

## 2. Your First TLA+ Check (60 Seconds)

Create `BoundedQueue.tla` and `BoundedQueue.cfg`:

```tla
---- MODULE BoundedQueue ----
EXTENDS Naturals, Sequences

CONSTANTS MaxLen, SafePush
VARIABLES q, count

TypeOK ==
  /\ q \in Seq(1..2)
  /\ Len(q) <= MaxLen
  /\ count \in 0..MaxLen

Init ==
  /\ q = <<>>
  /\ count = 0

Push(x) ==
  /\ (SafePush => Len(q) < MaxLen)
  /\ q' = Append(q, x)
  /\ count' = count + 1

Pop ==
  /\ Len(q) > 0
  /\ q' = Tail(q)
  /\ count' = count - 1

Next == (\E x \in 1..2 : Push(x)) \/ Pop

SizeMatches == Len(q) = count
BoundOK     == Len(q) <= MaxLen
====
```

```cfg
INIT Init
NEXT Next
CONSTANTS
  MaxLen = 3
  SafePush = TRUE
INVARIANT TypeOK
INVARIANT SizeMatches
INVARIANT BoundOK
```

Run the standard verification loop:

```sh
# 1. Static lint before searching (catches unprimed updates, missing vars, shadowed names)
tlz lint -json BoundedQueue.tla

# 2. Bounded model check (schema-2 JSON on the last line of stdout)
tlz check -json -timeout 60 -maxmem 4G BoundedQueue.tla
```

Because every state has at least one enabled action (`Push` or `Pop`), `tlz` verifies all invariants and deadlock freedom, returning `"status":"ok"` with exit code `0`.

---

## 3. Triggering & Debugging a Counterexample

Never copy or regex-mutate `.cfg` files for planted-bug tests or parameter sweeps. Override constants directly on the CLI with repeatable `-const` (alias `-D`):

```sh
# Flip SafePush=FALSE without touching BoundedQueue.cfg
tlz check -trace-diff -const SafePush=FALSE BoundedQueue.tla
```

`tlz` exits `12` (`invariant`) and prints a compact structural diff (`-trace-diff`) showing only the variables that changed on each step.

Other fast ways to inspect a failure:

```sh
# Export the counterexample trace as a Mermaid diagram, Graphviz DOT, or Apalache ITF JSON
tlz check -const SafePush=FALSE -dumpTrace mermaid trace.mmd BoundedQueue.tla

# Evaluate any expression or action in a specific state
tlz eval -json BoundedQueue.tla 'BoundOK' -state 'q = <<1, 2, 1>> /\ count = 3'

# Ask why an action is disabled (lists every failing guard conjunct with file & line)
tlz eval -json --why-not BoundedQueue.tla 'Pop' -state 'q = <<>> /\ count = 0'
```

You can also pass a JSON trace step directly to `-state` (uses `stateText` if present, otherwise `state`):

```sh
tlz eval -json BoundedQueue.tla 'Next' -state '{"stateText": {"q": "<<1>>", "count": "1"}}'
```

---

## 4. Scaling to Large & Unbounded Specs

### Sound Safety Reductions (`-reduce`)

Enable all applicable sound safety reductions (orbit symmetry, dead-variable canonicalization, Sleep-Set/Ample-Set POR) with one flag — or select a subset:

```sh
tlz check -reduce -timeout 120 BoundedQueue.tla
tlz check -reduce=sym,dead,por -timeout 120 Spec.tla
```

`tlz inspect -json Spec.tla` shows what reductions apply before running. Reductions auto-disable when `PROPERTIES` or an unsafe `VIEW` is present.

### Hybrid, Interpreter, and Compiled Modes

| Flag | When to use |
|---|---|
| *(default auto)* | Runs interpreter up to `-budget` (2 s), then AOT-compiles with Zig if needed |
| `-interp` | Small specs (~1–2 ms, ~12 MB RAM, zero compile latency, no Zig required) |
| `-compiled` | Repeated runs on large specs (~2–6 ms warm cache) or CI where missing Zig should fail fast (`exit 150`) |
| `-deterministic` | Exact 1-worker counterexample tie-breaking across `-workers N` |

Manage the compiled-checker cache (`$TLZ_CACHE`, default `~/.cache/tlz`):

```sh
tlz cache path
tlz cache size
tlz cache clean
```

### Huge / Unbounded Specs (`tlz sim`)

When the state space is too large for exhaustive BFS, use parallel native simulation (`-guided` enables L1 coverage-guided fuzzing):

```sh
tlz sim -json -guided -num 20000 -depth 200 -seed 1 BoundedQueue.tla
```

> **Note:** `"mode":"simulate"` with `"status":"ok"` exits `0` but is **not a proof**, and temporal `PROPERTIES` are not checked (listed under `propertiesNotChecked`). Always check `mode` in JSON output.

---

## 5. Checking Real System Logs (`tlz conform`)

Log your service's transitions as JSON Lines (`{"state": {...}}` for the initial state, then `{"action": "Push", "state": {...}}`) and stream them directly into `tlz conform`:

```sh
# Stream a valid execution log over stdin (exits 0)
printf '%s\n' \
  '{"state":{"q":[],"count":0}}' \
  '{"action":"Push","state":{"q":[1],"count":1}}' \
  '{"action":"Pop","state":{"q":[],"count":0}}' \
  | tlz conform -json -trace - BoundedQueue.tla
```

Passing `-trace -` streams from `stdin` and exits immediately on the first non-conforming transition (`exit 20`) or invariant violation (`exit 12`). You can also enforce coverage gates (`--require-all-actions`, `--require-all-fields`), or round-trip a `tlz check -json` trace via `jq -c '.trace[] | if .action then {action, state} else {state} end'`.

---

## 6. Agent & CI Best Practices

- **Always bound exploratory runs:** pass `-timeout SECS` and `-maxmem SIZE|PCT` (e.g., `-maxmem 4G` or `50%`). Bound hits exit `98` with `"status":"incomplete"` and `reason` (`timeout`, `maxmem`, `maxstates`, `maxdepth`).
- **Read the last stdout line under `-json`:** every subcommand (`check`, `lint`, `eval`, `sim`, `conform`, `inspect`, `cache`) emits exactly one schema-2 JSON object on the final line (use `-json=stream` for live progress lines).
- **Avoid thread oversubscription in parallel test runners:** under `go test` (`t.Parallel()`) or `pytest -n`, pass `-interp -workers 1` for small specs so medium BFS levels don't spawn `N × N` threads.
- **Remember `-deadlock`:** matching TLC, `-deadlock` turns deadlock checking **off** (deadlock checking is on by default).
- **MCP server for coding agents:**

```sh
claude mcp add tlz -- tlz mcp
```

- **Agent Skill:** copy or install [`skills/tlz-tla/SKILL.md`](../skills/tlz-tla/SKILL.md) so your coding agent follows the full TLA+ lint/check/debug loop automatically.
