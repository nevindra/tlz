# `tlz` for Coding Agents

`tlz` is designed to be driven programmatically by coding agents. Start by reading the version-locked guide embedded in the binary (`tlz guide [--tla|--mbt|--patterns]`) or load the task-specific skill:

- **TLA+ (`.tla` + `.cfg`):** [skills/tlz-tla/SKILL.md](skills/tlz-tla/SKILL.md) · [docs/getting-started-tla.md](docs/getting-started-tla.md)
- **`.tlz` & Locked Contracts (`LAWS.tlz` + `model.tlz`):** [skills/tlz-spec/SKILL.md](skills/tlz-spec/SKILL.md) · [docs/getting-started-tlz.md](docs/getting-started-tlz.md)
- **Active MBT & Trace Conformance (`tlz mbt` / `tlz conform`):** [skills/tlz-mbt/SKILL.md](skills/tlz-mbt/SKILL.md)

## Core Loop

```sh
tlz guide                                                 # embedded syntax & loop reference (--tla | --mbt | --patterns)
tlz lint -json Spec.tla                                   # static check before BFS
tlz check -json -timeout 120 -maxmem 4G Spec.tla          # bounded BFS; read last stdout line (schema 2)
tlz check -json --verdict model.tlz                       # strict .tlz CI gate (lock + strict-pack + witnesses + cross-check)
tlz audit -json --mutate model.tlz                        # dead actions, witness reachability, single-binary mutation score
tlz eval -json --why-not Spec.tla 'Act' -state '<state>'  # pinpoint failing guard conjuncts
tlz check -json -inductive TypeOK [-inv Inv] Spec.tla     # inductive CTI check (Init => Inv & 1-step Next => Inv')
tlz diff -json --check-refinement Old.tla New.tla         # structural, coverage & refinement diff between spec versions
tlz testgen -json -out traces/ Spec.tla                   # export minimal action-coverage JSONL/ITF test traces
tlz mbt -json --cmd "./harness" --guided --shrink --require-lock model.tlz
```

## Non-Negotiable Rules

1. **Always bound checks.** Pass `-timeout SECS` and `-maxmem SIZE|PCT` (plus `-maxstates` / `-maxdepth` while exploring). Bound hits exit `98` (`"status":"incomplete"`), which is **not** a proof.
2. **Read only the last line of stdout under `-json`.** Every subcommand (`check`, `sim`, `eval`, `conform`, `mbt`, `audit`, `explain`, `inspect`, `lint`, `cache`) emits one schema-2 JSON object (`version`, `schema: 2`, `status`, ...) on its final line (`-json=stream` prefixes progress events).
3. **Never edit `LAWS.tlz` or `.tlz.lock`, and never run `tlz lock`** unless explicitly instructed by a human.
4. **Never mutate `.cfg` temp files.** Use repeatable `-const NAME=VALUE` (alias `-D`, or `Op<-Def`) or `-config -`.
5. **Stream logs via stdin.** Use `tlz conform -json -trace - Spec.tla` instead of temp `.jsonl` files.
6. **Avoid thread oversubscription in parallel test runners.** Under `t.Parallel()` / `pytest -n`, pass `-interp -workers 1` for small specs.
7. **Know the footguns:**
   - `-deadlock` turns deadlock checking **OFF** (on by default).
   - `"kind":"unsupported"` in a `setup-error` means valid TLA+ that `tlz` does not handle yet — do not keep rewriting syntax.
   - `tlz sim` exits `0` with `"mode":"simulate"` when sampled runs pass; always check `mode` (not a proof; skips `PROPERTIES`).
   - In `tlz eval -state`, JSON arrays decode as sequences; pass `stateText` (TLA+ text) when set vs. sequence or string vs. model value matters.
   - Under `-compiled`, missing Zig or compile errors fail fast (`exit 150`) with the first Zig error line in `message`.

## Schema-2 JSON & Exit Codes

Trace steps contain `action` (`null` on initial state), `changed`, JSON `state`, and TLA+ `stateText`.

| `status` | exit | meaning | key fields |
|---|---:|---|---|
| `ok` | `0` | no error (`"mode":"simulate"` = sampled only) | `generated`, `distinct`, `depth`, `path`, `elapsed` |
| `assumption` | `10` | `ASSUME` is false | `message`, `file`, `line`, `col` |
| `deadlock` | `11` | state has no successor | `trace` |
| `invariant`, `invariant-init`, `cti` | `12` | invariant violated (or 2-state CTI under `-inductive`) | `name`, `trace` |
| `liveness`, `action-property`, `refinement-violated` | `13` | temporal, `[][A]_v`/`always_step`, `within(k)`, `AG EF`, or `diff --check-refinement` violated | `name`, `trace`, `loopTo`, `hint` |
| `law-tampered` | `14` | `.tlz.lock` missing/tampered or unapproved `constraint:` | `lockPath`, `tampered`, `message` |
| `audit-failed` | `15` | dead action, unreachable witness, surviving mutant, or unmet coverage gate | `deadActions`, `witnesses`, `mutation`, `coverageSummary` |
| `non-conforming` / log error | `20`–`23` | `conform` or `mbt` state/transition mismatch (`20`) or malformed/limit log error | `divergence`, `failedGuards`, `reproFile` |
| `incomplete` | `98` / `99` | bound reached (`maxstates`/`maxdepth`/`timeout`/`maxmem`) or `-interp -budget` | `reason`, `peakRssBytes`, `maxMemBytes` |
| `setup-error` | `150` / `151` | parse/config/semantic/unsupported/strict-pack/zig-build error | `kind`, `message`, `file`, `line`, `col`, `hint` |
| `error` | `255` | runtime evaluation error | `message`, `file`, `line`, `trace`, `hint` |

## Engine Tiers & Warm Caching

- **Packed-state bytecode VM** (default for safety runs without external Zig): zero-dependency flat-byte BFS with automatic fallback to the AST interpreter; set `TLZ_NO_VM=1` to force the AST interpreter.
- **Warm local daemon** (`tlz daemon start|stop|status [-idle SECS] [-json]`): keeps parsed specs, type envs, and pre-compiled VM bytecode hot in memory (default idle exit: `600s`). Eligible CLI calls (`check`, `eval`, `lint`, `inspect`) automatically route through a running matching daemon and silently fall back if none is running; pass `--no-daemon` or set `TLZ_NO_DAEMON=1` to bypass. Every lookup re-hashes all dependent files (spec, `.cfg`, `LAWS.tlz`, `.tlz.lock`, `EXTENDS`/`INSTANCE`) via SHA-256 so edits invalidate immediately.

## MCP Server (`tlz mcp`)

Register the 12-tool stdio MCP server (backed by a persistent in-process `WarmEngine` cache for sub-10 ms warm `tlz_check`, `tlz_eval`, `tlz_lint`, `tlz_inspect`, and `tlz_guide` calls):

```sh
claude mcp add tlz -- tlz mcp
```

Tools: `tlz_guide`, `tlz_check`, `tlz_mbt`, `tlz_testgen`, `tlz_audit`, `tlz_explain`, `tlz_lock_status`, `tlz_eval`, `tlz_simulate`, `tlz_conform`, `tlz_inspect`, `tlz_lint`. (`tlz_lock` is intentionally omitted so only humans/CI can lock contracts.) `isError` is set only for setup errors, not spec violations.
