# `tlz` for Coding Agents

`tlz` is designed to be driven programmatically by coding agents. Start by reading the version-locked guide embedded in the binary (`tlz guide [--tla|--mbt|--patterns]`) or load the task-specific skill:

- **TLA+ (`.tla` + `.cfg`):** [skills/tlz-tla/SKILL.md](skills/tlz-tla/SKILL.md) · [docs/getting-started-tla.md](docs/getting-started-tla.md)
- **`.tlz` & Locked Contracts (`LAWS.tlz` + `model.tlz`):** [skills/tlz-spec/SKILL.md](skills/tlz-spec/SKILL.md) · [docs/getting-started-tlz.md](docs/getting-started-tlz.md)
- **Active MBT & Trace Conformance (`tlz test`):** [skills/tlz-mbt/SKILL.md](skills/tlz-mbt/SKILL.md)

## Core Loop (7 Commands + Utilities)

```sh
tlz guide                                                   # embedded syntax & loop reference (--tla | --mbt | --patterns)
tlz check --static -json model.tlz                          # pure static lint (no BFS; symmetry, literal-leak, tautologies)
tlz check -json=agent model.tlz                             # Schema-3 1-turn batched verdict (defaults: --timeout 60 --max-mem 70%)
tlz check -json=agent --mutate model.tlz                    # include surviving-only mutants with minimal escaped traces
tlz check --verdict --summary-md - model.tlz                # strict CI gate + single-pass PR review Markdown
tlz check --propose-law "law ..." -json model.tlz           # read-only hypothetical verifier -> unified git diff LAWS.tlz
tlz check --lock-status -json model.tlz                     # read-only .tlz.lock verification
tlz check --watch model.tlz                                 # <30ms save-loop
tlz build --lang ts|py|tla model.tlz                        # emit *.tlz.gen.ts|py Adapter & laws, or TLC .tla + .cfg
tlz test --init-harness ts|py model.tlz                     # scaffold thin one-time Adapter harness
tlz test -json --cmd "./harness" --guided --shrink --probe-disabled 2 --export-repro pytest model.tlz
tlz test -json --trace - Spec.tla                           # streaming passive JSONL conformance
tlz test -json --gen traces/ Spec.tla                       # export minimal action-coverage traces
tlz eval -json --inspect-state -state '<state>' Spec.tla    # enabled + disabled actions with failing guards in 1 call
tlz eval -json --find-path Spec.tla '<predicate>'           # shortest path from Init to predicate
tlz eval -json --why-not Spec.tla 'Act' -state '<state>'    # pinpoint failing guard conjuncts
tlz diff -json --check-refinement Old.tla New.tla           # structural, coverage & refinement diff
tlz fmt --check model.tlz                                   # canonical 2-space formatter (-w writes)
tlz studio model.tlz                                        # live web debugger (--html report.html for static HTML)
```

Utilities: `eval`, `guide`, `mcp`, `cache`, `daemon`, `version`. Legacy names (`sim`, `mbt`, `conform`, `testgen`, `audit`, `explain`, `inspect`, `lint`, `viz`, `lock-status`) remain as hidden deprecated aliases warning on `stderr` only.

`tlz.toml` (auto-discovered from cwd to Git root; `--no-config` ignores) accepts only `[spec] paths` and `[check] timeout / max_mem / max_states / workers` — it has **no keys** to disable deadlock, witnesses, lock, or `--strict-pack`.

## Non-Negotiable Rules

1. **Respect bounds.** `check` / `test` default to `--timeout 60 --max-mem 70%` (override via CLI or `tlz.toml`; pass `--max-states` / `--max-depth` while exploring). Bound hits exit `98` (`"status":"incomplete"`), which is **not** a proof.
2. **Read only the last line of stdout under `-json` / `-json=agent`.** Every subcommand emits one JSON object on its final line (`-json=stream` prefixes progress events; `-json=agent` emits Schema 3 with lints, lock status, `--collect-all` failed laws, witnesses, dead actions, redundant guards, surviving mutants, and gate checklist).
3. **Never edit `LAWS.tlz` or `.tlz.lock`, and never run `tlz lock`** unless explicitly instructed by a human. (`tlz lock` is 100% mutating/human-only; use `tlz check --lock-status` or `tlz check --propose-law` for read-only checks.)
4. **Never mutate `.cfg` temp files.** Use repeatable `-const NAME=VALUE` (alias `-D`, or `Op<-Def`) or `-config -`.
5. **Stream logs via stdin.** Use `tlz test -json --trace - Spec.tla` instead of temp `.jsonl` files.
6. **Avoid thread oversubscription in parallel test runners.** Under `t.Parallel()` / `pytest -n`, pass `--interp --workers 1` for small specs.
7. **Know the footguns:**
   - `--no-deadlock` (legacy `-deadlock`) turns deadlock checking **OFF** (on by default).
   - `"kind":"unsupported"` in a `setup-error` means valid TLA+ that `tlz` does not handle yet — do not keep rewriting syntax.
   - `tlz check --sim` exits `0` with `"mode":"simulate"` when sampled runs pass; always check `mode` (not a proof; skips `PROPERTIES`).
   - Use `require <cond> else :err_code` for Gate 2 MBT error-code validation (set-membership default; `--strict-error-order` opt-in).
   - In `tlz eval -state`, JSON arrays decode as sequences; pass `stateText` (TLA+ text) when set vs. sequence or string vs. model value matters.
   - Under `--compiled`, missing Zig or compile errors fail fast (`exit 150`) with the first Zig error line in `message`.

## JSON & Exit Codes

Trace steps contain `action` (`null` on initial state), `changed`, JSON `state`, and TLA+ `stateText` (Schema-3 `-json=agent` uses delta-only transitions and COI-sliced initial states).

| `status` | exit | meaning | key fields |
|---|---:|---|---|
| `ok` | `0` | no error (`"mode":"simulate"` = sampled only) | `generated`, `distinct`, `depth`, `path`, `elapsed` |
| `assumption` | `10` | `ASSUME` is false | `message`, `file`, `line`, `col` |
| `deadlock` | `11` | state has no successor | `trace` |
| `invariant`, `invariant-init`, `cti` | `12` | invariant violated (or 2-state CTI under `-inductive`) | `name`, `trace` |
| `liveness`, `action-property`, `refinement-violated` | `13` | temporal, `[][A]_v`/`always_step`, `within(k)`, `AG EF`, or `diff --check-refinement` violated | `name`, `trace`, `loopTo`, `hint` |
| `law-tampered` | `14` | `.tlz.lock` missing/tampered or unapproved `constraint:` | `lockPath`, `tampered`, `message` |
| `audit-failed` | `15` | dead action, unreachable witness, surviving mutant, or unmet coverage gate | `deadActions`, `witnesses`, `mutation`, `coverageSummary` |
| `non-conforming` / log error | `20`–`23` | `test --cmd`/`--trace` mismatch or `error-code-mismatch` (`20`), or malformed/limit log error | `divergence`, `failedGuards`, `reproFile` |
| `incomplete` | `98` / `99` | bound reached (`max-states`/`max-depth`/`timeout`/`max-mem`) or `--interp -budget` | `reason`, `peakRssBytes`, `maxMemBytes` |
| `setup-error` | `150` / `151` | parse/config/semantic/unsupported/strict-pack/zig-build error | `kind`, `message`, `file`, `line`, `col`, `hint` |
| `error` | `255` | runtime evaluation error | `message`, `file`, `line`, `trace`, `hint` |

## Engine Tiers & Warm Caching

- **Packed-state bytecode VM** (default without external Zig; safety, `PROPERTIES` and `SYMMETRY`): zero-dependency flat-byte BFS with automatic fallback to the AST interpreter; set `TLZ_NO_VM=1` to force the AST interpreter.
- **Warm local daemon** (`tlz daemon start|stop|status [-idle SECS] [-json]`): keeps parsed specs, type envs, and pre-compiled VM bytecode hot in memory (default idle exit: `600s`). Eligible CLI calls (`check`, `eval`, `lint`, `inspect`) automatically route through a running matching daemon and silently fall back if none is running; pass `--no-daemon` or set `TLZ_NO_DAEMON=1` to bypass. Every lookup re-hashes all dependent files via SHA-256 so edits invalidate immediately.

## MCP Server (`tlz mcp`)

Register the **6-tool** stdio MCP server (backed by a persistent in-process `WarmEngine` cache; `tlz_lock` is strictly omitted so only humans/CI can lock contracts):

```sh
claude mcp add tlz -- tlz mcp
```

Tools:
- `tlz_verify` — 1-turn batched verdict (`-json=agent`, plus `staticOnly`, `mutate`, `verdict`, `sim`, `summaryMd`, `lockStatusOnly`)
- `tlz_propose_law` — read-only candidate law verifier returning unified `git diff LAWS.tlz`
- `tlz_test` — Gate 2 `mode: "mbt" | "trace" | "gen"` (`cmd`, `http`, `probeDisabled`, `strictErrorOrder`, `exportRepro`, coverage gates)
- `tlz_debug` — `mode: "eval" | "why_not" | "inspect_state" | "find_path"`
- `tlz_diff` — structural, coverage, and `--check-refinement` diff between two spec versions
- `tlz_guide` — version-locked embedded guide (`tlz`, `tla`, `mbt`, `patterns`)

`isError` is set only for setup/trace errors, not spec violations.
