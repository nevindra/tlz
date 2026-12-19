# tlz guide --tla — TLA+ Checking & Agent Workflow Reference

## Core Agent Loop
```sh
tlz check --static -json Spec.tla                         # pure static lint before searching
tlz check -json=agent Spec.tla                             # Schema-3 batched verdict (defaults: --timeout 60 --max-mem 70%)
tlz check -json --strict-pack --compiled Spec.tla          # verify 100% packed fast path (no boxed rt.Val)
tlz eval -json --inspect-state -state '...' Spec.tla       # enabled + disabled actions with failing guards in 1 call
tlz eval -json --why-not Spec.tla 'Act' -state '...'       # pinpoint failing guard conjuncts
tlz eval -json --find-path Spec.tla '<predicate>'          # shortest path from Init to predicate
tlz check -json --mutate Spec.tla                          # dead-action + single-binary mutation audit
```

## Flag Cheat Sheet
- Default bounds: `--timeout 60 --max-mem 70%` (bound hits exit `98`; override via CLI or `tlz.toml`; `--no-config` ignores)
- Fast small specs: `tlz check -json --interp --timeout 30 Spec.tla`
- Parallel CI / `t.Parallel()`: `tlz check -json --interp --workers 1 --timeout 30 Spec.tla`
- Large specs (warm cache): `tlz check -json --compiled --timeout 120 Spec.tla`
- Disable deadlock check: `--no-deadlock` (legacy: `-deadlock`; deadlock checking is ON by default)
- Constant overrides (no temp `.cfg`): `-const Guard=FALSE -const N=4` (alias `-D`, or `Op<-AltOp`)
- Config from stdin: `-config -`
- Sound safety reductions: `-reduce` (all) or `-reduce=sym,dead,por`
- Exact 1-worker trace order: `-deterministic`
- Random / guided simulation: `tlz check --sim num=20000 --depth 200 --seed 1 --guided -json Spec.tla`
- Inductive verification (CTI): `tlz check -json -inductive TypeOK [-inv IndInv] Spec.tla` (also works with `--sim`)
- Spec diff & refinement check: `tlz diff -json [--check-refinement] OldSpec.tla NewSpec.tla`
- Action-coverage test trace generation: `tlz test -json --gen traces/ --coverage-target actions --maxtraces 20 --max-depth 30 Spec.tla`
- Streaming conformance: `./app | tlz test -json --trace - Spec.tla`
- Counterexample diffs & Mermaid: `--trace-diff`, `--dump-trace mermaid out.mmd`

## Exit Codes (Schema 2 `-json`, Schema 3 `-json=agent` on last line of stdout)
- `0`  ok (`"mode":"simulate"` = sampled only, not a proof)
- `10` ASSUME false
- `11` deadlock
- `12` invariant / law violated (or 2-state CTI under `-inductive`)
- `13` liveness / action property / refinement violated
- `14` law-tampered (`.tlz.lock` mismatch or missing with `--require-lock`)
- `15` audit-failed (dead action, unreachable witness, surviving mutants, or unmet coverage gate)
- `20`–`23` non-conforming (`tlz test --cmd`/`--trace`) or log error
- `98` incomplete (`--timeout`, `--max-mem`, `--max-states`, `--max-depth`)
- `150`/`151` setup-error (parse / semantic / `--strict-pack` / config / zig-build)
- `255` runtime evaluation error
