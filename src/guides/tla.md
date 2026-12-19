# tlz guide --tla — TLA+ Checking & Agent Workflow Reference

## Core Agent Loop
```sh
tlz lint -json Spec.tla                             # static check before searching
tlz check -json -timeout 120 Spec.tla               # hybrid check (interp <2s, else native Zig AOT)
tlz check -json --strict-pack -compiled Spec.tla    # verify 100% packed fast path (no boxed rt.Val)
tlz eval -json --why-not Spec.tla 'Act' -state '...' # pinpoint failing guard conjuncts
tlz audit -json --mutate Spec.tla                   # dead-action + single-binary mutation score
```

## Flag Cheat Sheet
- Fast small specs: `tlz -json -interp -timeout 30 Spec.tla`
- Parallel CI / `t.Parallel()`: `tlz -json -interp -workers 1 -timeout 30 Spec.tla`
- Large specs (warm cache): `tlz -json -compiled -timeout 120 Spec.tla`
- Constant overrides (no temp `.cfg`): `-const Guard=FALSE -const N=4` (alias `-D`, or `Op<-AltOp`)
- Config from stdin: `-config -`
- Sound safety reductions: `-reduce` (all) or `-reduce=sym,dead,por`
- Exact 1-worker trace order: `-deterministic`
- Random simulation: `tlz sim -json -num 20000 -depth 200 -seed 1 Spec.tla`
- Inductive verification (CTI): `tlz check -json -inductive TypeOK [-inv IndInv] Spec.tla` (also works with `-simulate`)
- Spec diff & refinement check: `tlz diff -json [--check-refinement] OldSpec.tla NewSpec.tla`
- Action-coverage test trace generation: `tlz testgen -json -coverage-target actions -maxtraces 20 -maxdepth 30 -out traces/ Spec.tla`
- Streaming conformance: `./app | tlz conform -json -trace - Spec.tla`
- Counterexample diffs & Mermaid: `-trace-diff`, `-dumpTrace mermaid out.mmd`

## Exit Codes (Schema 2 JSON on last line of stdout)
- `0`  ok
- `10` ASSUME false
- `11` deadlock
- `12` invariant / law violated
- `13` liveness / action property violated
- `14` law-tampered (`.tlz.lock` mismatch or missing with `--require-lock`)
- `15` audit-failed (dead action, unreachable witness, or surviving mutants)
- `20` non-conforming (`tlz conform`)
- `98` incomplete (`-timeout`, `-maxstates`, `-maxdepth`)
- `150`/`151` setup-error (parse / semantic / `--strict-pack` / config)
- `255` runtime evaluation error
