#!/usr/bin/env bash
# Stage 4 tests: CONSTRAINT / ACTION_CONSTRAINT, ASSUME, -coverage, TLC operators.
# Usage: tests/stage4/run.sh   (needs zig-out/bin/tlz; compares with `everystate` when installed)
# Columns: spec cfg expected-exit expected-"gen dist" ("-" = not checked) modes
D="$(cd "$(dirname "$0")" && pwd)"
T="$D/../../zig-out/bin/tlz"
export TLZ_CACHE="${TLZ_CACHE:-$D/.cache}"
cd "$D"
fail=0
check() { # spec cfg want_exit want_counts mode
  local spec=$1 cfg=$2 want=$3 counts=$4 mode=$5
  local flags="-workers 4" ; [ "$mode" != hybrid ] && flags="$flags -$mode"
  out=$($T $flags -config "$cfg.cfg" "$spec.tla" 2>&1); code=$?
  g=$(echo "$out" | grep -oE '[0-9]+ states generated' | tail -1 | cut -d' ' -f1)
  d=$(echo "$out" | grep -oE '[0-9]+ distinct states found' | tail -1 | cut -d' ' -f1)
  ok=1
  [ "$code" = "$want" ] || ok=0
  [ "$counts" = "-" ] || [ "$counts" = "$g $d" ] || ok=0
  if [ $ok = 1 ]; then echo "ok    $spec/$cfg $mode exit=$code ${g:-} ${d:-}"; else echo "FAIL  $spec/$cfg $mode want exit=$want '$counts' got exit=$code '$g $d'"; fail=1; fi
  if [ "$mode" = interp ] && [ "$code" = 0 ] && command -v everystate >/dev/null; then
    eo=$(everystate -workers 1 -config "$cfg.cfg" "$spec.tla" 2>&1)
    eg=$(echo "$eo" | grep -oE '[0-9]+ states generated' | tail -1 | cut -d' ' -f1)
    ed=$(echo "$eo" | grep -oE '[0-9]+ distinct states found' | tail -1 | cut -d' ' -f1)
    [ "$eg $ed" = "$g $d" ] && echo "      = everystate ($eg $ed)" || { echo "FAIL  everystate says '$eg $ed'"; fail=1; }
  fi
}
while read -r spec cfg want counts modes; do
  [ -z "$spec" ] && continue
  case "$spec" in \#*) continue;; esac
  for m in ${modes//,/ }; do check "$spec" "$cfg" "$want" "$(echo "$counts" | tr '_' ' ')" "$m"; done
done <<'CASES'
# spec cfg exit gen_dist modes
Con Con1 0 31_15 interp,compiled,hybrid
Con Con2 0 85_44 interp,compiled,hybrid
Con Con4 0 29_14 interp,compiled,hybrid
Con T2 0 31_15 interp,compiled
Con T3 0 1_0 interp,compiled
Con Con3 12 - interp,compiled,hybrid
Con T1 12 - interp,compiled
Con T4 12 - interp,compiled
Ass Ass_ok 0 2_1 interp,compiled,hybrid
Ass Ass_bad 10 - interp,compiled,hybrid
Ass2 Ass2 10 - interp,hybrid
Cov Cov 0 6_4 interp,hybrid
Tlc Tlc 0 3_3 interp,hybrid
Tlc2 Tlc2 0 18_12 interp,hybrid
Tlc3 Tlc3 255 - interp,hybrid
CASES
# -compiled must refuse (exit 150) specs that use TLC operators it does not support
$T -compiled Tlc2.tla >/dev/null 2>&1; [ $? = 150 ] && echo "ok    Tlc2 -compiled refused (150)" || { echo "FAIL  Tlc2 -compiled should exit 150"; fail=1; }
# coverage: warns about the action that never fired; JSON carries it too
o=$($T -coverage 5 -workers 2 Cov.tla 2>&1); echo "$o" | grep -q "Never> was never enabled" && echo "ok    coverage warns (text)" || { echo "FAIL  coverage text"; fail=1; }
o=$($T -coverage -json Cov.tla 2>&1); echo "$o" | grep -q '"neverEnabled":\["Never"\]' && echo "ok    coverage json" || { echo "FAIL  coverage json"; fail=1; }
o=$($T -coverage -compiled Cov.tla 2>&1); [ $? = 151 ] && echo "ok    -coverage -compiled refused (151)" || { echo "FAIL  -coverage -compiled"; fail=1; }
# counterexample steps name the action (interpreter)
o=$($T -interp -config Con3.cfg Con.tla 2>&1); echo "$o" | grep -q "State 2: <IncX>" && echo "ok    trace action names" || { echo "FAIL  trace action names"; fail=1; }
# JSON for a failed ASSUME
o=$($T -json -config Ass_bad.cfg Ass.tla 2>&1); echo "$o" | grep -q '"status":"assumption"' && echo "ok    assume json" || { echo "FAIL  assume json"; fail=1; }
[ $fail = 0 ] && echo "ALL OK" || { echo "SOME FAILED"; exit 1; }
