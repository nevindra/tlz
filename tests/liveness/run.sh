#!/usr/bin/env bash
# Early liveness detection: Early.tla has ~320k states and a fair violation of <>Done
# reachable in a few steps. tlz must exit 13 like everystate, and (early stop) must
# not explore the whole graph. Checked on the interpreter and on the compiled path
# (-interp / -compiled), which must agree. Usage: tests/liveness/run.sh   (needs zig-out/bin/tlz and zig)
D="$(cd "$(dirname "$0")" && pwd)"
T="$D/../../zig-out/bin/tlz"
cd "$D"
fail=0
for mode in -interp -compiled; do
  out=$($T $mode -workers 4 -config Early.cfg Early.tla 2>&1); code=$?
  d=$(echo "$out" | grep -oE '[0-9]+ distinct states found' | tail -1 | cut -d' ' -f1)
  echo "tlz $mode: exit=$code distinct=$d"
  [ "$code" = 13 ] || { echo "FAIL tlz $mode exit $code, want 13"; fail=1; }
  [ "${d:-0}" -lt 320000 ] || { echo "FAIL $mode: no early stop (distinct=$d of 320000)"; fail=1; }
  echo "$out" | grep -q "Property .* is violated" || { echo "FAIL $mode: no property named in the output"; fail=1; }
  echo "$out" | grep -qE "^(Back to state|Stuttering)" || { echo "FAIL $mode: no lasso in the output"; fail=1; }
done
if command -v everystate >/dev/null; then
  eo=$(everystate -workers 4 -config Early.cfg Early.tla 2>&1); ec=$?
  echo "everystate: exit=$ec distinct=$(echo "$eo" | grep -oE '[0-9]+ distinct states found' | tail -1 | cut -d' ' -f1)"
  [ "$ec" = 13 ] || { echo "FAIL everystate exit $ec"; fail=1; }
fi
# a variant where Stall never fires: the property holds and the whole graph is checked
mkdir -p "$D/.tmp" && sed 's/MODULE Early/MODULE EarlyOk/; s/^Stall == .*/Stall == FALSE \/\\ UNCHANGED <<x, y, stuck>>/' Early.tla > "$D/.tmp/EarlyOk.tla" && cp Early.cfg "$D/.tmp/EarlyOk.cfg"
cd "$D/.tmp"
for mode in -interp -compiled; do
  out=$($T $mode -workers 4 -config EarlyOk.cfg EarlyOk.tla 2>&1); code=$?
  echo "tlz $mode (holds): exit=$code $(echo "$out" | grep -oE '[0-9]+ distinct states found' | tail -1)"
  [ "$code" = 0 ] || { echo "FAIL $mode: holding property gave exit $code, want 0"; fail=1; }
done
cd "$D"; rm -rf "$D/.tmp"
# more distinct edge masks than one byte can number
for mode in -interp -compiled; do
  for c in "Masks 0" "MasksAll 13" "MasksNested 13"; do
    [ "$mode $c" = "-compiled MasksNested 13" ] && continue # interpreter only
    set -- $c
    $T $mode -workers 4 -config $1.cfg Masks.tla >/dev/null 2>&1; code=$?
    echo "tlz $mode $1: exit=$code"
    [ "$code" = "$2" ] || { echo "FAIL $mode $1: exit $code, want $2"; fail=1; }
  done
done
# a VIEW that merges states that are not alike: the trace is a behaviour of the spec
# (View), or says that it may not be (ViewCycle: without the VIEW the property holds)
for mode in -interp -compiled; do
  $T -json $mode -workers 4 -config View.cfg View.tla 2>/dev/null | tail -1 | python3 -c '
import json, sys
r = json.load(sys.stdin)
assert r["status"] == "liveness" and r["loopTo"] == -1 and "hint" not in r, r
t = [(s["state"]["c"], s["state"]["last"] - 1) for s in r["trace"]]
can = lambda c, last, i: c[i] < 5 and (i != last or c[i] < 2)
for (a, la), (b, lb) in zip(t, t[1:]):
    assert can(a, la, lb) and b == [x + (i == lb) for i, x in enumerate(a)], (a, la, b, lb)
assert not any(can(*t[-1], i) for i in range(5)), t[-1]' && echo "tlz $mode View: ok" || { echo "FAIL $mode View"; fail=1; }
  $T -json $mode -config ViewCycle.cfg ViewCycle.tla 2>/dev/null | tail -1 | python3 -c '
import json, sys
r = json.load(sys.stdin)
assert r["status"] == "liveness" and "VIEW" in r["hint"] and len(r["trace"]) == 3, r' && echo "tlz $mode ViewCycle: ok" || { echo "FAIL $mode ViewCycle"; fail=1; }
done
# properties with a CONSTRAINT (the verdicts and counts are TLC's)
for mode in "-interp -workers 1" "-interp -workers 4" -compiled; do
  for c in "Grows ok" "Beyond ok" "Flips ok" "Action ok" "Forward ok" "ByOne action-property Leap" "Never invariant Up"; do
    set -- $c
    $T -json $mode -config Bound$1.cfg Bound.tla 2>/dev/null | tail -1 | WANT="$2" LAST="$3" MODE="$mode" python3 -c '
import json, os, sys
r = json.load(sys.stdin)
assert r["status"] == os.environ["WANT"], r
assert r["path"] == ("compiled" if "compiled" in os.environ["MODE"] else "interp"), r
if r["status"] == "ok": assert (r["generated"], r["distinct"]) == (19, 8), r
else: assert len(r["trace"]) == 5 and r["trace"][-1]["action"] == os.environ["LAST"], r' && echo "tlz $mode Bound$1: ok" || { echo "FAIL $mode Bound$1"; fail=1; }
  done
done
[ $fail = 0 ] && echo "ALL OK" || exit 1
