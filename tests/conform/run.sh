#!/usr/bin/env bash
# Compares `tlz conform` with `everystate conform` on the cases in cases.txt:
# exit code, the first line of the text output, and for -json the status, message
# and the observation / ignored / matched / candidates counts.
# Extra private cases can go in cases.local.txt (git-ignored).
# Usage: tests/conform/run.sh   (needs zig-out/bin/tlz and everystate in PATH)
D="$(cd "$(dirname "$0")" && pwd)"
T="${TLZ:-$D/../../zig-out/bin/tlz}"
cd "$D"
fail=0
num() { grep -o "\"$1\":[0-9]*" | head -1 | cut -d: -f2; }
while read -r spec cfg log flags; do
  [ -z "$spec" ] && continue
  case "$spec" in \#*) continue;; esac
  f="logs/$log"; [ -f "$f" ] || f="logs/$log.jsonl"
  for fmt in text json; do
    j=""; [ $fmt = json ] && j="-json"
    to=$($T conform $j $flags -config $cfg.cfg -trace "$f" $spec.tla 2>&1); tc=$?
    eo=$(everystate conform $j $flags -config $cfg.cfg -trace "$f" $spec.tla 2>&1); ec=$?
    ok=1
    [ "$tc" = "$ec" ] || ok=0
    if [ $fmt = text ]; then
      [ "$(echo "$to" | head -1)" = "$(echo "$eo" | head -1)" ] || ok=0
    else
      for k in status observations ignored matched; do
        a=$(echo "$to" | grep -o "\"$k\":[^,}]*" | head -1); b=$(echo "$eo" | grep -o "\"$k\":[^,}]*" | head -1)
        [ "$a" = "$b" ] || ok=0
      done
      [ "$(echo "$to" | num candidates)" = "$(echo "$eo" | num candidates)" ] || ok=0
      [ "$(echo "$to" | grep -o '"message":"[^"]*"' | head -1)" = "$(echo "$eo" | grep -o '"message":"[^"]*"' | head -1)" ] || ok=0
    fi
    if [ $ok = 1 ]; then echo "ok    $spec $log $flags $fmt exit=$tc"; else
      echo "FAIL  $spec $log $flags $fmt tlz=$tc everystate=$ec"
      echo "  tlz:        $(echo "$to" | head -1 | cut -c1-200)"
      echo "  everystate: $(echo "$eo" | head -1 | cut -c1-200)"
      fail=1
    fi
  done
done < <(cat cases.txt cases.local.txt 2>/dev/null)
[ $fail = 0 ] && echo "ALL OK" || { echo "FAILURES"; exit 1; }
