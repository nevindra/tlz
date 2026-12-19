#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TLZ="${TLZ:-$ROOT/zig-out/bin/tlz}"
HARNESS="$ROOT/tests/mbt/marketplace_harness.py"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "[1/9] Testing tlz conform O(1) direct binding on huge domain (1..100000) + Table SurfaceMap..."
cat > "$TMP/BigLedger.tlz" <<'EOF'
spec BigLedger:
  type Id = 1..2
  state:
    ledger : Table[Id, 0..100000] = {=>}
    total  : 0..200000            = 0

  on deposit(id in Id, amt in 1..100000):
    when id not in ledger
    ledger[id] = amt
    total     += amt

  law sum_matches:
    total == sum(ledger.values)

  check small:
    Id = 1..2
EOF

cat > "$TMP/big.jsonl" <<'EOF'
{"state":{"ledger":{},"total":0}}
{"action":"deposit","params":{"id":1,"amt":75000},"state":{"ledger":{"1":75000},"total":75000}}
{"action":"deposit","params":{"id":2,"amt":25000},"state":{"ledger":{"1":75000,"2":25000},"total":100000}}
EOF

OUT="$("$TLZ" conform -json -trace "$TMP/big.jsonl" "$TMP/BigLedger.tlz")"
echo "$OUT" | grep -q '"status":"conforms"' || { echo "Expected conforms, got: $OUT"; exit 1; }

echo "[2/9] Testing tlz conform always_step (action-property) violation (exit 13)..."
cat > "$TMP/Mono.tlz" <<'EOF'
spec Mono:
  state:
    x : 0..5 = 0

  on bump:
    when x < 5
    x += 1

  on regress:
    when x > 0
    x -= 1

  law non_decreasing:
    always_step:
      x' >= x

  check small:
    x = 0
EOF
# Use a simple valid .tlz spec with always_step (no dummy const in check)
cat > "$TMP/Mono.tlz" <<'EOF'
spec Mono:
  const Max = 5
  state:
    x : 0..Max = 0

  on bump:
    when x < Max
    x += 1

  on regress:
    when x > 0
    x -= 1

  law non_decreasing:
    always_step:
      x' >= x

  check small: Max = 5
EOF

cat > "$TMP/mono_bad.jsonl" <<'EOF'
{"state":{"x":0}}
{"action":"bump","state":{"x":1}}
{"action":"regress","state":{"x":0}}
EOF

set +e
OUT="$("$TLZ" conform -json -trace "$TMP/mono_bad.jsonl" "$TMP/Mono.tlz")"
RC=$?
set -e
test "$RC" -eq 13 || { echo "Expected exit 13 for always_step violation, got $RC: $OUT"; exit 1; }
echo "$OUT" | grep -q '"status":"action-property"' || { echo "Expected action-property status: $OUT"; exit 1; }
echo "$OUT" | grep -q '"name":"non_decreasing"' || { echo "Expected non_decreasing name: $OUT"; exit 1; }

echo "[3/9] Testing tlz mbt --cmd on clean Marketplace service with --require-lock..."
mkdir -p "$TMP/market" "$TMP/deep"
cp "$ROOT/tests/tlz/market/LAWS.tlz" "$TMP/market/LAWS.tlz"
cp "$ROOT/tests/tlz/market/model.tlz" "$TMP/market/model.tlz"
"$TLZ" lock -json "$TMP/market/LAWS.tlz" >/dev/null

OUT="$("$TLZ" mbt -json --cmd "python3 $HARNESS" --runs 40 --depth 25 --seed 7 --require-lock "$TMP/market/model.tlz")"
echo "$OUT" | grep -q '"status":"ok"' || { echo "Clean MBT failed: $OUT"; exit 1; }
echo "$OUT" | grep -q '"mode":"mbt"' || { echo "Missing mode=mbt: $OUT"; exit 1; }
echo "$OUT" | grep -q '"action":"duplicate_webhook","fault":true' || { echo "Missing fault coverage entry: $OUT"; exit 1; }

echo "[4/9] Testing tlz mbt --cmd --shrink catching planted over_refund law bug + Mermaid dump + --replay..."
set +e
OUT="$("$TLZ" mbt -json --cmd "python3 $HARNESS --bug over_refund" --runs 60 --depth 30 --seed 1 --shrink --repro-dir "$TMP/repro" -dumpTrace mermaid "$TMP/bug.mmd" "$TMP/market/model.tlz")"
RC=$?
set -e
test "$RC" -eq 12 || { echo "Expected exit 12 (invariant), got $RC: $OUT"; exit 1; }
echo "$OUT" | grep -q '"status":"invariant"' || { echo "Expected invariant status: $OUT"; exit 1; }
echo "$OUT" | grep -q '"flaky":false' || { echo "Expected flaky=false: $OUT"; exit 1; }
test -s "$TMP/bug.mmd" || { echo "Expected Mermaid dump at $TMP/bug.mmd"; exit 1; }
REPRO="$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["reproFile"])' "$OUT")"
test -s "$REPRO" || { echo "Expected saved repro file: $REPRO"; exit 1; }
SHRUNK_STEPS="$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["shrunkSteps"])' "$OUT")"
test "$SHRUNK_STEPS" -le 4 || { echo "Expected shrunk trace <= 4 steps (checkout -> payment_webhook -> partial_refund), got $SHRUNK_STEPS: $OUT"; exit 1; }

# Verify deterministic --replay reproduces exit 12
set +e
ROUT="$("$TLZ" mbt -json --cmd "python3 $HARNESS --bug over_refund" --replay "$REPRO" "$TMP/market/model.tlz")"
RRC=$?
set -e
test "$RRC" -eq 12 || { echo "Expected replay exit 12, got $RRC: $ROUT"; exit 1; }
echo "$ROUT" | grep -q '"status":"invariant"' || { echo "Replay did not reproduce invariant: $ROUT"; exit 1; }

echo "[5/9] Testing tlz mbt --cmd --shrink catching wrong_fee model divergence (laws hold, exit 20 + auto-diagnostics)..."
set +e
OUT="$("$TLZ" mbt -json --cmd "python3 $HARNESS --bug wrong_fee" --runs 60 --depth 30 --seed 3 --shrink --no-repro "$TMP/market/model.tlz")"
RC=$?
set -e
test "$RC" -eq 20 || { echo "Expected exit 20 (non-conforming), got $RC: $OUT"; exit 1; }
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "non-conforming" and d["flaky"] is False, d
dv = d.get("divergence")
assert dv and dv["kind"] == "state-mismatch", d
vars_diff = sorted(x["variable"] for x in dv.get("diff", []))
assert "merchant" in vars_diff and "platform" in vars_diff, dv
assert "expectedState" in dv, dv
' "$OUT"

# Also verify guard-violated divergence includes failedGuards on disabled-action replay
cat > "$TMP/bad_guard.jsonl" <<'EOF'
{"op":"reset","seed":1}
{"op":"action","name":"fulfill","args":{"id":1,"actor":"m1"}}
EOF
set +e
GOUT="$("$TLZ" mbt -json --cmd "python3 $HARNESS" --replay "$TMP/bad_guard.jsonl" --no-repro "$TMP/market/model.tlz")"
GRC=$?
set -e
test "$GRC" -eq 20 || { echo "Expected exit 20 on disabled-action replay, got $GRC: $GOUT"; exit 1; }
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "non-conforming", d
dv = d.get("divergence")
assert dv and dv["kind"] == "guard-violated", d
assert len(dv.get("failedGuards", [])) >= 1, dv
' "$GOUT"

echo "[6/9] Testing tlz mbt --cmd --shrink flake detection on non-deterministic harness..."
set +e
OUT="$("$TLZ" mbt -json --cmd "python3 $HARNESS --bug flaky" --runs 60 --depth 30 --seed 1 --shrink --no-repro "$TMP/market/model.tlz")"
RC=$?
set -e
test "$RC" -eq 12 || { echo "Expected exit 12 on flaky bug, got $RC: $OUT"; exit 1; }
echo "$OUT" | grep -q '"flaky":true' || { echo "Expected flaky=true detection: $OUT"; exit 1; }

echo "[7/9] Testing tlz mbt --http transport (clean pass + planted bug)..."
PORT_OK="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
python3 "$HARNESS" --http "$PORT_OK" &
PID_OK=$!
trap 'kill $PID_OK 2>/dev/null || true; rm -rf "$TMP"' EXIT
sleep 0.3

OUT="$("$TLZ" mbt -json --http "http://127.0.0.1:$PORT_OK/mbt" --runs 25 --depth 20 --seed 9 --no-repro "$TMP/market/model.tlz")"
echo "$OUT" | grep -q '"status":"ok"' || { echo "HTTP MBT clean run failed: $OUT"; exit 1; }
kill "$PID_OK" 2>/dev/null || true
wait "$PID_OK" 2>/dev/null || true

PORT_BUG="$(python3 -c 'import socket; s=socket.socket(); s.bind(("127.0.0.1",0)); print(s.getsockname()[1]); s.close()')"
python3 "$HARNESS" --bug over_refund --http "$PORT_BUG" &
PID_BUG=$!
trap 'kill $PID_BUG 2>/dev/null || true; rm -rf "$TMP"' EXIT
sleep 0.3

set +e
OUT="$("$TLZ" mbt -json --http "http://127.0.0.1:$PORT_BUG/mbt" --runs 50 --depth 25 --seed 1 --shrink --no-repro "$TMP/market/model.tlz")"
RC=$?
set -e
kill "$PID_BUG" 2>/dev/null || true
wait "$PID_BUG" 2>/dev/null || true
test "$RC" -eq 12 || { echo "Expected HTTP MBT exit 12, got $RC: $OUT"; exit 1; }
echo "$OUT" | grep -q '"status":"invariant"' || { echo "Expected HTTP MBT invariant status: $OUT"; exit 1; }

echo "[8/9] Testing compiled & interpreted tlz sim -guided on deep sequential bug..."
cat > "$TMP/deep/DeepBug.tlz" <<'EOF'
spec DeepBug:
  const N = 8
  state:
    stage : 0..N = 0

  on advance(k in 0..N):
    if stage == k and stage < N:
      stage += 1
    else:
      stage = 0

  law never_reaches_n:
    stage < N

  check small: N = 8
EOF

set +e
OUT_I="$("$TLZ" sim -interp -guided -json -num 400 -depth 30 -seed 1 -deadlock "$TMP/deep/DeepBug.tlz")"
RC_I=$?
set -e
test "$RC_I" -eq 12 || { echo "Expected interp -guided exit 12, got $RC_I: $OUT_I"; exit 1; }
echo "$OUT_I" | grep -q '"guided":true' || { echo "Missing guided=true in interp sim: $OUT_I"; exit 1; }
echo "$OUT_I" | grep -q '"coverageBuckets":' || { echo "Missing coverageBuckets in interp sim: $OUT_I"; exit 1; }

set +e
OUT_C="$("$TLZ" sim -compiled -guided -json -num 400 -depth 30 -seed 1 -deadlock "$TMP/deep/DeepBug.tlz")"
RC_C=$?
set -e
test "$RC_C" -eq 12 || { echo "Expected compiled -guided exit 12, got $RC_C: $OUT_C"; exit 1; }
echo "$OUT_C" | grep -q '"path":"compiled"' || { echo "Expected compiled path: $OUT_C"; exit 1; }
echo "$OUT_C" | grep -q '"guided":true' || { echo "Missing guided=true in compiled sim: $OUT_C"; exit 1; }
echo "$OUT_C" | grep -q '"coverageBuckets":' || { echo "Missing coverageBuckets in compiled sim: $OUT_C"; exit 1; }

echo "[9/9] Testing MCP tlz_test (and legacy tlz_mbt/tlz_simulate), guided=true, and tlz guide --mbt..."
"$TLZ" guide --mbt | grep -q "tlz test --cmd" || { echo "guide --mbt missing tlz test docs"; exit 1; }

MCP_OUT="$(printf '%s\n%s\n%s\n%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}' \
  '{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}' \
  "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"tools/call\",\"params\":{\"name\":\"tlz_mbt\",\"arguments\":{\"spec\":\"$TMP/market/model.tlz\",\"cmd\":\"python3 $HARNESS\",\"runs\":15,\"depth\":15,\"seed\":1,\"noRepro\":true}}}" \
  "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"tools/call\",\"params\":{\"name\":\"tlz_simulate\",\"arguments\":{\"spec\":\"$TMP/deep/DeepBug.tlz\",\"num\":400,\"depth\":30,\"seed\":1,\"guided\":true,\"noDeadlock\":true}}}" \
  | "$TLZ" mcp)"
echo "$MCP_OUT" | grep -q '"name":"tlz_test"' || { echo "MCP tools/list missing tlz_test"; exit 1; }
echo "$MCP_OUT" | grep -q '"mode":"mbt"' || { echo "MCP tlz_mbt call failed: $MCP_OUT"; exit 1; }
echo "$MCP_OUT" | grep -q '"guided":true' || { echo "MCP tlz_simulate guided failed: $MCP_OUT"; exit 1; }

echo "[10/11] Testing issue #90: tlz conform coverage gates (--require-all-actions / --require-all-fields / --require-witnesses)..."
cat > "$TMP/WitSpec.tlz" <<'EOF'
spec WitSpec:
  const Max = 3
  state:
    x : 0..Max = 0
    y : 0..Max = 0

  on inc_x:
    when x < Max
    x += 1

  on inc_y:
    when y < Max
    y += 1

  witness reached_both:
    x >= 1 and y >= 1

  law bounded:
    x <= Max and y <= Max

  check small: Max = 3
EOF

# Partial trace: only calls inc_x, omits field y, never reaches witness reached_both
cat > "$TMP/partial.jsonl" <<'EOF'
{"state":{"x":0}}
{"action":"inc_x","state":{"x":1}}
EOF

set +e
COUT="$("$TLZ" conform -json --require-all-actions --require-all-fields --require-witnesses -trace "$TMP/partial.jsonl" "$TMP/WitSpec.tlz")"
CRC=$?
set -e
test "$CRC" -eq 15 || { echo "Expected exit 15 for unmet conform coverage gates, got $CRC: $COUT"; exit 1; }
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "audit-failed", d
cov = d["coverage"]
assert cov["missingActions"] == ["inc_y"], cov
assert cov["missingFields"] == ["y"], cov
assert cov["missingWitnesses"] == ["reached_both"], cov
' "$COUT"

# Complete trace: calls both actions, logs both fields, reaches witness
cat > "$TMP/full.jsonl" <<'EOF'
{"state":{"x":0,"y":0}}
{"action":"inc_x","state":{"x":1,"y":0}}
{"action":"inc_y","state":{"x":1,"y":1}}
EOF

COUT_OK="$("$TLZ" conform -json --require-all-actions --require-all-fields --require-witnesses -trace "$TMP/full.jsonl" "$TMP/WitSpec.tlz")"
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "conforms", d
cov = d["coverage"]
assert cov["actionsCovered"] == 2 and cov["actionsTotal"] == 2 and cov["missingActions"] == [], cov
assert cov["fieldsCovered"] == 2 and cov["fieldsTotal"] == 2 and cov["missingFields"] == [], cov
assert cov["witnessesReached"] == 1 and cov["witnessesTotal"] == 1 and cov["missingWitnesses"] == [], cov
' "$COUT_OK"

echo "[11/11] Testing issue #90: tlz mbt --guided + coverage gates (--require-all-actions / --require-all-fields / --require-witnesses) + MCP..."
# Shallow 1-step MBT run MUST fail --require-all-actions & --require-witnesses with exit 15
set +e
MOUT_FAIL="$("$TLZ" mbt -json --cmd "python3 $HARNESS" --runs 1 --depth 1 --seed 1 --no-repro --require-all-actions --require-witnesses "$TMP/market/model.tlz")"
MRC=$?
set -e
test "$MRC" -eq 15 || { echo "Expected exit 15 for unmet MBT coverage gate, got $MRC: $MOUT_FAIL"; exit 1; }
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "audit-failed" and d["mode"] == "mbt", d
cs = d["coverageSummary"]
assert len(cs["missingActions"]) > 0, cs
assert len(cs["missingWitnesses"]) > 0, cs
' "$MOUT_FAIL"

# Guided MBT run with moderate budget passes all coverage gates (actions, observable fields, and witnesses!)
MOUT_OK="$("$TLZ" mbt -json --cmd "python3 $HARNESS" --guided --runs 30 --depth 25 --seed 7 --no-repro --require-lock --require-all-actions --require-all-fields --require-witnesses "$TMP/market/model.tlz")"
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "ok" and d["guided"] is True and d["coverageBuckets"] > 0, d
cs = d["coverageSummary"]
assert cs["missingActions"] == [], cs
assert cs["missingFields"] == [], cs
assert cs["missingWitnesses"] == [], cs
assert cs["witnessesTotal"] > 0 and cs["witnessesReached"] == cs["witnessesTotal"], cs
' "$MOUT_OK"

# Verify MCP tlz_conform and tlz_mbt expose new flags cleanly
MCP_90="$(printf '%s\n%s\n%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}' \
  "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":\"tlz_conform\",\"arguments\":{\"spec\":\"$TMP/WitSpec.tlz\",\"trace\":\"$TMP/full.jsonl\",\"requireAllActions\":true,\"requireAllFields\":true,\"requireWitnesses\":true}}}" \
  "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"tools/call\",\"params\":{\"name\":\"tlz_mbt\",\"arguments\":{\"spec\":\"$TMP/market/model.tlz\",\"cmd\":\"python3 $HARNESS\",\"runs\":25,\"depth\":20,\"seed\":7,\"guided\":true,\"noRepro\":true,\"requireAllActions\":true,\"requireAllFields\":true,\"requireWitnesses\":true,\"maxMem\":\"50%\"}}}" \
  | "$TLZ" mcp)"
echo "$MCP_90" | grep -q '"witnessesReached":1' || { echo "MCP tlz_conform coverage gate failed: $MCP_90"; exit 1; }
echo "$MCP_90" | grep -q '"coverageBuckets":' || { echo "MCP tlz_mbt guided/gates failed: $MCP_90"; exit 1; }

echo "ALL PHASE 2 (v0.7.0) ACTIVE MBT, SHRINKER, GUIDED SIM & COVERAGE GATE TESTS PASSED!"
