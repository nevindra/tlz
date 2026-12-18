#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
TLZ="$ROOT/zig-out/bin/tlz"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

echo "[1/8] Testing tlz guide..."
"$TLZ" guide | grep -q "Lean .tlz v0.1 Reference"
"$TLZ" guide | grep -q "union({a, b})"
"$TLZ" guide | grep -q "i in Id"
"$TLZ" guide | grep -q "min_check: Id.len >= 3"
"$TLZ" guide --tla | grep -q "TLA+ Checking"
"$TLZ" guide --mbt | grep -q "Active MBT"
"$TLZ" guide -json | python3 -c 'import sys,json; d=json.load(sys.stdin); assert d["status"]=="ok" and d["schema"]==2 and d["topic"]=="tlz"'

echo "[2/8] Testing TwoPhase.tlz (interp == compiled --strict-pack == --emit-tla == fmt)..."
j_i=$("$TLZ" check -json -deadlock -interp "$ROOT/tests/tlz/TwoPhase.tlz" | tail -1)
j_c=$("$TLZ" check -json -deadlock -compiled --strict-pack "$ROOT/tests/tlz/TwoPhase.tlz" | tail -1)
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "ok" and b["status"] == "ok", (a, b)
assert a["distinct"] == 80 and b["distinct"] == 80, (a, b)
assert a["generated"] == b["generated"] == 178, (a, b)
' "$j_i" "$j_c"

# Profile large
j_l=$("$TLZ" check -json -deadlock -profile large -compiled --strict-pack "$ROOT/tests/tlz/TwoPhase.tlz" | tail -1)
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="ok" and d["distinct"]>80, d' "$j_l"

# --emit-tla parity
"$TLZ" --emit-tla -out "$TMP/emit_tp" "$ROOT/tests/tlz/TwoPhase.tlz" >/dev/null
j_tla=$("$TLZ" check -json -deadlock -compiled --strict-pack "$TMP/emit_tp/TwoPhase.tla" | tail -1)
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="ok" and d["distinct"]==80 and d["generated"]==178, d' "$j_tla"

# tlz fmt round-trip
"$TLZ" fmt "$ROOT/tests/tlz/TwoPhase.tlz" > "$TMP/TwoPhase.fmt.tlz"
j_fmt=$("$TLZ" check -json -deadlock -interp "$TMP/TwoPhase.fmt.tlz" | tail -1)
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="ok" and d["distinct"]==80, d' "$j_fmt"

echo "[3/8] Testing split LAWS.tlz + model.tlz (Marketplace + Table + lock + tamper + SurfaceMap)..."
mkdir -p "$TMP/mkt"
cp "$ROOT/tests/tlz/market/LAWS.tlz" "$ROOT/tests/tlz/market/model.tlz" "$TMP/mkt/"

# Missing lock with --require-lock must exit 14
set +e
j_nolock=$("$TLZ" check -json -deadlock --require-lock "$TMP/mkt/model.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 14
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="law-tampered", d' "$j_nolock"

# Lock & verify
"$TLZ" lock -json "$TMP/mkt/LAWS.tlz" | python3 -c 'import sys,json; d=json.load(sys.stdin); assert d["status"]=="ok" and d["laws"]==3'
j_mi=$("$TLZ" check -json -deadlock --require-lock -interp "$TMP/mkt/model.tlz" | tail -1)
j_mc=$("$TLZ" check -json -deadlock --require-lock -compiled --strict-pack "$TMP/mkt/model.tlz" | tail -1)
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "ok" and b["status"] == "ok", (a, b)
assert a["distinct"] == b["distinct"] == 11393, (a, b)
assert a["generated"] == b["generated"] == 35681, (a, b)
' "$j_mi" "$j_mc"

# --emit-tla parity on Marketplace
"$TLZ" --emit-tla -out "$TMP/emit_mkt" "$TMP/mkt/model.tlz" >/dev/null
j_mtla=$("$TLZ" check -json -deadlock -compiled --strict-pack "$TMP/emit_mkt/Marketplace.tla" | tail -1)
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="ok" and d["distinct"]==11393 and d["generated"]==35681, d' "$j_mtla"

# tlz explain
"$TLZ" explain -json "$TMP/mkt/model.tlz" | python3 -c '
import sys, json
d = json.load(sys.stdin)
assert d["status"] == "ok" and d["locked"] is True and d["lockOk"] is True
assert len(d["laws"]) == 3 and d["witnesses"][0]["status"] == "reachable"
assert "flowchart TD" in d["mermaid"]
'

# min_check ASSUME enforcement (InitStock=1 violates Buyer.len >= 2 and InitStock >= 2)
set +e
"$TLZ" check -json -deadlock -const InitStock=1 -interp "$TMP/mkt/model.tlz" >/dev/null
rc=$?
set -e
test "$rc" -eq 10

# Tamper test 1: weaken a law in LAWS.tlz -> exit 14
sed -i 's/o.refunded <= o.paid/o.refunded <= 999/' "$TMP/mkt/LAWS.tlz"
set +e
j_tamp=$("$TLZ" check -json -deadlock --require-lock "$TMP/mkt/model.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 14
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="law-tampered" and d["tampered"]=="no_over_refund", d' "$j_tamp"

# Restore LAWS.tlz; Tamper test 2: add unapproved constraint in model.tlz under --require-lock -> exit 14
cp "$ROOT/tests/tlz/market/LAWS.tlz" "$TMP/mkt/LAWS.tlz"
printf '\n  constraint:\n    escrow == 0\n' >> "$TMP/mkt/model.tlz"
set +e
j_tamp2=$("$TLZ" check -json -deadlock --require-lock "$TMP/mkt/model.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 14
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="law-tampered" and d["tampered"]=="constraint", d' "$j_tamp2"

# SurfaceMap test: plant fulfill bug (use o.paid instead of o.paid - o.refunded) -> catches money_conservation + clean sparse `orders` JSON!
cp "$ROOT/tests/tlz/market/model.tlz" "$TMP/mkt/model.tlz"
sed -i 's/let remaining = o.paid - o.refunded/let remaining = o.paid/' "$TMP/mkt/model.tlz"
set +e
j_bug=$("$TLZ" check -json -deadlock -interp "$TMP/mkt/model.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 12
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "invariant" and d["name"] in ("TypeOK", "money_conservation"), d
# SurfaceMap: initial orders must be clean empty {} with no __present/__val internals!
s0 = d["trace"][0]["state"]["orders"]
assert s0 == {}, f"expected clean empty table, got {s0}"
s_last = d["trace"][-1]["state"]["orders"]
assert "1" in s_last and s_last["1"]["status"] == "fulfilled", s_last
assert "__present" not in json.dumps(s_last), f"leaked __present in {s_last}"
' "$j_bug"

echo "[4/8] Testing JobQueue.tlz (Seq, pick, constraint, record spread) & BatchCron.tlz (for..where, step, either/or, swap)..."
j_ji=$("$TLZ" check -json -deadlock -interp "$ROOT/tests/tlz/JobQueue.tlz" | tail -1)
j_jc=$("$TLZ" check -json -deadlock -compiled "$ROOT/tests/tlz/JobQueue.tlz" | tail -1)
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "ok" and b["status"] == "ok", (a, b)
assert a["distinct"] == b["distinct"] and a["distinct"] > 10, (a, b)
' "$j_ji" "$j_jc"

j_bi=$("$TLZ" check -json -deadlock -interp "$ROOT/tests/tlz/BatchCron.tlz" | tail -1)
j_bc=$("$TLZ" check -json -deadlock -compiled --strict-pack "$ROOT/tests/tlz/BatchCron.tlz" | tail -1)
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "ok" and b["status"] == "ok", (a, b)
assert a["distinct"] == b["distinct"] and a["distinct"] > 10, (a, b)
' "$j_bi" "$j_bc"

echo "[5/8] Testing single-binary tlz audit --mutate..."
set +e
j_aud=$("$TLZ" audit -json --mutate -deadlock "$ROOT/tests/tlz/TwoPhase.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 15
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "audit-failed", d
assert d["deadActions"] == [], d
assert d["mutation"]["path"] == "compiled-single-bin", d
assert d["mutation"]["killed"] >= 4 and d["mutation"]["survived"] >= 1, d
' "$j_aud"

echo "[6/8] Testing negative static & --strict-pack checks..."
# 6a. Unbounded Nat in state
cat > "$TMP/bad_nat.tlz" <<'EOF'
spec BadNat:
  state:
    x : Nat = 0
  on inc:
    x += 1
EOF
out=$("$TLZ" check -json "$TMP/bad_nat.tlz" || true)
echo "$out" | grep -q "explicit finite bounds"

# 6b. `when` after mutation
cat > "$TMP/bad_when.tlz" <<'EOF'
spec BadWhen:
  state:
    x : 0..5 = 0
  on inc:
    x += 1
    when x < 5
EOF
out=$("$TLZ" check -json "$TMP/bad_when.tlz" || true)
echo "$out" | grep -q "cannot appear after a state mutation"

# 6c. Non-tail `if:`
cat > "$TMP/bad_if.tlz" <<'EOF'
spec BadIf:
  state:
    x : 0..5 = 0
  on inc:
    if x < 3:
      x += 1
    else:
      noop
    x += 1
EOF
out=$("$TLZ" check -json "$TMP/bad_if.tlz" || true)
echo "$out" | grep -q "tail position"

# 6d. Unreachable witness -> exit 15
cat > "$TMP/bad_wit.tlz" <<'EOF'
spec BadWit:
  state:
    x : 0..5 = 0
  on inc:
    when x < 2
    x += 1
  witness never_five: x == 5
  law ok: x <= 2
EOF
set +e
j_bw=$("$TLZ" check -json -deadlock "$TMP/bad_wit.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 15
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="audit-failed" and d["kind"]=="unreachable-witness", d' "$j_bw"

# 6e. --strict-pack fails on dynamic Seq (JobQueue has Seq[Job, max: 3]) -> exit 150
set +e
j_sp=$("$TLZ" check -json -deadlock -compiled --strict-pack "$ROOT/tests/tlz/JobQueue.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 150
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="setup-error" and "--strict-pack failed" in d["message"], d' "$j_sp"

echo "[7/8] Testing MCP tools (tlz_guide, tlz_audit, tlz_explain, tlz_lock_status; NO tlz_lock)..."
mcp_out=$(printf '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}\n{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}\n{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tlz_guide","arguments":{"topic":"tlz"}}}\n' | "$TLZ" mcp)
python3 -c '
import sys, json
lines = [json.loads(l) for l in sys.stdin.read().strip().splitlines() if l.strip()]
tools = [t["name"] for t in lines[1]["result"]["tools"]]
for req in ["tlz_guide", "tlz_audit", "tlz_explain", "tlz_lock_status", "tlz_check"]:
    assert req in tools, f"missing {req} in {tools}"
assert "tlz_lock" not in tools, "SECURITY VIOLATION: tlz_lock must NOT be exposed in MCP!"
g = lines[2]["result"]["structuredContent"]
assert g["status"] == "ok" and "Lean .tlz v0.1 Reference" in g["guide"]
' <<< "$mcp_out"

echo "[8/8] Testing Table reset/pure params (--strict-pack) & tlz lint on .tlz..."
cat > "$TMP/TablePure.tlz" <<'EOF'
spec TablePure:
  symmetric Id
  type Kind = :near | :far

  state:
    stops : Table[Id, Kind] = {=>}
    seen_near : Bool = false

  pure has_near(tbl: Table[Id, Kind]) -> Bool:
    any k in tbl.keys: tbl[k] == :near

  pure has_far(tbl: Table[Id, Kind]) -> Bool:
    any v in tbl.values: v == :far

  pure is_empty(tbl: Table[Id, Kind]) -> Bool:
    tbl == {=>}

  pure count_near(tbl: Table[Id, Kind]) -> Nat:
    sum(1 for k in tbl.keys where tbl[k] == :near)

  on add(i in Id, k in Kind):
    when i not in stops
    stops[i] = k
    if k == :near:
      seen_near = true
    else:
      noop

  on fill_all:
    when is_empty(stops)
    stops = { i => :near for i in Id }
    seen_near = true

  on close:
    when stops.len > 0
    stops = {=>}

  law consistent_near:
    has_near(stops) implies seen_near

  law empty_matches_len:
    is_empty(stops) == (stops.len == 0)

  law count_bounded:
    count_near(stops) <= stops.len

  law values_match_keys:
    has_far(stops) == (any k in stops.keys: stops[k] == :far)

  witness reached_near: has_near(stops)
  witness cleared_after_near: seen_near and stops == {=>}

  min_check: Id.len >= 3

  check small:
    Id = {:a, :b, :c}
EOF

j_ti=$("$TLZ" check -json -deadlock -interp "$TMP/TablePure.tlz" | tail -1)
j_tc=$("$TLZ" check -json -deadlock -compiled --strict-pack "$TMP/TablePure.tlz" | tail -1)
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "ok" and b["status"] == "ok", (a, b)
assert a["distinct"] == b["distinct"] == 14, (a, b)
assert a["generated"] == b["generated"] == 47, (a, b)
' "$j_ti" "$j_tc"

# tlz lint on clean .tlz files (spec, split LAWS + model, standalone LAWS)
for f in "$TMP/TablePure.tlz" "$ROOT/tests/tlz/TwoPhase.tlz" "$ROOT/tests/tlz/market/LAWS.tlz" "$ROOT/tests/tlz/market/model.tlz"; do
  j_ok=$("$TLZ" lint -json "$f" | tail -1)
  python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="ok" and d["diagnostics"]==[], d' "$j_ok"
done

# tlz lint warnings on .tlz
cat > "$TMP/LintWarn.tlz" <<'EOF'
spec LintWarn:
  const UsedC = 2
  const UnusedC = 9
  state:
    x : 0..UsedC = 0
    unused_v : 0..2 = 0
  pure unused_fn(a: Nat) -> Nat:
    a + 1
  on inc(x in 0..1):
    let UsedC = 1
    x = UsedC
EOF
j_lw=$("$TLZ" lint -json "$TMP/LintWarn.tlz" | tail -1)
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "warn", d
codes = sorted(x["code"] for x in d["diagnostics"])
assert codes == ["shadowed-name", "shadowed-name", "unused-const", "unused-def", "unused-var"], codes
' "$j_lw"

# tlz lint semantic error on .tlz (exit 150)
cat > "$TMP/LintErr.tlz" <<'EOF'
spec LintErr:
  state:
    x : 0..2 = 0
  on inc:
    x = unknown_ident + 1
EOF
set +e
j_le=$("$TLZ" lint -json "$TMP/LintErr.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 150
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="setup-error" and d["kind"]=="semantic", d' "$j_le"

echo "[9/9] Testing Bend-inspired quick wins: sibling LAWS.tlz, default lock constraint reject, --verdict, and guide --patterns..."
"$TLZ" guide --patterns | grep -q "Business Process & Distributed System Blueprints"
"$TLZ" guide --patterns -json | python3 -c 'import sys,json; d=json.load(sys.stdin); assert d["status"]=="ok" and d["topic"]=="patterns"'

# Sibling LAWS.tlz rule: a spec sitting next to LAWS.tlz without `follows` must fail with exit 14
mkdir -p "$TMP/sib"
cp "$ROOT/tests/tlz/market/LAWS.tlz" "$TMP/sib/LAWS.tlz"
cat > "$TMP/sib/rogue.tlz" <<'EOF'
spec Rogue:
  state:
    x : 0..2 = 0
  on inc:
    when x < 2
    x += 1
EOF
set +e
j_sib=$("$TLZ" check -json -deadlock "$TMP/sib/rogue.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 14
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="law-tampered" and d["tampered"]=="follows", d' "$j_sib"

# Locked dir rejects unapproved constraint: even WITHOUT --require-lock
mkdir -p "$TMP/mkt_verdict"
cp "$ROOT/tests/tlz/market/LAWS.tlz" "$ROOT/tests/tlz/market/model.tlz" "$TMP/mkt_verdict/"
"$TLZ" lock "$TMP/mkt_verdict/LAWS.tlz" >/dev/null
cp "$TMP/mkt_verdict/model.tlz" "$TMP/mkt_verdict/model_c.tlz"
printf '\n  constraint:\n    escrow == 0\n' >> "$TMP/mkt_verdict/model_c.tlz"
set +e
j_cdef=$("$TLZ" check -json -deadlock "$TMP/mkt_verdict/model_c.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 14
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="law-tampered" and d["tampered"]=="constraint", d' "$j_cdef"

# tlz check --verdict on locked Marketplace -> ALL LAWS CHECK + compiled==interp cross-check
j_v=$("$TLZ" check -json -deadlock --verdict "$TMP/mkt_verdict/model.tlz" | tail -1)
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "ok" and d["verdict"] == "ALL LAWS CHECK", d
assert d["locked"] is True and d["strictPack"] is True and d["crossChecked"] is True, d
assert d["distinct"] == 11393 and d["generated"] == 35681 and d["deadActions"] == [], d
' "$j_v"
"$TLZ" check -deadlock --verdict "$TMP/mkt_verdict/model.tlz" | grep -q "Verdict: ALL LAWS CHECK"

# tlz check --verdict rejects dead action (exit 15 + SOME LAWS FAIL)
mkdir -p "$TMP/dead_v"
cat > "$TMP/dead_v/DeadSpec.tlz" <<'EOF'
spec DeadSpec:
  state:
    x : 0..2 = 0
  on inc:
    when x < 2
    x += 1
  on never_fires:
    when x == 99
    x = 0
  law in_range: x <= 2
EOF
"$TLZ" lock "$TMP/dead_v/DeadSpec.tlz" >/dev/null
set +e
j_dv=$("$TLZ" check -json -deadlock --verdict "$TMP/dead_v/DeadSpec.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 15
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "audit-failed" and d["verdict"] == "SOME LAWS FAIL", d
assert d["deadActions"] == ["never_fires"], d
' "$j_dv"

# MCP tlz_check(verdict: true) and tlz_guide(topic: "patterns")
MCP_V="$(printf '%s\n%s\n%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}' \
  "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/call\",\"params\":{\"name\":\"tlz_check\",\"arguments\":{\"spec\":\"$TMP/mkt_verdict/model.tlz\",\"noDeadlock\":true,\"verdict\":true}}}" \
  '{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tlz_guide","arguments":{"topic":"patterns"}}}' \
  | "$TLZ" mcp)"
echo "$MCP_V" | grep -q 'ALL LAWS CHECK'
echo "$MCP_V" | grep -q 'Business Process'

# Issue #80: primed variable in law without always_step: lowers cleanly as action property (no SIGSEGV)
cat > "$TMP/PrimeLawOk.tlz" <<'EOF'
spec PrimeLawOk:
  const M = 2
  state:
    x : 0..M = 0
  on inc:
    when x < M
    x += 1
  law mono: x' >= x
  check s: M = 2
EOF
for m in -interp -compiled; do
  j_p=$("$TLZ" check -json -deadlock "$m" "$TMP/PrimeLawOk.tlz" | tail -1)
  python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="ok" and d["distinct"]==3, d' "$j_p"
done

cat > "$TMP/PrimeLawBad.tlz" <<'EOF'
spec PrimeLawBad:
  const M = 2
  state:
    x : 0..M = 0
  on inc:
    when x < M
    x += 1
  law mono: x' <= x
  check s: M = 2
EOF
set +e
j_pb=$("$TLZ" check -json -deadlock -interp "$TMP/PrimeLawBad.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 13
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="action-property", d' "$j_pb"

echo "ALL .tlz v0.7.0 END-TO-END TESTS PASSED!"
