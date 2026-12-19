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

# 6e. --strict-pack fails on oversized dynamic Seq (max > 64 falls back to heap Seq) -> exit 150
cat > "$TMP/huge_seq.tlz" <<'EOF'
spec HugeSeq:
  state:
    q : Seq[1..2, max: 100] = []
  on push:
    when q.len < 2
    q.push(1)
EOF
set +e
j_sp=$("$TLZ" check -json -deadlock -compiled --strict-pack "$TMP/huge_seq.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 150
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="setup-error" and "--strict-pack failed" in d["message"], d' "$j_sp"

echo "[7/8] Testing MCP tools (6-tool consolidated surface; NO tlz_lock)..."
mcp_out=$(printf '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}\n{"jsonrpc":"2.0","id":2,"method":"tools/list","params":{}}\n{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tlz_guide","arguments":{"topic":"tlz"}}}\n' | "$TLZ" mcp)
python3 -c '
import sys, json
lines = [json.loads(l) for l in sys.stdin.read().strip().splitlines() if l.strip()]
tools = [t["name"] for t in lines[1]["result"]["tools"]]
for req in ["tlz_verify", "tlz_propose_law", "tlz_test", "tlz_debug", "tlz_diff", "tlz_guide"]:
    assert req in tools, f"missing {req} in {tools}"
assert len(tools) == 6, f"expected 6 MCP tools, got {tools}"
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

# tlz lint on clean .tlz files (spec, standalone LAWS) and advisory symmetry-undeclared on split model
for f in "$TMP/TablePure.tlz" "$ROOT/tests/tlz/TwoPhase.tlz" "$ROOT/tests/tlz/market/LAWS.tlz"; do
  j_ok=$("$TLZ" check --static -json "$f" | tail -1)
  python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="ok" and d["diagnostics"]==[], d' "$j_ok"
done
j_mkt_lint=$("$TLZ" check --static -json "$ROOT/tests/tlz/market/model.tlz" | tail -1)
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "warn", d
assert [x["code"] for x in d["diagnostics"]] == ["symmetry-undeclared"], d
assert d["diagnostics"][0].get("suggestedPatch") == "symmetric Merchant", d
' "$j_mkt_lint"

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

echo "[10/10] Testing Tier 1 fixes: BoundedSeq --strict-pack, compiled Table JSON unwrap, Option/Seq lint & methods, audit source-mapping..."
# 1. BoundedSeq passes --strict-pack and matches interp state counts identically
j_jq_c=$("$TLZ" check -json --strict-pack -compiled -deadlock "$ROOT/tests/tlz/JobQueue.tlz" | tail -1)
j_jq_i=$("$TLZ" check -json -interp -deadlock "$ROOT/tests/tlz/JobQueue.tlz" | tail -1)
python3 -c '
import sys, json
c, i = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert c["status"] == "ok" and c["path"] == "compiled", c
assert i["status"] == "ok" and i["path"] == "interp", i
assert c["distinct"] == i["distinct"] and c["generated"] == i["generated"], (c, i)
' "$j_jq_c" "$j_jq_i"

# 2. let _ = ..., standalone pop_front/pop_back, pop_back let, and .slice() work in both interp and --strict-pack compiled
cat > "$TMP/SeqOps.tlz" <<'EOF'
spec SeqOps:
  state:
    q : Seq[1..3, max: 3] = []
    last_v : 0..3 = 0
  on push_v(v in 1..3):
    when q.len < 3
    q.push(v)
  on drop_front_stmt:
    when q.len > 0
    q.pop_front()
  on drop_front_discard:
    when q.len > 0
    let _ = q.pop_front()
  on pop_back_let:
    when q.len > 0
    let x = q.pop_back()
    last_v = x
  on drop_back_stmt:
    when q.len > 0
    q.pop_back()
  on keep_prefix:
    when q.len >= 2
    q = q.slice(1, q.len - 1)
  witness reached_pop: last_v == 3
  law bounded: q.len <= 3
EOF
j_so_c=$("$TLZ" check -json --strict-pack -compiled "$TMP/SeqOps.tlz" | tail -1)
j_so_i=$("$TLZ" check -json -interp "$TMP/SeqOps.tlz" | tail -1)
python3 -c '
import sys, json
c, i = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert c["status"] == "ok" and i["status"] == "ok", (c, i)
assert c["distinct"] == i["distinct"] and c["generated"] == i["generated"], (c, i)
' "$j_so_c" "$j_so_i"

# 3. Compiled mode unwraps Table[K, V] SurfaceMap cleanly in JSON traces (no __present/__val leak)
cat > "$TMP/TableTrace.tlz" <<'EOF'
spec TableTrace:
  const Seat = {:window, :aisle}
  const Guest = {:ada, :bea}
  state:
    booked : Table[Seat, Guest] = {=>}
  on reserve(s in Seat, g in Guest):
    when s not in booked
    booked[s] = g
EOF
set +e
j_tt=$("$TLZ" check -json --strict-pack -compiled "$TMP/TableTrace.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 11
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "deadlock" and d["path"] == "compiled", d
assert d["trace"][0]["state"]["booked"] == {}, d["trace"][0]
last = d["trace"][-1]["state"]["booked"]
assert set(last.keys()) == {"window", "aisle"}, last
assert all(isinstance(v, str) for v in last.values()), last
' "$j_tt"

# 4. Static lint catches Option[T] = :none, collection literal mismatches, and unknown variant tag in init
cat > "$TMP/OptBadInit.tlz" <<'EOF'
spec OptBadInit:
  state:
    v : Option[1..2] = :none
  on set_v:
    v = Some(1)
EOF
set +e
j_obi=$("$TLZ" lint -json "$TMP/OptBadInit.tlz" | tail -1)
rc=$?
set -e
test "$rc" -eq 150
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="setup-error" and "None" in (d.get("hint") or ""), d' "$j_obi"

# 5. tlz audit --mutate reports single-action name + .tlz line and skips dead const-guarded branches
cat > "$TMP/AuditMap.tlz" <<'EOF'
spec AuditMap:
  const Wrap = false
  state:
    x : 0..3 = 0
  on move_x:
    when x < 2
    let nx = if Wrap then (x + 1) % 4 else x + 1
    x = nx
  witness reaches_two: x == 2
  law never_three: x <= 2
  check safe: Wrap = false
EOF
j_am=$("$TLZ" audit -json --mutate -profile safe "$TMP/AuditMap.tlz" | tail -1)
python3 -c '
import sys, json
d = json.loads(sys.argv[1])
assert d["status"] == "ok", d
muts = d["mutation"]["mutants"]
assert len(muts) > 0, d
assert all(m["action"] == "move_x" and m["line"] == 5 for m in muts), muts
assert d["mutation"]["survived"] == 0, d
' "$j_am"

# 6. tlz guide documents match arms with colon, Option None/Some, and 1-indexed Seq
"$TLZ" guide | grep -q "match\` arms use \`case Pat:\`"
"$TLZ" guide | grep -q "Option\[T\]"
"$TLZ" guide | grep -q "1-indexed"

echo "[11/11] Testing tlz viz (single-file HTML + --mutate + --repro) and tlz studio (live HTTP click-to-step + why-not)..."
printf '{"op":"reset","state":{"wallet":{"b1":20,"b2":20},"orders":{}}}\n{"action":"checkout","args":{"id":1},"state":{"wallet":{"b1":10,"b2":20},"orders":{}},"divergence":{"kind":"state-mismatch"}}\n' > "$TMP/repro.jsonl"
j_vz=$("$TLZ" viz -json -deadlock --repro "$TMP/repro.jsonl" -out "$TMP/mkt.viz.html" "$ROOT/tests/tlz/market/model.tlz" | tail -1)
python3 -c '
import sys, json, re
d = json.loads(sys.argv[1])
assert d["status"] == "ok" and d["bytes"] > 10000, d
html = open(d["out"]).read()
m = re.search(r"const BUNDLE = (.*?);\n", html)
assert m, "missing embedded BUNDLE"
b = json.loads(m.group(1))
assert b["spec"]["name"] == "Marketplace" and b["check"]["status"] == "ok", b
assert any(w["name"] == "can_fulfill" and len(w["trace"]) >= 2 for w in b["witnesses"]), b["witnesses"]
assert b["repro"] is not None and len(b["repro"]["lines"]) == 2, b["repro"]
' "$j_vz"

# Live studio HTTP API test (/api/health, /, /api/step)
"$TLZ" studio -port 17429 -deadlock "$ROOT/tests/tlz/market/model.tlz" > "$TMP/studio.log" 2>&1 &
ST_PID=$!
for _ in $(seq 1 40); do
  if curl -fsS http://127.0.0.1:17429/api/health >/dev/null 2>&1; then break; fi
  sleep 0.2
done
st_h=$(curl -fsS http://127.0.0.1:17429/api/health)
st_0=$(curl -fsS -X POST http://127.0.0.1:17429/api/step -H 'content-type: application/json' -d '{"stateId":0}')
kill "$ST_PID" 2>/dev/null || true
wait "$ST_PID" 2>/dev/null || true
python3 -c '
import sys, json
h, d = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert h["ok"] is True and h["mode"] == "studio", h
assert d["ok"] is True and d["transitions"][0]["action"] == "checkout", d
dis = [x["action"] for x in d["disabledActions"]]
assert "checkout" not in dis and "fulfill" in dis, dis
' "$st_h" "$st_0"

echo "[12/12] Testing #91 past-time (once/historically/since/prev), AG EF (recoverable), and within(k) in BFS, compiled, conform & mbt..."
mkdir -p "$TMP/i91_past" "$TMP/i91_rec" "$TMP/i91_within"
cat > "$TMP/i91_past/PastOk.tlz" <<'EOF'
spec PastOk:
  state:
    status : :draft | :reviewed | :frozen | :published = :draft
    debt : 0..10 = 0
  on review:
    when status == :draft
    status = :reviewed
  on freeze:
    when status == :reviewed
    status = :frozen
  on publish:
    when status == :frozen
    status = :published
  on spend:
    when debt < 5
    debt += 1
  law reviewed_before_publish:
    status == :published implies once(status == :reviewed)
  law frozen_since_review:
    status == :published implies since(status == :frozen or status == :published, status == :reviewed)
  law never_exceeded_cap:
    historically(debt <= 5)
  law prev_check:
    status == :published implies (prev(status == :frozen) or prev(status == :published))
EOF
"$TLZ" fmt "$TMP/i91_past/PastOk.tlz" > "$TMP/i91_past/PastOk.fmt.tlz"
"$TLZ" lock -json "$TMP/i91_past/PastOk.tlz" | python3 -c 'import sys,json; d=json.load(sys.stdin); assert d["status"]=="ok" and d["laws"]==4'
j_p1=$("$TLZ" check -json -deadlock -interp --require-lock "$TMP/i91_past/PastOk.tlz" | tail -1)
j_p2=$("$TLZ" check -json -deadlock -compiled --strict-pack --require-lock "$TMP/i91_past/PastOk.tlz" | tail -1)
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "ok" and b["status"] == "ok" and b["path"] == "compiled"
assert a["distinct"] == b["distinct"] == 34 and a["generated"] == b["generated"] == 52
' "$j_p1" "$j_p2"

cat > "$TMP/i91_rec/RecBad.tlz" <<'EOF'
spec RecBad:
  state:
    health : :healthy | :degraded | :wedged = :healthy
  on degrade:
    when health == :healthy
    health = :degraded
  on recover:
    when health == :degraded
    health = :healthy
  on wedge:
    when health == :degraded
    health = :wedged
  on spin:
    when health == :wedged
    noop
  law always_recoverable:
    always recoverable(health == :healthy)
EOF
set +e
j_ri=$("$TLZ" check -json -deadlock -interp "$TMP/i91_rec/RecBad.tlz" | tail -1); rc_ri=$?
j_rc=$("$TLZ" check -json -deadlock -compiled "$TMP/i91_rec/RecBad.tlz" | tail -1); rc_rc=$?
set -e
test "$rc_ri" -eq 13 && test "$rc_rc" -eq 13
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "liveness" and b["status"] == "liveness" and b["path"] == "compiled"
assert a["name"] == b["name"] == "always_recoverable"
assert len(a["trace"]) == len(b["trace"]) == 3 and b["trace"][-1]["state"]["health"] == "wedged"
' "$j_ri" "$j_rc"

cat > "$TMP/i91_within/WithinOk.tlz" <<'EOF'
spec WithinOk:
  state:
    phase : :idle | :req | :step1 | :step2 | :done = :idle
  on start:
    when phase == :idle
    phase = :req
  on s1:
    when phase == :req
    phase = :step1
  on s2:
    when phase == :step1
    phase = :step2
  on finish:
    when phase == :step2
    phase = :done
  on reset:
    when phase == :done
    phase = :idle
  law within3_ok:
    within(3): (phase == :req) ~> (phase == :done)
  law ev4_ok:
    within(4): eventually phase == :done
EOF
cat > "$TMP/i91_within/WithinBad.tlz" <<'EOF'
spec WithinBad:
  state:
    phase : :idle | :req | :step1 | :step2 | :done = :idle
  on start:
    when phase == :idle
    phase = :req
  on s1:
    when phase == :req
    phase = :step1
  on s2:
    when phase == :step1
    phase = :step2
  on finish:
    when phase == :step2
    phase = :done
  on reset:
    when phase == :done
    phase = :idle
  law within2_bad:
    within(2): (phase == :req) ~> (phase == :done)
EOF
j_wi=$("$TLZ" check -json -deadlock -interp "$TMP/i91_within/WithinOk.tlz" | tail -1)
j_wc=$("$TLZ" check -json -deadlock -compiled "$TMP/i91_within/WithinOk.tlz" | tail -1)
python3 -c 'import sys,json; a,b=json.loads(sys.argv[1]),json.loads(sys.argv[2]); assert a["status"]=="ok" and b["status"]=="ok" and b["path"]=="compiled"' "$j_wi" "$j_wc"
set +e
j_wbi=$("$TLZ" check -json -deadlock -interp "$TMP/i91_within/WithinBad.tlz" | tail -1); rc_wbi=$?
j_wbc=$("$TLZ" check -json -deadlock -compiled "$TMP/i91_within/WithinBad.tlz" | tail -1); rc_wbc=$?
set -e
test "$rc_wbi" -eq 13 && test "$rc_wbc" -eq 13
python3 -c '
import sys, json
a, b = json.loads(sys.argv[1]), json.loads(sys.argv[2])
assert a["status"] == "liveness" and b["status"] == "liveness" and a["name"] == b["name"] == "within2_bad"
assert a["loopTo"] == -1 and b["loopTo"] == -1 and len(a["trace"]) == len(b["trace"])
' "$j_wbi" "$j_wbc"

cat > "$TMP/i91_within/tr.jsonl" <<'EOF'
{"state":{"phase":"idle"}}
{"action":"start","state":{"phase":"req"}}
{"action":"s1","state":{"phase":"step1"}}
{"action":"s2","state":{"phase":"step2"}}
{"action":"finish","state":{"phase":"done"}}
EOF
"$TLZ" conform -json -trace "$TMP/i91_within/tr.jsonl" "$TMP/i91_within/WithinOk.tlz" | python3 -c 'import sys,json; assert json.load(sys.stdin)["status"]=="conforms"'
set +e
j_cbad=$("$TLZ" conform -json -trace "$TMP/i91_within/tr.jsonl" "$TMP/i91_within/WithinBad.tlz" | tail -1); rc_cb=$?
set -e
test "$rc_cb" -eq 13
python3 -c 'import sys,json; d=json.loads(sys.argv[1]); assert d["status"]=="action-property" and d["name"]=="within2_bad", d' "$j_cbad"

echo "ALL .tlz v0.7.0 END-TO-END TESTS PASSED!"
