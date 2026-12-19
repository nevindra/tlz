#!/usr/bin/env bash
# Agent-facing behaviour: the -json result on every path, structured traces
# (interpreter = compiled), trace -> conform round trips, bounds, error kinds
# and hints, tlz eval, simulation, and the MCP server.
# Usage: tests/agent/run.sh   (needs zig-out/bin/tlz, python3; zig for the compiled path)
D="$(cd "$(dirname "$0")" && pwd)"
T="${TLZ:-$D/../../zig-out/bin/tlz}"
export TLZ_CACHE="${TLZ_CACHE:-$D/.cache}"
cd "$D"
fail=0
ok() { echo "ok    $1"; }
bad() { echo "FAIL  $1"; fail=1; }
# last line of stdout as JSON, then a Python expression over it (r) must be true
jcheck() { # name expr cmd...
  local name=$1 expr=$2; shift 2
  local out code
  out=$("$@" 2>/dev/null); code=$?
  if printf '%s' "$out" | CODE=$code python3 -c '
import json, os, sys
lines = [l for l in sys.stdin.read().splitlines() if l.strip()]
r = json.loads(lines[-1])
code = int(os.environ["CODE"])
sys.exit(0 if ('"$expr"') else 1)' 2>/dev/null; then ok "$name"; else bad "$name (exit $code): $(printf '%s' "$out" | tail -1 | cut -c1-300)"; fi
}

# --- every -json exit is one JSON object, with the version and schema
for spec in Viol EvalErr Vals Typo Inst; do
  for m in interp compiled; do
    jcheck "json $spec $m" 'r["schema"] == 2 and r["version"]' "$T" -json -$m $spec.tla
  done
done
jcheck "json setup: an undefined SYMMETRY is located" 'r["kind"] == "config" and r["line"] == 3 and r["file"] == "Sym.cfg" and "symmetry S" in r["message"] and code == 151' "$T" -json -config Sym.cfg Viol.tla
jcheck "json setup INSTANCE of a missing module" 'r["kind"] == "semantic" and r["line"] == 4 and "Foo.tla" in r["message"] and code == 150' "$T" -json Inst.tla
jcheck "parse error after a valid ENABLED is the parse error" 'r["kind"] == "parse" and r["line"] == 9' "$T" -json EnabledTypo.tla
jcheck "RECURSIVE declarations are accepted" 'r["status"] == "ok" and code == 0' "$T" -json Rec.tla
jcheck "json typo hint" '"did you mean" in r["hint"] and r["col"] == 26 and r["line"] == 5' "$T" -json Typo.tla
jcheck "json cfg typo hint" "\"'Inv'\" in r[\"hint\"] and r[\"line\"] == 3" "$T" -json -config TypoInv.cfg Viol.tla
jcheck "json unknown option" "\"'workers'\" in r[\"hint\"] and code == 151" "$T" -json -workerz 2 Viol.tla
jcheck "json no spec" 'r["status"] == "setup-error" and code == 2' "$T" -json
jcheck "json missing cfg" 'r["kind"] == "config" and "hint" in r' "$T" -json -config Nope.cfg Viol.tla

# --- structured traces: the same on both paths, actions named
cmp_paths() { # spec
  local a b
  a=$("$T" -json -interp "$1.tla" 2>/dev/null | tail -1); b=$("$T" -json -compiled -deterministic "$1.tla" 2>/dev/null | tail -1)
  if A="$a" B="$b" python3 -c '
import json, os
def key(r):
    return (r["status"], r.get("name"), r["generated"], r["distinct"], r["depth"], r.get("loopTo"),
            [(s["action"], s.get("changed"), s["state"], s["stateText"]) for s in r.get("trace", [])])
a, b = json.loads(os.environ["A"]), json.loads(os.environ["B"])
assert key(a) == key(b), (key(a), key(b))'; then ok "interp = compiled: $1"; else bad "interp != compiled: $1"; fi
}
cmp_paths Viol
cmp_paths EvalErr
cmp_paths Vals
cmp_paths Labels
cmp_paths Cyc

# --- several workers report what one worker does: counts, error and trace (#4)
cmp_workers() { # spec cfg path [flag]
  local a b w det=""
  [ "$3" = "compiled" ] && det="-deterministic"
  a=$("$T" -json -$3 $det $4 -workers 1 -config "$2.cfg" "$1.tla" 2>/dev/null | tail -1)
  for w in 2 4 8 8 8 8 8 8; do
    b=$("$T" -json -$3 $det $4 -workers $w -config "$2.cfg" "$1.tla" 2>/dev/null | tail -1)
    if ! A="$a" B="$b" python3 -c '
import json, os
def key(r):
    return (r["status"], r.get("name"), r["generated"], r["distinct"], r["depth"], r["queue"], r.get("coverage"),
            [(s["action"], s["state"]) for s in r.get("trace", [])])
a, b = json.loads(os.environ["A"]), json.loads(os.environ["B"])
assert a["status"] != "setup-error" and key(a) == key(b), (key(a), key(b))'; then bad "workers $w != 1: $2 $3 $4"; return; fi
  done
  ok "workers 2, 4, 8 = 1: $2 $3 $4"
}
for cfg in Det DetErr DetDead DetCon; do
  for m in interp compiled; do cmp_workers Det $cfg $m; done
done
# states that differ with one fingerprint, and an error part way through a state's successors
for m in interp compiled; do
  for cfg in DetView DetViewInv; do cmp_workers DetView $cfg $m; done
  for cfg in DetCut DetCutInv; do cmp_workers DetCut $cfg $m; done
done
cmp_workers Det DetCov interp -coverage
jcheck "trace actions and changed" 'r["trace"][1]["action"] == "Inc" and r["trace"][1]["changed"] == ["x"] and r["trace"][1]["state"]["x"] == 1' "$T" -json -interp Viol.tla
jcheck "eval error has a line and a trace" 'r["status"] == "error" and r["line"] == 6 and len(r["trace"]) == 3 and code == 255' "$T" -json -interp EvalErr.tla
jcheck "values: sets, seqs, records, functions, model values" 'r["trace"][1]["state"] == {"s":[1,2],"q":["u","v"],"r":{"name":"a\"b\\c","n":1},"f":[10,20],"g":{"3":True,"5":True},"m":"M2","t":{"<<1, 2>>":"x"},"b":True}' "$T" -json -interp Vals.tla

# --- a trace is a conform log
roundtrip() { # spec want_exit
  "$T" -json -interp "$1.tla" 2>/dev/null | tail -1 | python3 -c '
import json, sys
r = json.loads(sys.stdin.read())
for s in r["trace"]:
    print(json.dumps({"action": s["action"], "state": s["state"]} if s["action"] else {"state": s["state"]}))' > "$D/.rt_$1.jsonl"
  "$T" conform -trace "$D/.rt_$1.jsonl" "$1.tla" >/dev/null 2>&1; local c=$?
  [ "$c" = "$2" ] && ok "round trip $1 -> conform exit $c" || bad "round trip $1: conform exit $c, want $2"
  rm -f "$D/.rt_$1.jsonl"
}
roundtrip Viol 12
roundtrip Vals 0
roundtrip Labels 12
jcheck "a step without an operator is called Next" '[s["action"] for s in r["trace"]][4] == "Next"' "$T" -json -interp Labels.tla

# --- bounds
jcheck "maxdepth interp" 'r["status"] == "incomplete" and r["reason"] == "maxdepth" and r["depth"] == 5 and code == 98' "$T" -json -interp -maxdepth 5 Inf.tla
jcheck "maxdepth compiled" 'r["status"] == "incomplete" and r["reason"] == "maxdepth" and r["depth"] == 5 and code == 98' "$T" -json -compiled -maxdepth 5 Inf.tla
jcheck "maxstates interp" 'r["status"] == "incomplete" and r["reason"] == "maxstates" and code == 98' "$T" -json -interp -maxstates 100 Inf.tla
jcheck "timeout interp" 'r["status"] == "incomplete" and r["reason"] == "timeout" and code == 98' timeout 20 "$T" -json -interp -timeout 1 Inf.tla
jcheck "budget -interp" 'r["status"] == "incomplete" and r["reason"] == "budget" and code == 99' "$T" -json -interp -budget 0.5 Inf.tla
t0=$(date +%s)
jcheck "timeout hybrid, empty cache (bounds the zig build too)" 'r["status"] == "incomplete" and code == 98' env TLZ_CACHE="$D/.cache-empty-$$" timeout 30 "$T" -json -timeout 3 Inf.tla
t1=$(date +%s); [ $((t1 - t0)) -le 6 ] && ok "timeout hybrid took $((t1 - t0)) s" || bad "timeout hybrid took $((t1 - t0)) s"
rm -rf "$D/.cache-empty-$$"
out=$("$T" -json=stream -interp -timeout 2.5 Inf.tla 2>/dev/null)
if printf '%s' "$out" | python3 -c '
import json, sys
ls = [json.loads(l) for l in sys.stdin.read().splitlines() if l.strip()]
assert len(ls) >= 2 and all(l["event"] == "progress" for l in ls[:-1]) and ls[-1]["status"] == "incomplete"'; then ok "json=stream"; else bad "json=stream"; fi

# --- tlz eval
jcheck "eval constant" 'r["value"] == [[1,"a"],[2,"a"]] and code == 0' "$T" eval -json Viol.tla '{1,2} \X {"a"}'
jcheck "eval invariant in a state" 'r["states"][0]["value"] is False' "$T" eval -json Viol.tla Inv -state 'x = 4 /\ y = [a |-> 1]'
jcheck "eval successors from a JSON state" 'r["states"][0]["successors"][0]["action"] == "Reset" and r["states"][0]["successors"][0]["changed"] == ["x","y"]' "$T" eval -json Viol.tla Next -state '{"x": 5, "y": {"a": 1}}'
jcheck "eval successors with params" '[s["params"] for s in r["states"][0]["successors"]] == [["a"],["b"]]' "$T" eval -json EvalErr.tla Next -state '{"stateText": {"q": "<<\"a\">>"}}'
jcheck "eval needs every variable" 'r["status"] == "error" and code == 255' "$T" eval -json Viol.tla Inv -state 'x = 1'
jcheck "eval typo" "r[\"file\"] == \"<expr>\" and \"'x'\" in r[\"hint\"]" "$T" eval -json Viol.tla 'xx + 1' -state 'x = 1 /\ y = 2'

# --- simulation
a=$("$T" -json -simulate num=50 -depth 3 -seed 42 Inf.tla | sed 's/"elapsed":[0-9.]*//'); b=$("$T" -json -simulate num=50 -depth 3 -seed 42 Inf.tla | sed 's/"elapsed":[0-9.]*//')
[ "$a" = "$b" ] && ok "simulate: same seed, same run" || bad "simulate: seed not reproducible"
jcheck "simulate counts (as everystate)" 'r["mode"] == "simulate" and r["generated"] == 151 and r["depth"] == 4 and r["traces"] == 50 and "hint" in r' "$T" -json -simulate num=50 -depth 3 Inf.tla
jcheck "simulate: CONSTRAINT bounds behaviours" 'r["status"] == "ok" and r["generated"] == 1201 and r["depth"] == 5' "$T" -json -simulate num=200 -seed 3 -config ../stage4/Con1.cfg ../stage4/Con.tla
jcheck "simulate: states outside the model are checked" 'r["status"] == "invariant" and r["name"] == "XLt4" and r["trace"][-1]["state"]["x"] == 4' "$T" -json -simulate num=200 -seed 3 -config ../stage4/T1.cfg ../stage4/Con.tla
jcheck "simulate: no initial state in the model" 'r["status"] == "error" and code == 255' "$T" -json -simulate num=5 -config ../stage4/T3.cfg ../stage4/Con.tla
jcheck "simulate finds the violation" 'r["status"] == "invariant" and r["trace"][-1]["state"]["x"] == 4 and code == 12' "$T" -json -simulate num=10 -seed 1 Viol.tla

# --- MCP server
out=$(printf '%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"t","version":"1"}}}' \
  '{"jsonrpc":"2.0","method":"notifications/initialized"}' \
  '{"jsonrpc":"2.0","id":2,"method":"tools/list"}' \
  '{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tlz_check","arguments":{"spec":"Viol.tla","mode":"interp"}}}' \
  '{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"tlz_check","arguments":{"spec":"Typo.tla"}}}' \
  '{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"tlz_testgen","arguments":{"spec":"Viol.tla","maxTraces":5,"maxDepth":10}}}' \
  | "$T" mcp)
if printf '%s' "$out" | python3 -c '
import json, sys
ms = {m["id"]: m for m in map(json.loads, sys.stdin.read().splitlines())}
assert ms[1]["result"]["serverInfo"]["name"] == "tlz"
assert [t["name"] for t in ms[2]["result"]["tools"]] == ["tlz_check", "tlz_guide", "tlz_audit", "tlz_explain", "tlz_lock_status", "tlz_eval", "tlz_simulate", "tlz_mbt", "tlz_conform", "tlz_testgen", "tlz_inspect", "tlz_lint"]
assert ms[3]["result"]["structuredContent"]["status"] == "invariant" and not ms[3]["result"]["isError"]
assert ms[4]["result"]["isError"]
assert ms[5]["result"]["structuredContent"]["status"] == "ok" and ms[5]["result"]["structuredContent"]["actionsCovered"] >= 1 and not ms[5]["result"]["isError"]'; then ok "mcp"; else bad "mcp: $(printf '%s' "$out" | head -c 300)"; fi

# --- -auto-symmetry soundness (positive, distinguished leader, partial orbit, unsafe CHOOSE)
ASDIR=$(mktemp -d)
trap 'rm -rf "$ASDIR"' EXIT
cat > "$ASDIR/Sym.tla" <<'EOF'
---- MODULE Sym ----
EXTENDS FiniteSets
CONSTANT Nodes
VARIABLE s
Init == s = {}
Next == \E n \in Nodes : n \notin s /\ s' = s \cup {n}
Inv == Cardinality(s) < 3
====
EOF
printf 'CONSTANT Nodes = {n1, n2, n3, n4}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/Sym.cfg"
jcheck "auto-symmetry: symmetric spec finds violation (interp)" 'r["status"] == "invariant" and r["distinct"] == 3 and len(r["trace"]) == 4 and code == 12' "$T" -json -interp -auto-symmetry "$ASDIR/Sym.tla"
jcheck "auto-symmetry: symmetric spec finds violation (compiled)" 'r["status"] == "invariant" and r["distinct"] == 3 and len(r["trace"]) == 4 and r["path"] == "compiled" and code == 12' "$T" -json -compiled -auto-symmetry "$ASDIR/Sym.tla"

cat > "$ASDIR/Partial.tla" <<'EOF'
---- MODULE Partial ----
CONSTANT Nodes, Leader, Followers
VARIABLE s
Init == s = {}
Next == \E n \in Nodes : n \notin s /\ s' = s \cup {n}
====
EOF
printf 'CONSTANT Nodes = {n1, n2, n3, n4}\nCONSTANT Leader = n1\nCONSTANT Followers = {n2, n3, n4}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/Partial.cfg"
jcheck "auto-symmetry: rejects Nodes with Leader, keeps Followers orbit" 'r["status"] == "ok" and r["distinct"] == 8 and code == 0' "$T" -json -interp -auto-symmetry "$ASDIR/Partial.tla"

cat > "$ASDIR/Choose.tla" <<'EOF'
---- MODULE Choose ----
CONSTANT Nodes
VARIABLE s
Init == s = {}
Next == (\E n \in Nodes : n \notin s /\ s' = s \cup {n}) \/ (s /= {} /\ s' = s \ {CHOOSE x \in s : TRUE})
====
EOF
printf 'CONSTANT Nodes = {n1, n2, n3}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/Choose.cfg"
jcheck "auto-symmetry: soundly rejects unsafe CHOOSE on model values" 'r["status"] == "ok" and r["distinct"] == 8 and code == 0' "$T" -json -interp -auto-symmetry "$ASDIR/Choose.tla"

# --- #62: BitSet domain identifier must not become undeclared across non-cfg candidates
cat > "$ASDIR/DomBug.tla" <<'EOF'
---- MODULE DomBug ----
CONSTANT A, B, S
VARIABLE x
Init == x = A
Next == x' = x
Cand1 == x \in S
Cand2 == [y \in S |-> y = x][x]
====
EOF
printf 'INIT Init\nNEXT Next\nCONSTANT\n  A = A\n  B = B\n  S = {A, B}\n' > "$ASDIR/DomBug.cfg"
jcheck "issue #62: BitSet domain across non-cfg candidates compiles cleanly" 'r["status"] == "ok" and r["distinct"] == 1 and r["path"] == "compiled" and code == 0' "$T" -json -compiled -timeout 30 "$ASDIR/DomBug.tla"

# --- #63: Lazy parent replay on safety Visited (non-dense dynamic seq state)
cat > "$ASDIR/SeqViol.tla" <<'EOF'
---- MODULE SeqViol ----
EXTENDS Sequences, Integers
VARIABLE q
Init == q = <<>>
Next == Len(q) < 4 /\ \E v \in {1, 2} : q' = Append(q, v)
Inv == Len(q) < 3
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/SeqViol.cfg"
jcheck "issue #63: lazy parent replay exact shortest invariant trace (-fast)" 'r["status"] == "invariant" and r["name"] == "Inv" and len(r["trace"]) == 4 and r["path"] == "compiled" and code == 12' "$T" -json -compiled -fast -workers 4 -timeout 30 "$ASDIR/SeqViol.tla"
jcheck "issue #63: lazy parent replay exact shortest invariant trace (-workers 1)" 'r["status"] == "invariant" and r["name"] == "Inv" and len(r["trace"]) == 4 and r["path"] == "compiled" and code == 12' "$T" -json -compiled -workers 1 -timeout 30 "$ASDIR/SeqViol.tla"

cat > "$ASDIR/SeqDead.tla" <<'EOF'
---- MODULE SeqDead ----
EXTENDS Sequences, Integers
VARIABLE q
Init == q = <<>>
Next == Len(q) < 2 /\ q' = Append(q, Len(q) + 1)
====
EOF
printf 'INIT Init\nNEXT Next\n' > "$ASDIR/SeqDead.cfg"
jcheck "issue #63: lazy parent replay exact shortest deadlock trace (-fast)" 'r["status"] == "deadlock" and len(r["trace"]) == 3 and r["path"] == "compiled" and code == 11' "$T" -json -compiled -fast -workers 2 -timeout 30 "$ASDIR/SeqDead.tla"

# --- #67: Outlined pure operators and split Next/inv functions
cat > "$ASDIR/Outline.tla" <<'EOF'
---- MODULE Outline ----
EXTENDS Integers
VARIABLE x, y
BigCheck(a, b) ==
  /\ a >= 0 /\ a <= 5 /\ b >= 0 /\ b <= 5
  /\ (a + b >= 0) /\ (a * 2 + b >= 0)
  /\ ((a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5))
  /\ ((b = 0 \/ b = 1 \/ b = 2 \/ b = 3 \/ b = 4 \/ b = 5))
Init == x = 0 /\ y = 0
A1 == BigCheck(x, y) /\ x < 3 /\ x' = x + 1 /\ y' = y
A2 == BigCheck(x, y) /\ y < 3 /\ y' = y + 1 /\ x' = x
A3 == BigCheck(x, y) /\ x = 3 /\ y = 3 /\ x' = 0 /\ y' = 0
Next == A1 \/ A2 \/ A3
Inv1 == BigCheck(x, y)
Inv2 == BigCheck(y, x) /\ x + y <= 6
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv1\nINVARIANT Inv2\n' > "$ASDIR/Outline.cfg"
jcheck "issue #67: outlined pure op matches interp (compiled)" 'r["status"] == "ok" and r["distinct"] == 16 and r["path"] == "compiled" and code == 0' "$T" -json -compiled -timeout 30 "$ASDIR/Outline.tla"
"$T" --emit-zig "$ASDIR/outzig" "$ASDIR/Outline.tla" >/dev/null 2>&1
if grep -q "fn out_" "$ASDIR/outzig/spec.zig" && grep -q "fn inv0(" "$ASDIR/outzig/spec.zig"; then ok "issue #67: emits outlined out_ and per-invariant invN functions"; else bad "issue #67: missing outlined functions in spec.zig"; fi

# --- #5: Order-dependent builtins (RandomElement, TLCSet, Print) force 1 worker deterministically
cat > "$ASDIR/RandDet.tla" <<'EOF'
---- MODULE RandDet ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 10 /\ x' = x + RandomElement({1, 2, 3})
Inv == x <= 12
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/RandDet.cfg"
jcheck "issue #5: RandomElement forces 1 worker with singleWorkerReason" 'r["status"] == "ok" and r["workers"] == 1 and r["singleWorkerReason"] == "RandomElement" and code == 0' "$T" -json -interp -workers 4 -seed 7 "$ASDIR/RandDet.tla"
r1=$("$T" -json -interp -workers 4 -seed 7 "$ASDIR/RandDet.tla" | tail -1 | python3 -c 'import sys,json; d=json.load(sys.stdin); print(d["generated"], d["distinct"], d["depth"])')
r2=$("$T" -json -interp -workers 4 -seed 7 "$ASDIR/RandDet.tla" | tail -1 | python3 -c 'import sys,json; d=json.load(sys.stdin); print(d["generated"], d["distinct"], d["depth"])')
if [ "$r1" = "$r2" ]; then ok "issue #5: RandomElement -workers 4 -seed 7 deterministic across runs"; else bad "issue #5: non-deterministic runs: $r1 vs $r2"; fi

# --- #69: Delta invariant checking via static inv_reads & UNCHANGED masks
cat > "$ASDIR/DeltaInv.tla" <<'EOF'
---- MODULE DeltaInv ----
EXTENDS Naturals
VARIABLES a, b
HelperB == b < 3
Init == a = 0 /\ b = 0
StepA == a < 4 /\ a' = a + 1 /\ UNCHANGED b
StepB == b < 4 /\ b' = b + 1 /\ UNCHANGED a
Next == StepA \/ StepB
InvA == a <= 4
InvB == HelperB
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT InvA\nINVARIANT InvB\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/DeltaInv.cfg"
jcheck "issue #69: delta invariant catches violation through helper op" 'r["status"] == "invariant" and r["name"] == "InvB" and len(r["trace"]) == 4 and r["path"] == "compiled" and code == 12' "$T" -json -compiled -timeout 30 "$ASDIR/DeltaInv.tla"
"$T" --emit-zig "$ASDIR/deltazig" "$ASDIR/DeltaInv.tla" >/dev/null 2>&1
if grep -q "pub const inv_reads" "$ASDIR/deltazig/spec.zig" && grep -q "pub fn invariantChanged" "$ASDIR/deltazig/spec.zig"; then ok "issue #69: emits inv_reads and invariantChanged"; else bad "issue #69: missing inv_reads/invariantChanged in spec.zig"; fi

# --- #74: Branchless BitSet quantifiers & SIMD DomFn reductions
cat > "$ASDIR/BitSimd.tla" <<'EOF'
---- MODULE BitSimd ----
EXTENDS Naturals
CONSTANT Nodes
VARIABLES a, b, f
Init == a = {} /\ b = {} /\ f = [n \in Nodes |-> 0]
AddA == \E n \in Nodes : n \notin a /\ a' = a \cup {n} /\ UNCHANGED <<b, f>>
AddB == \E n \in Nodes : n \notin b /\ b' = b \cup {n} /\ UNCHANGED <<a, f>>
Bump == \E n \in Nodes : f[n] < 2 /\ f' = [f EXCEPT ![n] = @ + 1] /\ UNCHANGED <<a, b>>
Next == AddA \/ AddB \/ Bump
Overlap == \E x \in a : x \in b
Disjoint == \A x \in a : x \notin b
Sub == \A x \in a : x \in b
Both == {x \in a : x \in b}
Inv == /\ (Overlap <=> ~Disjoint)
       /\ (Sub <=> ({x \in a : x \notin b} = {}))
       /\ ((Both # {}) <=> Overlap)
       /\ (\A n \in Nodes : f[n] >= 0)
       /\ (\A n \in Nodes : f[n] <= 2)
       /\ ((\E n \in Nodes : f[n] = 2) => (\E n \in Nodes : f[n] > 1))
====
EOF
printf 'CONSTANT Nodes = {n1, n2, n3}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/BitSimd.cfg"
jcheck "issue #74: BitSet/DomFn compiled matches interp" 'r["status"] == "ok" and r["distinct"] == 1728 and r["path"] == "compiled" and code == 0' "$T" -json -compiled -timeout 30 "$ASDIR/BitSimd.tla"
jcheck "issue #74: BitSet/DomFn interp reference" 'r["status"] == "ok" and r["distinct"] == 1728 and r["path"] == "interp" and code == 0' "$T" -json -interp "$ASDIR/BitSimd.tla"
"$T" --emit-zig "$ASDIR/bitsimdzig" "$ASDIR/BitSimd.tla" >/dev/null 2>&1
if grep -q "\.intersects(" "$ASDIR/bitsimdzig/spec.zig" && grep -Eq "\.allCmp(Val)?\(" "$ASDIR/bitsimdzig/spec.zig" && grep -Eq "\.anyCmp(Val)?\(" "$ASDIR/bitsimdzig/spec.zig"; then ok "issue #74: emits branchless BitSet & SIMD DomFn ops"; else bad "issue #74: missing branchless/SIMD ops in spec.zig"; fi

# --- #51: tlz eval --why-not guard failure breakdown
cat > "$ASDIR/WhyNot.tla" <<'EOF'
---- MODULE WhyNot ----
EXTENDS Naturals
VARIABLES x, ready
Init == x = 0 /\ ready = FALSE
Send(k) == /\ ready = TRUE
           /\ x + k <= 5
           /\ x' = x + k
           /\ UNCHANGED ready
Next == Send(3)
====
EOF
printf 'INIT Init\nNEXT Next\n' > "$ASDIR/WhyNot.cfg"
jcheck "issue #51: eval --why-not reports failing guard in JSON" 'r["status"] == "ok" and r["enabled"] == False and len(r["failedGuards"]) >= 1 and r["failedGuards"][0]["line"] == 5 and r["failedGuards"][0]["value"] == False and code == 0' "$T" eval -json --why-not -state 'x = 4 /\ ready = FALSE' "$ASDIR/WhyNot.tla" 'Send(3)'
wtxt=$("$T" eval --why-not -state 'x = 4 /\ ready = FALSE' "$ASDIR/WhyNot.tla" 'Send(3)')
if echo "$wtxt" | grep -q "Failed guards:" && echo "$wtxt" | grep -q "ready = TRUE"; then ok "issue #51: eval --why-not text output"; else bad "issue #51: eval --why-not text output: $wtxt"; fi

# --- #57: -trace-diff and -dumpTrace mermaid (safety + liveness lasso)
cat > "$ASDIR/DiffTrace.tla" <<'EOF'
---- MODULE DiffTrace ----
EXTENDS Naturals
VARIABLES x, msgs, rec
Init == x = 0 /\ msgs = {} /\ rec = [a |-> 0, b |-> 0]
Step1 == x = 0 /\ x' = 1 /\ msgs' = msgs \cup {"m1"} /\ rec' = [rec EXCEPT !.a = 1]
Step2 == x = 1 /\ x' = 2 /\ msgs' = msgs \cup {"m2"} /\ UNCHANGED rec
Next == Step1 \/ Step2
Inv == x < 2
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/DiffTrace.cfg"
dtxt=$("$T" -interp -trace-diff -dumpTrace mermaid "$ASDIR/trace.mmd" "$ASDIR/DiffTrace.tla" 2>&1 || true)
if echo "$dtxt" | grep -q 'msgs = + {"m1"}' && echo "$dtxt" | grep -q '\.a: 0 -> 1'; then ok "issue #57: -trace-diff structural set & record diff (interp)"; else bad "issue #57: -trace-diff interp output: $dtxt"; fi
if grep -q "flowchart TD" "$ASDIR/trace.mmd" && grep -q 'msgs + ' "$ASDIR/trace.mmd" && grep -q -- '-->|' "$ASDIR/trace.mmd"; then ok "issue #57: -dumpTrace mermaid safety diagram"; else bad "issue #57: bad mermaid output"; fi
cdtxt=$("$T" -compiled -trace-diff "$ASDIR/DiffTrace.tla" 2>&1 || true)
if echo "$cdtxt" | grep -q 'x = 0 -> 1' && echo "$cdtxt" | grep -q 'x = 1 -> 2'; then ok "issue #57: -trace-diff compiled output"; else bad "issue #57: -trace-diff compiled output: $cdtxt"; fi

cat > "$ASDIR/LiveMmd.tla" <<'EOF'
---- MODULE LiveMmd ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <> (x = 9)
====
EOF
printf 'SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/LiveMmd.cfg"
"$T" -interp -dumpTrace mermaid "$ASDIR/live.mmd" "$ASDIR/LiveMmd.tla" >/dev/null 2>&1 || true
if grep -q "flowchart TD" "$ASDIR/live.mmd" && grep -q -- '-.->|"loop back to State' "$ASDIR/live.mmd"; then ok "issue #57: -dumpTrace mermaid liveness lasso"; else bad "issue #57: bad liveness mermaid"; fi

# --- #52: tlz lint static analyzer (rules + clean spec + MCP tlz_lint)
cat > "$ASDIR/LintBad.tla" <<'EOF'
---- MODULE LintBad ----
EXTENDS Naturals
CONSTANTS N, UnusedC
VARIABLES x, y, unused_v
Init == x = 0 /\ y = 0
Inc == x = x + 1 /\ UNCHANGED y
Half == x' = x + 1
Next == Inc \/ Half
DeadHelper == \E x \in 0..N : x > 0
====
EOF
printf 'CONSTANTS N = 2 UnusedC = 1\nINIT Init\nNEXT Next\n' > "$ASDIR/LintBad.cfg"
jcheck "issue #52: tlz lint detects all 5 diagnostic categories" 'r["status"] == "warn" and {"unprimed-update", "missing-assignment", "unused-var", "unused-const", "unused-def", "shadowed-name"}.issubset({d["code"] for d in r["diagnostics"]}) and code == 0' "$T" lint -json "$ASDIR/LintBad.tla"

cat > "$ASDIR/LintGood.tla" <<'EOF'
---- MODULE LintGood ----
EXTENDS Naturals
CONSTANT N
VARIABLES x, y
Init == x = 0 /\ y = 0
IncX == x < N /\ x' = x + 1 /\ UNCHANGED y
IncY == y < N /\ y' = y + 1 /\ UNCHANGED x
Next == IncX \/ IncY
Inv == x <= N /\ y <= N
====
EOF
printf 'CONSTANT N = 2\nINIT Init\nNEXT Next\nINVARIANT Inv\n' > "$ASDIR/LintGood.cfg"
jcheck "issue #52: tlz lint clean spec returns ok with zero diagnostics" 'r["status"] == "ok" and r["diagnostics"] == [] and code == 0' "$T" lint -json "$ASDIR/LintGood.tla"

# MCP check for tlz_lint and tlz_eval(whyNot)
mcp_out=$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"tlz_lint","arguments":{"spec":"%s"}}}\n{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"tlz_eval","arguments":{"spec":"%s","expr":"Send(3)","state":"x = 4 /\\\\ ready = FALSE","whyNot":true}}}\n' "$ASDIR/LintBad.tla" "$ASDIR/WhyNot.tla" | "$T" mcp)
if echo "$mcp_out" | python3 -c '
import sys, json
lines = [json.loads(l) for l in sys.stdin if l.strip()]
assert len(lines) == 2
l1 = lines[0]["result"]["structuredContent"]
l2 = lines[1]["result"]["structuredContent"]
assert l1["status"] == "warn" and any(d["code"] == "unprimed-update" for d in l1["diagnostics"])
assert l2["status"] == "ok" and l2["enabled"] is False and len(l2["failedGuards"]) >= 1
'; then ok "issues #51 & #52: MCP tlz_lint and tlz_eval(whyNot)"; else bad "issues #51 & #52: MCP failed: $mcp_out"; fi

# --- #66: compact State packing + sound overflow fallback (int & EnumStr)
cat > "$ASDIR/PackOverflowInt.tla" <<'EOF'
---- MODULE PackOverflowInt ----
EXTENDS Naturals
VARIABLE x
TypeOK == x \in 0..255
Init == x = 254
Next == x < 260 /\ x' = x + 1
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/PackOverflowInt.cfg"
jcheck "issue #66: narrow int overflow falls back cleanly and catches TypeOK violation" 'r["status"] == "invariant" and r["name"] == "TypeOK" and r["trace"][-1]["state"]["x"] == 256 and code == 12' "$T" -compiled -json "$ASDIR/PackOverflowInt.tla"

cat > "$ASDIR/PackOverflowEnum.tla" <<'EOF'
---- MODULE PackOverflowEnum ----
VARIABLE st
TypeOK == st \in {"idle", "busy"}
Init == st = "idle"
Next == \/ (st = "idle" /\ st' = "busy")
        \/ (st = "busy" /\ st' = "error")
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/PackOverflowEnum.cfg"
jcheck "issue #66: EnumStr out-of-domain falls back cleanly and catches TypeOK violation" 'r["status"] == "invariant" and r["name"] == "TypeOK" and r["trace"][-1]["state"]["st"] == "error" and code == 12' "$T" -compiled -json "$ASDIR/PackOverflowEnum.tla"

# --- -const / -D overrides, -config - (stdin), fast-cache isolation, and MCP constants
cat > "$ASDIR/Plant.tla" <<'EOF'
---- MODULE Plant ----
EXTENDS Naturals
CONSTANTS N, Guard, StepOp(_)
VARIABLE x
SafeStep(v) == v < N /\ x' = v + 1
BugStep(v) == v < N + 1 /\ x' = v + 1
Init == x = 0
Next == (Guard => x < N) /\ StepOp(x)
Inv == x <= N
====
EOF
printf 'CONSTANTS\n  N = 3\n  Guard = TRUE\n  StepOp <- SafeStep\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/Plant.cfg"
jcheck "-const baseline passes (interp)" 'r["status"] == "ok" and r["distinct"] == 4 and code == 0' "$T" -json -interp "$ASDIR/Plant.tla"
jcheck "-const flips Guard=FALSE and subst StepOp<-BugStep catches violation (interp)" 'r["status"] == "invariant" and r["name"] == "Inv" and r["trace"][-1]["state"]["x"] == 4 and code == 12' "$T" -json -interp -const Guard=FALSE -const 'StepOp<-BugStep' "$ASDIR/Plant.tla"
jcheck "-D alias and last-override-wins (compiled fast-cache isolation)" 'r["status"] == "ok" and r["distinct"] == 6 and r["path"] == "compiled" and code == 0' "$T" -json -compiled -D N=2 -D N=5 "$ASDIR/Plant.tla"
jcheck "-const different value on same spec/cfg does not hit stale fast cache" 'r["status"] == "ok" and r["distinct"] == 3 and r["path"] == "compiled" and code == 0' "$T" -json -compiled -const N=2 "$ASDIR/Plant.tla"
jcheck "-const in tlz eval" 'r["value"] == 10 and code == 0' "$T" eval -json -const N=10 "$ASDIR/Plant.tla" 'N'
jcheck "-const malformed fails with exit 151 and hint" 'r["status"] == "setup-error" and r["kind"] == "config" and "hint" in r and code == 151' "$T" -json -interp -const 'N=' "$ASDIR/Plant.tla"

# -config - (stdin) for check (interp & compiled), eval, lint, and conflict with conform -trace -
cfg_in=$'CONSTANTS N = 2 Guard = TRUE StepOp <- SafeStep\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n'
out_stdin=$(printf '%s' "$cfg_in" | "$T" -json -interp -config - "$ASDIR/Plant.tla" 2>/dev/null)
if printf '%s' "$out_stdin" | python3 -c 'import json,sys; r=json.loads(sys.stdin.read().splitlines()[-1]); assert r["status"]=="ok" and r["distinct"]==3'; then ok "-config - stdin (interp)"; else bad "-config - stdin (interp): $out_stdin"; fi
out_stdin_c=$(printf '%s' "$cfg_in" | "$T" -json -compiled -config - "$ASDIR/Plant.tla" 2>/dev/null)
if printf '%s' "$out_stdin_c" | python3 -c 'import json,sys; r=json.loads(sys.stdin.read().splitlines()[-1]); assert r["status"]=="ok" and r["distinct"]==3 and r["path"]=="compiled"'; then ok "-config - stdin (compiled)"; else bad "-config - stdin (compiled): $out_stdin_c"; fi
jcheck "-config - with conform -trace - rejected cleanly" 'r["status"] == "setup-error" and r["kind"] == "config" and "stdin" in r["message"] and code == 151' "$T" conform -json -config - -trace - "$ASDIR/Plant.tla"

# MCP constants + autoSymmetry
mcp_const=$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"tlz_check","arguments":{"spec":"%s","mode":"interp","constants":{"Guard":false,"StepOp":"<- BugStep","N":2}}}}\n{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"tlz_check","arguments":{"spec":"%s","mode":"interp","autoSymmetry":true}}}\n' "$ASDIR/Plant.tla" "$ASDIR/Sym.tla" | "$T" mcp)
if echo "$mcp_const" | python3 -c '
import sys, json
lines = [json.loads(l) for l in sys.stdin if l.strip()]
assert len(lines) == 2
c1 = lines[0]["result"]["structuredContent"]
c2 = lines[1]["result"]["structuredContent"]
assert c1["status"] == "invariant" and c1["trace"][-1]["state"]["x"] == 3
assert c2["status"] == "invariant" and c2["distinct"] == 3
'; then ok "MCP constants and autoSymmetry"; else bad "MCP constants/autoSymmetry: $mcp_const"; fi

# --- No-Zig CI fallback: fast fail on -compiled, clean fallbackReason past -budget, quiet on tiny specs
NOZIG_CACHE="$ASDIR/nozig-cache"
jcheck "no-zig: -compiled fails fast with hint" 'r["status"] == "setup-error" and r["kind"] == "semantic" and "hint" in r and code == 150' env PATH=/usr/bin:/bin TLZ_CACHE="$NOZIG_CACHE" "$T" -json -compiled Inf.tla
jcheck "no-zig: tiny spec finishes without fallbackReason" 'r["status"] == "ok" and "fallbackReason" not in r and code == 0' env PATH=/usr/bin:/bin TLZ_CACHE="$NOZIG_CACHE" "$T" -json "$ASDIR/Plant.tla"
jcheck "no-zig: auto run crossing -budget emits fallbackReason zig-not-found" 'r["status"] == "incomplete" and r["reason"] == "timeout" and r.get("fallbackReason") == "zig-not-found" and code == 98' env PATH=/usr/bin:/bin TLZ_CACHE="$NOZIG_CACHE" "$T" -json -budget 0.2 -timeout 0.6 Inf.tla

# --- Issue #70: share-nothing partitioned-owner BFS exact counts & shortest traces across 1,2,4,8,16 workers
cat > "$ASDIR/PartBFS.tla" <<'EOF'
---- MODULE PartBFS ----
EXTENDS Naturals
CONSTANTS N, Lim, Bad, D
VARIABLES x, y
Init == x = [i \in D |-> 0] /\ y = 0
Next ==
  \E i \in D :
    /\ x[i] < N
    /\ y < Lim
    /\ x' = [x EXCEPT ![i] = @ + 1]
    /\ y' = y + 1
Inv == \A i \in D : x[i] <= Bad
====
EOF
printf 'CONSTANTS\n  N = 10\n  Lim = 5\n  Bad = 5\n  D = {d1, d2, d3, d4, d5, d6, d7}\nINIT Init\nNEXT Next\nINVARIANT Inv\n' > "$ASDIR/PartBFS.cfg"
# Passing run (-deadlock, Lim=5, Bad=5 -> 792 distinct states across multiple PartBlocks & inbox drains)
part_ref=$("$T" -json -compiled -deadlock -workers 1 "$ASDIR/PartBFS.tla" | tail -n 1)
part_dist=$(printf '%s' "$part_ref" | python3 -c 'import json,sys; print(json.load(sys.stdin)["distinct"])')
part_gen=$(printf '%s' "$part_ref" | python3 -c 'import json,sys; print(json.load(sys.stdin)["generated"])')
for pw in 1 2 4 8 16; do
    jcheck "issue #70: partitioned BFS passing exact counts (workers=$pw)" "r['status'] == 'ok' and r['distinct'] == $part_dist and r['generated'] == $part_gen and code == 0" "$T" -json -compiled -deadlock -workers "$pw" "$ASDIR/PartBFS.tla"
done
# Invariant violation (Bad=3 -> x[i] reaches 4 at depth 4 -> shortest trace has 5 states)
for pw in 1 2 4 8 16; do
    jcheck "issue #70: partitioned BFS invariant replay shortest trace (workers=$pw)" 'r["status"] == "invariant" and r["name"] == "Inv" and len(r["trace"]) == 5 and code == 12' "$T" -json -compiled -deadlock -workers "$pw" -const Bad=3 "$ASDIR/PartBFS.tla"
done
# Deadlock detection (Lim=3, deadlock enabled -> deadlocks at y=3, shortest trace has 4 states)
for pw in 1 2 4 8 16; do
    jcheck "issue #70: partitioned BFS deadlock replay shortest trace (workers=$pw)" 'r["status"] == "deadlock" and len(r["trace"]) == 4 and r["trace"][-1]["state"]["y"] == 3 and code == 11' "$T" -json -compiled -workers "$pw" -const Lim=3 "$ASDIR/PartBFS.tla"
done

# --- Issue #72: sound dead-variable canonicalization (-auto-canonicalize / -auto-reduce)
cat > "$ASDIR/DeadProto.tla" <<'EOF'
---- MODULE DeadProto ----
EXTENDS Naturals
CONSTANT K
VARIABLES phase, step, payload, retry
Init == phase = "IDLE" /\ step = 0 /\ payload = 0 /\ retry = 0
IdleWork == phase = "IDLE" /\ step < 4 /\ step' = step + 1 /\ UNCHANGED <<phase, payload, retry>>
Start == phase = "IDLE" /\ \E p \in 1..K, r \in 1..3 : phase' = "ACTIVE" /\ payload' = p /\ retry' = r /\ UNCHANGED step
Finish == phase = "ACTIVE" /\ phase' = "IDLE" /\ UNCHANGED <<step, payload, retry>>
Next == IdleWork \/ Start \/ Finish
Inv == (phase = "ACTIVE") => (payload \in 1..K /\ retry \in 1..3)
InvReadsDead == (phase = "IDLE") => (payload = 0)
====
EOF
printf 'CONSTANTS K = 4\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/DeadProto.cfg"
printf 'CONSTANTS K = 4\nINIT Init\nNEXT Next\nINVARIANT InvReadsDead\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/DeadProtoBad.cfg"
jcheck "issue #72: inspect reports deadVarRules in JSON" 'r["status"] == "ok" and len(r.get("deadVarRules", [])) == 2 and {x["variable"] for x in r["deadVarRules"]} == {"payload", "retry"} and code == 0' "$T" inspect -json "$ASDIR/DeadProto.tla"
dead_raw=$("$T" -json -interp "$ASDIR/DeadProto.tla" | tail -n 1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["distinct"])')
jcheck "issue #72: -auto-canonicalize reduces states (interp)" "r['status'] == 'ok' and r['distinct'] < $dead_raw and code == 0" "$T" -json -interp -auto-canonicalize "$ASDIR/DeadProto.tla"
dead_can=$("$T" -json -interp -auto-canonicalize "$ASDIR/DeadProto.tla" | tail -n 1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["distinct"])')
jcheck "issue #72: -reduce=dead matches compiled == interp" "r['status'] == 'ok' and r['distinct'] == $dead_can and r['path'] == 'compiled' and code == 0" "$T" -json -compiled -reduce=dead "$ASDIR/DeadProto.tla"
jcheck "cli: -reduce (all) enables dead-var canonicalization cleanly" "r['status'] == 'ok' and r['distinct'] == $dead_can and code == 0" "$T" -json -interp -reduce "$ASDIR/DeadProto.tla"
jcheck "issue #72: soundness negative - invariant reading dead var is NOT canonicalized (interp)" 'r["status"] == "invariant" and r["name"] == "InvReadsDead" and code == 12' "$T" -json -interp -auto-canonicalize -config "$ASDIR/DeadProtoBad.cfg" "$ASDIR/DeadProto.tla"
jcheck "issue #72: soundness negative - invariant reading dead var is NOT canonicalized (compiled)" 'r["status"] == "invariant" and r["name"] == "InvReadsDead" and code == 12' "$T" -json -compiled -auto-canonicalize -config "$ASDIR/DeadProtoBad.cfg" "$ASDIR/DeadProto.tla"

# --- Issue #54: sound Partial Order Reduction (-por: Sleep-Set + Ample-Set)
cat > "$ASDIR/PorCounters.tla" <<'EOF'
---- MODULE PorCounters ----
EXTENDS Naturals
CONSTANT N
VARIABLES a, b, c, d
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0
Next ==
  \/ (a < N /\ a' = a + 1 /\ UNCHANGED <<b, c, d>>)
  \/ (b < N /\ b' = b + 1 /\ UNCHANGED <<a, c, d>>)
  \/ (c < N /\ c' = c + 1 /\ UNCHANGED <<a, b, d>>)
  \/ (d < N /\ d' = d + 1 /\ UNCHANGED <<a, b, c>>)
InvAll == a + b + c + d <= 4 * N
InvD == d <= N
InvInterleavingBug == ~(a = 2 /\ b = 0 /\ c = 0 /\ d = 0)
====
EOF
printf 'CONSTANTS N = 5\nINIT Init\nNEXT Next\nINVARIANT InvAll\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/PorCounters.cfg"
printf 'CONSTANTS N = 5\nINIT Init\nNEXT Next\nINVARIANT InvD\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/PorCountersD.cfg"
printf 'CONSTANTS N = 5\nINIT Init\nNEXT Next\nINVARIANT InvInterleavingBug\nCHECK_DEADLOCK FALSE\n' > "$ASDIR/PorCountersBug.cfg"
por_base_gen=$("$T" -json -compiled "$ASDIR/PorCounters.tla" | tail -n 1 | python3 -c 'import json,sys; print(json.load(sys.stdin)["generated"])')
jcheck "issue #54: -por Sleep-Set cuts transitions >= 3x (interp)" "r['status'] == 'ok' and r['distinct'] == 1296 and r['generated'] * 3 <= $por_base_gen and code == 0" "$T" -json -interp -por "$ASDIR/PorCounters.tla"
jcheck "issue #54: -por Sleep-Set cuts transitions >= 3x (compiled)" "r['status'] == 'ok' and r['distinct'] == 1296 and r['generated'] * 3 <= $por_base_gen and r['path'] == 'compiled' and code == 0" "$T" -json -compiled -por "$ASDIR/PorCounters.tla"
jcheck "issue #54: -por Ample-Set collapses invisible counters (interp)" 'r["status"] == "ok" and r["distinct"] == 21 and r["generated"] == 21 and code == 0' "$T" -json -interp -por -config "$ASDIR/PorCountersD.cfg" "$ASDIR/PorCounters.tla"
jcheck "issue #54: -por Ample-Set collapses invisible counters (compiled)" 'r["status"] == "ok" and r["distinct"] == 21 and r["generated"] == 21 and r["path"] == "compiled" and code == 0' "$T" -json -compiled -por -config "$ASDIR/PorCountersD.cfg" "$ASDIR/PorCounters.tla"
jcheck "issue #54: soundness negative - catches interleaving-only bug (interp)" 'r["status"] == "invariant" and r["name"] == "InvInterleavingBug" and len(r["trace"]) == 3 and code == 12' "$T" -json -interp -por -config "$ASDIR/PorCountersBug.cfg" "$ASDIR/PorCounters.tla"
jcheck "issue #54: soundness negative - catches interleaving-only bug (compiled)" 'r["status"] == "invariant" and r["name"] == "InvInterleavingBug" and len(r["trace"]) == 3 and code == 12' "$T" -json -compiled -por -config "$ASDIR/PorCountersBug.cfg" "$ASDIR/PorCounters.tla"
printf 'CONSTANTS N = 2\nINIT Init\nNEXT Next\nINVARIANT InvAll\nCHECK_DEADLOCK TRUE\n' > "$ASDIR/PorCountersDL.cfg"
jcheck "issue #54: soundness - detects terminal deadlock under -por (compiled)" 'r["status"] == "deadlock" and len(r["trace"]) == 9 and code == 11' "$T" -json -compiled -por -config "$ASDIR/PorCountersDL.cfg" "$ASDIR/PorCounters.tla"

# MCP reduce (unified) + legacy autoCanonicalize/por compat + tlz sim + removed legacy flags
mcp_red=$(printf '{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"tlz_check","arguments":{"spec":"%s","mode":"interp","reduce":true}}}\n{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"tlz_check","arguments":{"spec":"%s","config":"%s","mode":"interp","reduce":"por"}}}\n{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"tlz_check","arguments":{"spec":"%s","mode":"interp","autoCanonicalize":true}}}\n' "$ASDIR/DeadProto.tla" "$ASDIR/PorCounters.tla" "$ASDIR/PorCountersD.cfg" "$ASDIR/DeadProto.tla" | "$T" mcp)
if echo "$mcp_red" | python3 -c "
import sys, json
lines = [json.loads(l) for l in sys.stdin if l.strip()]
assert len(lines) == 3
c1 = lines[0]['result']['structuredContent']
c2 = lines[1]['result']['structuredContent']
c3 = lines[2]['result']['structuredContent']
assert c1['status'] == 'ok' and c1['distinct'] == $dead_can
assert c2['status'] == 'ok' and c2['distinct'] == 21
assert c3['status'] == 'ok' and c3['distinct'] == $dead_can
"; then ok "MCP reduce (unified + legacy compat)"; else bad "MCP reduce: $mcp_red"; fi

jcheck "cli: -reduce (all) applies sym on symmetric spec" 'r["status"] == "invariant" and r["distinct"] == 3 and code == 12' "$T" -json -interp -reduce "$ASDIR/Sym.tla"
jcheck "cli: -reduce (all) applies por when no sym/dead" 'r["status"] == "ok" and r["distinct"] == 21 and r["generated"] == 21 and code == 0' "$T" -json -interp -reduce -config "$ASDIR/PorCountersD.cfg" "$ASDIR/PorCounters.tla"
jcheck "cli: unknown -reduce=bogus fails with exit 151 and hint" 'r["status"] == "setup-error" and r["kind"] == "config" and "hint" in r and code == 151' "$T" -json -reduce=bogus "$ASDIR/PorCounters.tla"
jcheck "cli: tlz sim subcommand works with -num/-depth/-seed" 'r["status"] == "ok" and r["mode"] == "simulate" and r["traces"] == 5 and r["seed"] == 42 and code == 0' "$T" sim -json -num 5 -depth 10 -seed 42 "$ASDIR/PorCounters.tla"
jcheck "cli: removed --parse flag rejected with exit 151" 'r["status"] == "setup-error" and r["kind"] == "config" and code == 151' "$T" -json --parse "$ASDIR/PorCounters.tla"
jcheck "cli: removed -stats flag rejected with exit 151" 'r["status"] == "setup-error" and r["kind"] == "config" and code == 151' "$T" -json -stats "$ASDIR/PorCounters.tla"

# Issue #86: sentinel+record, @@ on records/mixed maps, and external CommunityModules FiniteSetsExt/SequencesExt intrinsics
I86DIR="$ASDIR/i86"
mkdir -p "$I86DIR"
cat > "$I86DIR/SentinelRec.tla" <<'EOF'
---- MODULE SentinelRec ----
CONSTANT NULL
VARIABLE msg
Init == msg = NULL
Next == \/ (msg = NULL /\ msg' = [type |-> "Ping", src |-> 1])
        \/ (msg /= NULL /\ msg.type = "Ping" /\ msg' = NULL)
Inv == msg = NULL \/ (msg.type = "Ping" /\ msg.src = 1)
====
EOF
printf 'CONSTANT NULL = NULL\nINIT Init\nNEXT Next\nINVARIANT Inv\n' > "$I86DIR/SentinelRec.cfg"
jcheck "issue #86: sentinel + record compiles cleanly" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 2 and r["generated"] == 3 and code == 0' "$T" -json -deadlock -compiled "$I86DIR/SentinelRec.tla"

cat > "$I86DIR/RecMerge.tla" <<'EOF'
---- MODULE RecMerge ----
EXTENDS Integers, TLC
VARIABLE r
Init == r = [a |-> 1] @@ [b |-> 2]
Next == \/ (r.a < 3 /\ r' = ("a" :> (r.a + 1)) @@ r)
        \/ (r.b < 3 /\ r' = [b |-> r.b + 1] @@ r)
Inv == r.a >= 1 /\ r.a <= 3 /\ r.b >= 2 /\ r.b <= 3
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\n' > "$I86DIR/RecMerge.cfg"
jcheck "issue #86: @@ on records and mixed maps compiles cleanly" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 6 and r["generated"] == 8 and code == 0' "$T" -json -deadlock -compiled "$I86DIR/RecMerge.tla"

cat > "$I86DIR/FiniteSetsExt.tla" <<'EOF'
---- MODULE FiniteSetsExt ----
EXTENDS Integers, FiniteSets
RECURSIVE MapThenFoldSet(_, _, _, _, _)
MapThenFoldSet(op(_, _), base, f(_), choose(_), S) ==
    IF S = {} THEN base
    ELSE LET x == choose(S)
         IN op(f(x), MapThenFoldSet(op, base, f, choose, S \ {x}))
FoldSet(op(_, _), base, S) == MapThenFoldSet(op, base, LAMBDA x: x, LAMBDA s: CHOOSE x \in s: TRUE, S)
ReduceSet(op(_, _), S, acc) == FoldSet(op, acc, S)
SumSet(S) == FoldSet(LAMBDA x, y: x + y, 0, S)
Quantify(S, P(_)) == MapThenFoldSet(LAMBDA x, y: x + y, 0, LAMBDA x: IF P(x) THEN 1 ELSE 0, LAMBDA s: CHOOSE x \in s: TRUE, S)
====
EOF
cat > "$I86DIR/ExtFolds.tla" <<'EOF'
---- MODULE ExtFolds ----
EXTENDS Integers, Sequences, FiniteSets, FiniteSetsExt, SequencesExt
VARIABLES s, q
Init == s = {} /\ q = <<>>
Next == \/ (\E x \in 1..3 : x \notin s /\ s' = s \cup {x} /\ q' = Append(q, x))
        \/ (s /= {} /\ s' = {} /\ q' = <<>>)
Inv == SumSet(s) = FoldLeft(LAMBDA a, b: a + b, 0, q)
    /\ SumSet(s) = FoldRight(LAMBDA a, b: a + b, q, 0)
    /\ SumSet(s) = ReduceSet(LAMBDA a, b: a + b, s, 0)
    /\ Quantify(s, LAMBDA x: x >= 2) <= Cardinality(s)
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\n' > "$I86DIR/ExtFolds.cfg"
jcheck "issue #86: external CommunityModules FiniteSetsExt/SequencesExt compiles cleanly" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 16 and r["generated"] == 31 and code == 0' "$T" -json -deadlock -compiled "$I86DIR/ExtFolds.tla"

# Issue #89: -maxmem RSS memory guard (interp, compiled, sim, env var, invalid syntax)
jcheck "issue #89: invalid -maxmem fails cleanly with exit 151" 'r["status"] == "setup-error" and r["kind"] == "config" and "hint" in r and code == 151' "$T" -json -maxmem 0 "$I86DIR/SentinelRec.tla"
jcheck "issue #89: -maxmem 1K stops interpreter cleanly with exit 98" 'r["status"] == "incomplete" and r["reason"] == "maxmem" and r["peakRssBytes"] > 0 and r["maxMemBytes"] == 1024 and code == 98' "$T" -json -interp -maxmem 1K "$D/Inf.tla"
jcheck "issue #89: -maxmem 1K stops compiled checker cleanly with exit 98" 'r["status"] == "incomplete" and r["reason"] == "maxmem" and r["path"] == "compiled" and r["peakRssBytes"] > 0 and r["maxMemBytes"] == 1024 and code == 98' "$T" -json -compiled -maxmem 1K "$D/Inf.tla"
jcheck "issue #89: -maxmem 1K stops simulation cleanly with exit 98" 'r["status"] == "incomplete" and r["reason"] == "maxmem" and r["mode"] == "simulate" and r["peakRssBytes"] > 0 and code == 98' "$T" sim -json -interp -num 100 -depth 50 -seed 1 -maxmem 1K "$D/Inf.tla"
jcheck "issue #89: TLZ_MAXMEM env var respected" 'r["status"] == "incomplete" and r["reason"] == "maxmem" and r["maxMemBytes"] == 2048 and code == 98' env TLZ_MAXMEM=2K "$T" -json -interp "$D/Inf.tla"
jcheck "issue #89: generous -maxmem 50% allows normal check to pass" 'r["status"] == "ok" and code == 0' "$T" -json -interp -maxmem 50% "$I86DIR/SentinelRec.tla"

# Issue #97: filtered function set in Init (DomFn vs Fn)
I97DIR="$ASDIR/i97"
mkdir -p "$I97DIR"
cat > "$I97DIR/FnFilterInit.tla" <<'EOF'
---- MODULE FnFilterInit ----
EXTENDS Integers
CONSTANTS Keys, Special
VARIABLE f

Init == f \in {g \in [Keys -> -1..2] :
                 \A k \in Keys : IF k \in Special THEN g[k] = -1 ELSE g[k] >= 0}

Next == \E k \in Keys : /\ f[k] < 2
                        /\ f' = [f EXCEPT ![k] = @ + 1]

Spec == Init /\ [][Next]_f

TypeOK == f \in [Keys -> -1..2]
====
EOF
cat > "$I97DIR/FnFilterInit.cfg" <<'EOF'
CONSTANTS
    Keys = {k1, k2}
    Special = {k2}
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
jcheck "issue #97: filtered function set in Init (interp)" 'r["status"] == "ok" and r["generated"] == 20 and r["distinct"] == 12 and code == 0' "$T" check -json -interp -config "$I97DIR/FnFilterInit.cfg" "$I97DIR/FnFilterInit.tla"
jcheck "issue #97: filtered function set in Init (compiled)" 'r["status"] == "ok" and r["path"] == "compiled" and r["generated"] == 20 and r["distinct"] == 12 and code == 0' "$T" check -json -compiled -config "$I97DIR/FnFilterInit.cfg" "$I97DIR/FnFilterInit.tla"

# Issue #98: EXCEPT key from a variable typed as []const rt.Val (<<>> or mixed tuple)
cat > "$I97DIR/SeqKey.tla" <<'EOF'
---- MODULE SeqKey ----
EXTENDS Integers, Sequences
CONSTANTS Keys
VARIABLES owners, job

Init == /\ owners = [k \in Keys |-> {}]
        /\ job = <<>>

Start(k) == /\ job = <<>>
            /\ job' = <<k, 1>>
            /\ owners' = [owners EXCEPT ![k] = @ \cup {"w"}]

End == /\ job # <<>>
       /\ owners' = [owners EXCEPT ![job[1]] = @ \ {"w"}]
       /\ job' = <<>>

Next == (\E k \in Keys : Start(k)) \/ End
Spec == Init /\ [][Next]_<<owners, job>>
TypeOK == owners \in [Keys -> SUBSET {"w"}]
====
EOF
cat > "$I97DIR/SeqKey.cfg" <<'EOF'
CONSTANTS
    Keys = {k1, k2}
SPECIFICATION Spec
INVARIANT TypeOK
CHECK_DEADLOCK FALSE
EOF
jcheck "issue #98: rt.Val EXCEPT key (interp)" 'r["status"] == "ok" and r["generated"] == 5 and r["distinct"] == 3 and code == 0' "$T" check -json -interp -config "$I97DIR/SeqKey.cfg" "$I97DIR/SeqKey.tla"
jcheck "issue #98: rt.Val EXCEPT key (compiled)" 'r["status"] == "ok" and r["path"] == "compiled" and r["generated"] == 5 and r["distinct"] == 3 and code == 0' "$T" check -json -compiled -config "$I97DIR/SeqKey.cfg" "$I97DIR/SeqKey.tla"

# Issue #99: failed zig build-exe surfaces first Zig compiler error line + hint in JSON and text
FAKEZIG="$I97DIR/fakebin"
mkdir -p "$FAKEZIG"
cat > "$FAKEZIG/zig" <<'EOF'
#!/bin/sh
if [ "$1" = "version" ]; then echo "0.17.1"; exit 0; fi
echo "spec.zig:45:686: error: expected type 'rt.Str', found 'rt.Val'" >&2
exit 1
EOF
chmod +x "$FAKEZIG/zig"
I99CACHE="$I97DIR/cache99"
jcheck "issue #99: failed zig build-exe reports first error line & hint (json)" 'r["status"] == "setup-error" and r["kind"] == "semantic" and "spec.zig:45:686: error:" in r["message"] and "-interp" in r.get("hint", "") and code == 150' env TLZ_CACHE="$I99CACHE" PATH="$FAKEZIG:$PATH" "$T" check -json -compiled -config "$I97DIR/SeqKey.cfg" "$I97DIR/SeqKey.tla"
out99=$(env TLZ_CACHE="$I99CACHE" PATH="$FAKEZIG:$PATH" "$T" check -compiled -config "$I97DIR/SeqKey.cfg" "$I97DIR/SeqKey.tla" 2>&1 || true)
if echo "$out99" | grep -q "spec.zig:45:686: error:" && echo "$out99" | grep -q -- "-interp"; then
  ok "issue #99: failed zig build-exe reports first error line & hint (text)"
else
  bad "issue #99 text output: $out99"
fi

# Issue #49: tlz testgen (JSONL round-trip with tlz conform + ITF export)
TGDIR=$(mktemp -d)
trap 'rm -rf "$ASDIR" "$I97DIR" "$TGDIR"' EXIT
jcheck "issue #49: tlz testgen actions JSONL" 'r["status"] == "ok" and r["actionsCovered"] == r["actionsTotal"] and r["actionsTotal"] == 3 and r["uncovered"] == [] and r["traces"] >= 1 and code == 0' "$T" testgen -json -coverage-target actions -maxtraces 10 -maxdepth 20 -out "$TGDIR/jsonl" ../conform/Q.tla
for tf in "$TGDIR"/jsonl/*.jsonl; do
  jcheck "issue #49: testgen JSONL passes conform ($(basename "$tf"))" 'r["status"] == "conforms" and code == 0' "$T" conform -json -trace "$tf" ../conform/Q.tla
done
jcheck "issue #49: tlz testgen ITF format" 'r["status"] == "ok" and r["format"] == "itf" and len(r["files"]) >= 1 and code == 0' "$T" testgen -json -format itf -out "$TGDIR/itf" ../conform/Q.tla

# Issue #59: tlz diff (structural, coverage newlyDead, and --check-refinement)
cat > "$TGDIR/Old.tla" <<'EOF'
---- MODULE Old ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 3 /\ x' = x + 1
Reset == x = 3 /\ x' = 0
Next == Inc \/ Reset
Inv == x <= 3
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\n' > "$TGDIR/Old.cfg"
cat > "$TGDIR/GoodRef.tla" <<'EOF'
---- MODULE GoodRef ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Inc == x < 3 /\ x' = x + 1 /\ y' = y
Tick == y < 1 /\ y' = y + 1 /\ x' = x
Reset == x = 3 /\ x' = 0 /\ y' = 0
Next == Inc \/ Tick \/ Reset
Inv == x <= 3
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\n' > "$TGDIR/GoodRef.cfg"
cat > "$TGDIR/BadRef.tla" <<'EOF'
---- MODULE BadRef ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 3 /\ x' = x + 1
Jump == x = 0 /\ x' = 3
Reset == FALSE /\ x' = 0
Next == Inc \/ Jump \/ Reset
Inv == x <= 3
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT Inv\n' > "$TGDIR/BadRef.cfg"
jcheck "issue #59: tlz diff valid refinement" 'r["status"] == "ok" and r["refinement"] == "holds" and r["variables"]["added"] == ["y"] and r["actions"]["added"] == ["Tick"] and code == 0' "$T" diff -json --check-refinement "$TGDIR/Old.tla" "$TGDIR/GoodRef.tla"
jcheck "issue #59: tlz diff broken refinement + newlyDead" 'r["status"] == "refinement-violated" and r["refinement"] == "violated" and r["actions"]["newlyDead"] == ["Reset"] and len(r["trace"]) == 2 and code == 13' "$T" diff -json --check-refinement "$TGDIR/Old.tla" "$TGDIR/BadRef.tla"

# Issue #53: -inductive TypeOK CTI finder (interp, compiled, and -simulate)
cat > "$TGDIR/Ind.tla" <<'EOF'
---- MODULE Ind ----
EXTENDS Naturals
VARIABLES x, y
TypeOK == x \in 0..5 /\ y \in 0..5
Init == x = 0 /\ y = 0
Step == x < 5 /\ x' = x + 1 /\ y' = y + 1
Next == Step
WeakInv == y <= 5 /\ (x = 0 => y = 0)
StrongInv == x = y
BadBase == x > 0
====
EOF
printf 'INIT Init\nNEXT Next\nINVARIANT WeakInv\n' > "$TGDIR/Ind.cfg"
jcheck "issue #53: -inductive CTI (interp)" 'r["status"] == "cti" and r["name"] == "WeakInv" and len(r["trace"]) == 2 and r.get("inductive") is True and code == 12' "$T" check -json -interp -inductive TypeOK "$TGDIR/Ind.tla"
jcheck "issue #53: -inductive CTI (compiled)" 'r["status"] == "cti" and r["path"] == "compiled" and r["name"] == "WeakInv" and len(r["trace"]) == 2 and r.get("inductive") is True and code == 12' "$T" check -json -compiled -inductive TypeOK "$TGDIR/Ind.tla"
jcheck "issue #53: -inductive CTI (simulate)" 'r["status"] == "cti" and r["mode"] == "simulate" and len(r["trace"]) == 2 and code == 12' "$T" sim -json -interp -inductive TypeOK -num 500 -seed 1 "$TGDIR/Ind.tla"
jcheck "issue #53: -inductive StrongInv ok (interp)" 'r["status"] == "ok" and r.get("inductive") is True and code == 0' "$T" check -json -interp -inductive TypeOK -inv StrongInv "$TGDIR/Ind.tla"
jcheck "issue #53: -inductive StrongInv ok (compiled)" 'r["status"] == "ok" and r["path"] == "compiled" and r.get("inductive") is True and code == 0' "$T" check -json -compiled -inductive TypeOK -inv StrongInv "$TGDIR/Ind.tla"
jcheck "issue #53: -inductive BadBase fails Init => Inv" 'r["status"] == "invariant-init" and r["name"] == "BadBase" and code == 12' "$T" check -json -interp -inductive TypeOK -inv BadBase "$TGDIR/Ind.tla"

# Issue #10: compiled tableau properties and WF/SF inside a property
jcheck "issue #10: compiled tableau P1Spec" 'r["status"] == "liveness" and r["path"] == "compiled" and r["distinct"] == 8 and r["loopTo"] == 4 and code == 13' "$T" check -json -compiled -deterministic -config ../lang/LtlP1Spec.cfg ../lang/Ltl.tla
jcheck "issue #10: compiled WF inside property P6Spec (false)" 'r["status"] == "liveness" and r["path"] == "compiled" and r["distinct"] == 8 and code == 13' "$T" check -json -compiled -deterministic -config ../lang/LtlP6Spec.cfg ../lang/Ltl.tla
jcheck "issue #10: compiled WF inside property P7Spec (true)" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 8 and code == 0' "$T" check -json -compiled -deterministic -config ../lang/LtlP7Spec.cfg ../lang/Ltl.tla

# Issue #96: warm local daemon (tlz daemon) & persistent warm tlz mcp cache
DDIR=$(mktemp -d)
cleanup_daemon() {
  TLZ_CACHE="$DDIR/cache" "$T" daemon stop -json >/dev/null 2>&1 || true
  rm -rf "$DDIR"
}
trap cleanup_daemon EXIT
cat > "$DDIR/DTest.tla" <<'EOF'
---- MODULE DTest ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < N /\ x' = x + 1
Inv == x <= N
====
EOF
printf 'INIT Init\nNEXT Next\nCONSTANT N = 4\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$DDIR/DTest.cfg"

jcheck "issue #96: daemon status when stopped" 'r["status"] == "stopped" and r["running"] is False and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" daemon status -json
jcheck "issue #96: daemon start" 'r["status"] == "ok" and r["running"] is True and r["alreadyRunning"] is False and r["idleTimeoutSecs"] == 120 and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" daemon start -idle 120 -json
jcheck "issue #96: daemon start idempotent" 'r["status"] == "ok" and r["running"] is True and r["alreadyRunning"] is True and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" daemon start -idle 120 -json

jcheck "issue #96: daemon warm check (miss)" 'r["status"] == "ok" and r["distinct"] == 5 and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" check -json "$DDIR/DTest.tla"
jcheck "issue #96: daemon warm check (hit)" 'r["status"] == "ok" and r["distinct"] == 5 and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" check -json "$DDIR/DTest.tla"
jcheck "issue #96: daemon warm eval (miss)" 'r["status"] == "ok" and r["value"] == 5 and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" eval -json "$DDIR/DTest.tla" 'N + 1'
jcheck "issue #96: daemon warm eval (hit)" 'r["status"] == "ok" and r["value"] == 5 and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" eval -json "$DDIR/DTest.tla" 'N + 1'
jcheck "issue #96: daemon warm lint (miss)" 'r["status"] == "ok" and r["diagnostics"] == [] and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" lint -json "$DDIR/DTest.tla"
jcheck "issue #96: daemon warm lint (hit)" 'r["status"] == "ok" and r["diagnostics"] == [] and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" lint -json "$DDIR/DTest.tla"
jcheck "issue #96: daemon warm inspect (hit)" 'r["status"] == "ok" and r["module"] == "DTest" and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" inspect -json "$DDIR/DTest.tla"

st1=$(TLZ_CACHE="$DDIR/cache" "$T" daemon status -json)
python3 - "$st1" <<'PY' && ok "issue #96: daemon cacheHits incremented" || bad "issue #96: daemon stats bad: $st1"
import json, sys
d = json.loads(sys.argv[1])
assert d["running"] is True and d["requests"] >= 7 and d["cacheHits"] >= 3, d
PY
req_before=$(python3 -c 'import json,sys; print(json.loads(sys.argv[1])["requests"])' "$st1")

# Bypass flags must NOT hit daemon
jcheck "issue #96: --no-daemon bypass" 'r["status"] == "ok" and r["distinct"] == 5 and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" check -json --no-daemon "$DDIR/DTest.tla"
jcheck "issue #96: TLZ_NO_DAEMON=1 bypass" 'r["status"] == "ok" and r["distinct"] == 5 and code == 0' env TLZ_CACHE="$DDIR/cache" TLZ_NO_DAEMON=1 "$T" check -json "$DDIR/DTest.tla"
req_after=$(TLZ_CACHE="$DDIR/cache" "$T" daemon status -json | python3 -c 'import json,sys; print(json.load(sys.stdin)["requests"])')
if [ "$req_before" = "$req_after" ]; then ok "issue #96: --no-daemon and TLZ_NO_DAEMON=1 did not touch daemon"; else bad "issue #96: bypass incremented requests: $req_before -> $req_after"; fi

# Editing spec file on disk must immediately invalidate daemon cache
printf 'INIT Init\nNEXT Next\nCONSTANT N = 7\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$DDIR/DTest.cfg"
jcheck "issue #96: cfg edit invalidates daemon cache" 'r["status"] == "ok" and r["distinct"] == 8 and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" check -json "$DDIR/DTest.tla"
cat > "$DDIR/DTest.tla" <<'EOF'
---- MODULE DTest ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < N /\ x' = x + 1
Inv == x < N
====
EOF
jcheck "issue #96: spec edit invalidates daemon cache" 'r["status"] == "invariant" and r["name"] == "Inv" and code == 12' env TLZ_CACHE="$DDIR/cache" "$T" check -json "$DDIR/DTest.tla"

# Daemon stop cleanly shuts down
jcheck "issue #96: daemon stop" 'r["status"] == "ok" and r["stopped"] is True and r["wasRunning"] is True and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" daemon stop -json
jcheck "issue #96: daemon status after stop" 'r["status"] == "stopped" and r["running"] is False and code == 0' env TLZ_CACHE="$DDIR/cache" "$T" daemon status -json

# Persistent warm MCP latency (< 10 ms warm end-to-end)
printf 'INIT Init\nNEXT Next\nCONSTANT N = 4\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n' > "$DDIR/DTest.cfg"
cat > "$DDIR/DTest.tla" <<'EOF'
---- MODULE DTest ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < N /\ x' = x + 1
Inv == x <= N
====
EOF
python3 - "$T" "$DDIR/DTest.tla" <<'PY' && ok "issue #96: tlz mcp warm check/eval/lint < 10 ms" || bad "issue #96: tlz mcp warm latency check failed"
import json, subprocess, sys, time
tlz, spec = sys.argv[1], sys.argv[2]
p = subprocess.Popen([tlz, "mcp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, bufsize=1)
def rpc(obj):
    t0 = time.perf_counter()
    p.stdin.write(json.dumps(obj) + "\n")
    p.stdin.flush()
    line = p.stdout.readline()
    ms = (time.perf_counter() - t0) * 1000.0
    return json.loads(line), ms
try:
    r, _ = rpc({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {"protocolVersion": "2025-06-18"}})
    assert "result" in r
    # Warm up each tool
    for idx, (tool, args) in enumerate([
        ("tlz_check", {"spec": spec, "noDeadlock": True}),
        ("tlz_eval", {"spec": spec, "expr": "N + 1"}),
        ("tlz_lint", {"spec": spec}),
        ("tlz_inspect", {"spec": spec}),
    ], start=2):
        r, _ = rpc({"jsonrpc": "2.0", "id": idx, "method": "tools/call", "params": {"name": tool, "arguments": args}})
        assert r["result"]["isError"] is False, r
    # Measure warm roundtrips (median of 5)
    timings = {}
    rid = 10
    for tool, args in [
        ("tlz_check", {"spec": spec, "noDeadlock": True}),
        ("tlz_eval", {"spec": spec, "expr": "N + 1"}),
        ("tlz_lint", {"spec": spec}),
        ("tlz_inspect", {"spec": spec}),
    ]:
        samples = []
        for _ in range(5):
            r, ms = rpc({"jsonrpc": "2.0", "id": rid, "method": "tools/call", "params": {"name": tool, "arguments": args}})
            rid += 1
            assert r["result"]["isError"] is False, r
            samples.append(ms)
        samples.sort()
        med = samples[2]
        timings[tool] = round(med, 3)
        assert med < 10.0, f"{tool} warm median {med:.2f}ms >= 10ms"
    print(f"mcp_warm_ms={timings}", file=sys.stderr)
finally:
    p.stdin.close()
    p.wait(timeout=5)
PY

v=$("$T" --version); [ "${v#tlz }" != "$v" ] && ok "version: $v" || bad "version: $v"
exit $fail
