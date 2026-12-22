#!/usr/bin/env bash
# Language coverage: theorems and proofs skipped, EXTENDS of modules next to the
# spec, CONSTANT N <- Def substitutions, \o and user-defined infix operators,
# records with different fields in one set (compiled as variants), fairness
# actions that assign only some variables, x \in Nat \ {0}, operator parameters
# and LAMBDA, and bound tuples.
# Usage: tests/lang/run.sh   (needs zig-out/bin/tlz, python3; zig for the compiled path)
D="$(cd "$(dirname "$0")" && pwd)"
T="${TLZ:-$D/../../zig-out/bin/tlz}"
export TLZ_CACHE="${TLZ_CACHE:-$D/.cache}"
cd "$D"
fail=0
ok() { echo "ok    $1"; }
bad() { echo "FAIL  $1"; fail=1; }
jcheck() { # name expr cmd...   (r: the last line of stdout as JSON, code: the exit code)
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
both() { # name expr args...: the same check on the interpreter and the compiled path
  local name=$1 expr=$2; shift 2
  jcheck "$name (interp)" "$expr" "$T" -json -interp "$@"
  jcheck "$name (compiled)" "$expr" "$T" -json -compiled "$@"
}
cmp_paths() { # name args...: interpreter and compiled give the same result and trace
  # (-compiled goes on in the interpreter when the generated code does not build)
  local name=$1; shift
  local a b
  a=$("$T" -json -interp "$@" 2>/dev/null | tail -1); b=$("$T" -json -compiled -deterministic "$@" 2>/dev/null | tail -1)
  if A="$a" B="$b" python3 -c '
import json, os
def key(r):
    return (r["status"], r.get("name"), r["generated"], r["distinct"], r["depth"],
            [(s["action"], s.get("changed"), s["state"], s["stateText"]) for s in r.get("trace", [])])
a, b = json.loads(os.environ["A"]), json.loads(os.environ["B"])
assert b["path"] == "compiled", "the generated code does not build"
assert key(a) == key(b), (key(a), key(b))'; then ok "interp = compiled: $name"; else bad "interp != compiled: $name: $a / $b"; fi
}

# --- THEOREM, LEMMA, USE and proofs are skipped; AXIOM is an ASSUME
both "theorems and proofs skipped" 'r["status"] == "ok" and r["distinct"] == 4' Thm.tla
jcheck "ASSUME x \\in Nat \\ {0}" 'r["status"] == "assumption" and code == 10' "$T" -json -interp -config ThmZero.cfg Thm.tla

# --- EXTENDS Base (a file next to the spec), CONSTANT N <- Def
both "EXTENDS a local module, N <- Def" 'r["status"] == "ok" and r["distinct"] == 31' -config MCBase.cfg MCBase.tla
both "Op <- Def with parameters, and Nat <- Def" 'r["status"] == "ok" and r["distinct"] == 7' -config MCBaseOver.cfg MCBase.tla
jcheck "error in an extended module: its file and line" 'r["status"] == "error" and r["file"] == "Base.tla" and r["line"] == 13' "$T" -json -interp -config MCBaseErr.cfg MCBase.tla
jcheck "error in an extended module, compiled: its file and line" 'r["status"] == "error" and r["file"] == "Base.tla" and r["line"] == 13' "$T" -json -compiled -config MCBaseErr.cfg MCBase.tla
jcheck "N <- typo: config error with a hint" 'r["kind"] == "config" and r["line"] == 2 and "MCN" in r["hint"] and code == 151' "$T" -json -config MCBaseTypo.cfg MCBase.tla
cmp_paths "\\o and a user-defined infix operator" -config MCBase.cfg MCBase.tla
# hybrid, no binary cached: the interpreter runs out of budget, then the compiled
# run reports with the extended module's file (once a crash: its file list was freed)
cold=$(mktemp -d)
jcheck "EXTENDS a local module, interpreter then compiled" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 31' env TLZ_CACHE="$cold" "$T" -json -budget 0 -config MCBase.cfg MCBase.tla
rm -rf "$cold"

# --- records with different fields in one set
cmp_paths "variant records" Var.tla
jcheck "variant records: the violation" 'r["status"] == "invariant" and r["name"] == "NoCommit" and r["trace"][-1]["state"]["msgs"][0] == {"kind": "commit"}' "$T" -json -compiled Var.tla
# a variant whose field holds the variant again has no finite type: the compiler
# says so, and hybrid uses the interpreter (once a stack overflow)
jcheck "variant records nested in themselves: hybrid interprets" 'r["status"] == "ok" and r["path"] == "interp" and r["distinct"] == 260' "$T" -json Nest.tla
jcheck "variant records nested in themselves: -compiled says why" 'r["status"] == "setup-error" and code == 150 and "Nest.tla:16" in r["message"] and "field load" in r["message"]' "$T" -json -compiled Nest.tla

# --- WF_x(A) where A assigns only some variables
jcheck "partial fairness action: property holds" 'r["status"] == "ok" and r["distinct"] == 9' "$T" -json -interp -config Cat.cfg Cat.tla
jcheck "partial fairness action: without it, a violation" 'r["status"] == "liveness"' "$T" -json -interp -config CatNoFair.cfg Cat.tla
jcheck "partial fairness action: subscript it does not assign is an error" 'r["status"] == "error" and "look" in r["message"]' "$T" -json -interp -config CatBad.cfg Cat.tla
jcheck "partial fairness action: hybrid falls back to the interpreter" 'r["status"] == "ok" and r["path"] == "interp"' "$T" -json -config Cat.cfg Cat.tla

# --- RECURSIVE, ^, WF_<<..>>, labels, CHOOSE x : x \notin S, unused costly definitions
jcheck "RECURSIVE, ^, WF_<<x, y>>, a label, a definition given a value in the cfg" 'r["status"] == "ok" and r["distinct"] == 12' "$T" -json -interp Misc.tla
jcheck "the same, compiled" 'r["status"] == "ok" and r["distinct"] == 12 and r["path"] == "compiled"' "$T" -json -compiled Misc.tla
jcheck "an unbounded CHOOSE is an error, as in TLC" 'r["status"] == "error" and "unbounded CHOOSE" in r["message"] and r["line"] == 7' "$T" -json -interp -config MiscChoose.cfg Misc.tla
jcheck "a cfg without INIT/NEXT checks only the ASSUMEs" 'r["status"] == "ok" and r["distinct"] == 0 and code == 0' "$T" -json -config MiscAssumeOnly.cfg Misc.tla

# --- INSTANCE: named (N!Op, a refinement checked as a property) and unnamed, WITH, _names
jcheck "INSTANCE WITH: the refinement holds" 'r["status"] == "ok" and r["distinct"] == 7' "$T" -json -interp -config Impl.cfg Impl.tla
jcheck "INSTANCE WITH: a step that breaks it" 'r["status"] == "action-property" and r["name"] == "Refines" and code == 13 and r["trace"][-1]["action"] == "Jump"' "$T" -json -interp -config ImplBad.cfg Impl.tla
jcheck "INSTANCE WITH, compiled: the refinement holds" 'r["status"] == "ok" and r["distinct"] == 7 and r["path"] == "compiled"' "$T" -json -compiled -config Impl.cfg Impl.tla
cmp_paths "INSTANCE WITH: a step that breaks it" -config ImplBad.cfg Impl.tla
jcheck "unnamed INSTANCE, parameters from here, LOCAL" 'r["status"] == "ok" and r["distinct"] == 5' "$T" -json -interp -config Uses.cfg Uses.tla
jcheck "unnamed INSTANCE, compiled" 'r["status"] == "ok" and r["distinct"] == 5' "$T" -json -compiled -config Uses.cfg Uses.tla

# --- ENABLED in an invariant, N <- [M] Def
jcheck "ENABLED in an invariant" 'r["status"] == "ok" and r["distinct"] == 12' "$T" -json -config MiscEnabled.cfg Misc.tla
jcheck "ENABLED in an invariant: violated" 'r["status"] == "invariant-init" and r["name"] == "CanGive"' "$T" -json -interp -config MiscEnabledBad.cfg Misc.tla
cmp_paths "ENABLED in an invariant" -config MiscEnabled.cfg Misc.tla
cmp_paths "ENABLED in an invariant: violated" -config MiscEnabledBad.cfg Misc.tla
jcheck "N <- [Module] Def" 'r["status"] == "ok" and r["distinct"] == 7' "$T" -json -interp -config MCBaseQual.cfg MCBase.tla

# --- operator parameters, LAMBDA, CONSTANT Op(_) <- Def, x' as an argument, SelectSeq, <<a, b>> binders
jcheck "higher-order operators (interp)" 'r["status"] == "ok" and r["distinct"] == 5 and r["generated"] == 9' "$T" -json -interp HigherOrder.tla
jcheck "higher-order operators (compiled)" 'r["status"] == "ok" and r["distinct"] == 5 and r["generated"] == 9 and r["path"] == "compiled"' "$T" -json -compiled HigherOrder.tla
jcheck "an unbounded quantifier is an error when evaluated" 'r["status"] == "error" and "unbounded quantifier" in r["message"]' "$T" eval -json HigherOrder.tla 'Unused'

# --- constructs the compiler once left to the interpreter (counts as TLC's)
for c in "Shelf 1657 377" "Given 142 124"; do
  set -- $c
  jcheck "$1, compiled" 'r["status"] == "ok" and r["path"] == "compiled" and (r["generated"], r["distinct"]) == ('"$2, $3"')' "$T" -json -compiled $1.tla
done
for c in Shelf ShelfLend ShelfFull ShelfShrinks ShelfOut; do cmp_paths "$c" -config $c.cfg Shelf.tla; done
for c in Given GivenLow; do cmp_paths "$c" -config $c.cfg Given.tla; done
cmp_paths "a tuple with fields of two types compiles via rt.Val" Mixed.tla
jcheck "a tuple with fields of two types (compiled)" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 3' "$T" -json -compiled Mixed.tla

# --- a violation, and then an error in the same state: the trace is still whole
for w in 1 4; do jcheck "a violation before an error, $w workers" 'r["status"] == "invariant" and [s["action"] for s in r["trace"]] == [None, "Good"]' "$T" -json -interp -workers $w Late.tla; done
cmp_paths "a violation before an error" Late.tla
both "an initial state breaks the invariant, the next one is an error" 'r["status"] == "invariant-init" and r["trace"][0]["state"] == {"i": 0, "q": 0}' -config LateInit.cfg Late.tla

# --- CommunityModules operators built in (src/stdlib.zig), TLC registers
jcheck "CommunityModules operators" 'r["status"] == "ok" and r["value"] is True' "$T" eval -json Community.tla Checks
jcheck "TLCSet / TLCGet(i) and TLCGet(\"config\")" 'r["status"] == "ok" and r["distinct"] == 5' "$T" -json -workers 1 Regs.tla
jcheck "TLCGet(\"config\").worker is the worker count" 'r["status"] == "assumption"' "$T" -json -workers 2 Regs.tla

# --- THEOREM T == e used in ASSUME, Inv!2 and T!: selectors, x \in D tested lazily
jcheck "named theorems, subexpression selectors, lazy membership" 'r["status"] == "ok" and r["distinct"] == 4 and r["elapsed"] < 2' "$T" -json -interp Select.tla

# --- SYMMETRY, VIEW, ALIAS (counts as everystate's)
jcheck "SYMMETRY: one state per orbit" 'r["status"] == "ok" and r["distinct"] == 12 and r["generated"] == 44' "$T" -json -config SymS.cfg Sym.tla
jcheck "VIEW: states with the same view are one" 'r["status"] == "ok" and r["distinct"] == 16 and r["generated"] == 58' "$T" -json -config SymV.cfg Sym.tla
jcheck "SYMMETRY and VIEW together" 'r["status"] == "ok" and r["distinct"] == 4' "$T" -json -config SymSV.cfg Sym.tla
both "SYMMETRY on a function of model values" 'r["status"] == "ok" and r["generated"] == 21 and r["distinct"] == 10' -config SymFnS.cfg SymFn.tla
both "VIEW of a function of model values" 'r["status"] == "ok" and r["generated"] == 55 and r["distinct"] == 27' -config SymFnW.cfg SymFn.tla
for cfg in SymS SymV SymSV; do cmp_paths "$cfg" -config $cfg.cfg Sym.tla; done
for cfg in SymRichS SymRichV SymRichSV; do cmp_paths "$cfg" -config $cfg.cfg SymRich.tla; done
jcheck "SYMMETRY, compiled: the invariant's trace" 'r["status"] == "invariant" and r["path"] == "compiled" and len(r["trace"]) == 9' "$T" -json -compiled -config SymRichS.cfg SymRich.tla

# --- a function on 1..n indexed by a value known only at run time (a tuple, or a function on integers)
cmp_paths "f[i] and [f EXCEPT ![i] = ..] on 1..n" -config FnIndex.cfg FnIndex.tla
cmp_paths "a tuple meets a function on 1..n" -config FnIndexMix.cfg FnIndex.tla
cmp_paths "<<>> meets a function on pairs" EmptyFn.tla
both "a function on 1..n: index out of range" 'r["status"] == "error" and r["message"] == "sequence index out of range" and r["line"] == 13 and len(r["trace"]) == 2' -config FnIndexOutFn.cfg FnIndex.tla
both "a tuple: index out of range" 'r["status"] == "error" and r["message"] == "sequence index out of range" and r["line"] == 14 and len(r["trace"]) == 2' -config FnIndexOutTuple.cfg FnIndex.tla

# --- general temporal properties (automaton x state graph), WF/SF in a property
jcheck "P1 under Spec: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP1Spec.cfg Ltl.tla
jcheck "P1 under SpecW: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP1SpecW.cfg Ltl.tla
jcheck "P2 under Spec: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP2Spec.cfg Ltl.tla
jcheck "P2 under SpecW: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP2SpecW.cfg Ltl.tla
jcheck "P3 under Spec: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP3Spec.cfg Ltl.tla
jcheck "P3 under SpecW: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP3SpecW.cfg Ltl.tla
jcheck "P4 under Spec: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP4Spec.cfg Ltl.tla
jcheck "P4 under SpecW: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP4SpecW.cfg Ltl.tla
jcheck "P5 under Spec: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP5Spec.cfg Ltl.tla
jcheck "P5 under SpecW: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP5SpecW.cfg Ltl.tla
jcheck "P6 under Spec: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP6Spec.cfg Ltl.tla
jcheck "P6 under SpecW: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP6SpecW.cfg Ltl.tla
jcheck "P7 under Spec: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP7Spec.cfg Ltl.tla
jcheck "P7 under SpecW: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP7SpecW.cfg Ltl.tla
jcheck "P8 under Spec: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP8Spec.cfg Ltl.tla
jcheck "P8 under SpecW: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP8SpecW.cfg Ltl.tla
jcheck "P9 under Spec: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP9Spec.cfg Ltl.tla
jcheck "P9 under SpecW: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP9SpecW.cfg Ltl.tla
jcheck "P10 under Spec: ok" 'r["status"] == "ok" and r["distinct"] == 8' "$T" -json -interp -config LtlP10Spec.cfg Ltl.tla
jcheck "P10 under SpecW: liveness" 'r["status"] == "liveness" and r["distinct"] == 8' "$T" -json -interp -config LtlP10SpecW.cfg Ltl.tla

# --- LET values kept per instance, except those reading the next state
jcheck "LET memo follows each branch when it reads x'" 'r["status"] == "ok" and r["distinct"] == 3 and r["generated"] == 10' "$T" -json -interp Memo.tla

jcheck "per-state memo: definitions, calls, recursive functions; primed ones evaluated anew" 'r["status"] == "deadlock" and r["distinct"] == 4' "$T" -json -interp Memo2.tla

jcheck "a constant too big to precompute is computed once, when needed" 'r["status"] == "ok" and r["distinct"] == 4' "$T" -json -interp Deferred.tla

jcheck "a LET value read unprimed, then primed (and in UNCHANGED), is evaluated in the next state" 'r["status"] == "deadlock" and r["distinct"] == 4' "$T" -json -interp MemoPrime.tla

jcheck "scratch scopes: LET values kept across them, x' read inside follows each branch" 'r["status"] == "deadlock" and r["distinct"] == 5 and r["generated"] == 7' "$T" -json -interp Scratch.tla
jcheck "visited table grows past its first size (1 worker)" 'r["status"] == "ok" and r["distinct"] == 1700005' "$T" -json -interp -deadlock -workers 1 Grow.tla
jcheck "visited table grows past its first size (4 workers)" 'r["status"] == "ok" and r["distinct"] == 1700005' "$T" -json -interp -deadlock -workers 4 Grow.tla

jcheck "ENABLED inside a scratch scope reads an enclosing LET" 'r["status"] == "deadlock" and r["distinct"] == 5' "$T" -json -interp ScratchEnabled.tla

# --- guards an \E starts with that ignore its bound variables, tested once
jcheck "hoisted \\E guards: the same steps as one test per binding" 'r["status"] == "ok" and r["distinct"] == 112 and r["generated"] == 557' "$T" -json -interp Hoist.tla
jcheck "hoisted \\E guards, with coverage" 'r["status"] == "ok" and r["distinct"] == 112 and r["generated"] == 557' "$T" -json -interp -coverage Hoist.tla
cmp_paths "hoisted \\E guards" Hoist.tla

# --- SANY ASCII user-definable operators, radix literals, call-by-name actions, deferred primed reads (#75)
both "SANY ASCII ops, radix literals, deferred primed reads" 'r["status"] == "ok" and r["distinct"] == 9 and r["generated"] == 11' SanyOps.tla
cmp_paths "SANY ASCII ops, radix literals, deferred primed reads" SanyOps.tla

# --- action composition (\cdot) in interpreter and compiler (#76)
both "action composition (\\cdot)" 'r["status"] == "ok" and r["distinct"] == 10 and r["generated"] == 14' Cdot.tla
cmp_paths "action composition (\\cdot)" Cdot.tla

# --- operator arguments under a prime or a temporal operator are expressions, not
# values: the VM, the interpreter and the compiled path agree with TLC
every() { # name expr args...: the check on the bytecode VM, the interpreter and the compiled path
  local name=$1 expr=$2; shift 2
  jcheck "$name (vm)" "$expr" env TLZ_NO_VM=0 "$T" -json -interp "$@"
  jcheck "$name (interp)" "$expr" env TLZ_NO_VM=1 "$T" -json -interp "$@"
  jcheck "$name (compiled)" "$expr and r[\"path\"] == \"compiled\"" "$T" -json -compiled "$@"
}
case=0
for want in 4,4 4,4 4,4 4,4 7,3 7,4 4,4 4,4 4,4 4,4 5,2 4,3 4,4 4,4; do
  case=$((case + 1))
  every "call by name, form $case" "r['status'] == 'ok' and (r['generated'], r['distinct']) == ($want)" -const Case=$case ByName.tla
done
every "call by name: [](a), a ~> b, [][v' # v]_v" 'r["status"] == "ok" and r["distinct"] == 4' ByNameLive.tla
every "call by name: [](a) violated" 'r["status"] == "invariant" and r["name"] == "Below3" and len(r["trace"]) == 4' -config ByNameLiveBelow3.cfg ByNameLive.tla
every "call by name: a ~> b violated" 'r["status"] == "liveness" and r["name"] == "Never7"' -config ByNameLiveNever7.cfg ByNameLive.tla
every "call by name: [][v' > v]_v violated" 'r["status"] == "action-property" and r["name"] == "Climbing" and len(r["trace"]) == 5' -config ByNameLiveClimbing.cfg ByNameLive.tla

# --- values without a fixed layout, and expressions without bytecode
for vm in 0 1; do for w in 1 4; do
  jcheck "loose values (TLZ_NO_VM=$vm, $w workers)" 'r["status"] == "ok" and r["generated"] == 36743 and r["distinct"] == 23768 and r["depth"] == 12' env TLZ_NO_VM=$vm "$T" -json -interp -workers $w Loose.tla
  jcheck "loose values, violated (TLZ_NO_VM=$vm, $w workers)" 'r["status"] == "invariant" and r["name"] == "Bound" and len(r["trace"]) == 10' env TLZ_NO_VM=$vm "$T" -json -interp -workers $w -config LooseBad.cfg Loose.tla
done; done

# --- what the VM has a short cut for, and look-alikes; one step per way an action holds (counts from TLC)
every "short cuts and look-alikes" 'r["status"] == "ok" and (r["generated"], r["distinct"], r["depth"]) == (22766, 2856, 7)' Shapes.tla
case=0
for want in 91 91 91 91 61 91 67 61 61 61 61 52 31; do
  case=$((case + 1))
  for vm in 0 1; do jcheck "steps of an action, form $case (TLZ_NO_VM=$vm)" "r['status'] == 'ok' and (r['generated'], r['distinct']) == ($want, 20)" env TLZ_NO_VM=$vm "$T" -json -interp -const Case=$case Steps.tla; done
done

# --- stdout and stderr in one file: neither writes over the other
log=$(mktemp)
echo "kept" > "$log"
"$T" -interp Shapes.tla >> "$log" 2>&1
"$T" -interp Shapes.tla > "$log.both" 2>&1
if head -1 "$log" | grep -qx kept && ! grep -qP '\x00' "$log.both" && [ "$(tail -n +2 "$log" | wc -l)" = "$(wc -l < "$log.both")" ]; then ok "stdout and stderr in one file"; else bad "stdout and stderr in one file"; fi
rm -f "$log" "$log.both"

# --- the trace of a violation among the last states (once: a table that filled up, forever)
jcheck "trace of a late violation" 'r["status"] == "invariant" and len(r["trace"]) == 5 and r["trace"][4]["state"] == {"a": 60, "b": 60, "c": 60, "d": 1}' timeout 60 "$T" -json -interp TailTrace.tla

# --- a value the compiled layout has no room for: built again with a wider one,
# which the next run starts from (#101)
wide=$(mktemp -d)
jcheck "a set that outgrows its bitset stays compiled" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 12' env TLZ_CACHE="$wide" "$T" -json -compiled GrowSet.tla
jcheck "a set that outgrows its bitset, second run" 'r["status"] == "ok" and r["path"] == "compiled" and r["distinct"] == 12' env TLZ_CACHE="$wide" "$T" -json -compiled GrowSet.tla
rm -rf "$wide"
cmp_paths "functions over 1..n are sequences" FnSeqs.tla

if [ $fail -eq 0 ]; then echo "ALL OK"; else echo "SOME FAILED"; exit 1; fi
