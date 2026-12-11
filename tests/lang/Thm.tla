---- MODULE Thm ----
EXTENDS Naturals
CONSTANT N
ASSUME NPos == N \in Nat \ {0}
AXIOM Small == N < 100
VARIABLE x
Init == x = 0
Next == x < N /\ x' = x + 1
TypeOK == x \in 0..N

THEOREM Safe == Init /\ [][Next]_x => []TypeOK
<1>1. Init => TypeOK
  BY DEF Init, TypeOK
<1>2. TypeOK /\ [Next]_x => TypeOK'
  <2>1. ASSUME TypeOK, Next PROVE TypeOK'
    OBVIOUS
  <2>2. QED BY <2>1 DEF TypeOK
<1>3. QED
  PROOF OMITTED

LEMMA Trivial == TRUE
  OBVIOUS

USE DEF TypeOK

Double(y) == 2 * y
====
