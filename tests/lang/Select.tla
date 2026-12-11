---- MODULE Select ----
\* Named theorems (ASSUME T), Name!k and Name!: selectors, and x \in D for a
\* definition D of a big set (tested, not built).
EXTENDS Naturals
VARIABLE x
THEOREM Small == \A n \in 1..3 : n < 4
ASSUME Small
ASSUME Small!:
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == /\ x \in 0..3
       /\ x # 7
       /\ {x} \in Big
Inv2 == Inv!2 /\ Inv!1
Big == {s \in SUBSET (0..21) : TRUE}
====
