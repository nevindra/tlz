---- MODULE Sym ----
\* SYMMETRY (orbits of model values), VIEW (states with the same view are one
\* state), ALIAS (accepted; it only changes how TLC prints traces).
EXTENDS Naturals, TLC, FiniteSets
CONSTANTS Proc, Val
VARIABLES owner, val, count
Init == owner = [p \in Proc |-> FALSE] /\ val \in Val /\ count = 0
Next == \/ \E p \in Proc : owner[p] = FALSE /\ owner' = [owner EXCEPT ![p] = TRUE] /\ UNCHANGED <<val, count>>
        \/ \E v \in Val : val' = v /\ count' = (count + 1) % 3 /\ UNCHANGED owner
Perms == Permutations(Proc) \cup Permutations(Val)
View == <<owner, val>>
Alias == [owners |-> {p \in Proc : owner[p]}]
Inv == count < 3
====
