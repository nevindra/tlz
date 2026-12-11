---- MODULE SymFn ----
\* SYMMETRY and VIEW on a function of model values (issue #2)
EXTENDS Naturals, TLC
CONSTANT P
VARIABLES x, n
Init == x = [p \in P |-> 0] /\ n = 0
Next == \E p \in P : x[p] < 2 /\ x' = [x EXCEPT ![p] = x[p] + 1] /\ n' = (n + 1) % 3
Perms == Permutations(P)
Vw == x
====
