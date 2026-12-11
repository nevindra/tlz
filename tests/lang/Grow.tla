---- MODULE Grow ----
\* More initial states, and more successors of one state, than the visited
\* table first has room for: it grows as it fills.
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y \in 0..600000
Next == \/ x = 0 /\ y = 0 /\ x' = 1 /\ y' \in 0..1100000
        \/ x = 1 /\ y < 3 /\ x' = 2 /\ y' = y
====
