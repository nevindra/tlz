---- MODULE MemoPrime ----
\* A LET value read unprimed, then primed: the primed read is of the next state.
EXTENDS Naturals
VARIABLE x, y
Init == x = 0 /\ y = 0
Next == LET s == x + 1 IN /\ x < 3 /\ x' = s /\ s' = x + 2
                          /\ y' = y /\ ~UNCHANGED s
====
