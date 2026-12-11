---- MODULE Deferred ----
\* A constant definition too big to compute ahead of the search is computed
\* once, when the search first needs it.
EXTENDS Naturals
VARIABLE f
Big == {g \in [1..9 -> 1..4] : g[1] = 1 /\ g[9] = 4}
Init == f \in {g \in Big : g[2] = 1 /\ g[3] = 1 /\ g[4] = 1 /\ g[5] = 1 /\ g[6] = 1 /\ g[7] = 1}
Next == UNCHANGED f
Inv == f \in Big
====
