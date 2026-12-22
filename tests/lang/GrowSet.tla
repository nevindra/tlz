---- MODULE GrowSet ----
\* The set grows to elements the sampled states never held: the compiled path has
\* to build again with a wider layout instead of leaving the run (#101).
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = {0}
Next == Cardinality(x) < 12 /\ x' = x \cup {Cardinality(x) * 30}
====
