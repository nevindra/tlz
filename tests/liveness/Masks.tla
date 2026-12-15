---- MODULE Masks ----
\* A step to the set t is a step of A(i) for every i in t, so the 511 sets give 511
\* different edge masks: more than an index of one byte holds (graph.zig, MaskCol).
\* Every property depends on them: fairness of A(i) is what brings i back.
EXTENDS Naturals
CONSTANT N
VARIABLE x
S == 1..N
Init == x = {}
Next == \E t \in SUBSET S : t # {} /\ x' = t
A(i) == \E t \in SUBSET S : i \in t /\ x' = t
Spec == Init /\ [][Next]_x /\ \A i \in S : WF_x(A(i))
Back == \A i \in S : []<>(i \in x)
All == []<>(x = S)
\* not one of the simple shapes: an automaton, and its product with the graph
Nested == <>(x = {1} /\ <>(x = {2}))
NestedOk == []((x = {1}) => <>(1 \in x /\ <>(N \in x)))
====
