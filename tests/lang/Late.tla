---- MODULE Late ----
\* From the first state, Good breaks the invariant and then Broken is an error.
EXTENDS Integers, Sequences
VARIABLES i, q
Init == i \in 0..1 /\ q = 0
Good == i' = i /\ q' = 1
Broken == i' = i /\ q' = Head(<<>>)
Next == Good \/ Broken
Inv == q = 0
\* LateInit: the state i = 0 breaks it, and it has no value in i = 1
First == i = 1 /\ Head(<<>>) = 0
====
