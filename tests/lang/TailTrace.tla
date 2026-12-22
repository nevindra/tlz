---- MODULE TailTrace ----
\* The only bad state is among the last of 219661: the search for its trace has to
\* grow its table as the first search did.
EXTENDS Naturals
CONSTANT N
VARIABLES a, b, c, d
Init == a = 0 /\ b = 0 /\ c = 0 /\ d = 0
Next == \/ \E x \in 1..N : a = 0 /\ a' = x /\ UNCHANGED <<b,c,d>>
        \/ \E y \in 1..N : a > 0 /\ b = 0 /\ b' = y /\ UNCHANGED <<a,c,d>>
        \/ \E z \in 1..N : b > 0 /\ c = 0 /\ c' = z /\ UNCHANGED <<a,b,d>>
        \/ c > 0 /\ d = 0 /\ d' = 1 /\ UNCHANGED <<a,b,c>>
        \/ d > 0 /\ UNCHANGED <<a,b,c,d>>
Inv == ~(d = 1 /\ a = N /\ b = N /\ c = N)
====
