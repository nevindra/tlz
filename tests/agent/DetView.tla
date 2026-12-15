---- MODULE DetView ----
\* The view merges states that are not alike: `last` decides what comes next, so
\* the states found depend on which of the merged ones is kept.
EXTENDS Naturals
CONSTANT N, M, K
VARIABLES c, last
Init == c = [i \in 1..N |-> 0] /\ last \in 1..N
Next == \E i \in 1..N : /\ c[i] < M
                        /\ i # last \/ c[i] < 2
                        /\ c' = [c EXCEPT ![i] = c[i] + 1]
                        /\ last' = i
Sum == LET S[k \in 0..N] == IF k = 0 THEN 0 ELSE S[k-1] + c[k] IN S[N]
Inv == ~(Sum = K /\ last = 2)
CView == c
====
