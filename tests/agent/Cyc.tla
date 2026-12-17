---- MODULE Cyc ----
EXTENDS Naturals
CONSTANT N, M
VARIABLES c
Procs == 1..N
Init == c = [i \in Procs |-> 0]
Next == \E i \in Procs : c' = [c EXCEPT ![i] = (c[i] + 1) % M]
Done == \A i \in Procs : c[i] = M-1
Spec == Init /\ [][Next]_c /\ WF_c(Next)
Live == []<>Done
====
