---- MODULE U ----
\* Sets as JSON arrays: each element once.
EXTENDS Naturals
VARIABLES free, used, jobs, held
Init == /\ free = {1, 2}
        /\ used = {}
        /\ jobs = {[id |-> 1, n |-> 1], [id |-> 1, n |-> 2], [id |-> 2, n |-> 1]}
        /\ held = [p |-> {}, q |-> {1, 2}]
Grab(i) == i \in free /\ free' = free \ {i} /\ used' = used \cup {i} /\ UNCHANGED <<jobs, held>>
Next == \E i \in {1, 2} : Grab(i)
====
