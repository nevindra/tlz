---- MODULE ViewCycle ----
\* The view hides h. The stored state with x = 1 has h = 0 (found first), from
\* which x goes on to 2 and 3; only h = 1 can go back from 3 to 1.
EXTENDS Naturals
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\ h = 0
Next == \/ x = 0 /\ x' = 1 /\ h' = 0
        \/ x = 1 /\ h = 0 /\ x' = 2 /\ h' = 0
        \/ x = 2 /\ x' = 1 /\ h' = 1
        \/ x = 1 /\ h = 1 /\ x' = 4 /\ h' = 1
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Done == <>(x = 4)
Vw == x
====
