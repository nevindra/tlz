---- MODULE Early ----
\* A large grid (x, y) plus a flag. Stall can fire at any time and disables Step,
\* so <>Done fails on a short lasso (stall, then wander in y forever). The full
\* state space is ~320k states; the violation is among the first levels.
EXTENDS Naturals
CONSTANT N
VARIABLES x, y, stuck
vars == <<x, y, stuck>>

Init == x = 0 /\ y = 0 /\ stuck = FALSE
Step == ~stuck /\ x < N /\ x' = x + 1 /\ UNCHANGED <<y, stuck>>
Wander == y' \in 0..N /\ UNCHANGED <<x, stuck>>
Stall == ~stuck /\ stuck' = TRUE /\ UNCHANGED <<x, y>>
Next == Step \/ Wander \/ Stall

Spec == Init /\ [][Next]_vars /\ WF_vars(Step)
Spec2 == Init /\ [][Next]_vars /\ WF_vars(Step) /\ WF_vars(Stall)
Done == <>(x = N)
====
