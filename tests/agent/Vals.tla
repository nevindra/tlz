---- MODULE Vals ----
EXTENDS Naturals, Sequences
CONSTANTS M1, M2
VARIABLES s, q, r, f, g, m, t, b
Init == /\ s = {}
        /\ q = <<>>
        /\ r = [name |-> "a\"b\\c", n |-> 0]
        /\ f = [i \in 1..2 |-> i * 10]
        /\ g = [i \in {3, 5} |-> TRUE]
        /\ m = M1
        /\ t = (<<1, 2>> :> "x")
        /\ b = FALSE
Step == /\ ~b
        /\ s' = {1, 2}
        /\ q' = <<"u", "v">>
        /\ r' = [r EXCEPT !.n = 1]
        /\ f' = f
        /\ g' = g
        /\ m' = M2
        /\ t' = t
        /\ b' = TRUE
Next == Step
====
