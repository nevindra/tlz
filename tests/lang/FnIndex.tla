---- MODULE FnIndex ----
\* A function on 1..n indexed by a value known only at run time (issue #1):
\* compiled as a function on integers, or as a tuple (<<0, 0, 0>>).
EXTENDS Naturals
VARIABLES f, t
Init == f = [i \in {1, 2} |-> 0] /\ t = <<0, 0, 0>>
Next == \/ \E i \in {1, 2} : f[i] < 2 /\ f' = [f EXCEPT ![i] = f[i] + 1] /\ UNCHANGED t
        \/ \E i \in DOMAIN t : t[i] < f[1] /\ t' = [t EXCEPT ![i] = @ + 1, ![4 - i] = 0] /\ UNCHANGED f
\* the same with a tuple and a function built in Next: they meet as functions on 1..n
NextMix == \E i \in 1..2 : f[i] < 2 /\ f' = [j \in 1..2 |-> IF j = i THEN f[j] + 1 ELSE f[j]]
                         /\ t' = <<f[i], 0, 1>>
\* an index out of 1..n, once f[1] = 1: an error, with a trace
NextOutFn == \E i \in 1..3 : (i < 3 \/ f[1] = 1) /\ f[i] < 2 /\ f' = [f EXCEPT ![i] = f[i] + 1] /\ UNCHANGED t
NextOutTuple == \E i \in 1..4 : (i < 4 \/ t[1] = 1) /\ t[i] < 2 /\ t' = [t EXCEPT ![i] = t[i] + 1] /\ UNCHANGED f
====
