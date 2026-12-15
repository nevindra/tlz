---- MODULE DetCut ----
\* 1000 cannot be evaluated. 256 is the last state of the first chunk of states a
\* worker takes and 257 the first of the next one, so with several workers 257
\* finds 1000 first; one worker finds it from 256, and stops there.
EXTENDS Naturals
VARIABLE x
Init == x \in 1..600
Next == \/ x = 256 /\ x' \in {900, 1000, 1001, 1002}
        \/ x = 257 /\ x' \in {1000, 1003, 1004}
        \/ x \notin {256, 257} /\ x < 600 /\ x' = x + 5000
Err == x = 1000 => <<1>>[x] = 0
Inv == x # 900
====
