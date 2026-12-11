---- MODULE Memo ----
\* A LET value is computed once per instance of the LET, unless it reads the
\* next state: then it follows each branch of the action.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == LET a == x'
            b == x + 1
            c == {y + b : y \in 0..1}
        IN \E v \in 0..2 : x' = v /\ a = v /\ b > 0 /\ c # {}
====
