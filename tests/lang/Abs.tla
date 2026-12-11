---- MODULE Abs ----
\* An abstract counter: it only goes up, by one, below Max.
EXTENDS Naturals
CONSTANT Max
VARIABLE n
Init == n = 0
Up == n < Max /\ n' = n + 1
Next == Up
Spec == Init /\ [][Next]_n
Below(k) == n < k
\* a bound name equal to a parameter's substitute must not be captured
AllBelow == \A m \in 0..Max : m <= Max
====
