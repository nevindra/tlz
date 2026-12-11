---- MODULE ScratchEnabled ----
\* ENABLED inside a quantifier over many values, reading a LET value of the
\* enclosing scope for the first time.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1
Inv == LET k == x + 1
       IN \A i \in 0..100 : (x < 4) => ENABLED (x' = x + k - 1 + i % 2 /\ k > x)
====
