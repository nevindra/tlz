---- MODULE Tlc3 ----
EXTENDS Naturals, TLC
VARIABLES x
Init == x = 0
Next == x' = x + 1 /\ Assert(x < 2, "x reached 2") /\ x < 5
====
