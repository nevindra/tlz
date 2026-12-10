---- MODULE R ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' = x + 1 /\ y' = y
B == x' = x /\ y' = y + 1
Next == A \/ B
Inv == y < 1
====
