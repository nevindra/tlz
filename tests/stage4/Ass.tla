---- MODULE Ass ----
EXTENDS Naturals
CONSTANT N
VARIABLES x
ASSUME N > 5
ASSUME NatOk == N \in Nat
Init == x = 0
Next == x' = x
====
