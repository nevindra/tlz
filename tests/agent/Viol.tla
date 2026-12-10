---- MODULE Viol ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = [a |-> 1]
Inc == x < 5 /\ x' = x + 1 /\ UNCHANGED y
Reset == x = 5 /\ x' = 0 /\ y' = [y EXCEPT !.a = 2]
Next == Inc \/ Reset
Inv == x < 4
====
