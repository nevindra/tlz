---- MODULE Cov ----
EXTENDS Naturals, TLC
VARIABLES x
Init == x = 0
Inc == x < 3 /\ x' = x + 1
Dec == x > 1 /\ x' = x - 1
Never == x > 100 /\ x' = x
Next == Inc \/ Dec \/ Never
====
