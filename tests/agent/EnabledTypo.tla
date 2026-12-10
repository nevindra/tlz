---- MODULE EnabledTypo ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Grow == x < 3 /\ x' = x + 1
CanGrow == ENABLED Grow
S == "INSTANCE in a string"
Next == Grow
Inv == x <= 3 /\ x >= = 0
====
