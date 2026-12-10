---- MODULE Con ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
IncX == x < 10 /\ x' = x + 1 /\ y' = y
IncY == y < 10 /\ y' = y + 1 /\ x' = x
Next == IncX \/ IncY
Constr == x + y <= 4
ActC == x' <= 3
Inv == x + y <= 100
InvBad == x + y < 5

XLt4 == x < 4
Never == FALSE
InvBad2 == x = 5
====
