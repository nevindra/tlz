---- MODULE Labels ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Bump(i) == x' = x + i /\ UNCHANGED y
Sub == /\ x > 0
       /\ \/ x' = x - 1 /\ y' = y + 1
          \/ Halve
Halve == x' = x \div 2 /\ y' = y + 2
Reset == x' = 0 /\ y' = y + 3
Next == \/ \E i \in 1..2 : Bump(i)
        \/ (x' = x + 10 /\ UNCHANGED y)
        \/ Sub
        \/ IF x > 3 THEN Reset ELSE FALSE
Inv == y < 9
Small == x < 30
====
