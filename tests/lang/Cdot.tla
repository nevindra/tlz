---- MODULE Cdot ----
EXTENDS Naturals
VARIABLES x, y

Init == x = 0 /\ y = 0

Inc == x < 4 /\ x' = x + 1 /\ UNCHANGED y
Step2 == Inc \cdot Inc

\* Multi-branch composition + UNCHANGED inside right operand + outer conjunct reading original x
ChooseX == x < 3 /\ x' \in {x + 1, x + 2} /\ UNCHANGED y
AddY == y' = x /\ UNCHANGED x
BranchComp == (ChooseX \cdot AddY) /\ x' <= 4

\* Nested composition + action-predicate test (\cdot in guard)
Inc3 == Inc \cdot Inc \cdot Inc

Next ==
    \/ Step2
    \/ BranchComp
    \/ (x = 0 /\ Inc3)

Inv == x <= 4 /\ y <= 4
====
