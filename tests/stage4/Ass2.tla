---- MODULE Ass2 ----
EXTENDS Naturals
CONSTANT N
VARIABLES x
ASSUME N > 1
ASSUME 1 \div 0 = 1
Init == x = 0
Next == x' = x
====
