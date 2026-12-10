---- MODULE Inst ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE Foo
Init == x = 0
Next == x < 3 /\ x' = x + 1
====
