---- MODULE Tlc2 ----
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES p, q, s
Leq(a, b) == a >= b
Init == /\ p \in Permutations(S)
        /\ q = ("x" :> 1 @@ "y" :> 2 @@ "x" :> 99)
        /\ s = SortSeq(<<3, 1, 2, 5, 4>>, Leq)
Next == /\ s' = s
        /\ q' = (q @@ "z" :> 3)
        /\ p' = p
Inv1 == Cardinality(Permutations(S)) = 6
Inv2 == q["x"] = 1 /\ DOMAIN q \subseteq {"x", "y", "z"}
Inv3 == ToString(s) = "<<5, 4, 3, 2, 1>>"
====
