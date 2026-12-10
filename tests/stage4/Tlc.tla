---- MODULE Tlc ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, f
Init == x = 0 /\ f = (1 :> "a" @@ 2 :> "b")
Next == /\ x < 2
        /\ x' = Print(<<"lvl", TLCGet("level")>>, x + 1)
        /\ f' = [f EXCEPT ![1] = ToString(x)]
Inv == PrintT(f) /\ Assert(x < 3, "x too big")
====
