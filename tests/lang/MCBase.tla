---- MODULE MCBase ----
EXTENDS Base
MCN == 4
MCLimit(k) == k < 2
MCProcs == {"p", "q"}
MCNat == 0..10
NatOK == n \in Nat
====
