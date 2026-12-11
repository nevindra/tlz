---- MODULE Impl ----
\* Two-step implementation of Abs: n is lo + hi; Abs's Max is Limit * 2.
EXTENDS Naturals
CONSTANT Limit
VARIABLES lo, hi
Init == lo = 0 /\ hi = 0
StepLo == lo < Limit /\ lo' = lo + 1 /\ UNCHANGED hi
StepHi == hi < Limit /\ lo = Limit /\ hi' = hi + 1 /\ UNCHANGED lo
Jump == lo < Limit /\ lo' = Limit /\ UNCHANGED hi
Next == StepLo \/ StepHi
NextBad == StepLo \/ StepHi \/ Jump
Spec == Init /\ [][Next]_<<lo, hi>>
SpecBad == Init /\ [][NextBad]_<<lo, hi>>
A == INSTANCE Abs WITH n <- lo + hi, Max <- Limit * 2
Refines == A!Spec
_inv == A!Below(Limit * 2 + 1) /\ A!AllBelow
====
