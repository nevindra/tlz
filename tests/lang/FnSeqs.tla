---- MODULE FnSeqs ----
\* Functions over 1..n built with [1..n -> S] are sequences; with Mode 1 some are not.
EXTENDS Naturals, Sequences
CONSTANT Mode
VARIABLES f, i
MySeq(S) == UNION {[1..n -> S] : n \in 0..2}
Odd(S) == UNION {[n..2 -> S] : n \in 0..2}
Init == f \in (IF Mode = 0 THEN MySeq({3,4}) ELSE Odd({3,4})) /\ i = 0
Next == /\ i < 2 /\ i' = i+1 /\ f' = IF f \in Seq(Nat) THEN Append(f, i) ELSE f
Small == Mode = 1 \/ Len(f) < 5
====
