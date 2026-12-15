---- MODULE Given ----
\* Operators given to recursive definitions: each call must use its own operator.
\* Folds over a sequence, a LET function inside a higher-order operator, a LAMBDA
\* that reads a bound name, and a record passed to an operator that takes a field.
EXTENDS Integers, Sequences
VARIABLES s, last

RECURSIVE Fold(_, _, _)
Fold(F(_, _), b, q) == IF q = <<>> THEN b ELSE Fold(F, F(b, Head(q)), Tail(q))
Reduce(F(_, _), q) ==
  LET to[i \in 0..Len(q)] == IF i = 0 THEN 0 ELSE F(to[i - 1], q[i])
  IN to[Len(q)]
Map(F(_), q) == [i \in 1..Len(q) |-> F(q[i])]
Later(m, n) == m.at > n

Sum == Fold(LAMBDA a, b : a + b, 0, s)
Max == Fold(LAMBDA a, b : IF a > b THEN a ELSE b, 0, s)
Above(n) == Fold(LAMBDA a, b : IF b > n THEN a + 1 ELSE a, 0, s)

Init == s = <<>> /\ last = [at |-> 0, big |-> FALSE]
Add(k) == /\ Len(s) < 3
          /\ s' = Append(s, k)
          /\ last' = [at |-> k, big |-> Later([at |-> k, note |-> <<>>], 2)]
Double == /\ s # <<>> /\ Max <= 3
          /\ s' = Map(LAMBDA e : 2 * e, s)
          /\ UNCHANGED last
Next == Double \/ \E k \in 1..3 : Add(k)
Spec == Init /\ [][Next]_<<s, last>>

Agree == /\ Sum = Reduce(LAMBDA a, b : a + b, s)
         /\ Max = Reduce(LAMBDA a, b : IF a > b THEN a ELSE b, s)
         /\ \A n \in 0..4 : Above(n) = Len(SelectSeq(s, LAMBDA e : e > n))
         /\ Map(LAMBDA e : e, s) = s
         /\ (IF s = <<>> THEN s ELSE Map(LAMBDA e : e + 1, s)) \in {<<>>, [i \in 1..Len(s) |-> s[i] + 1]}
Low == Sum - Max < 8   \* broken: 2 + 4 + 6, or 4 + 4 + 6
====
