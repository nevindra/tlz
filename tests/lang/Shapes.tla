---- MODULE Shapes ----
\* Expressions the bytecode VM has a short cut for, next to look-alikes it must
\* not take it for.
EXTENDS Integers, FiniteSets, Sequences
VARIABLES a, b, owner, log, rec

Odd == {1, 3}
Kinds == {"x", "y"}
Owners == {<<1>>, <<2>>}
Both == <<"both", 3>>

\* an interval only where the domain is one, and in this order of the parameters
Within(lo, hi) == {i \in Odd : lo <= i /\ i <= hi}
Back(hi, lo) == {i \in 1..3 : lo <= i /\ i <= hi}
\* a name says nothing about what an operator is
Sum(f, S) == Cardinality(S) + f[1]
Cnt == [i \in 1..3 |-> a + i]

Init ==
  /\ a = 0
  /\ b = 0
  /\ owner \in Owners            \* set below to a value of another type
  /\ log = <<>>
  /\ rec = [x |-> 0, y |-> 1]

\* what follows the \E runs once per value, with the others still to come
Move ==
  /\ \E i \in 1..3 : a' = 0 \/ a' = i
  /\ b' = (b * 3 + a * 2 + 1) % 7
  /\ UNCHANGED <<owner, log, rec>>

Take ==
  /\ owner' = IF Len(owner) = 1 THEN Both ELSE <<1>>
  /\ UNCHANGED <<a, b, log, rec>>

\* guards that read no bound variable, or the first one only
Put(k, n) ==
  /\ Len(log) < 2
  /\ rec[k] < 2
  /\ log' = Append(log, [kind |-> k, val |-> n])
  /\ rec' = [rec EXCEPT ![k] = @ + 1]
  /\ UNCHANGED <<a, b, owner>>

Next == Move \/ Take \/ \E k \in Kinds, n \in 0..2 : Put(k, n)

Inv ==
  /\ a \in 0..3
  /\ \A i \in Within(a, 3) : i \in Odd
  /\ \A i \in Within(0 - 5, 9) : i \in Odd
  /\ \A i \in {j \in Odd : a <= j /\ j <= 3} : i # 2
  /\ \A q \in 1..2 : \A i \in {j \in 1..3 : q <= j /\ j <= a} : i >= q /\ i <= a
  /\ (\E i \in Back(3, 2) : a >= 0) /\ ~(\E i \in Back(2, 3) : a >= 0)
  /\ Sum(Cnt, 1..3) = 4 + a
  /\ \A k \in Kinds : rec[k] \in 0..2
  /\ \A i \in 1..Len(log) : log[i].kind \in Kinds
  /\ owner = Both \/ owner \in Owners
====
