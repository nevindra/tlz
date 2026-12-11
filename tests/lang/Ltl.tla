---- MODULE Ltl ----
\* Temporal properties beyond the fixed patterns: the automaton of the negation
\* on the product with the state graph; WF/SF inside a property; [A]_v in Next.
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Inc == x < 3 /\ x' = x + 1 /\ UNCHANGED y
Flip == y' = 1 - y /\ UNCHANGED x
Reset == x = 3 /\ x' = 0 /\ UNCHANGED y
Next == Inc \/ [Flip]_vars \/ Reset
Spec == Init /\ [][Next]_vars /\ WF_vars(Inc) /\ WF_vars(Reset)
SpecW == Init /\ [][Next]_vars /\ WF_vars(Inc)
\* general formulas
P1 == [](x = 3 => <>[](x = 3))            \* false: Reset leaves 3
P2 == (x = 0) => <>(x = 3)                 \* true under Spec
P3 == []<><<Inc>>_vars                      \* true under Spec
P4 == [](x = 1 => [](x >= 1))               \* false
P5 == IF y = 0 THEN <>(x = 2) ELSE <>(x = 1) \* true
P6 == WF_vars(Flip)                         \* false: Flip may never happen
P7 == WF_vars(Inc)                          \* true under Spec
P8 == []<><<Reset>>_vars                     \* true under Spec, false under SpecW
P9 == <>[][x' >= x]_x                       \* false
P10 == \A v \in 0..3 : [](x = v => <>(x # v))  \* true under Spec? x=... Flip steps keep x
====
