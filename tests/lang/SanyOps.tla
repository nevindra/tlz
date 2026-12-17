---- MODULE SanyOps ----
EXTENDS Naturals, Sequences
VARIABLES x, y

a ++ b == a + b
a -- b == a - b
a // b == a \div b
a %% b == a % b
a && b == a /\ b
a || b == a \/ b
a | b == a + b
a !! b == a + b
a ## b == a * b
a $$ b == a + b
a ?? b == a + b
a ::= b == a + b
a := b == a + b
a |- b == a + b
a |= b == a + b
a -| b == a + b
a =| b == a + b
a ... b == a..b
a (/) b == a \div b
a (\X) b == a * b
a (.) b == a + b
a / b == a \div b
a $ b == a + b
a ? b == a + b

FoldPair(Op(_, _), a, b) == Op(a, b)

\* Action passed by name through nested wrappers (LockHS pattern)
Wrap1(A) == A /\ y' = x' + 1
Wrap2(A) == x < \h104 /\ Wrap1(A)
StepAct == x' \in {x ++ \b10, x ++ (\o10 -- \b110)}

Init ==
    /\ x = \hFF
    /\ y = (1 ++ 2) -- (4 // 2) + (7 %% 4) + (2 ## 3) + (1 (.) 2) + (6 (/) 2) + (2 (\X) 3)
           + (1 | 1) + (1 !! 1) + (1 $$ 1) + (1 ?? 1) + (1 ::= 1) + (1 := 1)
           + (1 |- 1) + (1 |= 1) + (1 -| 1) + (1 =| 1) + (4 / 2) + (1 $ 1) + (1 ? 1)
           + FoldPair(++, 3, 4)

\* Also test deferred primed read: guard and RHS read x' before x' is assigned later
DeferredStep ==
    /\ x = \hFF
    /\ y' = x' + 10
    /\ x' > \hFF
    /\ x' \in (\hFF ... \h102)

Next ==
    \/ Wrap2(StepAct)
    \/ DeferredStep

Inv == ((x >= \hFF) && (y >= 0)) || FALSE
====
