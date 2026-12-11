---- MODULE HigherOrder ----
\* Operator parameters P(_), LAMBDA, CONSTANT Op(_, _) set by the cfg, an
\* action operator given x' (call by name), SelectSeq, bound tuples <<a, b>>.
EXTENDS Naturals, Sequences
CONSTANT Step(_, _), Pick(_)
VARIABLES x, log

ChooseOne(S, P(_)) == CHOOSE e \in S : P(e) /\ \A f \in S : P(f) => f = e
Twice(F(_), v) == F(F(v))
Inc(v) == v + 1
Pairs == {<<a, b>> \in (0..2) \X (0..2) : a < b}
Sums == {a + b : <<a, b>> \in Pairs}
Diff == [<<a, b>> \in Pairs |-> b - a]
Unused == \A u, w : u = w   \* unbounded: parsed, never evaluated
SetTo(old, new, v) == new = v

MCStep(old, new) == new = (old + 1) % 4
MCPick(v) == v * 2

Init == /\ x = ChooseOne(0..3, LAMBDA e : e * e = 4)
        /\ log = <<>>
Next == \/ /\ Step(x, x')
           /\ log' = Append(log, Pick(x))
        \/ /\ \E <<a, b>> \in Pairs : a = x /\ SetTo(x, x', b)
           /\ UNCHANGED log
Bounded == Len(log) < 3

Inv == /\ Twice(Inc, 0) = 2
       /\ Twice(LAMBDA v : v * 3, 1) = 9
       /\ Sums = {1, 2, 3}
       /\ Diff[<<0, 2>>] = 2
       /\ SelectSeq(log, LAMBDA v : v > 2) = SelectSeq(log, LAMBDA v : v >= 3)
       /\ x \in 0..3
====
