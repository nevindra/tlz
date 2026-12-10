---- MODULE EvalErr ----
EXTENDS Naturals, Sequences
VARIABLES q
Init == q = <<>>
Send(m) == Len(q) < 2 /\ q' = Append(q, m)
Bad == Len(q) = 2 /\ q' = <<q[5]>>
Next == (\E m \in {"a","b"} : Send(m)) \/ Bad
====
