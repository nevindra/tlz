---- MODULE Q2 ----
EXTENDS Naturals, Sequences
CONSTANTS Msgs, Max
VARIABLES queue, count, flag, rec, fn
Init == queue = <<>> /\ count = 0 /\ flag = FALSE /\ rec = [a |-> 0, b |-> "x"] /\ fn = [m \in Msgs |-> 0]
Send(m) == /\ Len(queue) < 2 /\ queue' = Append(queue, m) /\ UNCHANGED <<count, flag, rec, fn>>
Handle == /\ queue # <<>> /\ queue' = Tail(queue) /\ count' = count + 1 /\ fn' = [fn EXCEPT ![Head(queue)] = @ + 1] /\ UNCHANGED <<flag, rec>>
Toggle == /\ flag' = ~flag /\ rec' = [rec EXCEPT !.a = @ + 1] /\ UNCHANGED <<queue, count, fn>>
Next == (\E m \in Msgs : Send(m)) \/ Handle \/ Toggle
Inv == count < Max
Cn == count < 1
====
