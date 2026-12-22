---- MODULE Loose ----
\* Values without a fixed layout (records with different fields in one set, a
\* sequence without a bound, functions over changing domains, a set of sets) and
\* expressions the bytecode does not know, next to ones it does.
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANT Break
VARIABLES net, log, f, fam, n
vars == <<net, log, f, fam, n>>
Msgs == {[type |-> "a", x |-> 1], [type |-> "b", y |-> <<1, "s">>]}
Init == net = {} /\ log = <<>> /\ f = [x \in {} |-> 0] /\ fam = {{}} /\ n = 0
Send(m) == m \notin net /\ net' = net \cup {m} /\ UNCHANGED <<log, f, fam, n>>
Recv == \E m \in net : /\ Len(log) < 3
                       /\ log' = Append(log, m)
                       /\ net' = net \ {m}
                       /\ n' = n + Cardinality(net')
                       /\ UNCHANGED <<f, fam>>
Put(k) == /\ k \notin DOMAIN f
          /\ f' = (k :> Len(log)) @@ f
          /\ fam' = fam \cup {DOMAIN f'}
          /\ UNCHANGED <<net, log, n>>
Next == \/ \E m \in Msgs : Send(m)
        \/ Recv
        \/ \E k \in 1..3 : Put(k)
Types == \A i \in 1..Len(log) : LET m == log[i] IN IF m.type = "a" THEN m.x = 1 ELSE m.y[2] = "s"
Sizes == Cardinality(fam) = Cardinality(DOMAIN f) + 1
Bound == Break = 0 \/ ~(Len(log) = 3 /\ Cardinality(DOMAIN f) = 3)
====
