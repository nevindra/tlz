---- MODULE Var ----
EXTENDS Naturals
CONSTANT P
VARIABLES msgs, last
Init == msgs = {} /\ last = [kind |-> "none"]
Send(p) == /\ msgs' = msgs \cup {[kind |-> "prep", from |-> p]}
           /\ last' = [kind |-> "prep", from |-> p]
Commit == /\ \A p \in P : [kind |-> "prep", from |-> p] \in msgs
          /\ msgs' = msgs \cup {[kind |-> "commit"]}
          /\ last' = [last EXCEPT !.from = "x"]
Next == Commit \/ \E p \in P : Send(p)
TypeOK == msgs \subseteq ([kind : {"prep"}, from : P] \cup [kind : {"commit"}])
NoCommit == [kind |-> "commit"] \notin msgs
Inv2 == \A m \in msgs : m.kind = "prep" => m.from \in P
====
