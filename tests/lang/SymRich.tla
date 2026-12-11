---- MODULE SymRich ----
\* SYMMETRY and VIEW over sets, records, sequences and functions of model
\* values; with an invariant violated, the trace
EXTENDS Naturals, Sequences, FiniteSets, TLC
CONSTANTS Proc, Val
VARIABLES holder, queue, sent, last
Init == holder = [v \in Val |-> {}] /\ queue = <<>> /\ sent = {} /\ last = [who |-> "none", what |-> CHOOSE v \in Val : TRUE]
Send(p, v) == /\ p \notin holder[v] /\ Len(queue) < 2
              /\ holder' = [holder EXCEPT ![v] = @ \cup {p}]
              /\ queue' = Append(queue, [who |-> p, what |-> v])
              /\ UNCHANGED <<sent, last>>
Recv == /\ queue /= <<>>
        /\ sent' = sent \cup {<<Head(queue).who, Head(queue).what>>}
        /\ last' = [who |-> "some", what |-> Head(queue).what]
        /\ queue' = Tail(queue)
        /\ UNCHANGED holder
Next == (\E p \in Proc, v \in Val : Send(p, v)) \/ Recv
Perms == Permutations(Proc) \cup Permutations(Val)
Inv == Cardinality(sent) < 4
Vw == <<holder, sent>>
====
