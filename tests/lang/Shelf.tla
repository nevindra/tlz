---- MODULE Shelf ----
\* Constructs that the compiler once left to the interpreter: SubSeq, SelectSeq,
\* UNION, recursive operators (one with a set, one that reads the state), operators
\* as arguments, ENABLED in an invariant, an argument that reads the next state,
\* [i \in 1..n |-> e] where a sequence is wanted, r \in [D -> S], a set that stays
\* empty, a record field that EXCEPT gives a wider type, and [][A]_v.
EXTENDS Integers, Sequences, FiniteSets
VARIABLES shelf, seats, card, spare
vars == <<shelf, seats, card, spare>>

Books == 1..3
Names == {"ann", "bob"}

RECURSIVE Total(_), Count(_), Above(_)
Total(s) == IF s = <<>> THEN 0 ELSE Head(s) + Total(Tail(s))
Count(S) == IF S = {} THEN 0 ELSE 1 + Count(S \ {CHOOSE e \in S : TRUE})
Above(i) == IF i > Len(shelf) THEN 0 ELSE shelf[i] + Above(i + 1)

Without(s, i) == SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))
First(s) == IF s = <<>> THEN <<>> ELSE SubSeq(s, 1, 1)
Keep(s, P(_)) == SelectSeq(s, LAMBDA e : P(e))
Same(v, next) == next = v
Lent == UNION {seats[p] : p \in Names}

Init == /\ shelf = [i \in 1..2 |-> i]
        /\ seats = [p \in Names |-> {}]
        /\ card = [last |-> <<>>, by |-> "ann"]
        /\ spare = {}

Lend(p) == \E i \in 1..Len(shelf) :
           /\ Cardinality(seats[p]) < 2
           /\ seats' = [seats EXCEPT ![p] = @ \cup {shelf[i]}]
           /\ card' = [card EXCEPT !.last = Append(First(card.last), shelf[i]), !.by = p]
           /\ shelf' = Without(shelf, i)
           /\ Same(spare, spare')
Return(p) == \E b \in seats[p] :
             /\ seats' = [seats EXCEPT ![p] = @ \ {b}]
             /\ shelf' = Append(shelf, b)
             /\ UNCHANGED <<card, spare>>
New == /\ Len(shelf) = 0
       /\ \E b \in Books \ Lent : shelf' = <<b>>
       /\ UNCHANGED <<seats, card, spare>>
Next == New \/ \E p \in Names : Lend(p) \/ Return(p)
Spec == Init /\ [][Next]_vars /\ WF_vars(\E p \in Names : Return(p))

Types == /\ seats \in [{"ann", "bob"} -> SUBSET Books]
         /\ shelf \in [1..Len(shelf) -> Books]
         /\ spare = {}
Sums == /\ Total(shelf) = Above(1)
        /\ Count(Lent) = Cardinality(Lent)
        /\ Len(Keep(shelf, LAMBDA b : b > 1)) <= 2
        /\ \A p \in Names : Count(seats[p]) = Cardinality(seats[p])
CanAct == ENABLED Next
CanLend == ENABLED (\E p \in Names : Lend(p))   \* not when the shelf is empty
Full == Total(shelf) < 5                         \* broken by <<2, 3>> or <<3, 2>>
Out == Len(SubSeq(shelf, 1, 2)) = 2              \* an error: SubSeq past the end
Counted == [][Len(shelf') <= Len(shelf) + 1]_shelf
Shrinks == [][Len(shelf') < Len(shelf)]_shelf    \* broken by Return
====
