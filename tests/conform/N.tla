---- MODULE N ----
\* A function on 1..n written as a JSON object, and actions behind wrappers.
EXTENDS Naturals, Sequences
VARIABLES seats, log, bag
Init == /\ seats = [i \in 1..3 |-> 0]
        /\ log = <<>>
        /\ bag = [a |-> <<1, 2>>]
Take(i, n) == /\ seats[i] = 0
              /\ seats' = [seats EXCEPT ![i] = n]
              /\ log' = Append(log, i)
              /\ UNCHANGED bag
Clear == seats' = [i \in 1..3 |-> 0] /\ UNCHANGED <<log, bag>>
Visit == \E i \in 1..3 : Take(i, 7)
Work == Visit \/ Clear
Both == /\ Len(log) = 1
        /\ \E i \in 1..3 : Take(i, 9)
Next == \/ Work
        \/ Both
        \/ seats' = [seats EXCEPT ![1] = 5] /\ UNCHANGED <<log, bag>>
====
