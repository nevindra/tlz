---- MODULE Scratch ----
\* Quantifiers and filters over many values run in scratch memory: a LET value
\* first computed inside one is kept; one that reads x' follows each branch.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == LET big == 0..200
            k == x + 1
            n == x'
        IN /\ x < 3
           /\ \E v \in {1, 2} : x' = x + v
           /\ \A i \in big : i + k > x
           /\ {i \in big : i % 7 = k} # {}
           /\ \E i \in big : i = n
           /\ n > x /\ k = x + 1
           /\ (CHOOSE i \in big : i = n + 1) = x' + 1
====
