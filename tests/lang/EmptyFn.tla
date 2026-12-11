---- MODULE EmptyFn ----
\* [s \in {} |-> 0] is <<>>, the empty function of any domain: here one on pairs
EXTENDS Naturals
VARIABLES amt, n
Init == amt = [s \in {} |-> 0] /\ n = 0
Next == /\ n < 2 /\ n' = n + 1
        /\ amt' = [s \in DOMAIN amt \cup {<<"a", n + 1>>} |-> IF s \in DOMAIN amt THEN amt[s] ELSE n]
====
