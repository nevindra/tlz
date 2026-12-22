---- MODULE Steps ----
\* A quantifier, disjunction or implication in an action is one step per way it
\* holds, a CASE or IF arm and an operator likewise; inside \A or a condition it is not.
EXTENDS Integers
CONSTANTS Case, A, B, C
VARIABLES m, n
Quorum == {{A,B},{A,C},{B,C}}
Ok(Q,b) == \A a \in Q : m[a] >= b
Ok2(Q,b) == /\ \A a \in Q : m[a] >= b
            /\ \E c \in -1..(b-1) : c # 0
Ok3(Q,b) == /\ \A a \in Q : m[a] >= b
            /\ \E c \in -1..(b-1) : /\ c # 0 => \E a \in Q : m[a] = c
                                    /\ \A d \in (c+1)..(b-1), a \in Q : m[a] # d
Init == m = [a \in {A,B,C} |-> 1] /\ n = 0
Next == /\ n < 3
        /\ \/ Case = 1 /\ \E Q \in Quorum : Ok(Q,0)
           \/ Case = 2 /\ \E Q \in Quorum : Ok2(Q,1)
           \/ Case = 3 /\ \E Q \in Quorum : Ok3(Q,1)
           \/ Case = 4 /\ \E c \in -1..2: c # 0
           \/ Case = 5 /\ \E Q \in Quorum : A \in Q
           \/ Case = 6 /\ \E Q \in Quorum : \A a \in Q : m[a] >= 0
           \/ Case = 7 /\ \E c \in -1..0 : c # 0 => \E a \in {A,B} : m[a] = c+2
           \/ Case = 8 /\ \E c \in -1..0 : \A d \in (c+1)..0, a \in {A,B} : m[a] # d
           \/ Case = 9 /\ \E c \in -1..0 : (c # 0) => c < 5
           \/ Case = 10 /\ LET G(x) == \E c \in 0..x : c < 5 IN G(1)
           \/ Case = 11 /\ LET g == \E c \in 0..1 : c < 5 IN g
           \/ Case = 12 /\ CASE n = 0 -> \E c \in 0..1 : c < 5 [] n = 1 -> n > 0 [] OTHER -> n = 2 \/ n > 0
           \/ Case = 13 /\ CASE n = 0 -> n < 5 [] OTHER -> n < 7
        \* last: TLC takes what follows the last assignment as a condition
        /\ \E a \in {A,B,C} : m' = [m EXCEPT ![a] = @+1]
        /\ n' = n+1
====
