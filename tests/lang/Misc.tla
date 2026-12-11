---- MODULE Misc ----
EXTENDS Naturals, Sequences
CONSTANT Procs
VARIABLES x, owner
RECURSIVE Sum(_)
Sum(s) == IF s = <<>> THEN 0 ELSE Head(s) + Sum(Tail(s))
NoProc == CHOOSE p : p \notin Procs
\* never used: it must not be evaluated (it would take very long)
Costly == CHOOSE f \in [1..12 -> 1..4] : Sum([i \in 1..12 |-> f[i]]) > 100
Init == x = 0 /\ owner = NoProc
Take(p) == owner = NoProc /\ owner' = p /\ UNCHANGED x
Give == /\ owner # NoProc
        /\ owner' = NoProc
        /\ x' = (x + 2^2) % 2^4
Next == Give \/ \E p \in Procs : Take(p)
Spec == Init /\ [][Next]_<<x, owner>> /\ WF_<<x, owner>>(Give)
Inv == /\ Lab:: owner \in Procs \cup {NoProc}
       /\ LET RECURSIVE Down(_)
              Down(n) == IF n = 0 THEN 0 ELSE Down(n - 1)
          IN Down(x) = 0
Released == owner # NoProc ~> owner = NoProc
AlwaysMoves == ENABLED Next
CanGive == ENABLED Give
====
