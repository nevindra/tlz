---- MODULE Base ----
EXTENDS Naturals, Sequences
CONSTANTS N, Procs
VARIABLES log, n
Limit(k) == k < N
a \prec b == a < b
Init == log = <<>> /\ n = 0
Next == \E p \in Procs : /\ Limit(n)
                         /\ n' = n + 1
                         /\ log' = log \o <<p>>
Ordered == \A i \in 1..Len(log) - 1 : i \prec (i + 1)
LenOK == Len(log) = n
BadIndex == log[n + 1] = log[1]
====
