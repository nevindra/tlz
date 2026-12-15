---- MODULE Det ----
\* Many interleavings reach the same states, and the levels near the error hold
\* more than a worker's chunk of 256 states: what -workers N reports must be
\* what one worker reports.
EXTENDS Naturals
CONSTANT N, M
VARIABLES c
Init == c = [i \in 1..N |-> 0]
Next == \E i \in 1..N : c[i] < M /\ c' = [c EXCEPT ![i] = c[i] + 1]
Sum == LET S[k \in 0..N] == IF k = 0 THEN 0 ELSE S[k-1] + c[k] IN S[N]
Inv == Sum < 23
Err == IF Sum = 23 THEN c[N+1] = 0 ELSE TRUE
Small == Sum <= 23
\* the same steps by two actions, for -coverage: many states are found by both
Inc(i) == c[i] < M /\ c' = [c EXCEPT ![i] = c[i] + 1]
Odd == \E i \in 1..N : i % 2 = 1 /\ Inc(i)
Even == \E i \in 1..N : i % 2 = 0 /\ Inc(i)
OddEven == Odd \/ Even
Low == c[1] + c[2] + c[3] + c[7] < 13
====
