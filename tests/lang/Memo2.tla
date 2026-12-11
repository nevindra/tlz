---- MODULE Memo2 ----
\* Values kept for the state being expanded: definitions without parameters,
\* calls with small arguments, and f[n] of a recursive function. Primed, they
\* are evaluated in the next state.
EXTENDS Naturals
VARIABLE x
D == x + 1
F(a) == a + x
fib[n \in 0..40] == IF n < 2 THEN n ELSE fib[n-1] + fib[n-2]
G(k) == LET g[n \in 0..k] == IF n < 2 THEN n + x ELSE g[n-1] + g[n-2] IN g[k]
Init == x = 0
Next == /\ x < 3
        /\ x' = D
        /\ D' = x + 2
        /\ F(1) = x + 1 /\ F(1)' = x + 2
        /\ fib[30] = 832040
        /\ G(30) = 832040 + x * 1346269
====
