---- MODULE ByName ----
\* Operator arguments under a prime: an argument is an expression, not a value,
\* so v' inside the operator is the argument in the next state. One form per Case.
EXTENDS Naturals, Sequences
CONSTANT Case
VARIABLES q, r
vars == <<q, r>>

Drop(v)     == v' = Tail(v)
Set(v, y)   == v' = y
Same(e)     == e' = e
Keep(v)     == UNCHANGED v
Bump(v)     == v \in Nat /\ v' = v + 1
Grow(v)     == v' > v
In(v)       == v' \in {1, 2}
Guarded(v)  == v # <<>> /\ Drop(v)
Do(A(_), v) == A(v)
Hop(v)      == Set(v, v + 1)
Shrink(v)   == LET n == Tail(v) IN v' = n /\ Len(v') = Len(v) - 1

Init == q = <<1, 2, 3>> /\ r = 0
Next ==
  \/ Case = 1  /\ q # <<>> /\ Drop(q) /\ UNCHANGED r
  \/ Case = 2  /\ q # <<>> /\ Set(q, Tail(q)) /\ Set(r, r)
  \/ Case = 3  /\ r < 3 /\ Bump(r) /\ UNCHANGED q
  \/ Case = 4  /\ r < 3 /\ r' = r + 1 /\ Keep(q)
  \/ Case = 5  /\ In(r) /\ UNCHANGED q
  \/ Case = 6  /\ r < 3 /\ r' \in 0..3 /\ Grow(r) /\ UNCHANGED q
  \/ Case = 7  /\ Guarded(q) /\ UNCHANGED r
  \/ Case = 8  /\ q # <<>> /\ Do(Drop, q) /\ UNCHANGED r
  \/ Case = 9  /\ q # <<>> /\ Do(LAMBDA v : v' = Tail(v), q) /\ UNCHANGED r
  \/ Case = 10 /\ r < 3 /\ Hop(r) /\ UNCHANGED q
  \/ Case = 11 /\ \E z \in 0..2 : r' = z /\ q' = q /\ Same(r % 2)
  \/ Case = 12 /\ \E z \in 0..2 : r' = z /\ q' = q /\ LET m == r + 1 k == m * 2 IN k' > k
  \/ Case = 13 /\ q # <<>> /\ Shrink(q) /\ UNCHANGED r
  \/ Case = 14 /\ q # <<>> /\ (LET B(v) == v' = Tail(v) IN B(q)) /\ UNCHANGED r
CanBump == Case = 3 => (ENABLED (Bump(r) /\ UNCHANGED q))
====
