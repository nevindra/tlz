------------------------------- MODULE Hoist -------------------------------
(* Guards an \E starts with that do not depend on its bound variables are   *)
(* tested once, for the first binding (eval.zig, Hoist). Each kind of guard *)
(* below must give the same states as testing it for every binding.         *)
EXTENDS Naturals

Procs == {"p", "q"}
Msgs == {"m1", "m2", "m3"}

VARIABLES busy, pc, inbox, count

vars == <<busy, pc, inbox, count>>

Init ==
  /\ busy = FALSE
  /\ pc = [x \in Procs |-> "idle"]
  /\ inbox = {}
  /\ count = 0

\* the guards open the operator the \E calls, on one line, and read no parameter
Post(p, m) ==
  /\ ~busy /\ count <= 3
  /\ busy' = TRUE
  /\ inbox' = inbox \cup {<<p, m>>}
  /\ UNCHANGED <<pc, count>>

\* the guard reads a parameter whose argument is bound outside the \E
Take(p, m) ==
  /\ pc[p] = "idle"
  /\ <<p, m>> \in inbox
  /\ pc' = [pc EXCEPT ![p] = "busy"]
  /\ inbox' = inbox \ {<<p, m>>}
  /\ busy' = FALSE
  /\ UNCHANGED count

\* the \E body is inline; its guard reads a parameter of the enclosing operator
Done(p) ==
  \E m \in Msgs :
    /\ pc[p] = "busy"
    /\ count < 3
    /\ count' = count + 1
    /\ pc' = [pc EXCEPT ![p] = "idle"]
    /\ UNCHANGED <<busy, inbox>>

\* guards at two levels under \E p, m: count < 2 reads neither (tested once),
\* Idle(p), a definition that assigns nothing, reads only p (once per p)
Idle(p) == pc[p] = "idle"
Peek(p, m) ==
  /\ count < 2 /\ Idle(p)
  /\ <<p, m>> \notin inbox
  /\ count' = count + 1
  /\ UNCHANGED <<busy, pc, inbox>>

\* the first guard depends on the bound variable: nothing is hoisted past it
Drop ==
  \E k \in 0..3 :
    /\ k = count
    /\ ~busy
    /\ count' = 0
    /\ UNCHANGED <<busy, pc, inbox>>

Next ==
  \/ \E p \in Procs, m \in Msgs : Post(p, m)
  \/ \E p \in Procs : \E m \in Msgs : Take(p, m)
  \/ \E p \in Procs : Done(p)
  \/ \E p \in Procs, m \in Msgs : Peek(p, m)
  \/ Drop

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ busy \in BOOLEAN
  /\ count \in 0..3
=============================================================================
