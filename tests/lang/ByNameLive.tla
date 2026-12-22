---- MODULE ByNameLive ----
\* Operator arguments under temporal operators: [](a), a ~> b and [][v' # v]_v
\* read the argument in every state, not its value in the first one.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Step(v) == v' = (v + 1) % 4
Always(a) == [](a)
Leads(a, b) == a ~> b
Moves(v) == [][v' # v]_v
Climbs(v) == [][v' > v]_v
Spec == Init /\ [][Step(x)]_x /\ WF_x(Step(x))
Below4 == Always(x < 4)
Below3 == Always(x < 3)
Returns == Leads(x = 1, x = 0)
Never7 == Leads(x = 1, x = 7)
Moving == Moves(x)
Climbing == Climbs(x)
====
