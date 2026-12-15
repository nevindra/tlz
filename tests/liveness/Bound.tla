---- MODULE Bound ----
\* Properties together with a CONSTRAINT. Counter n grows for ever, so only the
\* constraint makes the model finite. As in TLC: a liveness property is checked on
\* the states and steps inside the model, [][A]_v on every step, and WF's ENABLED
\* also sees the steps that leave the model.
EXTENDS Naturals
VARIABLES n, on
vars == <<n, on>>

Init == n = 0 /\ on = FALSE
Up == n' = n + 1 /\ UNCHANGED on
Leap == n = 3 /\ n' = n + 3 /\ UNCHANGED on
Toggle == on' = ~on /\ UNCHANGED n
Next == Up \/ Leap \/ Toggle

Spec == Init /\ [][Next]_vars /\ WF_vars(Up)
SpecToggle == Init /\ [][Next]_vars /\ WF_vars(Toggle)
Small == n < 4
OnlyUp == n' > n \/ on' # on

Grows == <>(n >= 3)          \* WF(Up): at n = 3 every Up leaves the model
Beyond == <>(n >= 4)         \* states outside the model do not count
Flips == []<>on
ByOne == [][n' <= n + 1]_n   \* broken by Leap, a step that leaves the model
Forward == [][n' >= n]_n
Never == [](n < 4)           \* a state outside the model still breaks it
====
