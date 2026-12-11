---- MODULE Cat ----
\* WF_cat(Move): Move assigns only `cat`; its steps are the Next steps that agree on it
EXTENDS Naturals
CONSTANT Boxes
VARIABLES cat, look
Move == \/ cat' = cat + 1
        \/ cat' = cat - 1
Move2 == Move /\ cat' \in 1..Boxes
Look == look' = IF look = Boxes THEN 1 ELSE look + 1
Next == Move2 /\ Look
Init == cat \in 1..Boxes /\ look = 1
Spec == Init /\ [][Next]_<<cat, look>> /\ WF_cat(Move2)
NoFair == Init /\ [][Next]_<<cat, look>>
Bad == Init /\ [][Next]_<<cat, look>> /\ WF_look(Move2)
Moves == []<>(cat # 1)
====
