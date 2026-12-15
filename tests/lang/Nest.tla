---- MODULE Nest ----
\* A record with optional parts (tray: [tag] or [tag, size]) kept in a field of
\* another one (oven: [tag] or [tag, load]): all of them share the field tag.
EXTENDS Naturals, Sequences
VARIABLES tray, sold, oven

Empty == [tag |-> "empty"]
Bread(n) == [tag |-> "bread", size |-> n]

Init == tray = Empty /\ sold = <<>> /\ oven = Empty

Knead == /\ tray = Empty
         /\ \E n \in 1..3 : tray' = Bread(n)
         /\ UNCHANGED <<sold, oven>>
Bake == /\ oven = Empty
        /\ oven' = [tag |-> "hot", load |-> tray]
        /\ tray' = Empty
        /\ UNCHANGED sold
Sell == /\ oven.tag = "hot"
        /\ Len(sold) < 2
        /\ sold' = IF oven.load.tag = "bread" THEN Append(sold, oven.load.size) ELSE sold
        /\ oven' = Empty
        /\ UNCHANGED tray
Next == Knead \/ Bake \/ Sell
Spec == Init /\ [][Next]_<<tray, sold, oven>>
Small == Len(sold) <= 2
====
