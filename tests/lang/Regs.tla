---- MODULE Regs ----
\* TLC registers (TLCSet / TLCGet(i)) and TLCGet("config").
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCGet("config").mode = "bfs" /\ TLCGet("config").worker = 1
ASSUME TLCSet(3, 0)
Init == x = 0
Next == /\ x < 4
        /\ x' = x + 1
        /\ TLCSet(3, TLCGet(3) + 1)
Inv == TLCGet(3) <= 4
====
