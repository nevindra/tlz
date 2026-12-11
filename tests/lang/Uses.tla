---- MODULE Uses ----
\* An unnamed INSTANCE: Abs's definitions, its parameters taken from here.
EXTENDS Naturals
CONSTANT Max
VARIABLE n
INSTANCE Abs
LOCAL Twice(k) == 2 * k
Ok == Below(Twice(Max))
====
