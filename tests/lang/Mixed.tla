---- MODULE Mixed ----
\* A place that holds a number or a string has no Zig type: the compiler says so,
\* and hybrid uses the interpreter.
EXTENDS Naturals
VARIABLES job
Init == job = <<"none", 0>>
Next == \/ job[1] = "none" /\ job' = <<"number", 1>>
        \/ job[1] = "number" /\ job' = <<"text", "done">>
        \/ job[1] = "text" /\ job' = <<"none", 0>>
====
