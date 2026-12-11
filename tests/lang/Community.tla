---- MODULE Community ----
\* CommunityModules operators tlz knows without a file (src/stdlib.zig).
EXTENDS Naturals, Sequences, FiniteSets, TLC, TLCExt, FiniteSetsExt, Functions,
        SequencesExt, Bags, Bitwise, UndirectedGraphs, Json, Folds
B == SetToBag({1, 2}) (+) SetToBag({2})
Checks ==
  /\ Min({3, 1, 2}) = 1 /\ Max({3, 1, 2}) = 3
  /\ SumSet({1, 2, 3}) = 6 /\ Quantify(1..5, LAMBDA i : i % 2 = 0) = 2
  /\ kSubset(2, 1..3) = {{1, 2}, {1, 3}, {2, 3}}
  /\ Range(<<4, 5, 4>>) = {4, 5} /\ IsInjective(<<1, 2>>) /\ ~IsInjective(<<1, 1>>)
  /\ FoldFunction(LAMBDA a, b : a + b, 0, <<1, 2, 3>>) = 6
  /\ IsPrefix(<<1>>, <<1, 2>>) /\ ~IsPrefix(<<2>>, <<1, 2>>) /\ IsSuffix(<<2>>, <<1, 2>>)
  /\ Reverse(<<1, 2, 3>>) = <<3, 2, 1>> /\ ToSet(<<1, 1>>) = {1} /\ Last(<<1, 2>>) = 2
  /\ FoldLeft(LAMBDA a, b : a - b, 10, <<1, 2>>) = 7 /\ Remove(<<1, 2, 1>>, 1) = <<2>>
  /\ B[2] = 2 /\ BagCardinality(B) = 3 /\ (B (-) SetToBag({2})) = SetToBag({1, 2})
  /\ CopiesIn(3, B) = 0
  /\ (12 & 10) = 8 /\ (12 ^^ 10) = 6 /\ shiftR(8, 2) = 2
  /\ IsStronglyConnected([node |-> 1..3, edge |-> {{1, 2}, {2, 3}}])
  /\ ~IsStronglyConnected([node |-> 1..3, edge |-> {{1, 2}}])
  /\ RandomElement({7}) = 7
====
