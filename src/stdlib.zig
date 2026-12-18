//! Modules tlz knows without a file: the parts of TLA+'s CommunityModules
//! (and a few TLC operators) that are plain TLA+, written as TLA+. A file of
//! the same name next to the spec wins (Examples ship their own Bits, Graphs).
//! Operators that only make sense outside a model checker's search (writing
//! files) fail when evaluated, so a spec that never reaches them still runs.

const std = @import("std");

pub fn source(name: []const u8) ?[]const u8 {
    inline for (modules) |m| if (std.mem.eql(u8, m[0], name)) return m[1];
    return null;
}

const modules = [_]struct { []const u8, []const u8 }{
    .{ "FiniteSetsExt", finite_sets_ext },
    .{ "Functions", functions },
    .{ "SequencesExt", sequences_ext },
    .{ "Bags", bags },
    .{ "Bitwise", bitwise },
    .{ "UndirectedGraphs", undirected_graphs },
    .{ "Json", json },
    .{ "SVG", svg },
    .{ "TLCExt", tlc_ext },
    .{ "Folds", folds },
};

const finite_sets_ext =
    \\---- MODULE FiniteSetsExt ----
    \\Max(S) == CHOOSE x \in S : \A y \in S : x >= y
    \\Min(S) == CHOOSE x \in S : \A y \in S : x <= y
    \\RECURSIVE FoldSet(_, _, _)
    \\FoldSet(op(_, _), base, set) ==
    \\    IF set = {} THEN base
    \\    ELSE LET x == CHOOSE x \in set : TRUE
    \\         IN op(x, FoldSet(op, base, set \ {x}))
    \\ReduceSet(op(_, _), set, acc) == FoldSet(op, acc, set)
    \\SumSet(S) == FoldSet(LAMBDA x, y : x + y, 0, S)
    \\ProductSet(S) == FoldSet(LAMBDA x, y : x * y, 1, S)
    \\MapThenSumSet(op(_), S) == FoldSet(LAMBDA x, y : op(x) + y, 0, S)
    \\Quantify(S, P(_)) == Cardinality({s \in S : P(s)})
    \\kSubset(k, S) == {s \in SUBSET S : Cardinality(s) = k}
    \\SymDiff(A, B) == (A \ B) \cup (B \ A)
    \\FlattenSet(S) == UNION S
    \\Range(f) == {f[x] : x \in DOMAIN f}
    \\====
;

const functions =
    \\---- MODULE Functions ----
    \\Restrict(f, S) == [x \in S \cap DOMAIN f |-> f[x]]
    \\RestrictValues(f, P(_)) == LET D == {x \in DOMAIN f : P(f[x])} IN [x \in D |-> f[x]]
    \\Range(f) == {f[x] : x \in DOMAIN f}
    \\Inverse(f, S, T) == [t \in T |-> CHOOSE s \in S : t \in Range(f) => f[s] = t]
    \\AntiFunction(f) == [y \in Range(f) |-> CHOOSE x \in DOMAIN f : f[x] = y]
    \\IsInjective(f) == \A a, b \in DOMAIN f : f[a] = f[b] => a = b
    \\IsSurjective(f, S, T) == \A t \in T : \E s \in S : f[s] = t
    \\IsBijection(f, S, T) == IsInjective(f) /\ IsSurjective(f, S, T)
    \\ExistsInjection(S, T) == Cardinality(S) <= Cardinality(T)
    \\ExistsSurjection(S, T) == IF T = {} THEN S = {} ELSE Cardinality(S) >= Cardinality(T)
    \\ExistsBijection(S, T) == Cardinality(S) = Cardinality(T)
    \\RECURSIVE FoldFunctionOnSet(_, _, _, _)
    \\FoldFunctionOnSet(op(_, _), base, f, indices) ==
    \\    IF indices = {} THEN base
    \\    ELSE LET i == CHOOSE i \in indices : TRUE
    \\         IN op(f[i], FoldFunctionOnSet(op, base, f, indices \ {i}))
    \\FoldFunction(op(_, _), base, f) == FoldFunctionOnSet(op, base, f, DOMAIN f)
    \\====
;

const sequences_ext =
    \\---- MODULE SequencesExt ----
    \\ToSet(s) == {s[i] : i \in DOMAIN s}
    \\RECURSIVE SetToSeq(_)
    \\SetToSeq(S) == IF S = {} THEN <<>> ELSE LET x == CHOOSE x \in S : TRUE IN <<x>> \o SetToSeq(S \ {x})
    \\Contains(s, e) == \E i \in 1..Len(s) : s[i] = e
    \\Reverse(s) == [i \in 1..Len(s) |-> s[(Len(s) - i) + 1]]
    \\Remove(s, e) == SelectSeq(s, LAMBDA t : t # e)
    \\ReplaceAll(s, old, new) == [i \in 1..Len(s) |-> IF s[i] = old THEN new ELSE s[i]]
    \\InsertAt(s, i, e) == SubSeq(s, 1, i - 1) \o <<e>> \o SubSeq(s, i, Len(s))
    \\ReplaceAt(s, i, e) == [s EXCEPT ![i] = e]
    \\RemoveAt(s, i) == SubSeq(s, 1, i - 1) \o SubSeq(s, i + 1, Len(s))
    \\Cons(elt, seq) == <<elt>> \o seq
    \\Front(s) == SubSeq(s, 1, Len(s) - 1)
    \\Last(s) == s[Len(s)]
    \\IsPrefix(s, t) == Len(s) <= Len(t) /\ SubSeq(s, 1, Len(s)) = SubSeq(t, 1, Len(s))
    \\IsStrictPrefix(s, t) == IsPrefix(s, t) /\ s # t
    \\IsSuffix(s, t) == IsPrefix(Reverse(s), Reverse(t))
    \\IsStrictSuffix(s, t) == IsSuffix(s, t) /\ s # t
    \\Prefixes(s) == {SubSeq(s, 1, l) : l \in 0..Len(s)}
    \\Suffixes(s) == {SubSeq(s, l, Len(s)) : l \in 1..Len(s) + 1}
    \\RECURSIVE FoldLeft(_, _, _)
    \\FoldLeft(op(_, _), base, s) == IF s = <<>> THEN base ELSE FoldLeft(op, op(base, Head(s)), Tail(s))
    \\RECURSIVE FoldRight(_, _, _)
    \\FoldRight(op(_, _), s, base) == IF s = <<>> THEN base ELSE op(Head(s), FoldRight(op, Tail(s), base))
    \\FoldSeq(op(_, _), base, s) == FoldRight(op, s, base)
    \\FlattenSeq(ss) == FoldLeft(LAMBDA a, b : a \o b, <<>>, ss)
    \\SumSeq(s) == FoldLeft(LAMBDA a, b : a + b, 0, s)
    \\Zip(s, t) == [i \in 1..(IF Len(s) < Len(t) THEN Len(s) ELSE Len(t)) |-> <<s[i], t[i]>>]
    \\Indices(s) == 1..Len(s)
    \\BoundedSeq(S, n) == UNION {[1..m -> S] : m \in 0..n}
    \\SeqOf(S, n) == BoundedSeq(S, n)
    \\Range(s) == {s[i] : i \in DOMAIN s}
    \\CommonPrefixes(S) == {p \in UNION {Prefixes(s) : s \in S} : \A t \in S : IsPrefix(p, t)}
    \\LongestCommonPrefix(S) ==
    \\    IF S = {} THEN <<>>
    \\    ELSE CHOOSE p \in CommonPrefixes(S) : \A q \in CommonPrefixes(S) : Len(q) <= Len(p)
    \\====
;

const bags =
    \\---- MODULE Bags ----
    \\IsABag(B) == \A e \in DOMAIN B : B[e] \in Nat /\ B[e] > 0
    \\BagToSet(B) == DOMAIN B
    \\SetToBag(S) == [e \in S |-> 1]
    \\BagIn(e, B) == e \in DOMAIN B
    \\EmptyBag == [e \in {} |-> 0]
    \\CopiesIn(e, B) == IF e \in DOMAIN B THEN B[e] ELSE 0
    \\B1 (+) B2 == [e \in DOMAIN B1 \cup DOMAIN B2 |-> CopiesIn(e, B1) + CopiesIn(e, B2)]
    \\B1 (-) B2 == LET D == {e \in DOMAIN B1 : CopiesIn(e, B1) > CopiesIn(e, B2)}
    \\             IN [e \in D |-> B1[e] - CopiesIn(e, B2)]
    \\B1 \sqsubseteq B2 == \A e \in DOMAIN B1 : B1[e] <= CopiesIn(e, B2)
    \\RECURSIVE BagCardinalityOf(_, _)
    \\BagCardinalityOf(B, D) == IF D = {} THEN 0 ELSE LET e == CHOOSE e \in D : TRUE IN B[e] + BagCardinalityOf(B, D \ {e})
    \\BagCardinality(B) == BagCardinalityOf(B, DOMAIN B)
    \\BagOfAll(F(_), B) ==
    \\    [y \in {F(x) : x \in DOMAIN B} |-> BagCardinalityOf(B, {x \in DOMAIN B : F(x) = y})]
    \\RECURSIVE BagUnionOf(_)
    \\BagUnionOf(S) == IF S = {} THEN EmptyBag ELSE LET b == CHOOSE b \in S : TRUE IN b (+) BagUnionOf(S \ {b})
    \\BagUnion(S) == BagUnionOf(S)
    \\====
;

const bitwise =
    \\---- MODULE Bitwise ----
    \\RECURSIVE BitAnd(_, _, _, _)
    \\BitAnd(x, y, n, m) == LET exp == 2^n IN
    \\    IF m <= 0 THEN 0 ELSE exp * ((x \div exp) % 2) * ((y \div exp) % 2) + BitAnd(x, y, n + 1, m \div 2)
    \\x & y == BitAnd(x, y, 0, x)
    \\RECURSIVE BitXor(_, _, _, _)
    \\BitXor(x, y, n, m) == LET exp == 2^n IN
    \\    IF m <= 0 THEN 0 ELSE exp * (((x \div exp) + (y \div exp)) % 2) + BitXor(x, y, n + 1, m \div 2)
    \\x ^^ y == BitXor(x, y, 0, IF x > y THEN x ELSE y)
    \\shiftR(n, pos) == n \div (2^pos)
    \\====
;

const undirected_graphs =
    \\---- MODULE UndirectedGraphs ----
    \\IsUndirectedGraph(G) ==
    \\    /\ G = [node |-> G.node, edge |-> G.edge]
    \\    /\ \A e \in G.edge : e \subseteq G.node /\ Cardinality(e) = 2
    \\RECURSIVE ReachableFrom(_, _)
    \\ReachableFrom(S, G) ==
    \\    LET N == S \cup {m \in G.node : \E n \in S : {m, n} \in G.edge}
    \\    IN IF N = S THEN S ELSE ReachableFrom(N, G)
    \\AreConnectedIn(m, n, G) == n \in ReachableFrom({m}, G)
    \\ConnectedComponents(G) == {ReachableFrom({n}, G) : n \in G.node}
    \\IsStronglyConnected(G) == Cardinality(ConnectedComponents(G)) = 1
    \\====
;

const svg =
    \\---- MODULE SVG ----
    \\SVGElem(_name, _attrs, _children, _innerText) ==
    \\    [name |-> _name, attrs |-> _attrs, children |-> _children, innerText |-> _innerText]
    \\SVGMerge(r1, r2) == [k \in DOMAIN r1 \cup DOMAIN r2 |-> IF k \in DOMAIN r1 THEN r1[k] ELSE r2[k]]
    \\Line(x1, y1, x2, y2, attrs) ==
    \\    SVGElem("line", SVGMerge([x1 |-> ToString(x1), y1 |-> ToString(y1), x2 |-> ToString(x2), y2 |-> ToString(y2)], attrs), <<>>, "")
    \\Circle(cx, cy, r, attrs) ==
    \\    SVGElem("circle", SVGMerge([cx |-> ToString(cx), cy |-> ToString(cy), r |-> ToString(r)], attrs), <<>>, "")
    \\Rect(x, y, w, h, attrs) ==
    \\    SVGElem("rect", SVGMerge([x |-> ToString(x), y |-> ToString(y), width |-> ToString(w), height |-> ToString(h)], attrs), <<>>, "")
    \\Text(x, y, text, attrs) ==
    \\    SVGElem("text", SVGMerge([x |-> ToString(x), y |-> ToString(y)], attrs), <<>>, text)
    \\Image(x, y, width, height, href, attrs) ==
    \\    SVGElem("image", SVGMerge([x |-> ToString(x), y |-> ToString(y), width |-> ToString(width), height |-> ToString(height), href |-> href], attrs), <<>>, "")
    \\Group(children, attrs) == SVGElem("g", attrs, children, "")
    \\Svg(children, attrs) == SVGElem("svg", attrs, children, "")
    \\SVGDoc(children, vbX, vbY, vbW, vbH, attrs) ==
    \\    Svg(children, SVGMerge([xmlns |-> "http://www.w3.org/2000/svg",
    \\        viewBox |-> ToString(vbX) \o " " \o ToString(vbY) \o " " \o ToString(vbW) \o " " \o ToString(vbH)], attrs))
    \\PointOnLine(from, to, segment) ==
    \\    [x |-> from.x + ((to.x - from.x) \div segment), y |-> from.y + ((to.y - from.y) \div segment)]
    \\SVGElemToString(elem) == Assert(FALSE, "SVGElemToString is not supported by tlz")
    \\SVGSerialize(svg, frameNamePrefix, frameNumber) == Assert(FALSE, "SVGSerialize (writing a file) is not supported by tlz")
    \\NodeOfRingNetwork(cx, cy, r, n, m) == Assert(FALSE, "NodeOfRingNetwork (it needs reals) is not supported by tlz")
    \\====
;

const json =
    \\---- MODULE Json ----
    \\JsonSerialize(absoluteFilename, value) == Assert(FALSE, "JsonSerialize (writing a file) is not supported by tlz")
    \\ndJsonSerialize(absoluteFilename, value) == Assert(FALSE, "ndJsonSerialize (writing a file) is not supported by tlz")
    \\JsonDeserialize(absoluteFilename) == Assert(FALSE, "JsonDeserialize (reading a file) is not supported by tlz")
    \\ndJsonDeserialize(absoluteFilename) == Assert(FALSE, "ndJsonDeserialize (reading a file) is not supported by tlz")
    \\====
;

const tlc_ext =
    \\---- MODULE TLCExt ----
    \\Trace == Assert(FALSE, "Trace (TLCExt) is not supported by tlz")
    \\AssertError(err, exp) == Assert(FALSE, "AssertError (TLCExt) is not supported by tlz")
    \\====
;

const folds =
    \\---- MODULE Folds ----
    \\RECURSIVE MapThenFoldSet(_, _, _, _, _)
    \\MapThenFoldSet(op(_, _), base, f(_), choose(_), S) ==
    \\    IF S = {} THEN base
    \\    ELSE LET x == choose(S)
    \\         IN op(f(x), MapThenFoldSet(op, base, f, choose, S \ {x}))
    \\====
;
