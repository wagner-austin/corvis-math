# Erdős 128, sparse halves

[Question](https://www.erdosproblems.com/128) · [Erdős, problem 25](https://users.renyi.hu/~p_erdos/1976-36.pdf#page=21) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/128.lean)

`Question` is the contrapositive for labelled simple graphs. Each
induced edge is counted twice in the symmetric matrix. The size bound
rounds down, even for odd orders. Taking a subset can only remove edges.

Both partial targets assume a proper three-colouring with each class
of weight 1/3. Orient edges cyclically, so each undirected edge now
contributes once. Total weighted degree must be constant and the two
colour degrees may differ by at most 10% of their sum at every vertex.
The convention for weights and orientations follows [23](../erdos_23/).

`WeightedHalf` seeks fractions between zero and one retaining at least
half the vertex weight and inducing edge weight at most 1/50. Each
vertex contributes its original weight times its retained fraction.
`UniformHalf` seeks an actual vertex set of at least floor(n/2) vertices
with at most n²/50 induced edges for equal vertex weights.

## Prior work checked on 30 December 2026 UTC

[Razborov](https://arxiv.org/abs/2104.09406) treats several classes,
including strongly regular graphs. [Núñez Gallego-Albertos](https://zenodo.org/records/25121164/files/three_colours_en.pdf)
uses neighbourhoods and completion from the root colour, reporting the
three-colour result through 4859n²/40000 edges. [Bispo, Mendonça and Mota](https://arxiv.org/abs/2612.17292)
report the bound for minimum degree greater than n/3.
[Van Diest](https://zenodo.org/records/25523606/files/erdos128-sparse-halves-2026-12-22.pdf)
studies the sparse and dense ranges. [Tušar](https://zenodo.org/records/24731533/files/erdos128-order26-note-v1.0.pdf)
reports order 26. The [posted claim](https://www.erdosproblems.com/forum/thread/128/proof-claims)
uses a weaker constant. These results were not replayed here.
The 1993 publisher PDF, one zbMATH query and Semantic Scholar remained
inaccessible on retry. No novelty claim.

## Proof guide

Write the two weighted colour degrees as m+d and m−d. Here m is
constant and |d| ≤ m/10. Expectations sample vertices independently
by weight. If all candidate halves are too expensive, taking all
of one colour and half of the next in each cyclic order gives
m > 3/25 by averaging.

For a root r and vertex u let h(r,u) count the weight of common
outgoing neighbours plus that of common incoming neighbours. Different
colours give zero. Put T(r) = Eᵤ h(r,u). Each root has neighbour mass
2m, with each neighbour sending between 0.9m and 1.1m back to the
root colour. Hence 1.8m² ≤ T ≤ 2.2m². Interchanging summations gives
E T = E[(m+d)²+(m−d)²] ≤ 2.02m².

Take the whole neighbourhood of r and a fraction 1−s q(r)² h(r,u)
at each u of the root colour. The two sets are separately independent,
so the resulting weight and edge cost are respectively

$$2m+1/3-s q(r)^2 T(r),\qquad T(r)-s q(r)^2\mathbb E_u h(r,u)^2.$$

Use the following choices.

| Range | s | q(r) | t |
|---|---|---|---|
| m ≤ 3/20 | (m−1/12)/m² | (3−T(r)/(2m²))/2 | 3m/5 |
| m ≥ 3/20 | 2/(5m) | 1 | m |

Both choices keep the fractions between zero and one and retain mass
at least 1/2. In the first row use x(3−x)² ≤ 4 for x=T/(2m²) between
0.9 and 1.1. Both rows give E[q(m²−d²)] ≥ 0.98m².

As in the [cut argument](../erdos_23/), bound h² below by four times
the product of the two overlap counts. Exchange r and u and use the
arithmetic mean of q(r)² and q(u)² to bound their product q(r)q(u).
Summing first over the middle vertices now gives a square for each
ordered pair of path endpoints. The square vanishes outside consecutive
colour pairs missing their edge, a set of mass 1/3−m. Taking its tangent
at t gives the following upper bound on mean cost.

$$2.02m^2 - 4s\big(2t\cdot 0.98m^2 - t^2(1/3-m)\big).$$

Each row reduces this expression to a quadratic strictly below 1/50
in its range. This proves the weighted result.

For uniform weights, transfer equal fractions from the more expensive
of two fractional vertices to the cheaper until one is integral. Price
is the sum of retained fractions over all neighbours. The linear change
is nonpositive and the quadratic change is nonpositive as well, since
there are no loops. At most one fractional vertex remains. Discard it
to retain at least floor(n/2) vertices. This last step needs no colouring.

The [independent reader](https://github.com/wagner-austin/corvis-math/pull/32#pullrequestreview-6557581023)
confirmed the statement and both partial targets at
`832356b4c7127fa02ce237dbe5127a4b077b569d`. On 30 December 2026 UTC
both unchanged targets passed sandboxed `lake comparator --json` with
Lean 4.37.1 and nanoda. Challenge and solution have matching direct
imports. The [finite tests](../../attempts/128.md) were separate.
