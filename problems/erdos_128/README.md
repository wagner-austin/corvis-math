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
