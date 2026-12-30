# Erdős 167, Tuza's conjecture

[Problem and discussion](https://www.erdosproblems.com/forum/discuss/167) · [Erdős, section 10](https://users.renyi.hu/~p_erdos/1988-27.pdf#page=10) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/167.lean)

A packing is a family of pairwise edge-disjoint triangles in a finite
simple graph. A cover consists of graph edges meeting every triangle.
Deleting a cover leaves a triangle-free graph. The full question asks
for a cover of size at most 2k whenever every packing has size at most k.

## Partial targets

Both require a graph without a four-clique and a maximum packing P.
A free edge is present but belongs to no member of P. A private
replacement at a packed edge completes it to a triangle using two free
edges. Call a packed edge needed if it has a private replacement or
belongs to a triangle with one free edge and another packed edge whose
owner has a private replacement on a different edge.

* `LocalChoice` asks that if a packed triangle has a private replacement
  then at least one of its other two edges is not needed.
* `CoverBound` asks for Tuza's bound if every packed triangle has a private
  replacement and every triangle outside P contains a free edge.

## Prior work checked on 30 December 2026 UTC

[Vuong](https://arxiv.org/abs/2612.12882) and [Shi](https://hexagonmath.org/2612.07236)
study universal bounds through auxiliary packings and exchanges.
[Jandhyala](https://hexagonmath.org/2612.03499) considers independent
sets meeting every triangle. [Triangle-overlap cores](https://arxiv.org/abs/2611.11128)
gives density and local restrictions. These reports were not independently
replayed. The broad bibliographic searches were incomplete and Semantic
Scholar returned 429 on retry. No novelty claim.

## Proof guide

Write xay for a packed triangle with private replacement xaw on xa.
Two private replacements on different edges would either form a
four-clique with the packed triangle or replace it by two edge-disjoint
triangles. Hence only xa can have a private replacement.

Now suppose xy is needed. A second packed triangle is involved, sharing
one endpoint of xy. Say it is xzb with yz free. Its private replacement
uses xb or zb. Unless the two replacements share an edge, they and xyz
would replace two packed triangles by three. In a graph without
four-cliques, that shared edge can only be xw. In particular the
second packed triangle must meet xay at x, and bw is free.

If ay is also needed, the same argument gives a packed triangle avc with
yv and cw free. A four-clique would result from z = v or b = c.
The four triangles xyz, ayv, xbw and acw now replace xay, xzb and avc,
contradicting maximal size. This proves `local_choice`.

Choose xa and one other edge so as to include all needed edges of each
packed triangle. Under the extra hypotheses of `cover_bound`, a triangle
outside the packing has one or two packed edges by maximality. A sole
packed edge is private. If there are two and neither is private, each
is needed by the private replacement on another edge of the other's
packed triangle. The union of the chosen pairs therefore meets every
triangle.

The [independent reader](https://github.com/wagner-austin/corvis-math/pull/33#pullrequestreview-6557733573)
confirmed the full question and both partial targets at
`c1e0ab2520e0e536a1a7a511b8ed784a38c77456`. Both partial targets passed
sandboxed `lake comparator --json` with Lean 4.37.1 and nanoda on
30 December 2026 UTC. The [finite screen](../../attempts/167.md)
is separate from the proofs.
