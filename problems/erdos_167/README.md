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
