# Erdős 23, cuts in triangle-free graphs

[Question](https://www.erdosproblems.com/23) · [Original, problem 5](https://users.renyi.hu/~p_erdos/1976-36.pdf#page=5) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/23.lean)

The full question uses a symmetric loopless Boolean adjacency matrix on
5n labelled vertices. The sum counts each deleted edge twice. A bipartition
keeps all crossing edges, and any bipartite subgraph has a partition
that keeps at least its edges.

The comparator target is a weighted special case. Give the graph a proper
three-colouring and orient the edges cyclically, so each edge is counted
once. Normalize nonnegative vertex weights to sum to one. The two degrees
are the sums of neighbour weights in the other two classes. Assume their
absolute difference is at most one tenth of their sum at every vertex.
Seek a cut losing at most 1/25 of the squared total vertex weight, with
each lost edge charged the product of its endpoint weights. Uniform weights
on 5n vertices give the desired n² bound for this class when n is positive.
The empty graph poses no restriction in the full question.

## Prior work checked on 30 December 2026 UTC

[Sorbalo](https://certxiv.org/abs/certxiv:2612.00021) studies balanced three-colourings.
[Wang](https://doi.org/10.5281/zenodo.25120749) treats weighted graphs
with arbitrary class masses and exact local balance. The present target
permits unequal local degrees.

[Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179) discuss
density ranges and a general bound. [Xiang](https://hexagonmath.org/2612.00911)
studies limitations of several approaches. [Lawrence](https://zenodo.org/records/25212753/files/five-roots.pdf)
reports a five-reference cut theorem for 25 vertices.
[McKay](https://users.cecs.anu.edu.au/~bdm/data/graphs.html) lists
extremizers through 23 vertices. These reports were not independently
replayed here. Semantic Scholar returned 429 on retry. No novelty claim.
