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

## How the proof handles imbalance

The neighbourhood cut and the estimate using paths between the other
two classes follow the ideas of Sorbalo and Wang. The Lean proof here
keeps separate incoming and outgoing degrees throughout. Two costs of
imbalance have to be paid. The mass of edges between the other two colours
depends on the root colour, and there are fewer directed two-edge paths.

All expectations below use the vertex weights. Write a and b for the two
degrees, m=(a+b)/2, d=(a−b)/2 and μ=E m. Suppose every cut loses more than
1/25. Cutting around a vertex leaves edges only outside its neighbourhood.
Mantel's bound there forces m ≤ 3/10 everywhere. For each colour in turn,
put the other two on opposite sides and assign each remaining vertex to
its cheaper side. Summing those three losses gives E(m−|d|) ≥ 3/25.

Choose a random root. Outside its colour, separate its neighbours from its
non-neighbours. Assign each vertex in its colour to the cheaper side.
Let X be the expected edge mass between the two colours other than the
root's. Let B be the sum of the three pairwise products of colour masses.
For a vertex of colour i, put z equal to the previous colour mass minus
the next colour mass, divided by three. Summing over oriented edges gives
X = μ/3 + E(2zd). As z² ≤ 4(1/3−B)/9, completing the square gives

$$ X \le \mu/3 + 4t^2(1/3-B) + 2\mathbb E d^2, \qquad t=19/80. $$

For a root and a vertex u let f and g be their common outgoing and
incoming neighbour masses. Their sum h vanishes across different colours.
The cheaper assignment costs at most 2h−4fg/m(u), taking the quotient
as zero when m(u)=0. The average outside cost is X−2E(ab) and the mean
of h is E(a²+b²). Write K for the mean of fg/m(u). Then

$$ 1/25 \le X + 2\mathbb E m^2 + 6\mathbb E d^2 - 4K. $$

Exchange root and vertex and average the two reciprocals. Their geometric
mean gives a lower bound on K. After reversing the order of summation
this bound is a mean square over ordered endpoint pairs. The quantity
squared is the total weight of middle vertices of directed two-edge
paths between the endpoints, each divided by the square root of its m.
It vanishes outside a set of mass B−μ by triangle-freeness. Using the
tangent to the square at t on this set gives

$$ K \ge 2t\mathbb E[(m^2-d^2)/\sqrt m] - t^2(B-\mu). $$

The scalar estimate in `scalar` uses |d| ≤ m/10 to bound the combined
penalty (8+1.9/√m)d² by 0.35|d|, including the zero-degree case.
The linear saving from the three simple cuts covers this penalty.
Substitution gives a loss at most 1/25−161/480000, contradicting the
assumption. This strict margin applies inside the contradiction argument.

The [independent reader](https://github.com/wagner-austin/corvis-math/pull/31#pullrequestreview-6557453818)
approved the question and partial target at
`a2e51a80140250488f6cb49ca0d8798c146e42ca`. On 30 December 2026 UTC
the unchanged target passed the sandboxed `lake comparator --json`
with Lean 4.37.1 and nanoda. Challenge and solution have matching direct
imports. The [examples](../../attempts/23.md) were checked separately.
