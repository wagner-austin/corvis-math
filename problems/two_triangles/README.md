# Two disjoint triangles

The claim omits connectivity. It asks for an edge partition into at most
⌈n/2⌉ simple paths for every finite simple graph. Two disjoint triangles
need at least four paths, exceeding the bound of three on six vertices.
This gives no conclusion about the connected problem.

The statement adapts the [decomposition definition](https://github.com/google-deepmind/formal-conjectures/blob/c89247afe68cdf3755a9692eb633ebe893216408/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Decomposition.lean)
and the historical variant to direct Mathlib imports. The solution embeds
the clauses and the proof of unsatisfiability. A clause holds when any listed literal
matches the assignment. A formula holds when all its clauses hold. This
keeps the original lists independent of the SAT library’s storage format.
`w_ec_eq` and the other equality checks tie them to the encoder. The workflow flips a literal in
`w_ec` to check that this link fails. The [original evidence](../../receipts/path_decomp_e5/)
also records the distinction between the two statements.
