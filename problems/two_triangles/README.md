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
`w_ec_eq` ties the edge clauses to the encoder. Flipping a literal breaks
that equality.

The [source statement](https://github.com/google-deepmind/formal-conjectures/blob/c89247afe68cdf3755a9692eb633ebe893216408/FormalConjectures/ErdosProblems/583.lean)
requires `G.Connected`. The archived variant dropped that hypothesis while
retaining the source comment. The solver recorded the two triangles on
2026-12-27 UTC. The [review of the port](https://github.com/wagner-austin/corvis-math/pull/16)
confirmed the omission and the two kernel verdicts.

The [archived SAT files](../../receipts/path_decomp_e5/) independently
establish unsatisfiability of a concrete CNF. The Lean proof additionally
connects the encoding to the graph statement.
