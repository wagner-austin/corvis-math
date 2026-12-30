# Product irregularity strength

For every N ≥ 9 the proof constructs a connected graph on N vertices whose
vertex clique cover number and product irregularity strength are both four.
Attach three length-two pendant paths at one vertex of a clique of size N − 6.
The proof supplies a labeling with four labels and rules out three or fewer.

This gives an infinite family for [Baldouski, Problem 4.15](https://arxiv.org/abs/1806.10500).
The formal statement specifies every order from nine onward.

The independent reader checked that clique fibers partition the vertices
and that each edge contributes once at each endpoint. The two parameters
are exact minima. Distinct orders give nonisomorphic graphs, so the
conclusion is stronger than the requested infinitude.

A previous candidate, Low and Roberts Conjecture 6.1, was dropped when
the reader found [a similar argument](https://mathdb.com/p/376190).
The campaign did not verify that posting.

A separate AI session reviewed the statement. The archived nanoda replay
of `target_proof` passed on 2026-12-25 06:16:27 UTC with the Lean 4.33.1 export.
