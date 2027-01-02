# 4-connected 2-cyclic graphs have at least 7n/3 edges

**Theorem.** Every 4-connected 2-cyclic simple graph on n ≥ 9 vertices has at least 7n/3 edges.

A graph is *2-cyclic* if every set of one or two vertices either dominates the graph
or has a cycle among its neighbours outside the set. *4-connected* means here that the graph
stays connected after removing any three or fewer vertices.

[Challenge.lean](Challenge.lean) has the claim for graphs on `Fin n`, in whole numbers: `3 * edges ≥ 7 * n`.
Three definitions of [Statement.lean](Statement.lean) belong to it: `boundary`, `FourConnected` and `TwoCyclic`.
The others in that file only serve the proof.

## The question

This is Conjecture 5 of F. Botler, Y. S. Couto, C. G. Fernandes, E. F. de Figueiredo, R. Gómez,
V. F. dos Santos and C. M. Sato, *Extremal Problems on Forest Cuts and Acyclic Neighborhoods in Sparse Graphs*,
[arXiv:2411.17885v2, page 3](https://arxiv.org/pdf/2411.17885v2#page=3).

- Their Theorem 3(c) gives at least 2n edges, for 3-connected 2-cyclic graphs and n ≥ 6.
- The bound cannot be raised. Replacing every vertex of a 4-connected 4-regular graph by an octahedron
  gives infinitely many such graphs with exactly 7n/3 edges (Remark 4(d)).
- Graphs with 7 vertices and 16 edges, and with 8 vertices and 18 edges, show that n ≥ 9 is needed (Figure 2).
  These examples are theirs.

## Related bounds, different statements

With 3-connected in place of 4-connected the bound is [9n/4 for n ≥ 10](../nine_quarters/README.md).

The following are about graphs without a *forest cut*, a set of vertices that induces a forest and whose
removal disconnects the graph.

- Theorem 3(a) of the same paper: a connected graph without a forest cut has at least 9n/4 − 15/4 edges.
- I. I. Bogdanov, E. Neustroeva, G. Sokolov, A. Volostnov, N. Russkin and V. Voronov,
  *On forest and bipartite cuts in sparse graphs*, [arXiv:2505.16179](https://arxiv.org/abs/2505.16179):
  a connected graph with fewer than (19n − 28)/8 edges has a forest cut.
- [`forestCut_large`](https://github.com/grenadeComing/formal-conjectures-proofs/blob/d0e1279f131b347954ec83166be8147f1d17f272/Palomar/ForestCuts29Twelfths/Challenge.lean)
  by Ke Zhang (GitHub: grenadeComing): on n ≥ 11 vertices fewer than 29n/12 edges force a forest cut of some size.

Here only sets of one or two vertices are restricted, so larger forest cuts may exist.
The octahedron graphs have fewer than 29n/12 edges.

## The argument

Give a vertex of degree d the charge 120(3d − 14). With m edges the charges add up to 120(6m − 14n).
It is enough to move charge between vertices until none is negative.
Only degree 4 starts negative. Such a vertex lacks 240, a vertex of degree 5 has 120 to spare, one of degree 6 has 480.

1. **Octahedra.** Some vertices of degree 4 and 5 form octahedra with two vertices of degree 4.
   The other four have exactly the 480 that these two need.
2. **Large vertices.** A vertex of degree at least 6 pays its neighbours of degree 4 and supports those of degree 5.
   The amounts depend on its degree and on what lies beside it.
3. **Degree 5.** At such a vertex at most four neighbours have degree 4, and the edges among these share no end.
   This decides how its charge is divided among them, often unequally.
4. **Degree 4.** At most two neighbours have degree 4 again. The cases two, one and none are treated in turn.
   The cycle among the neighbours limits how many small payments can come together.

| Part | In [Solution.lean](Solution.lean) |
|---|---|
| From connectivity and cycles to local rules | `Hyp.expand`, `Hyp.ring` |
| The octahedra | `oct_special`, `oct_square`, `Hyp.poolIn` |
| What is paid | `largeRate`, `grant`, `fee`, `transfer` |
| No vertex of degree 5 or more pays too much | `five_budget`, `large_budget` |
| Every vertex of degree 4 receives 240 | `middle_covered`, `endpoints`, `isolated_income`, `Hyp.lowIn` |
| Conclusion | `conjecture_five` |

## What it rests on

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
Two kernels, Lean's own and nanoda, must accept it. No case was settled by a computer search.

## Check it

On Linux with Git, Elan and bubblewrap, from the root of the repository:

```
export PATH="$(lean --print-prefix)/bin:$PATH"
lake exe cache get
lake build problems.seven_thirds.Challenge
lake comparator --config=problems/seven_thirds/comparator.json --json
```

With four cores of a desktop processor this took two minutes and 3.2 GB of memory. Mathlib fills about 8 GB of disk.

## Search for earlier answers

On 30 December 2026 and 1 January 2027 arXiv, OpenAlex, Semantic Scholar, Crossref and GitHub were searched,
with the works known to cite the source. No proof or counterexample was found. The search has gaps.
Google Scholar and theses were not searched, and long result lists were read by title only.
No priority is claimed. The proof has not been refereed.
