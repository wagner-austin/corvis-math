# 3-connected 2-cyclic graphs have at least 9n/4 edges

**Theorem.** Every 3-connected 2-cyclic simple graph on n ≥ 10 vertices has at least 9n/4 edges.

A graph is *2-cyclic* if every set of one or two vertices either dominates the graph
or has a cycle among its neighbours outside the set.
[Statement.lean](Statement.lean) has the definitions, [Challenge.lean](Challenge.lean) the claim
for graphs on `Fin n`, in whole numbers: `9 * n ≤ 4 * edges`. "3-connected" means there that the graph
stays connected after removing any two or fewer vertices.

## The question

F. Botler, Y. S. Couto, C. G. Fernandes, E. F. de Figueiredo, R. Gómez, V. F. dos Santos and C. M. Sato,
*Extremal Problems on Forest Cuts and Acyclic Neighborhoods in Sparse Graphs*,
[arXiv:2411.17885v2](https://arxiv.org/pdf/2411.17885v2).

- Theorem 3(c) proves at least 2n edges for n ≥ 6.
- [Page 5](https://arxiv.org/pdf/2411.17885v2#page=5) says of 9n/4 for n ≥ 10:
  "As far as we know, it may hold". The authors do not call it a conjecture.
- The bound cannot be raised. Replacing every vertex of a 3-connected cubic graph by an octahedron
  gives infinitely many such graphs with exactly 9n/4 edges (Remark 4(c)). A graph with 9 vertices and 20 edges
  shows that n ≥ 10 cannot become n ≥ 9. Both are theirs.

## Related bounds, different statements

These are about graphs without a *forest cut*, a set of vertices that induces a forest and whose
removal disconnects the graph.

- Theorem 3(a) of the same paper: a connected graph without a forest cut has at least 9n/4 − 15/4 edges.
- I. I. Bogdanov, E. Neustroeva, G. Sokolov, A. Volostnov, N. Russkin and V. Voronov,
  *On forest and bipartite cuts in sparse graphs*, [arXiv:2505.16179](https://arxiv.org/abs/2505.16179):
  a connected graph with fewer than (19n − 28)/8 edges has a forest cut.
- [`forestCut_large`](https://github.com/grenadeComing/formal-conjectures-proofs/blob/d0e1279f131b347954ec83166be8147f1d17f272/Palomar/ForestCuts29Twelfths/Challenge.lean)
  by Ke Zhang (GitHub: grenadeComing): on n ≥ 11 vertices fewer than 29n/12 edges force a forest cut of some size.

Here only sets of one or two vertices are restricted, so larger forest cuts may exist. The octahedron
graphs have fewer than 29n/12 edges. Neither statement contains the other.

## The argument

Give a vertex of degree d the charge 2d − 9. With m edges the charges add up to 4m − 9n.
It is enough to move charge between vertices until none is negative.
Only degrees 3 and 4 start negative. They lack 3 and 1. [Rule.lean](Rule.lean) moves the charge.

1. **Closed groups.** Three vertices of degree 4 whose other neighbours are exactly three vertices of
   degree 5 balance to zero. In a similar group with two vertices of degree 5 and a larger one, these three pay.
2. **Degree 3.** Each neighbour of degree at least 6 gives 1, each of degree 5 gives 1 or 1/2.
   The largest give what is missing. A neighbour of degree 4 is paid at the same time.
3. **Degree 4.** Larger neighbours give up to 1/2 (degree 6), 2/3 (7), 5/6 (8) or 1 (9 and more),
   neighbours of degree 5 that can pay share the rest. In two cases one neighbour pays all.
   If a vertex of degree 5 is asked for more than it has, its largest neighbours help.

A vertex could be overdrawn only if one of certain small patterns surrounded it.
There are 561 patterns. Each fixes a few vertices, their degrees and some edges, and allows anything outside.
Each is impossible for every n ≥ 10, not only in small graphs.

| Part | Files |
|---|---|
| Patterns | [cases](cases): per pattern the graph argument (`.lean`), the formula (`.cnf`) and its refutation (`.lrat`) |
| From graphs to formulas | [Base](Base.lean), [Transfer](Transfer.lean) |
| The rule, and that it keeps the sum | [Rule](Rule.lean), [Conservation](Conservation.lean) |
| Which neighbours of a vertex of degree 4 cannot pay | [Covered](Covered.lean) |
| No vertex ends negative | [Small](Small.lean) (degrees 3 and 4), [Halves](Halves.lean) (5), [Six](Six.lean), [Seven](Seven.lean), [Eight](Eight.lean), [Big](Big.lean) (9 and more) |
| Conclusion | [Solution](Solution.lean) |

## What it rests on

Lean derives every formula from the graph definitions and checks every refutation step,
so the solver that found the refutations (CaDiCaL) need not be trusted.
The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
Two kernels, Lean's own and nanoda, must accept it.

## Check it

On Linux with Git, Elan and bubblewrap, from the root of the repository:

```
export PATH="$(lean --print-prefix)/bin:$PATH"
lake exe cache get
export LEAN_NUM_THREADS=2
lake build problems.nine_quarters.Challenge
lake comparator --config=problems/nine_quarters/comparator.json --json
```

With four cores of a desktop processor and 15 GB of memory this took one hour. It fills 13 GB of disk, Mathlib included.
Single cases need up to 9 GB of memory. The second variable keeps Lean from checking too many at once.

## Search for earlier answers

On 1 January 2027 arXiv, OpenAlex, Semantic Scholar, zbMATH, Crossref and GitHub were searched,
with the works known to cite the source. No earlier answer was found. The search has gaps.
MathDB, dblp and the official EUROCOMB'25 volume could not be opened, Google Scholar was not searched,
theses were not searched directly, and broad word searches gave too many hits to read.
No priority is claimed. The proof has not been refereed.
