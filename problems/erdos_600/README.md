# Erdős 600, first question

[Tracker](https://www.erdosproblems.com/600) · [1987 paper, question 11, pp. 226–227](https://users.renyi.hu/~p_erdos/1987-28.pdf) · [Formal Conjectures, part i](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/600.lean#L52)

Use the tracker's “at least” edge convention. The original paper uses
G(n,e(n,r)) without spelling this out. A literal exact-count reading would
admit vacuous thresholds such as one edge. The tracker asks about fixed
r ≥ 2. The ratio question is separate.

`FirstQuestion` records the open target. Only the two partial statements in
`Challenge.lean` are submitted for comparison. One concerns successive orders,
and the second assumes two growth bounds and asks for arbitrarily large gaps
at arbitrarily large orders. Neither asserts the full limit.

## Source check on 30 December 2026 UTC

Read the paper and checked the scan across the page break. The
[discussion](https://www.erdosproblems.com/forum/discuss/600) contains a local
edge-addition test and a blow-up argument. The [working report](https://www.erdosproblemaday.com/report/600)
also discusses finite orders. The [data](https://github.com/teorth/erdosproblems/blob/b3337ebac10945fd38acbd00db8a40ec67a26244/data/problems.yaml)
list 600 as open. The formal proof link in Formal Conjectures concerns the
subquadratic upper bound.

The literature search included [Fox and Loh](https://arxiv.org/abs/1106.0290),
[Potechin](https://arxiv.org/abs/1412.1838) and a [triangle removal argument](https://doi.org/10.5281/zenodo.25699472).
These address density bounds. No resolution of the successive-threshold
limit was located. Coverage is incomplete. Semantic Scholar returned 429
and a second zbMATH query failed after retry. No novelty claim.

Screened all simple graphs through order nine with nauty, including empty,
complete, bipartite, cyclic and disconnected examples. The order-nine
maximum edge counts for r = 2, 3 were 18 and 21. Finite checks cannot
establish either asymptotic claim.

## Partial results

The [independent readback](https://github.com/wagner-austin/corvis-math/pull/27#pullrequestreview-6557155258)
on 30 December 2026 UTC confirmed the full statement and the two weaker
targets at `214e33056a9283026d90c546de7166cb4d506770`. The statement is
unchanged. The comparator needs public names, so the challenge now exports
the same declarations and their statement import.

Write F(n,r) for the maximum admissible edge count. Duplicating a vertex
of maximum degree adds at least the average degree to the edge count.
Each edge gains at most one common neighbour. Hence

$$ (n+2)F(n,r) \le nF(n+1,r+1). $$

Suppose the gap at fixed r stays below k from some order onward.
Choose a later positive a with F(a,r) > ka. With D = a(a+1), induction
gives D F(m,r) ≥ m(m+1) + Dkm for every m ≥ a, contradicting arbitrarily
late orders with D F(m,r) < m². The two growth hypotheses are assumptions
in this proof. The argument leaves open whether small gaps recur.

The solving session ran `lake build` and sandboxed `lake comparator --json`
with Lean 4.37.1 and nanoda on 30 December 2026 UTC. Both kernels accepted
the two partial targets. See the [attempt note](../../attempts/600.md).

