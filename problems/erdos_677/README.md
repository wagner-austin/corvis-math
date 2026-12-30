# Erdős 677, equal-length intervals

[Problem](https://www.erdosproblems.com/677) · [Acta, p. 78](https://users.renyi.hu/~p_erdos/1979-23.pdf#page=8) · [Mathematics Magazine, problem 2](https://users.renyi.hu/~p_erdos/1979-22.pdf) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/677.lean)

The question concerns two disjoint blocks of consecutive positive integers
of the same positive length. The starting index can be zero. Adjacent
blocks are included. The [upstream interval definition](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean#L27)
uses the same open left endpoint and closed right endpoint.

The open problem is recorded as `Question`. The two comparator targets
are necessary conditions for a counterexample. Neither rules out equality
in general. The different-length question is separate.

## Prior work checked on 30 December 2026 UTC

The [catalog](https://github.com/teorth/erdosproblems/blob/b3337ebac10945fd38acbd00db8a40ec67a26244/data/problems.yaml)
lists this as falsifiable. The [discussion](https://www.erdosproblems.com/forum/discuss/677)
includes fixed-separation divisibility and examples with unequal lengths.
[Boente](https://zenodo.org/records/24931043) discusses the latter.
[Koch, Theorem 1](https://zenodo.org/records/25666492) reports a finiteness
result for equal prime supports and explicitly leaves the LCM question open.
The cited preprints have not been independently verified here. One Semantic
Scholar query still returned 429 on retry. No novelty claim.

Exact integer screening for lengths 1 through 24 and both starts from
0 through 10,000 found no equal LCMs at disjoint positions of equal length.
Four unequal-length examples reproduced the positive controls.

## Checked implications

Let L be the common LCM and W the LCM of the integers from
m−n−k+1 to m−n+k−1. These are exactly the cross-block differences.
For each later term y, put q = L/y. Every earlier term x divides both
yq and xq, hence also (y−x)q and Wq. Consequently L divides Wq.
Cancelling q shows that y divides W, giving L dividing W.

For the second target, any common multiple T of m+1 through m+k is
divisible by B(m,k) = k binom(m+k,k). Induct on k. For a block of
length k+1, apply the induction hypothesis to the two length-k blocks.
The identities

$$ (m+k+1) B(m,k) = (m+1) B(m+1,k) = k B(m,k+1) $$

show that k B(m,k+1) divides both (m+k+1)T and (m+1)T. Subtract
and cancel k. Applying this with T = L gives the binomial test.

On 30 December 2026 UTC the [independent reader](https://github.com/wagner-austin/corvis-math/pull/29#pullrequestreview-6557290116)
confirmed the question and both partial targets at
`651115c152c3b16041ec06f4dfc96306614516cd`. The solving session checked
unchanged statements, matching direct imports and a sandboxed
`lake comparator --json` replay with Lean 4.37.1 and nanoda.
Both kernels accepted the partial results. The
[finite search](../../attempts/677.md) was separate.
