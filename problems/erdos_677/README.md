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
