# Erdős 64, cycles of power-of-two length

[Problem and discussion](https://www.erdosproblems.com/forum/discuss/64) · [UCSD collection](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/PowerOfTwoCycles.html) · [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures/ErdosProblems/64.lean)

`Question` asks for a simple cycle of length 2ᵏ with k ≥ 2 in any
nonempty finite simple graph where each vertex has at least three
neighbours. The list of vertices omits the repeated final vertex.

## Cubic Cayley graphs

[Casafranca, section 6.2, question 1](https://github.com/AndyRCC/erdos-gyarfas-cayley/blob/ba7e881cdd4ad7e8df84ffcad202aaddef30dd9a/proofs/03_derived_length_3.md#62-remarks-and-open-problems)
asks for the sharp upper bound for type III, giving 64 and 128 as
candidates. `Upper64` asks whether 64 always suffices, including for
infinite groups. This concerns the upper bound alone. The group has
trivial third derived subgroup. The three distinct nonidentity
involutions give edges from g to gs for each generator s. Connectivity
is unnecessary because one can restrict to the subgroup they generate.

`HasCycle` records a word of the given length with product one.
The vertices immediately before the steps, starting at the identity,
must be distinct. Left translations preserve edges.

`LargeGirth` is a partial target. Assume no nonempty reduced word of
length at most twelve has value in the second derived subgroup.
Equivalently the three generators remain distinct nonidentity
involutions modulo that subgroup and the resulting graph has girth
greater than twelve. The target is a simple cycle of length 16, 32
or 64 in the original graph.

## Other sources checked on 30 December 2026 UTC

[Burkhart](https://arxiv.org/abs/2611.05060) studies odd order and
nilpotent groups. [Ma](https://arxiv.org/abs/2612.42014) considers
sufficiently large girth of the original graph. [Devine](https://zenodo.org/records/25637305)
reports a check through order 71, [Gillespie](https://zenodo.org/records/25592118)
studies small radius and [MathLab](https://zenodo.org/records/25118064)
studies Petersen covers. The [tracker claims](https://www.erdosproblems.com/forum/thread/64/proof-claims)
include a proposed general proof. These reports were not independently
verified. The bibliography search was incomplete, including rate limits
at Semantic Scholar. No novelty claim.

## Proof guide

Write H for the quotient by the second derived subgroup. The words
`bcacababcacaba` and `bcacabcbcacabc` close in H. Up to cyclic shifts
and relabelling, each is a commutator of two commutators with a pair
of equal consecutive letters cancelled. If both words close in the
original group, remove their common six-letter beginning and follow
one remaining path and the reverse of the other. This gives the
16-cycle `abcacabacbacacbc`.

Otherwise relabel to make the first word U have nonidentity product.
The paths A = cUc and B = bVb use V = `cababcacababca`, a cyclic shift
of U. In H these trace two 14-cycles with a two-edge path between them,
starting at its midpoint. The check `checkedChart` separates all 29
vertices. For each pair, cancel adjacent equal letters in the word
between them and remove matching ends. If the result is still too
long, rotate and replace seven letters by their reverse using a
14-letter square relation. This gives a nonempty reduced word of length
at most twelve, which cannot close in H.

Back in the original group, A and B have commuting nonidentity products
u and v. If u = v or uv = 1, follow A and the appropriate orientation
of B for 32 steps. Otherwise follow A, B and their inverses in that
order for 64 steps. Each visited vertex is specified by one of the
29 quotient positions and a shift among 1, u, v, uv. The proof checks
that no pair of coordinates repeats and that different coordinates
give different group elements.

The [independent reader](https://github.com/wagner-austin/corvis-math/pull/35#pullrequestreview-6557968338)
confirmed the statements at `fc613a53d6d9e3ed64c60b9af9ab5f61dbfe1c10`.
Only `LargeGirth` is proved here. On 30 December 2026 UTC, sandboxed
`lake comparator --json` accepted it with Lean 4.37.1 and nanoda.
The [finite checks](../../attempts/64.md) are separate.
