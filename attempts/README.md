# Screening and past attempts

Treat the [ranking](../receipts/screening/erdos.tsv) as suggestions. Verify current status.

## Screened out

One line per problem with the reason to skip or revisit.

- [488](https://www.erdosproblems.com/488), density of multiples of a finite set: skip, the answer is no. We checked [Bloom’s exposition](https://www.erdosproblems.com/488) of the counterexample by hand and put in a number. Let A be the integers in (2^(10k), 2^(10k+10)] with no prime factor above 2^10. Up to max A the only multiples of A are its own members. For some k, counting multiples up to 2^(10k+1)·∏p then gives a density ratio of at least (2^10/40)·∏(1 − 1/p) ≈ 2.06, over the 172 primes p < 2^10. PARI confirms in exact fractions that this exceeds 2. Larger exponents than 10 make the ratio as large as you like, so no other constant rescues the question. Direct counts mislead: with primes up to 97 and A inside (20000, 2020000) the ratio is only 1.20. A [Lean proof](https://gist.github.com/declangessel/d8e15e5ff1b6c7e99e3d86d7c66f1d08/034be67a5c958e55505bb357f9e4ef3015788465#file-erdos488-lean) by Gessel, made with AI, uses primes up to 256. Its statement matches Formal Conjectures and a text search found no `sorry` or added axiom, but it was not built here. On 1 January 2027 Formal Conjectures still marked 488 open, with the [correction](https://github.com/google-deepmind/formal-conjectures/pull/5297) unmerged. Revisit only if an error is found in the argument.
- [551](https://www.erdosproblems.com/551), R(C_k, K_n) for k ≥ n: skip. A [preprint](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Cycle-clique-Ramsey-numbers-September-25-2026/Cycle-clique-Ramsey-numbers-September-25-2026.pdf) claims the full range and has a [Lean proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Combinatorics/Ramsey/CycleClique/MainTheorem.lean) of it. Its statement matches and a text search found no `sorry` or added axiom, but nothing was built or replayed here. Revisit only if a replay fails.
- [743](https://www.erdosproblems.com/743), [tree packing](https://users.renyi.hu/~gyarfas/Cikkek/10_GyarfasLehel_PackingTreesOfDifferentOrderIntoKn.pdf#page=1). We tested whether unused degrees determine if a packing can be finished. In K₆, fix tree edges 12, 13, 14, 25, 36. Path 3–5–4–6–2 leaves two triangles, so no four-vertex path fits. Path 2–4–6–5–3 lets us finish with 1–5–4–3, 3–2–6 and 6–1. Both leave degree two everywhere after the first path. This rules out the shortcut for a single tree sequence. Revisit if a cheaper test can safely replace [Kapoor’s comparison of unused graphs up to isomorphism](https://github.com/RajveerKapoor/erdos-work/blob/377027d9a3d55a881fecd6618f200d180d4a08ca/743/RESULT.md#method). The [claimed general proof was withdrawn](https://arxiv.org/abs/2410.13840v3).

## Initial ranking

| Erdős problem numbers in order | Why reachable | State at screening |
|---|---|---|
| [647](https://www.erdosproblems.com/647), 677, 850 | Check a divisor bound, equal interval LCMs or three equal prime supports. Each needs one pair or integer. | Check published search bounds first |
| 23, 128, 167, 64, 151, 583, 149 | Finite graphs give cut, packing, path or colouring certificates. | Keep connectivity for 583 |
| 19, 475, 556, 580 | Isolate the remaining finite ranges in colouring, sequencing, Ramsey and embedding problems. | Check effective cutoffs |
| 628, 743, 835, 723 | Encode disjoint subgraphs, tree packings, Johnson colourings or incidence systems. | Large search spaces |
| 107, 1082 | Test point configurations with exact orientations and distances. | Need general position |
| 137, 672, 307, 7 | A single product, pair of prime sets or covering system suffices. | Check arithmetic exclusions |
| 287, 375, 458, 699, 242, 779, 1160 | One violation would settle each. | Substantial existing searches or costly verification |
| 506, 848, 993, 617, 364, 366, 114, 982, 1020 | Finite cases or counterexamples in principle. | Check source ambiguities and resolution claims first. Formal Conjectures marks 848 solved. |
| [600](https://www.erdosproblems.com/600) (i), 112, 614, 273, 686, 1056, 203, 188, 567 (iii) | Adjacent orders, short certificates or requested special cases | 600 screened before the finite list was identified |
| Remaining [Erdős entries](../receipts/screening/erdos.tsv), then [Formal Conjectures](../receipts/screening/formal-conjectures.tsv) | Follow finite, bound and special-case flags. Skip duplicates. | Automated screening only |

## Coverage

The [catalog snapshot](https://github.com/teorth/erdosproblems/blob/b3337ebac10945fd38acbd00db8a40ec67a26244/data/problems.yaml)
and [site](https://www.erdosproblems.com/tags) gave question text for all 530 candidates on 30 December 2026 UTC.
The first 42 comprise 26 falsifiable, nine verifiable and seven decidable entries.
The rest comprise 476 open entries and 12 with one-sided independence results.
The combined status excludes entries with recorded formal solutions, including 92 labelled open (Lean).

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/ba190105510be0f8ea0f163fc16bb97bf9b67be1/FormalConjectures)
had 2,734 declarations tagged `category research open`. The table keeps 2,675 after dropping
59 declarations in Erdős files with recorded formal solutions. Append `.lean` to the file column.
The line locates the attribute. A file can contain several questions.
The next leads are Green 14 (explicit colouring), steady square-free words
(list obstruction), word-representable graphs (multiplicity lower bound)
and Costas arrays of order 32 (one permutation). Each still needs a source check.

## Reading the scores

Priority below 99 records the selections above. For the rest, sort by descending
score, then source order by number or file and line. Scores are lexical triage.
A flag can miss a construction or mark an infeasible bound.

- Add four for finite-object vocabulary such as graphs, colourings, integers
  or finite sets without growth markers. Subtract one for growth markers
  such as limits, density, little-o or infinite quantifiers.
- Add two each for bound language or inequalities and for special-case wording
  or variant names. Use site questions in the first table and declaration
  names, docstrings and types in the second.
- For Erdős add one for a matching numbered file. Subtract two for a
  forum proof claim and two for a recent developments section. The open declaration count is informational.
- In the second table subtract twelve for Graffiti conjectures. These
  computer-generated statements are outside the target selection.

Retired parity helper lemmas (`even_mul_succ`, `odd_sq_mod_four`) remain in Git history at [`f2cf3ee`](https://github.com/wagner-austin/corvis-math/blob/f2cf3ee/lemmas/CheckedLemmas.lean).
