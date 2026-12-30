# Balanced trinomials in a circulant permanent

The target negates the assertion that for each order at least three, some
trinomial with balanced positive exponents achieves a maximum coefficient.
At order eight the proof bounds all balanced coefficients by 16 and exhibits
a trinomial with exponents 2, 4, 2 and coefficient 20. This comparison
suffices without determining the maximum.

See Brualdi and Schroeder, *Circulant matrices and mathematical juggling*,
Remark 4.10.

The independent reader checked the displacement convention in
[equation (3.4)](https://doi.org/10.26493/2590-9770.1235.c68). Each permutation
contributes once. Balance means that positive exponents differ by at most
one. The example leaves the restriction to multiples of three undecided.

An earlier candidate, Conjecture 4 in arXiv:2508.17569v1, was dropped after
the reader found [an existing solution](https://github.com/google-deepmind/formal-conjectures/pull/8302).

A separate AI session reviewed the statement. The archived nanoda replay
of `target_proof` passed on 2026-12-25 06:18:20 UTC with the Lean 4.33.1 export.
