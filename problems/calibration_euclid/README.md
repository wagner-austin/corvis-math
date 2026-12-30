# Unbounded primes

For every natural number n there is a prime p with n ≤ p. This checks
the setup against Mathlib’s `Nat.exists_infinite_primes`. The inequality
allows p = n.

The CI job also changes the target, adds a direct import, tries an unfinished
proof and a compiler-dependent proof, and names an unavailable second kernel.
Each change must be refused.

The independent reader matched this to Euclid’s *Elements*, IX.20.
There are no extra assumptions on n and the prime predicate is Mathlib’s.

A separate AI session reviewed the statement. The archived nanoda replay
of `target_proof` passed on 2026-12-25 06:18:46 UTC with the Lean 4.33.1 export.
