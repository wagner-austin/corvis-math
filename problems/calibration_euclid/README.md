# Unbounded primes

For every natural number n there is a prime p with n ≤ p. This checks
the setup against Mathlib’s `Nat.exists_infinite_primes`. The inequality
allows p = n.

The CI job also changes the target, adds a direct import, tries an unfinished
proof and a compiler-dependent proof, and names an unavailable second kernel.
Each change must be refused.
