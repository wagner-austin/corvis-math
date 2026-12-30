# Higman–Neumann candidate 129420890

The statement denies that every binary operation satisfying law 129420890
also satisfies the Higman–Neumann identity. The proof constructs an operation
on the natural numbers by extending partial operations. Its infinite domain
matters when comparing the claim with finite tests.

The equation identifiers refer to the [Higman–Neumann data](https://github.com/teorth/equational_theories/blob/6f6814bdea928079dafad061ee84ca65c7746791/data/Higman-Neumann.json).

The independent reader checked the parentheses of both equations and the
unrestricted quantifier over magmas. The target is the specialization,
distinct from parent 129428374. Z3 returned UNSAT on 24 auxiliary checks
during exploration. The Lean proof does not depend on those checks.

A separate AI session reviewed the statement. The archived nanoda replay
of `target_proof` passed on 2026-12-25 06:19:47 UTC with the Lean 4.33.1 export.
