# Provenance & Prior-Art Disclosure: `equational_theories:hn_67953691`

> **AI authorship and verification disclosure:** Statements, proofs, readbacks, and reviews for this campaign were made by AI models in separate sessions. Both Lean kernels (`lean` 4.33.1 and `nanoda_bin`) accepted the proof under the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. No human mathematician has reviewed them. References below to `independent-reviewer`, `independently verified`, or `FINAL MATHEMATICAL GO` denote separate AI sessions and automated dual-kernel verification, not human mathematician review.

## Target & Primary Source

- **Catalog / ID**: `equational_theories:hn_67953691` (Higman–Neumann candidate law `#67953691`, parent `#67958395`, class `finite-equivalent`).
- **Pinned Upstream Commit**: `teorth/equational_theories` at `6f6814bdea928079dafad061ee84ca65c7746791` (`2026-12-13`):
  - `data/Higman-Neumann.json`: `{"id": 67953691, "law": "x = (y ◇ y) ◇ (y ◇ ((x ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z)))", "parent": 67958395, "class": "finite-equivalent"}`
  - `data/Higman-Neumann.md`: notes that the 21 `finite-equivalent` laws characterize Ward quasigroups among finite magmas while whether they admit infinite non-Ward models remained unresolved.
  - Equational Theories Project paper (`arXiv:2512.07087v2`, Section 10 / `paper/higman.tex`): notes that no efforts had been made in the paper to find infinite countermodels for the 34 unresolved Higman–Neumann laws using the project's greedy/infinite techniques.

## Exact-Target Prior Art & Attribution

- **Terence Tao (2024-11-16 19:25, Lean Zulip archive)**: In the `458659-Equational` stream topic [`Higman-Neumann characterization of groups`](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Higman-Neumann.20characterization.20of.20groups.html), Terence Tao explicitly attempted an infinite recursive countermodel for **exact law `67953691`** using seven recursive rules and nonconstant squares (`2^a`), and explicitly left its recursive consistency unresolved / inconclusive.
- **2025 Infinite Counterexamples Thread**: In the `458659-Equational` stream topic [`Infinite counterexamples`](https://leanprover-community.github.io/archive/stream/458659-Equational/topic/Infinite.20counterexamples.html), project contributors discussed greedy partial-magma approaches to unresolved Higman–Neumann laws.
- **What This Proof Adds**: Rather than verifying Terence Tao's specific seven-rule recursive ansatz, our `Proof.lean` resolves the same target (`#67953691`) with a different one-step greedy construction on `ℕ` (disjoint `free` and `forced` triples bounded by `bound : ℕ`, starting from the closed-world two-edge seed `{0 ◇ 0 = 2, 1 ◇ 1 = 3}` and totalized via `Nat.unpair`), proving its consistency and totality. The key structural closure is `d_never_forced` (coupled with `no_forced_cube_on_d`, `no_t5`, and `no_t6`), which proves every intermediate `d`-term `(w ◇ z) ◇ (c(a0) ◇ z)` is always `free`, yielding exact 1-step classification `stepAux_isD_iff` and direct `law` preservation without multi-wave cascades.

## Bounded Prior-Art Screening & `UNKNOWN` Coverage Gaps

Prior-art screening is **bounded**, not an exhaustive novelty certificate:
- Automated offline sweep (`prior_art_receipt.json`) queried 18 endpoints; 7 returned HTTP 200 snapshots (zero resolved exact-target proofs found among inspected hits) and **11 venues returned `UNKNOWN` / unavailable coverage gaps** (`datacite:UNAVAILABLE`, `semantic_scholar:RATE_LIMITED`, `isitsolved:TRUNCATED`, `github_formal_conjectures:UNAVAILABLE`, `github_trureturing:UNAVAILABLE`, `github_principiamath:UNAVAILABLE`, `github_open_math_agents:UNAVAILABLE`, `github_openai_math:UNAVAILABLE`, `github_justin_sun_prize:UNAVAILABLE`, `github_lean4_math:UNAVAILABLE`, `ai_math_results:UNAVAILABLE` — exact 11 gaps recorded verbatim in `prior_art_receipt.json` and `state.json`).
- Independent early screening (commit `55eb176e5d85a7c82d41dc28e138640354170d37`) additionally checked `teorth/equational_theories` issues/PRs (0 exact-ID hits), `google-deepmind/formal-conjectures` issues/PRs (0 exact-ID hits), OpenAlex (0 exact-ID hits; first 10 of 88 broader works inspected), and Zulip/web archives (locating the two threads above; failed global GitHub queries recorded as `UNKNOWN`).

## Dual-Kernel & Independent Audit Receipts

- **Statement.lean SHA-256**: `536c6388d68a7f0939887d738c52e796893c04cb7cd6da8707ecb71502618474`
- **Statement Lock Closure SHA-256**: `f2b646687b2efc1301e61df6c2ce245d3032c0ec9f5cff2860ed75b6176edae8`
- **Proof.lean & Sealed Blob SHA-256**: `27d0ce773807f4fcaacf90732ba54c9d22502e58619696fd65a51b28ca1c4ba0`
- **Exported NDJSON (`14,314,337` bytes) SHA-256**: `6bc15a89f4d2a80e92421f937aae26936782a79853a39b4c5906d9df763ace62`
- **Axioms (`#print axioms`)**: `[propext, Classical.choice, Quot.sound]` only (zero `sorry`, zero `admit`, zero `native_decide`).
- **Rust `nanoda_bin` Verbatim Summary (`second_kernel_artifacts/nanoda.stdout.txt`)**: `3461` declarations checked, `0` typechecker errors, `1` pretty-printer warning (`Unable to print axioms`).
- **Independent Final Proof Audit (`independent-reviewer`)**: `FINAL MATHEMATICAL GO` published at commit `968923ec1b41539aa81c1c2389be160d2b8c86a8` (SHA-256 `a929d8a53e7fbb8840f803d4fc6438cd763af53db9a11711d0e9381049bf6233`; `hn67953691-final.md` SHA-256 `cbc8efeb36db8016dc5e220b60f8fa7ad10e00f86538a530831b63cbf83f79a5`), independently rebuilding and replaying Lean 4.33.1, all-owned `Expr` audit, standard axioms, `leanchecker`, and `nanoda_bin` with matching export SHA-256.
