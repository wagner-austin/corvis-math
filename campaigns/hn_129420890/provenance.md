# Provenance and Verification Disclosure: HN 129420890

> **AI authorship and verification disclosure:** Statements, proofs, readbacks, and reviews for this campaign were made by AI models in separate sessions. Both Lean kernels (`lean` 4.33.1 and `nanoda_bin`) accepted the proof under the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. No human mathematician has reviewed them. References below to `independent-reviewer`, `independently verified`, or `mathematical GO` denote separate AI sessions and automated dual-kernel verification, not human mathematician review.

## Target and Primary Source

- **Catalog entry:** `teorth/equational_theories` commit `6f6814bdea928079dafad061ee84ca65c7746791`, `data/Higman-Neumann.json` (`id = 129420890`, `parent = 129428374`, `class = finite-equivalent`), `data/Higman-Neumann.md`, and `paper/higman.tex` (Section "Higman--Neumann laws").
- **Candidate equation (`Eq129420890`):**
  `x = (((y ◇ y) ◇ (((y ◇ y) ◇ y) ◇ x)) ◇ z) ◇ (y ◇ z)`
- **Higman--Neumann Ward-quasigroup law (`EqHN`, Equation `#42323216`):**
  `x = y ◇ ((((y ◇ y) ◇ x) ◇ z) ◇ (((y ◇ y) ◇ y) ◇ z))`
- **Specialization distinction:** The five-variable parent law `#129428374` is `HN-equivalent`; this campaign resolves only its three-variable `finite-equivalent` specialization `#129420890` by constructing an infinite countermodel on `Nat` that satisfies `Eq129420890` and fails `EqHN` at `(0, 0, 0)`.

## Method Attribution and Bounded Prior-Art Scope

- **Exact-law prior discussion:** In the Lean Zulip Equational Theories stream (`Higman-Neumann characterization of groups`), Jose Brox (2025-03-12) reported extra-law heuristic searches and expressly listed `#129420890` among the undecided candidates; subsequent October 2025 lists and pinned `data/Higman-Neumann.json` (`6f6814bdea928079dafad061ee84ca65c7746791`) continue to classify `#129420890` as `finite-equivalent` (infinite non-Ward models unresolved).
- **Method history:** The greedy partial-magma extension method on `Nat` follows the infinite-counterexample methodology developed in the Equational Theories Project (`Infinite counterexamples` Zulip stream), including Terence Tao's November 2024 inconclusive recursive construction for the distinct `finite-equivalent` law `#67953691`. Here the shell-order enumeration (`enumPair` / `pairIdx` in non-decreasing `max a b` order) prevents retroactive forcing by guaranteeing that every already-defined pair `(a, b)` satisfies `max a b ≤ max a0 b0` when `(a0, b0)` is processed.
- **Bounded novelty and `UNKNOWN` venue gaps:** Automated host harvesting (`scripts/host_sweep.py`, 18 configured venues) returned 9 HTTP 200 snapshots and 9 `UNKNOWN` / non-200 coverage gaps (`prior_art_gaps = 9` in `prior_art_receipt.json`, including unauthenticated GitHub code-search / rate-limited endpoints and non-200 third-party search endpoints). Manual targeted searches across `teorth/equational_theories` issues/PRs, `google-deepmind/formal-conjectures` issues/PRs, OpenAlex, arXiv, and 2,000 Palomar v1 entries located no completed resolution of `#129420890`. Novelty claims remain strictly bounded to the checked sources.

## Dual-Kernel and Independent Audit Receipts

- **Sealed campaign commit:** `2921beaf5eb04799a78c2509a7d79a900d4aee32`
- **Independent screening (`independent-reviewer`):** `fa5866317839b75b83fc62d2e3b202070ae4fa07` 
- **Independent hash-bound readback (`independent-reviewer`):** `ed88d6558256cfeb80d80acde636033d40e2ccd5` (SHA-256 `8c84a81d800b37b706668503b0a0303b3faba6d71b7c50fb6c07550fbe1d4a9e`)
- **Independent final approval (`independent-reviewer`):** `10d6e98bcd9ec7d9010a015a346c59ca6c591f84` (SHA-256 `15d45e13505ac50f75d117030deb27a6970307d3b009f5915a65f34482602a5a`; SHA-256 `49408873179cf973902b1f6be92ac8daa9adf1c3683f0ea87fe7328ed9e110d0`)
- **Pinned artifact digests:**
  - `Statement.lean` (zero imports): `8ff54e80355523ae29e1405a8658fe8de389423a19862a5cf5aa31dfeb6f9aaf`
  - `lock_closure_sha256`: `e3ecd69eae5a9a824a38aad30eda3204bfc36754be9aa97db61911babc04937f`
  - `Proof.lean` (585 lines, zero imports beyond `Statement`): `ebeb59e316f5ac41b8990d3a73af349931a51615311ba982040db42cfbd3e69c`
  - `second_kernel_artifacts/_TargetExport.ndjson` (9,947,059 bytes): `732af4099568aafaddc68c781a03b100056eb0b6bbc16d30e8b122a6da1db673`
  - `core_tree_sha256` (unchanged across all stages): `2f24afef9b98d77d6e67de09abcbb5c41dfd148cc048cf5b654ef178478c3140`
- **Axioms:** Lean 4.33.1 `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `unsafe`, zero `native_decide`, zero solver trust). The supplementary 24-obligation Z3 5.5.0 script (`z3_verify_obligations.py`, `24/24 UNSAT` in `z3_obligations_receipt.txt`) is exploratory only and is not trusted by the Lean proof.
- **Verbatim `nanoda_bin` stdout (including non-fatal pretty-printer disclosure):**
  ```text
  Checked 1905 declarations with no typechecker errors, 1 pretty printer errors: [
      "Unable to print axioms",
  ]
  ```
  The single `nanoda_bin` pretty-printer message `"Unable to print axioms"` is a display-only pretty-printer error, not a typechecker error (0 typechecker errors across all 1,905 exported declarations; axioms were separately checked directly by Lean 4.33.1 and `leanchecker`).
