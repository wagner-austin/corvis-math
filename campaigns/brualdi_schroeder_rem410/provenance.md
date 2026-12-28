# Provenance and Verification Disclosure: Brualdi-Schroeder Remark 4.10

> **AI authorship and verification disclosure:** Statements, proofs, readbacks, and reviews for this campaign were made by AI models in separate sessions. Both Lean kernels (`lean` 4.33.1 and `nanoda_bin`) accepted the proof under the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`. No human mathematician has reviewed them. References below to `independent-reviewer`, `independently verified`, or `mathematical GO` denote separate AI sessions and automated dual-kernel verification, not human mathematician review.

## Target, Primary Source, and Exact Theorem Scope

- **Primary source:** Richard A. Brualdi and Michael W. Schroeder, *Circulant matrices and mathematical juggling*, *The Art of Discrete and Applied Mathematics* (ADAM), Vol. 1 (2018), #P2.01, pp. 1–17, DOI `10.26493/2590-9770.1235.c68`, publisher OA PDF `https://adam-journal.eu/index.php/ADAM/article/download/1235/1021` (SHA-256 `db8fba62dce36533dc9ba99d0e9edc084eb80f8c1889bbc467fb84a070ca3a89`), eq. (3.4) & Theorem 3.2 (p. 7) and Remark 4.10 (p. 15).
- **Conjecture refuted (Remark 4.10, p. 15):** Among all trinomials (monomials with exactly three distinct variables with positive exponents) occurring in $\operatorname{per}(C(x_0, x_1, \dots, x_{n-1}))$, does the maximum coefficient always occur when the exponents are as equal as possible (pairwise differences at most $1$)?
- **Formal refutation (`BrualdiSchroederRemark4_10.TargetProp`):** Disproved unconditionally at $n = 8$. Every occurring trinomial in $\operatorname{per}(C(x_0, \dots, x_7))$ with balanced positive exponents (the permutations of $(3, 3, 2)$ across all $\binom{8}{3} = 56$ three-element supports) has coefficient at most $16$, whereas the unbalanced trinomial $x_0^2 x_1^4 x_2^2$ has coefficient $20 > 16$.
- **Explicit theorem scope boundary:** This Lean theorem refutes the general balanced-exponent maximum assertion in Remark 4.10 at $n = 8$. It does **not** resolve the narrower subclaim restricted to orders divisible by $3$ ($n = 3k$, equal exponents $(k, k, k)$), nor does it formalize Conjecture 4.3(a,b) from the same paper (separate exploratory computations for Conjecture 4.3(a,b) and $n = 11$ are outside this theorem and carry no additional solve credit).

## Bounded Prior-Art Scope and Explicit Record Dispositions

- **Automated host sweep (`prior_art_receipt.json`, 18 configured venues):** Returned **12 coverage gaps** (preserved as explicit `UNKNOWN` / non-200 records) and **6 `UNCLASSIFIED` hits**:
  - **12 automated coverage gaps:** `openalex` (HTTP 429 rate limited), `semantic_scholar` (HTTP 429 rate limited), `hexagon` (HTTP 400 unavailable), `erdosproblems` (HTTP 404 — non-Erdos target), `ai_math_results` (HTTP 0 unavailable), and 7 unauthenticated GitHub code-search endpoints (`github_formal_conjectures`, `github_trureturing`, `github_principiamath`, `github_open_math_agents`, `github_openai_math`, `github_justin_sun_prize`, `github_lean4_math`, all HTTP 401 without token).
  - **6 automated `UNCLASSIFIED` hits (explicit dispositions):**
    1. `arxiv:0512146v3` (*Distribution of Eigenvalues of Real Symmetric Palindromic Toeplitz Matrices and Circulant Matrices*) — **unrelated** (eigenvalue distributions of Toeplitz/circulant matrices, not permanents or Remark 4.10).
    2. `arxiv:1008.4812v5` (*The Limiting Spectral Measure for Ensembles of Symmetric Block Circulant Matrices*) — **unrelated** (random matrix spectral measures, not permanents).
    3. `arxiv:1308.1057v3` (*Universality of local eigenvalue statistics in random matrices with external source*) — **unrelated** (random matrix eigenvalues).
    4. `arxiv:1404.1905v1` (*Developing a 21st Century Global Library for Mathematics Research*) — **unrelated** (digital math library infrastructure).
    5. `arxiv:2403.03513v3` (*Spectrum of random centrosymmetric matrices; CLT and Circular law*) — **unrelated** (random matrix spectra).
    6. `conjectures_io` (`cad26902a1a7f0c1`, query snapshot `https://conjectures.io/results?q=Circulant+matrices+and+mathematical+juggling+Brualdi+Schroeder`) — **no matching Brualdi-Schroeder Remark 4.10 entry observed** (HTTP 200 search page snapshot).
- **Separate manual and independent authenticated screening (distinct from automated 401 failures):** Authenticated GitHub CLI searches and independent verifier screening (`01b4fea`, `500f949`, `4761b85`) checked `google-deepmind/formal-conjectures` (all-state PRs and issues), `derekblair/math-proofs` (all-state PRs), global GitHub code search for title/DOI/authors, Zenodo, Crossref/OpenAlex citation records, and web searches for title, authors, Remark 4.10, and trinomial circulant permanent counterexamples; no prior resolution was located in checked sources. Unavailable venues remain `UNKNOWN`, and novelty remains strictly bounded to checked sources rather than exhaustive novelty certification.
- **Excluded earlier candidate retained in project record:** An earlier candidate (`arXiv:2508.17569v1` Conjecture 4) received an independent novelty veto from `independent-reviewer` (`35f83ff`) after repository-scoped all-state PR search identified prior resolution in `google-deepmind/formal-conjectures` PR #8302 and `derekblair/math-proofs` PR #58 (Nov 2026); it was dropped before statement locking and is documented in the companion wiki research log.

## Dual-Kernel and Independent Audit Receipts

- **Independent screening (`independent-reviewer`):** `01b4fea7c4f502cdd36cd0ac68e65bfb1993f29d` (plus independent C++20 full $8! = 40{,}320$-permutation crosscheck confirming max balanced $= 16$ and $(2,4,2) = 20$, not trusted by the Lean proof)
- **Independent hash-bound semantic readback (`independent-reviewer`):** `500f94979f610ef77dd6626c4553d0bc8667237c` (SHA-256 `5f1eace21418740dd878af4ca8061ffd3134703814356419856366f9f9742374`)
- **Sealed dual-kernel campaign commit:** `5c2c4377e921be0b90414afaf43451d4bf6c0884` (`core_tree_sha256 = e86e31521b42e6e0076ef2264509df9564b29000155b93521a026e8fb471fef7`, zero core engine edits)
- **Independent final mathematical GO (`independent-reviewer`):** `4761b8517830342152c1460bbb5f078f91ef9072` (SHA-256 `649e53a88143a96a0059fdc6cee3b818952193e77dfb6e12dfa75e0fd7694b5e`; SHA-256 `3e2bf32ccacd50662bab8f7c3a331508c61c493203e6e59cc0a9e2dbd13f16f0`; independent replay completed in `32.655s` locally with `core_tree_sha256 = 8a89a9f51079919e56475cdf337b8100587072861ed5f8c588163b8e802c1c71` at terminal transition `rev=4`, zero core engine edits in campaign commits)
- **Pinned artifact digests:**
  - `Statement.lean` (59 lines, zero imports): `82e8ff47aa959ec3ec9aa4e0882e740047143cdaac2754747d08f331fcac0050`
  - `spec.json`: `1e4b5a55d08a865b6a071a4ec8d8272369dab74e1cb6c87a8a913ce488ec6683`
  - `lock.json`: `23ab95d379a7f18d80cf5a8aed3ecfb162abc62ce421e847bc486da60a6e6d14`
  - `lock_closure_sha256`: `4cb851c8f99e93c298532821fe02e2429c61a90f5ae578a3705e30881ba4c2f8`
  - `Proof.lean` (597 lines, zero imports beyond `Statement`) and sealed blob: `67582da5cbc344276bcec1d73da19cb46c2f018a275c1ef5f29ebda06a403f4f`
  - `second_kernel_artifacts/_TargetExport.ndjson` (9,186,349 bytes, independently matched byte-for-byte by `independent-reviewer`): `39a2cc260134a765a310243d0a99d802a4f2aa003b50167e43d1acfb1067975e`
- **Axioms:** Lean 4.33.1 `#print axioms` reports only `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `unsafe`, zero `native_decide`, zero external solver trust). All 56 sorted supports $\times$ 3 balanced exponent triples and the $(2,4,2)$ witness are verified purely by kernel reduction (`rfl`) atop the proved soundness, completeness, nodup, and length theorems of `enumTrin`/`countTrin`.
- **Verbatim `nanoda_bin` stdout (including non-fatal pretty-printer disclosure):**
  ```text
  Checked 2238 declarations with no typechecker errors, 1 pretty printer errors: [
      "Unable to print axioms",
  ]
  ```
  The single `nanoda_bin` pretty-printer message `"Unable to print axioms"` is a display-only pretty-printer error, not a typechecker error (0 typechecker errors across all 2,238 exported declarations; axioms were separately checked directly by Lean 4.33.1 and stock `leanchecker`). Zero external cluster compute was used.
