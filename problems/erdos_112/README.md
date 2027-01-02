# Erdős 112: independent check of k(6,3) ≤ 30

**Earlier publication.** Nick Beaird published `k(6,3) = 30` earlier on **1 January 2027, 01:46 UTC**
([Zenodo record](https://doi.org/10.5281/zenodo.25853928); GitHub repository
[`Nickanbe/erdos-112-k63-eq-30`](https://github.com/Nickanbe/erdos-112-k63-eq-30), 01:47:14 UTC),
including a Lean formalisation of the lower bound and the reduction for the upper bound. That
publication makes no claim of priority and credits earlier work by T. S. Orden, P. Martins and
Schubr. The value `k(6,3) = 30` is not new here. **This folder is an independent check of the upper
bound `k(6,3) ≤ 30` only.** No novelty or priority is claimed.

## The question

[Erdős problem 112](https://www.erdosproblems.com/112) asks for the least `k = k(n, m)` such that
every directed graph on `k` vertices contains either an independent set of size `n` or a transitive
tournament of size `m`. Here `n = 6` and `m = 3`.

- **Proved here (conditionally on finite computations):** for every `N ≥ 30`, every directed graph
  on `N` vertices has six vertices with no arc between any two of them (in either direction) or
  three vertices `a, b, c` with `a → b`, `a → c` and `b → c`; hence `dirRamsey 6 3 ≤ 30`.
- **Not proved here:** `k(6,3) = 30`. The matching lower bound `k(6,3) ≥ 30` (a 29-vertex oriented
  graph with neither, due to T. S. Orden and later enumerated by P. Martins) is not formalised in
  this folder. The general problem `k(n, m)` remains open.
- **Definitions:** `IsIndep`, `IsTransTournament`, `ErdosRadoProperty` and `dirRamsey` in
  [FinalStatement.lean](FinalStatement.lean) follow Google DeepMind's Formal Conjectures
  (`112.lean`) under Apache 2.0 ([FinalStatement.lean.license](FinalStatement.lean.license)).

## What Lean proves

**There is no premise-free Lean theorem `k(6,3) ≤ 30`.** [Challenge.lean](Challenge.lean) and
[Solution.lean](Solution.lean) prove conditional implications, accepted by both Lean and `nanoda`
using only the axioms `propext`, `Classical.choice` and `Quot.sound`:

1. **`Ramsey112.complete`**: `(∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30`
   follows from four finite computational premises:
   - `D.check = true` — the small-graph lists and exclusion witnesses in `D` pass `Glue.Data.check`
     ([SmallCheck.lean](SmallCheck.lean)),
   - `∀ J ∈ D.jobs, ¬ Glue.Open J` — none of the 35,393 small SAT formulas generated from `D` has a
     satisfying assignment ([GlueStatement.lean](GlueStatement.lean)),
   - `priceCheck table profiles = true` — the integer discharging / pricing inequalities hold for
     every local degree profile ([PriceCheck.lean](PriceCheck.lean)),
   - `∀ m ∈ masksFromEleven, Closed m` — each of the 1,489 root 5×5 cross-matrix patterns with at
     least 11 directed triangles has a list of assumption leaves accepted by `covers 400`, with each
     leaf unsatisfiable under either the plain formula `formula` or the symmetry-breaking formula
     `formulaKept` ([CompleteStatement.lean](CompleteStatement.lean)).
2. **`Printing.complete_of_texts`** (with supporting theorems `fields_text`, `dimacs_text`,
   `same_output`, `leaf_output`, `main_writes`, `closed_of_text`, `small_of_text`): proves that
   [WriteText.lean](WriteText.lean) prints exact, round-trip-parseable DIMACS CNF text for `formula`,
   `formulaKept` and any assumption leaf, and that `k(6,3) ≤ 30` follows directly from
   unsatisfiability (`NoSolution`) of those printed DIMACS strings together with `D.check = true`
   and `priceCheck table profiles = true`.

Proved unconditionally inside Lean (not premises):

| Part | Files |
|---|---|
| `k(4,3) ≤ 15` (`four_in_fifteen`, kernel-checked decision tree) | [Fifteen.lean](Fifteen.lean), [FifteenTree.lean](FifteenTree.lean), [FourInFifteen.lean](FourInFifteen.lean) |
| Vertex naming, removed root, clauses and helper variables | [Statement.lean](Statement.lean), [Naming.lean](Naming.lean), [Removed.lean](Removed.lean), [Formula.lean](Formula.lean), [Clauses.lean](Clauses.lean) |
| Root 5×5 matrix classification (1,620 patterns; 1,489 with `t ≥ 11`) | [Table.lean](Table.lean), [Patterns.lean](Patterns.lean), [Eleven.lean](Eleven.lean) |
| Symmetry-breaking clauses and leaf-cover soundness | [Symmetry.lean](Symmetry.lean), [Subset.lean](Subset.lean), [Cover.lean](Cover.lean) |
| From small formulas and prices to a root of degree 10 in `t ≥ 11` triangles | [SmallHold.lean](SmallHold.lean), [PricesHold.lean](PricesHold.lean), [Sparse.lean](Sparse.lean), [Good.lean](Good.lean), [Whole.lean](Whole.lean) |
| Extension from oriented graphs on 30 vertices to all digraphs on `N ≥ 30` | [Final.lean](Final.lean), [Result.lean](Result.lean) |
| DIMACS printer and text-level reduction | [Dimacs.lean](Dimacs.lean), [WriteText.lean](WriteText.lean), [Roundtrip.lean](Roundtrip.lean), [PrintingStatement.lean](PrintingStatement.lean) |

## What was computed and by which programs

All four premises were checked externally by 1 January 2027, 11:29 UTC:

| Premise | Programs | Outcome | Cost |
|---|---|---|---|
| `D.check = true` | [SmallRun.lean](SmallRun.lean) on [small-data.tar.gz](small-data.tar.gz) (9 files); also checked separately in Lean + `nanoda` | `s DATA HOLD 35393 jobs` | ~1 s compiled |
| 35,393 small formulas | [SmallRun.lean](SmallRun.lean), **CaDiCaL 3.0.0** (`--lrat`), **`cake_lsr`** (CakeML-verified LRAT checker) | 35,393 / 35,393 `s VERIFIED UNSAT`, run twice independently with identical formula and proof digests; 200-formula sample also verified by `lrat_isa` (and halved proofs refused) | ~17 core hours |
| `priceCheck table profiles = true` | [PriceRun.lean](PriceRun.lean) (compiled Lean) on [price-table](price-table) (144 rows) and [price-profiles.gz](price-profiles.gz) (62,339 profiles) | `s PRICES HOLD` (largest total −2,799,972); no separate proof certificate | ~50 core minutes |
| 1,489 patterns `Closed` | Lean printers, [**`march_cu`**](https://github.com/marijnheule/CnC/tree/master/march_cu) (splitting only, untrusted), **CaDiCaL 3.0.0** (`--lrat`), **`cake_lsr`**, [CheckCover.lean](CheckCover.lean) | 1,489 / 1,489 closed: 842 whole, 647 split (22 using `formulaKept` on some leaves); **1,072,956 / 1,072,956** needed leaves accepted by `cake_lsr` ([table.tsv](table.tsv)); all 1,489 covers also checked separately in Lean + `nanoda` | ~17,000 core hours |

Independent spot checks re-solved 240 randomly drawn leaves with CaDiCaL 3.0.1 and verified all 240
with both `cake_lsr` and `lrat_isa` (all 240 truncated proofs refused), plus earlier 60-leaf and
1,000-leaf checks with `drat-trim`.

## What is included and what is not

Included in this folder (all tracked files under 2 MiB):

- The Lean source files, [comparator.json](comparator.json) and runner entry points
  ([WriteText.lean](WriteText.lean), [PrintPatterns.lean](PrintPatterns.lean),
  [CheckCover.lean](CheckCover.lean), [PriceRun.lean](PriceRun.lean), [SmallRun.lean](SmallRun.lean)).
- [table.tsv](table.tsv) (SHA-256 `d0c602a8e226f19c95ab854e190aad18103527a6f5426fb8f8597d562671b502`):
  one row per pattern for all 1,489 patterns, recording base formula digests `F` and `K`, whole vs.
  split status, leaf counts, `cake_lsr` counts and cover-list SHA-256 digests, plus the digest of
  the 436-file archived evidence manifest (`edcbbeca4a79d8610ab127c94d59e31094c57ddbd1cc8eed6a988bb12ffb064e`).
- [price-table](price-table) (`b5310f69d573576cc702357ab6a70dea34dd8dfe9b6eb7ddd536daf208319907`)
  and [price-profiles.gz](price-profiles.gz) (`058cba234b1cc42fe2ace176089244e70b5f938d1091d6e9a236027a3aab8161`).
- [small-data.tar.gz](small-data.tar.gz) (`c5a01bea2d6c58fe666c44e099f5b2dff8eafc633c88e8c8c87939a3bf71705b`):
  the 9 small-graph data files (`core22`, `core57`, `excluded`, `list6`, `list7`, `list8`,
  `list12`, `list13`, `list14`).

**Not included in Git** (too large for this repository or deleted after verification):

- **The 1,072,956 LRAT leaf proofs** (many TiB): deleted after `cake_lsr` verification; only formula
  and proof digests and verdicts were retained.
- **The 35,393 LRAT small-formula proofs**: deleted after `cake_lsr` verification; reproducible from
  [small-data.tar.gz](small-data.tar.gz) in ~17 core hours.
- **The full 1,072,956-leaf split lists** (6.9 MB compressed, above this repository's 2 MiB file
  limit): their per-pattern SHA-256 digests are in [table.tsv](table.tsv), and two concrete split
  leaves are given below.
- **The 436 archived evidence logs** and the separate Lean-kernel replay projects for `data/excluded`
  (5.1 MB uncompressed) and the 31 cover batches.

## What rests outside Lean and relation to Beaird's proof

1. **Definitions.** A mistake in the 12 statement files would pass both Lean and `nanoda`. These
   files were read by independent AI sessions, not by a human mathematician.
2. **Tools outside Lean:** Lean, `nanoda`, Mathlib, `cake_lsr` (its authors' CakeML proof was not
   re-checked here, and its I/O wrapper, compiler run and DIMACS parser stay outside that proof),
   the compiled Lean runs (`PriceRun`, `SmallRun`, `WriteText`, `CheckCover`), the acceptance
   digest joiner, SHA-256 and hardware. CaDiCaL and `march_cu` need no trust.
3. **Independence from Beaird's `k(6,3) = 30` proof.** The programs and main case split are separate
   (our argument does not pass through proving all degrees are 10, and attaches `cake_lsr`
   certificates to every small formula and leaf, though not to the price check). However, the proof
   architecture (a Lean implication from unsatisfiable SAT formulas, a Lean printer, LRAT proofs and
   a CakeML checker, using the 1,786-graph table on 13 vertices) follows a pattern Beaird's earlier
   package for `k(6,3) ≤ 31` had already used on this problem, which we knew. Both efforts also used
   AI agents from the same model families, which can share blind spots. Wherever intermediate counts
   can be compared (1,786 graphs on 13 vertices up to isomorphism; 1 and 0 on 14 and 15 vertices;
   minimum arcs 68 and 77 on 20 and 21 vertices; unique 19-vertex 57-arc graph with 38 directed
   triangles; minimum directed triangles 39 and 32 at 58 and 59 arcs), both agree.

## Repeat it

All commands run from the root of this repository on Linux with Git, Elan, bubblewrap, `cadical`
and `cake_lsr` (`nix shell nixpkgs#cadical` supplies CaDiCaL; `cake_lsr` is built from CakeML's
[`examples/cnf/lsr/array`](https://github.com/CakeML/cakeml/tree/1446f6359835d8e946fd0a959cbae015f9ccbfa2/examples/cnf/lsr/array)
at commit `1446f6359835d8e946fd0a959cbae015f9ccbfa2`).

### 1. Lean reduction (both kernels)

```bash
export PATH="$(lean --print-prefix)/bin:$PATH"
lake exe cache get
export LEAN_NUM_THREADS=2
lake build problems.erdos_112.Challenge
lake comparator --config=problems/erdos_112/comparator.json --json
```

On Linux with `LEAN_NUM_THREADS=2`, a clean build and sandboxed comparator run (Lean and `nanoda`
on all 9 target theorems) took about 3 minutes and 6.1 GB peak memory.

### 2. Pattern list and base-formula digests

```bash
lake env lean --run problems/erdos_112/PrintPatterns.lean | sort > /tmp/patterns.txt
diff -u <(awk 'NR>11 {print $1}' problems/erdos_112/table.tsv | sort) /tmp/patterns.txt
lake env lean --run problems/erdos_112/WriteText.lean plain 7730110 | sha256sum
lake env lean --run problems/erdos_112/WriteText.lean kept 1118591 | sha256sum
```

The first command matches all 1,489 pattern masks in [table.tsv](table.tsv). The two digests match
the `F` column of `7730110` (`0e48a9ef...`) and the `K` column of `1118591` (`756d4614...`).

### 3. Repeat one whole pattern and two split leaves

Whole pattern `7730110` (plain formula `F`):

```bash
lake env lean --run problems/erdos_112/WriteText.lean plain 7730110 > /tmp/whole.cnf
echo "0e48a9ef6824cfe6229f0795a9f31f8ccae95832463f1fe33684656160d0f4bb  /tmp/whole.cnf" | sha256sum -c
cadical -q --lrat /tmp/whole.cnf /tmp/whole.lrat
cake_lsr /tmp/whole.cnf /tmp/whole.lrat
```

Plain split leaf of pattern `1256061`:

```bash
lake env lean --run problems/erdos_112/WriteText.lean plain 1256061 \
  -51182 -439 229 51407 51180 51200 1309 -1301 51188 -51183 -11910 29263 \
  -51231 29223 -51186 -699 629 -563 29486 853 931 -932 -1000 -97 > /tmp/leaf_plain.cnf
echo "389e7d0fec2ffdd1bd9446f96f0284d79787bfc29291f71a9a1f7ce0b9e5779e  /tmp/leaf_plain.cnf" | sha256sum -c
cadical -q --lrat /tmp/leaf_plain.cnf /tmp/leaf_plain.lrat
cake_lsr /tmp/leaf_plain.cnf /tmp/leaf_plain.lrat
```

Symmetry-breaking split leaf of pattern `1118591` (`kept`):

```bash
lake env lean --run problems/erdos_112/WriteText.lean kept 1118591 \
  499 -502 -47800 -140 51663 51721 -51662 437 -700 -699 -630 -47114 \
  501 -770 -928 445 35 303 -52041 -46186 -853 -781 -520 -2085 > /tmp/leaf_kept.cnf
echo "3d0cb5f787e46b817ddf2f5b7e373c7f35533a9caa93b376d5e2ce181c67bcb6  /tmp/leaf_kept.cnf" | sha256sum -c
cadical -q --lrat /tmp/leaf_kept.cnf /tmp/leaf_kept.lrat
cake_lsr /tmp/leaf_kept.cnf /tmp/leaf_kept.lrat
```

In each case `sha256sum -c` prints `OK`, `cadical` exits 20 with `s UNSATISFIABLE`, and `cake_lsr`
prints `s VERIFIED UNSAT`. (Note: `cake_lsr` may exit 0 even when refusing a proof; check that its
sole stdout line is `s VERIFIED UNSAT` and stderr is empty.)

### 4. Repeat the small-graph data check and one small formula

```bash
mkdir -p /tmp/small_test/out
tar -xzf problems/erdos_112/small-data.tar.gz -C /tmp/small_test
lake env lean --run problems/erdos_112/SmallRun.lean /tmp/small_test/data check
lake env lean --run problems/erdos_112/SmallRun.lean /tmp/small_test/data write /tmp/small_test/out 0 1
cadical -q --lrat /tmp/small_test/out/0.cnf /tmp/small_test/0.lrat
cake_lsr /tmp/small_test/out/0.cnf /tmp/small_test/0.lrat
```

`SmallRun.lean ... check` prints `s DATA HOLD 35393 jobs`. Replacing `0 1` with `0 35393` writes all
35,393 small formulas (~17 core hours to solve and verify with `cadical --lrat` and `cake_lsr`).

### 5. Repeat the price check and the whole computation

To repeat the price check (`priceCheck table profiles = true`), build the native executable
`priceRun` and run it:

```bash
gzip -dc problems/erdos_112/price-profiles.gz > /tmp/price-profiles
lake build priceRun
.lake/build/bin/priceRun problems/erdos_112/price-table /tmp/price-profiles
```

Expected output: `rows 144 profiles 62339` and `s PRICES HOLD` (exit 0; ~44–50 core minutes
compiled).

To repeat the entire computation from scratch without trusting any archived log:

1. Run step 1 (Lean + `nanoda` comparator, ~3 min).
2. Run step 4 on all `0 35393` small jobs, solving each with `cadical --lrat` and verifying each
   with `cake_lsr` (~17 core hours).
3. Run step 5 on `price-table` and `price-profiles.gz` (~44–50 core minutes compiled).
4. For each of the 1,489 pattern masks from `PrintPatterns.lean`, print `plain <mask>` (or
   `kept <mask>` where symmetry clauses help) with `WriteText.lean`. The 842 patterns marked `whole`
   in [table.tsv](table.tsv) can be solved directly; the 647 patterns marked `split` can be split
   into assumption leaves (e.g. with [`march_cu`](https://github.com/marijnheule/CnC/tree/master/march_cu)),
   each leaf printed by `WriteText.lean`, solved with `cadical --lrat`, verified by `cake_lsr`, and
   the pattern's leaf list checked for completeness with `CheckCover.lean` (~17,000 core hours total).
