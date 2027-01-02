# corvis-math

Open problems, attempts on them, and Lean proofs that two independent kernels accept.
`gh issue list -l plan` shows where to start.

## Choose

Take a problem where one test could improve a bound or separate two ideas.
Read [attempts/](attempts/) first. Test standard families first; what falls there is
one line in [attempts/README.md](attempts/README.md#screened-out), not a target.
Read the source in full; a tracker that says open proves nothing.
Cite sources, name the gaps, label partial results.

## Explore

`nix shell nixpkgs#cadical nixpkgs#nauty nixpkgs#highs nixpkgs#pari nixpkgs#gcc`
SAT: `cadical --lrat f.cnf proof` · graphs: `geng` · integer programs: `highs` · number theory: `gp -q`
Use a ready tool before writing a loop. Stay with a promising problem; before
leaving, write what was tried, where it fails and what would unblock it.

## Count a result

Lean projects are for complete candidate solutions and real milestones.
A short attempt is one line in the list, landed by its own pull request.

1. Add only `problems/<name>/` with `Statement.lean`, `Challenge.lean` (targets `by sorry`)
   and `comparator.json` (see [calibration_euclid](problems/calibration_euclid/));
   never add another `lakefile.toml`, `lakefile.lean`, `lake-manifest.json` or `lean-toolchain`. Freeze it.
2. A reader who has not seen the proof restates the claim against the source.
   Call one with the [reader](.github/ISSUE_TEMPLATE/reader.md) Issue form. Explore meanwhile.
3. Add `Solution.lean` proving the targets with identical imports and list the folder
   in [proofs.yml](.github/workflows/proofs.yml). Run from the root on Linux (Git, Elan, bubblewrap):
   `export PATH="$(lean --print-prefix)/bin:$PATH" && lake exe cache get && lake build problems.<name>.Challenge && lake comparator --config=problems/<name>/comparator.json --json`.
   Lean and nanoda must accept using only `propext`, `Classical.choice` and `Quot.sound`.

A search result counts only when Lean prints the formula, every record carries
its digest, and a verified checker prints acceptance.
Work is finished when what only that attempt needed is gone.

## Never

Claim novelty, contact anyone outside, or put machine names, paths or accounts here.
AI proofs and reviews imply neither novelty nor human peer review. The
[two triangles](problems/two_triangles/) refute only the connectivity-free claim.
[MIT](LICENSE) applies except where indicated. The [path definitions](problems/two_triangles/Statement.lean)
adapt Google DeepMind’s Formal Conjectures under [Apache 2.0](LICENSES/Apache-2.0.txt).
