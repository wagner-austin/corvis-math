# corvis-math

Each [problem](problems/) is a standalone Lean project. The
[two disjoint triangles](problems/two_triangles/) refute a path decomposition
claim **without connectivity**. They say nothing about the connected problem.

## Start a problem

1. Before writing a statement, test standard families and discard any claim
   they refute. When choosing a target, check the full primary source and
   prior work once, recording sources and gaps. Copy the tracked files of
   [the prime example](problems/calibration_euclid/) into `problems/<name>/`.
   Omit `.lake/` and keep the toolchain and manifest pinned.
2. Put definitions and the claim in `Statement.lean`. Declare each target
   theorem in `Challenge.lean` with a `by sorry` placeholder. List its full
   name in `comparator.json`. Keep the kernel and axiom settings.
3. An independent reader translates the statement into prose without seeing
   the solution, compares hypotheses, quantifiers and scope with the source,
   and confirms the recorded check without repeating the search. Resolve
   discrepancies before attempting the proof.
4. Prove the same declarations in `Solution.lean` with the same direct imports
   as the challenge. Include any certificate and its check. Add the directory
   name to the [workflow matrix](.github/workflows/proofs.yml).

## Replay

Use a clean checkout on Linux with Git, Elan, bubblewrap and user namespaces.
In the problem directory, run `lake exe cache get` once for Mathlib imports,
then build the challenge and compare the solution with both kernels.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake comparator --json
```

On NixOS, use a toolchain that runs without `nix-ld` and replace the last
command with `nix shell nixpkgs#bubblewrap nixpkgs#git nixpkgs#coreutils -c lake comparator --json`.
Count a result as proven only after the independent readback and
acceptance by **Lean and nanoda** in the sandbox,
with no unfinished proof and only `propext`, `Classical.choice` and
`Quot.sound` allowed. CI also checks direct imports, both kernel reports,
[shared lemmas](lemmas/CheckedLemmas.lean) and [SAT certificates](receipts/path_decomp_e5/).

## Record the outcome

In the problem README, record the source, exact claim, readback, who checked
what and when, and any limitations. For failed attempts, include the approach,
inputs, bounds and point of failure. Keep generated exports and files larger
than 2 MiB out of Git.

Separate AI sessions produced the archived proofs and reviews. No novelty or
human peer review is claimed. Earlier [search trials](docs/native-proof-trials.md)
and [graph experiments](receipts/graph_tools/) record their own limitations.

[MIT](LICENSE) applies except where indicated. The [path definitions](problems/two_triangles/Statement.lean)
adapt Google DeepMind’s Formal Conjectures under [Apache 2.0](LICENSES/Apache-2.0.txt).
