# corvis-math

Each [problem](problems/) is a standalone Lean project. The
[two disjoint triangles](problems/two_triangles/) refute a path decomposition
claim **without connectivity**. They say nothing about the connected problem.

## Start a problem

1. Read attempt notes before choosing. Test standard families before drafting
   and discard claims they refute. Check the full primary source and prior
   work once, recording sources and gaps. Copy tracked files from
   [the prime example](problems/calibration_euclid/) to `problems/<name>/`.
   Keep the toolchain and manifest pinned.
2. Put definitions and the claim in `Statement.lean`. Declare each target
   theorem in `Challenge.lean` with a `by sorry` placeholder. List its full
   name in `comparator.json`. Keep the kernel and axiom settings.
3. Explore during review. Without seeing the solution, an independent reader
   translates the frozen statement into prose, checks hypotheses, quantifiers
   and scope against the source and spot-checks prior work.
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
Count complete proofs only after the reader's GO on the exact statement
and sandboxed acceptance by **Lean and nanoda**. Allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.
CI checks direct imports, both kernel reports,
[shared lemmas](lemmas/CheckedLemmas.lean) and [SAT certificates](receipts/path_decomp_e5/).

## Record the outcome

Record the source, exact claim, readback, who checked what, dates and limits
in the problem README. If two approaches hit the same obstacle and no third
is clear, record both approaches, inputs, bounds, obstacle, links and when
to retry in `attempts/<problem>.md`. Continue down the saved ranking.
Keep generated exports and files over 2 MiB out of Git.

Separate AI sessions produced the archived proofs and reviews. No novelty or
human peer review is claimed. Earlier [search trials](docs/native-proof-trials.md)
and [graph experiments](receipts/graph_tools/) record their own limitations.

[MIT](LICENSE) applies except where indicated. The [path definitions](problems/two_triangles/Statement.lean)
adapt Google DeepMind’s Formal Conjectures under [Apache 2.0](LICENSES/Apache-2.0.txt).
