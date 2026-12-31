# corvis-math

Open problems, attempts on them, and Lean proofs that two independent kernels accept.
`gh issue list -l plan` shows the open Issue with the plan and the next step.

## Choose and explore

Choose a problem where a test could improve a bound or distinguish competing ideas.
Check [past attempts](attempts/) and standard families. Batch rejections in
[one list](attempts/README.md#screened-out), one line each with the reason,
and include them with the next milestone.

Stay with promising problems. Before leaving, record each approach, exactly
where it fails, evidence or bounds and what would unblock it. Check primary
sources and earlier work before any claim. Cite sources, flag gaps and label partial results.

## Search tools

Run `nix shell nixpkgs#cadical nixpkgs#kissat nixpkgs#nauty nixpkgs#highs nixpkgs#pari nixpkgs#gcc`.
- SAT — `cadical input.cnf` or `kissat input.cnf`
- Triangle-free graphs — `geng -tq 10`
- Integer programs — `highs model.mps`
- Number theory — `gp -q`
- Custom searches — `g++ -O3 search.cpp -o search && ./search`

## Verify a result

Reserve Lean projects and pull requests for complete candidate solutions or milestones
that improve a bound, settle a substantive case or remove a specific obstacle.

1. Copy [the pinned example](problems/calibration_euclid/) with its kernel settings.
   Define the claim in `Statement.lean`, declare targets with `by sorry` in
   `Challenge.lean` and list full names in `comparator.json`.
2. An independent reader, blind to the solution, restates the frozen claim,
   checks hypotheses, quantifiers and scope against the source and spot-checks
   prior work. Keep exploring meanwhile.
3. Prove those declarations in `Solution.lean` with identical direct imports.
   Include certificate checks and add the project to [proofs.yml](.github/workflows/proofs.yml).
   Count only the exact statement with reader GO and sandboxed acceptance
   by Lean and nanoda using only `propext`, `Classical.choice` and `Quot.sound`.

## Replay

In a clean Linux checkout with Git, Elan, bubblewrap and user namespaces, run inside the project.

```sh
lake exe cache get  # for Mathlib
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake comparator --json
```

On NixOS use a toolchain independent of `nix-ld` and finish with
`nix shell nixpkgs#bubblewrap nixpkgs#git nixpkgs#coreutils -c lake comparator --json`.

Never claim novelty, contact anyone outside or put machine names, paths or accounts here.
AI proofs and reviews imply neither novelty nor human peer review. The
[two triangles](problems/two_triangles/) refute only the connectivity-free claim.
[MIT](LICENSE) applies except where indicated. The [path definitions](problems/two_triangles/Statement.lean)
adapt Google DeepMind’s Formal Conjectures under [Apache 2.0](LICENSES/Apache-2.0.txt).
