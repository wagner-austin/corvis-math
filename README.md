# corvis-math

Each [problem](problems/) has a pinned Lean project, a statement, a
solution and a short account of the result. Follow the [replay instructions](problems/README.md)
to check a target with Lean and nanoda. [Shared lemmas](lemmas/CheckedLemmas.lean)
are available for reuse.

The [two disjoint triangles](problems/two_triangles/) concern only the
variant without connectivity. The [SAT evidence](receipts/path_decomp_e5/)
is checked separately.

AI systems wrote the statements and proofs. Separate AI sessions reviewed
the statements. This work makes no claim of human peer review or novelty.

## License and third-party files and software

This repository is licensed under the [MIT License](LICENSE), except where an
individual file carries its own third-party license header.

The [path definitions](problems/two_triangles/Statement.lean) adapt Google
DeepMind’s Formal Conjectures under the [Apache License 2.0](LICENSES/Apache-2.0.txt).

The [historical graph receipts](receipts/graph_tools/) describe the checks
and limitations of earlier SAT and flag algebra experiments.
