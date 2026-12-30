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

Under the [Apache License 2.0](LICENSES/Apache-2.0.txt)

- [The path statement](problems/two_triangles/Statement.lean) adapts definitions from Google DeepMind’s Formal Conjectures.
- `tests/fixtures/leansms/MurtySimon5.lean`: unmodified theorem source from
  [LeanSMS](https://github.com/leansolving/leansms), commit
  `8fa708e4c8a00a8951dadc5c0f68863d057fcfab`, with an attribution header added.

Container images and workflows integrate unmodified third-party tools under
their own licenses: Lean 4 and Mathlib4 (Apache-2.0), `lean4export`
(Apache-2.0), `nanoda_bin` (Apache-2.0), LeanExplore (Apache-2.0), Loogle
(Apache-2.0), `lean-lsp-mcp` (MIT), `mcp-proxy` (MIT), CaDiCaL and `drat-trim`
(MIT), HiGHS (MIT), Z3 (MIT), `python-flint` (MIT), `lrat-catcher` (MIT),
`LeanSMS` and its SAT examples (Apache-2.0), and `nauty`/`geng` (Apache-2.0).

LeanSMS runs only in its optional exploration image with upstream Lean 4.24.0-rc1.
Its graph theorems use `native_decide` and remain search results under this
project's proof policy. The standard-axioms-only acceptance criterion is unmet
for the graph theorem; separate LRAT checking certifies only the SAT component.
