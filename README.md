# corvis-math

Formal mathematics with coding agents, local lemma-search tools, and
independent Lean 4.33.1 and `nanoda_bin` dual-kernel proof verification.

## Quick start

Requirements: Python 3.12 and `uv` (plus Docker for offline Lean 4.33.1 and
native solver verification).

```sh
uv sync --locked --group dev
make check-local
```

To build the pinned offline verifier container image (Lean 4.33.1, Mathlib,
`nanoda_bin`, CaDiCaL, HiGHS, Z3, and native solver tools):

```sh
make build-image HOST=local
make check
```

## Documentation

- [OPERATING_GUIDE.md](OPERATING_GUIDE.md): verification, solver, exploration,
  and replay commands.
- [docs/prover-container.md](docs/prover-container.md): one plain container
  start recipe for Gemini, Codex, Opus, and Fable with warm search over HTTP
  MCP and independent final checking via `scripts/check_proof.py`.
- [docs/warm-search.md](docs/warm-search.md): local read-only LeanExplore and
  Loogle MCP services on an internal Docker network.
- [docs/native-proof-trials.md](docs/native-proof-trials.md): measured proof
  and search trial results and their limits.
- [lemmas/CheckedLemmas.lean](lemmas/CheckedLemmas.lean): reusable Lean 4.33.1
  lemmas extracted from dual-kernel-verified proofs (3 standard axioms only).

## Accepted proofs

`campaigns/` holds locked statements, Lean 4 proofs, and dual-kernel
verification receipts for `calibration_euclid`, `baldouski_prob415`,
`brualdi_schroeder_rem410`, `hn_129420890`, `hn_67953691`, `wow3_gt8`, and
`wow3_gt11`.

## Authorship and verification disclosure

Statements, proofs, readbacks, and reviews in this repository were made by AI
models in separate sessions. Both Lean kernels (`lean` 4.33.1 and `nanoda_bin`)
accepted the archived proofs under the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`. No human mathematician has
reviewed them. Terms such as `independent-reviewer`, `independently verified`,
or `mathematical GO` in campaign provenance files refer only to separate AI
sessions and automated dual-kernel verification, never to human peer review.

## License and third-party files and software

This repository is licensed under the [MIT License](LICENSE), except where an
individual file carries its own third-party license header.

Third-party files included in this repository under the
[Apache License, Version 2.0](LICENSES/Apache-2.0.txt):

- `campaigns/source-preparation/c8a3037e-prepare-583/result/statements/erdos-583/UpstreamSource.lean`:
  from Google DeepMind's
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
  (`Copyright 2026 The Formal Conjectures Authors`).
- `tests/test_batch_cnf_encodings.py` (`LEAN_628` test fixture): excerpt from
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
  (`Copyright 2026 The Formal Conjectures Authors`).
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
