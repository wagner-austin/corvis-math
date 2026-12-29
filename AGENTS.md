# AGENTS.md

These are the rules of CLAUDE.md, for every harness. Edit CLAUDE.md, then run `make instructions`.

<!-- enforced:repo-claude-rules -->
_Rendered from `CLAUDE.md` by `make instructions`; `make check` fails on any edit made here, so change the code and render again._

# corvis-math

Formal-math discovery and dual-kernel verification platform (`wagner-austin/corvis-math`).
Canonical operating guide: [OPERATING_GUIDE.md](OPERATING_GUIDE.md).
On a branch `pr/issue-<N>-<program>-<role>` (with an optional short suffix), your assignment is Issue `<N>` in this repository: read `~/PROJECTS/MCPs/instructions/<role>.md` and every shared piece named in `~/PROJECTS/MCPs/instructions/roles.json` at startup and after every compaction.

## Non-Negotiable Invariants
- **Repository hygiene (`HYGIENE_CHECK_OK`):** Zero tracked `*_TargetExport.ndjson` or `> 2 MiB` artifacts (`math-engine export rehydrate` regenerates byte-exact exports under pinned image digest) and `AGENTS.md` matches `CLAUDE.md`.
- **Offline execution hosts:** Run offline `--network=none` Docker containers locally (`HOST=local`) or on configured SSH Docker hosts (`CORVIS_MATH_DOCKER_HOSTS`) by immutable image digest.
- **Shared contract models & plugins:** Keep `src/math_engine/exec_core/contracts.py` and `src/math_engine/brain/state.py` pure (no adapter or solver imports, enforced via Ruff `TID251`); extend via typed `CatalogPlugin` / `SolverPlugin` / `encoders/` protocols.
- **Native verified solvers & bounded exploration:** Verified solver plugins (`src/math_engine/solvers/`) use native engines only (zero pure-Python search loops in solver plugins) and independently re-verify every output at the receipt boundary under unified wall/memory budgets (Lean 4.33.1 + `nanoda_bin`, 3 standard axioms, zero `sorry`). Exploratory scripts (Python allowed) run strictly via the bounded offline exploration lane (`make explore SCRIPT=<file> KEY=<problem>`) writing provenance-only receipts under `campaigns/<key>/explore/`; exploration receipts establish execution provenance only and never certify mathematical theorems or novelty.
- **Validation gate:** Configure hooks once per clone via `make hooks`, run `make check-local` (or `make check` inside the verifier image) covering hygiene, `ruff`, `mypy --strict`, `pytest -n auto`, `>=90%` `erdos_verifier` branch coverage, and `>=80%` proof-replay `scripts/` branch coverage; CI runs on GitHub-hosted `ubuntu-latest` runners.
<!-- /enforced:repo-claude-rules -->
