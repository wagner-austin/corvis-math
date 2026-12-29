# corvis-math operating guide

Run Lean and solvers in bounded offline containers (`--network=none`) by
immutable image digest. The launcher allows `HOST=local` by default and accepts
additional SSH Docker hosts configured via `CORVIS_MATH_DOCKER_HOSTS`.

## Prior art and statement readback

Before any proof attempt, check literature status, open the primary defining
source and recent citing papers, run an independent blind Lean-to-prose
readback of `Statement.lean`, and verify ordinary Lean elaboration and
non-triviality inside the offline verifier container. A missing page, failed
lookup, or absent website status label is `unknown`, never evidence that a
problem is open.

## Proof production and checking

See [docs/prover-container.md](docs/prover-container.md) for the single
plain-container start recipe across Gemini (`agy`), Codex (`codex`), Opus
(`claude`), and Fable (`claude`) using local read-only LeanExplore and Loogle
over HTTP MCP (`docs/warm-search.md`) and reusable verified lemmas from
[lemmas/CheckedLemmas.lean](lemmas/CheckedLemmas.lean).

Statement locking is owned by `erdos_verifier.lock.create_statement_lock` and
`StatementLock`; the existing source-preparation path produces catalog locks.
Bind the lock hash before proof production and bind the candidate proof hash
before verification. Do not replace trusted hashes with values supplied by the
proof producer.

Check a prepared project through the container launcher:

```sh
python3 scripts/run_in_container.py --host local \
  --cpus 4 --memory 8g --timeout-seconds 600 \
  --image-digest <sha256:pinned-image-id> \
  --ro-input-dir <prepared-project> \
  --writable-subdir campaigns/native-check/solve/<new-run> --pull-receipts \
  'PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=.:src python3 -m scripts.check_proof \
   --project /input --lock-sha256 <trusted-lock-sha256> \
   --proof-sha256 <candidate-proof-sha256> \
   --out /workspace/campaigns/native-check/solve/<new-run>/checked'
```

The output directory must be new. The check defaults to 300 seconds per proof
and accepts at most 600. It prints `PROOF_ACCEPTED` with exit 0 only when both
kernels accept; a failed proof prints `PROOF_REJECTED` with exit 1. Kernel
acceptance establishes the locked proposition, not translation accuracy or
novelty.

## Retained commands

```sh
make check-local
make check
make solvers HOST=local [SOLVER=<id>] [JSON=1]
make solve HOST=local SOLVER=<id> KEY=<problem> PAYLOAD=<path> [TIMEOUT=30]
make prepare HOST=local QUEUE=<ranked.json> KEYS=erdos:11 \
  FC_REV=<40-hex-upstream-commit> RUN_ID=<new-id> TIMEOUT=120
make explore HOST=local SCRIPT=<script.py> KEY=<problem> [TOOL_IMAGE=lrat|leansms|flag] [TIMEOUT=120]
make build-image HOST=local [TARGET=verifier|lrat-catcher|leansms|flag-algebras]
make graph-tools-check TOOL=lrat HOST=local ARGS='--image-size-bytes <bytes>'
make graph-tools-check TOOL=leansms HOST=local ARGS='--image-size-bytes <bytes>'
make graph-tools-check TOOL=flag HOST=<host> ARGS='--image-size-bytes <bytes>'
make rehydrate TARGET=campaign:<slug> HOST=local
make host-verify TARGET=campaign:<slug> HOST=local
```

Optional graph-tool images (`erdos-pilot-verifier:v4.33.1-lrat`) carry separate
Lean toolchains for offline exploration only. Those Lean versions never verify a
campaign proof, and a `search result` is never called a proof.
Pass the actual image size reported by `docker image inspect --format '{{.Size}}'
on the execution host as `--image-size-bytes`; the launcher supplies the image digest.

The `leansms` image regenerates Murty–Simon n=5 with upstream Lean 4.24.0-rc1.
Its exploration directory contains `leansms/receipt.json`, compiler logs, and
pristine CNF, symmetry and LRAT files under `leansms/certificates`. Replay those
SAT files in the separate `lrat` image using `INPUT_DIR=<certificates-directory>`
and `ARGS='--from /input/inputs --image-size-bytes <lrat-image-bytes>'`. The graph theorem
uses compiled-code axioms; the
standard-axioms-only requirement remains unmet for that theorem even when the
separate SAT certificate passes. Both runs check deliberately damaged LRAT.

Build `flag-algebras` on a machine with enough memory: upstream documents 26–37 GB for its serial heavy
library modules. The stage builds the pinned upstream checker and Mantel case
with Lean 4.27.0. The Mantel-only HiGHS driver proposes a rational certificate,
checks its coefficients exactly, and passes it to upstream's unchanged theorem
source. It also damages one matrix entry and requires a proof-checker refusal.
The output directory retains both certificates, compiler logs and `receipt.json`;
only a successful Lean check with standard axioms earns `kernel proof`.
Other cases require upstream's flag enumeration and a separate experiment.

Each native solver has one `SolverRegistration(producer, replay)` entry in
`src/math_engine/solvers/registry.py`. Every solve invokes its independent
replay before reporting a verified result; unknown solver IDs are refused.

## Source checks and CI

`make check-local` runs hygiene, Ruff, strict mypy, pytest (`-m "not lean"`),
and the declared coverage floors (`>=90%` `src/erdos_verifier/*`, `>=80%`
proof-replay `scripts/`). GitHub Actions runs `.github/workflows/check.yml` and
path-filtered `.github/workflows/lean-smoke.yml` on GitHub-hosted
`ubuntu-latest` runners.
