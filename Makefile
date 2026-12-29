# Where workloads run and with what; make check uses local Docker with bounded resources.
HOST ?= local
CPUS ?= 4
MEMORY ?= 8g
CHECK_CPUS ?= 6
CHECK_MEMORY ?= 8g
CHECK_XDIST_WORKERS ?= 4
CHECK_CGROUP_PARENT ?=
CHECK_CONTAINER_NAME ?=
PYTEST_MARK_EXPR ?= not lean
PYTEST_EXTRA_ARGS ?=
RUN_LINT_TYPECHECK ?= 1
# The verifier image's tag, read from the one place it is written, the launcher's IMAGE_TAG.
IMAGE := $(shell sed -n 's/^IMAGE_TAG = "\(.*\)"$$/\1/p' scripts/run_in_container.py)
$(if $(IMAGE),,$(error scripts/run_in_container.py names no IMAGE_TAG))
# With -i make ignores errors, with -t it only marks targets as done, with -n it only prints them,
# and each ends green without a verdict. They are refused while make reads this file, since -i
# would ignore a refusal in a recipe too. MAKEFLAGS holds typed and inherited flags alike, the
# one-letter ones together in its first word.
$(if $(and $(filter check check-local publish worktree-publish,$(MAKECMDGOALS)),$(strip $(foreach flag,i n t,$(findstring $(flag),$(filter-out --%,$(firstword -$(MAKEFLAGS))))))),$(error MAKE_FLAGS_REFUSED: $(MAKECMDGOALS) cannot run under make's -i, -n or -t, typed or from the environment (MAKEFLAGS=$(MAKEFLAGS))))
HYGIENE_FLAGS ?=
EXPORT_MANIFEST := receipts/export_manifests.json
# The proof-replay scripts closure keeps its >=80% branch coverage floor via coverage's own CLI.
PROOF_REPLAY_SCRIPTS := scripts/check_proof.py,scripts/container_rehydrate.py,scripts/container_transport.py,scripts/host_lean_driver.py,scripts/host_nanoda_runner.py,scripts/host_nanoda_verify.py,scripts/host_stmt_exec.py,scripts/host_stmt_ref.py,scripts/host_verify_campaign.py,scripts/run_in_container.py,scripts/verify_shared_lean.py
# Sets the shell's $pin to TARGET's "<pinned image id> <directory>": math_engine export pin reads
# the sealed manifest through its one loader, in the current image (the host has no project
# environment), and a manifest it refuses leaves the recipe failed with EXPORT_PIN_REFUSED.
EXPORT_PIN = pin="$$(python3 scripts/run_in_container.py --host $(HOST) --cpus $(CPUS) --memory $(MEMORY) --receipt-path $(EXPORT_MANIFEST) "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine export pin --manifest $(EXPORT_MANIFEST) --target-id '$(TARGET)'")" && pin="$$(printf '%s\n' "$$pin" | sed -n 's/^EXPORT_PIN //p')" && test -n "$$pin"
EXPORT_USAGE = { echo "Usage: make $@ TARGET=<target_id in $(EXPORT_MANIFEST)> [HOST=local]" >&2; exit 2; }

TARGET ?= verifier
BUILD_TAG = $(if $(filter verifier,$(TARGET)),$(IMAGE),$(if $(filter lrat-catcher,$(TARGET)),erdos-pilot-verifier:v4.33.1-lrat,$(if $(filter leansms,$(TARGET)),erdos-pilot-verifier:v4.33.1-leansms,$(if $(filter flag-algebras,$(TARGET)),erdos-pilot-verifier:v4.33.1-flag,$(error UNKNOWN_BUILD_TARGET: $(TARGET))))))

.PHONY: build-image check check-local check-hygiene publish check-lean-shared solve explore graph-tools-check solvers prepare export-pin rehydrate host-verify instructions hooks worktree-new worktree-publish

build-image:
	@if [ "$(HOST)" = "local" ]; then \
		docker build --progress=plain --target "$(TARGET)" --build-context python-lock=. -t "$(BUILD_TAG)" docker; \
	else \
		tar -C . -cf - docker pyproject.toml uv.lock | ssh "$(HOST)" "rm -rf /var/tmp/corvis-scratch/erdos-pilot-build/docker /var/tmp/corvis-scratch/erdos-pilot-build/pyproject.toml /var/tmp/corvis-scratch/erdos-pilot-build/uv.lock && mkdir -p /var/tmp/corvis-scratch/erdos-pilot-build && tar -C /var/tmp/corvis-scratch/erdos-pilot-build -xf - && cd /var/tmp/corvis-scratch/erdos-pilot-build && docker build --progress=plain --target '$(TARGET)' --build-context python-lock=. -t '$(BUILD_TAG)' docker"; \
	fi

# Writes the text of CLAUDE.md into AGENTS.md; check-hygiene refuses the two when they differ.
instructions:
	python3 scripts/check_hygiene.py --render-agents --repo-root '$(CURDIR)'

check-hygiene:
	python3 scripts/check_hygiene.py $(HYGIENE_FLAGS)

check:
	@if [ "$(RUN_LINT_TYPECHECK)" = "1" ]; then $(MAKE) --no-print-directory check-hygiene; fi
	@set -eu; \
	digest="$$(docker image inspect --format '{{.Id}}' '$(IMAGE)' 2>/dev/null || true)"; \
	if [ -z "$$digest" ]; then \
		echo "ERDOS_IMAGE_UNAVAILABLE: pinned verifier image '$(IMAGE)' is not present locally; run 'make build-image HOST=<host>'" >&2; \
		exit 2; \
	fi; \
	cid="$(CHECK_CONTAINER_NAME)"; \
	if [ -z "$$cid" ]; then cid="corvis-math-check-$$$$"; fi; \
	cleanup() { \
		rc=$$?; \
		existing="$$(docker ps -aq --filter "name=^/$${cid}$$")" || exit 1; \
		if [ -n "$$existing" ]; then \
			docker rm -f $$existing >/dev/null || exit 1; \
		fi; \
		remaining="$$(docker ps -aq --filter "name=^/$${cid}$$")" || exit 1; \
		if [ -n "$$remaining" ]; then \
			echo "CHECK_CLEANUP_FAILED: container $$cid remains: $$remaining" >&2; \
			exit 1; \
		fi; \
		exit "$$rc"; \
	}; \
	trap cleanup EXIT INT TERM; \
	docker run --rm --init --name "$$cid" \
		--network=none --read-only --cap-drop=ALL --security-opt=no-new-privileges \
		--user "$$(id -u):$$(id -g)" \
		--cpus "$(CHECK_CPUS)" --memory "$(CHECK_MEMORY)" --memory-swap "$(CHECK_MEMORY)" \
		--label io.corvis.fleet.probe=session --label io.corvis.gh-runner=corvis-math \
		$(if $(CHECK_CGROUP_PARENT),--cgroup-parent=$(CHECK_CGROUP_PARENT),) \
		--tmpfs /tmp:rw,exec,nosuid,nodev \
		-v "$(CURDIR):/workspace:ro" \
		-w /workspace \
		-e "ERDOS_IMAGE_DIGEST=$$digest" \
		-e "PYTEST_XDIST_AUTO_NUM_WORKERS=$(CHECK_XDIST_WORKERS)" \
		-e "PYTHONDONTWRITEBYTECODE=1" \
		-e "PYTHONPATH=.:src" \
		-e "HOME=/tmp" \
		-e "UV_CACHE_DIR=/tmp/uv-cache" \
		-e "COVERAGE_FILE=/tmp/.coverage" \
		-e "RUFF_CACHE_DIR=/tmp/ruff-cache" \
		-e "MYPY_CACHE_DIR=/tmp/mypy-cache" \
		-e "RUN_LINT_TYPECHECK=$(RUN_LINT_TYPECHECK)" \
		-e "PYTEST_MARK_EXPR=$(PYTEST_MARK_EXPR)" \
		"$$digest" bash -lc 'set -euo pipefail; \
			printf "CHECK_IMAGE_DIGEST: %s\n" "$$ERDOS_IMAGE_DIGEST"; \
			printf "CHECK_CGROUP: %s\n" "$$(cat /proc/self/cgroup 2>/dev/null || true)"; \
			printf "CHECK_MEMORY_MAX: %s\n" "$$(cat /sys/fs/cgroup/memory.max 2>/dev/null || true)"; \
			printf "CHECK_CPU_MAX: %s\n" "$$(cat /sys/fs/cgroup/cpu.max 2>/dev/null || true)"; \
			uv sync --locked --check --no-install-project; \
			mark_args=(); \
			if [ -n "$$PYTEST_MARK_EXPR" ]; then mark_args=(-m "$$PYTEST_MARK_EXPR"); fi; \
			if [ "$$RUN_LINT_TYPECHECK" = "1" ]; then \
				ruff check src scripts tests; \
				mypy src scripts tests; \
				pytest -n auto -o addopts="" -o cache_dir=/tmp/.pytest_cache --cov=erdos_verifier --cov=scripts --cov-branch --cov-report= "$${mark_args[@]}" $(PYTEST_EXTRA_ARGS); \
				coverage report --include="src/erdos_verifier/*" --show-missing --fail-under=90; \
				coverage report --include="$(PROOF_REPLAY_SCRIPTS)" --show-missing --fail-under=80; \
			else \
				pytest -n auto -o addopts="" -o cache_dir=/tmp/.pytest_cache "$${mark_args[@]}" $(PYTEST_EXTRA_ARGS); \
			fi; \
			printf "CHECK_MEMORY_PEAK: %s\n" "$$(cat /sys/fs/cgroup/memory.peak 2>/dev/null || true)"; \
			printf "CHECK_MEMORY_EVENTS: %s\n" "$$(tr "\n" " " < /sys/fs/cgroup/memory.events 2>/dev/null || true)"'
	@echo "=== ALL CHECKS PASSED ==="

check-local:
	@if [ "$(RUN_LINT_TYPECHECK)" = "1" ]; then $(MAKE) --no-print-directory check-hygiene; fi
	@bash -euo pipefail -c '\
	export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=".:src" PYTEST_XDIST_AUTO_NUM_WORKERS="$(CHECK_XDIST_WORKERS)"; \
	mark_args=(); \
	if [ -n "$(PYTEST_MARK_EXPR)" ]; then mark_args=(-m "$(PYTEST_MARK_EXPR)"); fi; \
	if [ "$(RUN_LINT_TYPECHECK)" = "1" ]; then \
		uv run --locked --group dev ruff check src scripts tests; \
		uv run --locked --group dev mypy src scripts tests; \
		uv run --locked --group dev pytest -n auto -o addopts="" --cov=erdos_verifier --cov=scripts --cov-branch --cov-report= "$${mark_args[@]}" $(PYTEST_EXTRA_ARGS); \
		uv run --locked --group dev coverage report --include="src/erdos_verifier/*" --show-missing --fail-under=90; \
		uv run --locked --group dev coverage report --include="$(PROOF_REPLAY_SCRIPTS)" --show-missing --fail-under=80; \
	else \
		uv run --locked --group dev pytest -n auto -o addopts="" "$${mark_args[@]}" $(PYTEST_EXTRA_ARGS); \
	fi'
	@echo "=== ALL CHECKS PASSED ==="

publish:
	@set -eu; \
	changes="$$(git status --porcelain --untracked-files=all)" || { echo "PUBLISH_NO_REPOSITORY: git cannot inspect this checkout" >&2; exit 2; }; \
	test -z "$$changes" || { printf 'PUBLISH_UNCOMMITTED: commit or clean these files before publish:\n%s\n' "$$changes" >&2; exit 2; }; \
	command -v gh >/dev/null 2>&1 || { echo "PUBLISH_GH_MISSING: gh CLI is required for make publish" >&2; exit 2; }; \
	git fetch origin main; \
	git rebase origin/main; \
	sha="$$(git rev-parse HEAD)"; \
	ref="refs/heads/ci-check/$$sha"; \
	cleanup() { \
		rc=$$?; \
		found="$$(git ls-remote origin "$$ref")" || exit 1; \
		if [ -n "$$found" ]; then \
			git push origin --delete "$$ref" >/dev/null || exit 1; \
		fi; \
		remaining="$$(git ls-remote origin "$$ref")" || exit 1; \
		if [ -n "$$remaining" ]; then \
			echo "PUBLISH_CLEANUP_FAILED: $$ref still present on origin" >&2; \
			exit 1; \
		fi; \
		exit "$$rc"; \
	}; \
	trap cleanup EXIT INT TERM; \
	git push --force-with-lease origin "HEAD:$$ref"; \
	run_id=""; \
	i=0; \
	while [ "$$i" -lt 60 ]; do \
		run_id="$$(gh run list --commit "$$sha" --branch "ci-check/$$sha" --limit 10 --json databaseId,workflowName --jq '[.[] | select(.workflowName == "Check")][0].databaseId // empty' 2>/dev/null || true)"; \
		if [ -n "$$run_id" ]; then break; fi; \
		sleep 2; \
		i=$$((i + 1)); \
	done; \
	test -n "$$run_id" || { echo "PUBLISH_NO_RUN: timed out waiting for check.yml run for $$sha" >&2; exit 1; }; \
	gh run watch "$$run_id" --exit-status; \
	lean_run_id="$$(gh run list --commit "$$sha" --branch "ci-check/$$sha" --limit 10 --json databaseId,workflowName --jq '[.[] | select(.workflowName == "Lean Smoke")][0].databaseId // empty' 2>/dev/null || true)"; \
	if [ -n "$$lean_run_id" ]; then \
		gh run watch "$$lean_run_id" --exit-status; \
	fi; \
	git push origin "HEAD:refs/heads/main"

# One retained export's manifest entry as "<pinned image id> <directory>": the image that made
# the export, which a replay or a resume past its Lean step runs under, never IMAGE.
export-pin:
	@test -n "$(TARGET)" || $(EXPORT_USAGE)
	@$(EXPORT_PIN) && printf '%s\n' "$$pin"

# Regenerate one retained second-kernel export byte-exact under the image its manifest entry
# pins: the launcher runs exactly that image id or refuses ERDOS_IMAGE_UNAVAILABLE. The export
# is written into the entry's own directory, the run's one writable mount, and pulled back.
rehydrate:
	@test -n "$(TARGET)" || $(EXPORT_USAGE)
	$(EXPORT_PIN) && set -- $$pin && python3 scripts/run_in_container.py --host $(HOST) --cpus $(CPUS) --memory $(MEMORY) --timeout-seconds 1800 --image-digest "$$1" --writable-subdir "$$2" --rehydrate-export --pull-receipts --receipt-path $(EXPORT_MANIFEST) "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine export rehydrate --manifest $(EXPORT_MANIFEST) --repo-root /workspace --target-id '$(TARGET)'"

# Lock a retained campaign, rehydrate its pinned export under its sealed image digest, run
# host-side kernel-only verification (nanoda_bin + NDJSON closure + refs), write
# host_kernel_verification.json, and remove the bulk export again.
host-verify:
	@test -n "$(TARGET)" || $(EXPORT_USAGE)
	$(EXPORT_PIN) && set -- $$pin && python3 -m scripts.host_verify_campaign --host $(HOST) --cpus $(CPUS) --memory $(MEMORY) --timeout-seconds 1800 --image-digest "$$1" --campaign "$$2" --target-id "$(TARGET)" --manifest $(EXPORT_MANIFEST)



check-lean-shared:
	python3 scripts/run_in_container.py --host $(HOST) "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 scripts/verify_shared_lean.py"

solve:
	@test -n "$(SOLVER)" -a -n "$(KEY)" -a -n "$(PAYLOAD)" || { echo "Usage: make solve SOLVER=<id> KEY=<problem> PAYLOAD=<path> [HOST=local] [WORK_DIR=...] [OUT=...] [TIMEOUT=30] [MAX_MEMORY_MB=2048]" >&2; exit 2; }
	python3 -m scripts.host_launcher solve --host $(HOST) --cpus $(CPUS) --memory $(MEMORY) --solver "$(SOLVER)" --key "$(KEY)" --payload "$(PAYLOAD)" $(if $(WORK_DIR),--work-dir "$(WORK_DIR)",) $(if $(OUT),--out "$(OUT)",) $(if $(RUN_ID),--run-id "$(RUN_ID)",) $(if $(TIMEOUT),--timeout-seconds "$(TIMEOUT)",) $(if $(MAX_MEMORY_MB),--max-memory-mb "$(MAX_MEMORY_MB)",)



explore:
	@test -n "$(SCRIPT)" -a -n "$(KEY)" || { echo "Usage: make explore SCRIPT=<file> KEY=<problem> [HOST=local] [TOOL_IMAGE=lrat|leansms|flag] [RUN_ID=...] [INPUT_DIR=...] [ARGS='...'] [TIMEOUT=120] [MAX_MEMORY_MB=2048]" >&2; exit 2; }
	python3 -m scripts.host_launcher explore --host $(HOST) --cpus $(CPUS) --memory $(MEMORY) --script "$(SCRIPT)" --key "$(KEY)" $(if $(TOOL_IMAGE),--tool-image "$(TOOL_IMAGE)",) $(if $(RUN_ID),--run-id "$(RUN_ID)",) $(if $(INPUT_DIR),--input-dir "$(INPUT_DIR)",) $(if $(ARGS),--args="$(ARGS)",) $(if $(TIMEOUT),--timeout-seconds "$(TIMEOUT)",) $(if $(MAX_MEMORY_MB),--max-memory-mb "$(MAX_MEMORY_MB)",)

graph-tools-check:
	@case "$(TOOL)" in \
		lrat) $(MAKE) explore SCRIPT=scripts/graph_tools_lrat.py KEY=graph-tools-lrat TOOL_IMAGE=lrat HOST="$(HOST)" CPUS="$(CPUS)" MEMORY=16g TIMEOUT=600 MAX_MEMORY_MB=49152 $(if $(RUN_ID),RUN_ID="$(RUN_ID)",) $(if $(INPUT_DIR),INPUT_DIR="$(INPUT_DIR)",) $(if $(ARGS),ARGS="$(ARGS)",) ;; \
		leansms) $(MAKE) explore SCRIPT=scripts/graph_tools_leansms.py KEY=graph-tools-leansms TOOL_IMAGE=leansms HOST="$(HOST)" CPUS="$(CPUS)" MEMORY=16g TIMEOUT=600 MAX_MEMORY_MB=49152 $(if $(RUN_ID),RUN_ID="$(RUN_ID)",) $(if $(ARGS),ARGS="$(ARGS)",) ;; \
		flag) $(MAKE) explore SCRIPT=scripts/graph_tools_flag.py KEY=graph-tools-flag TOOL_IMAGE=flag HOST="$(HOST)" CPUS="$(CPUS)" MEMORY=32g TIMEOUT=600 MAX_MEMORY_MB=49152 $(if $(RUN_ID),RUN_ID="$(RUN_ID)",) $(if $(ARGS),ARGS="$(ARGS)",) ;; \
		*) echo "Usage: make graph-tools-check TOOL=lrat|leansms|flag [HOST=local] [RUN_ID=...] [INPUT_DIR=...] [ARGS='...']" >&2; exit 2 ;; \
	esac

solvers:
	python3 -m scripts.host_launcher solvers --host $(HOST) $(if $(SOLVER),--solver "$(SOLVER)",) $(if $(JSON),--json,)

prepare:
	@test -n "$(QUEUE)" -a -n "$(KEYS)" -a -n "$(FC_REV)" -a -n "$(RUN_ID)" || { echo "Usage: make prepare QUEUE=<ranked.json> KEYS=erdos:N,erdos:M FC_REV=<40-hex> RUN_ID=<new-run> [HOST=local] [TIMEOUT=120]" >&2; exit 2; }
	uv run --locked --only-group host python -m scripts.host_prepare --host $(HOST) --cpus $(CPUS) --memory $(MEMORY) --queue "$(QUEUE)" --keys "$(KEYS)" --revision "$(FC_REV)" --run-id "$(RUN_ID)" $(if $(TIMEOUT),--timeout-seconds "$(TIMEOUT)",)



hooks:
	git config core.hooksPath .githooks

worktree-new:
	@test -n "$(LABEL)" || { echo "WORKTREE_LABEL_REQUIRED: pass LABEL=<worktree-label>" >&2; exit 2; }
	git fetch origin main
	git worktree add --detach "../corvis-math-$(LABEL)" origin/main

worktree-publish: publish

worktree-remove:
	@test -n "$(LABEL)" || { echo "WORKTREE_LABEL_REQUIRED: pass LABEL=<worktree-label>" >&2; exit 2; }
	git worktree remove "../corvis-math-$(LABEL)"
