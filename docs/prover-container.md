# Plain-Container Proof Start Recipe

One container image (`erdos-pilot-verifier:v4.33.1`, pinned by immutable image
ID), one mount layout, one internal Docker network for warm search over native
Streamable HTTP MCP, one checked-lemma file, and one final dual-kernel verifier
for all four model arms: **Gemini** (`agy`), **Codex** (`codex`), **Opus**
(`claude`), and **Fable** (`claude`). No custom prover loop, model adapter, or
socket bridge program is used.

## 1. Pre-run gate (independent reader)

Before any proof attempt, run the prior-art and semantic readback checklist in
a separate session that will not prove the target. Require `RUN_VERDICT: GO`
(`OPEN: YES`, `SAME_MEANING: YES`, `LEAN_SANITY: YES`).

## 2. Shared container and internal warm-search network

Start the two read-only warm-search services (`docker/warm-search/compose.yaml`)
on the `internal: true` Docker network `corvis-math-search` (zero published
host ports, zero external internet access for the search containers):

- LeanExplore MCP endpoint: `http://corvis-math-search-explore:8000/mcp`
- Loogle MCP endpoint: `http://corvis-math-search-loogle:8000/mcp`

Stage an empty per-run directory `$STAGE` (deleted on exit):

- **Mounted into the container:**
  - `$STAGE/workspace:/workspace:rw` — starts with `Statement.lean`, `lock.json`, and empty `Proof.lean`.
  - `$STATEMENT_DIR/Statement.lean:/workspace/Statement.lean:ro` and `$STATEMENT_DIR/lock.json:/workspace/lock.json:ro` — read-only lock overlay.
  - `$REPO/lemmas/CheckedLemmas.lean:/workspace/CheckedLemmas.lean:ro` — accepted reusable helper lemmas (Section 3).
  - `$STAGE/home:/home/prover:rw` — holds only this harness's isolated config (and login where file-based).
  - Read-only harness binary mount under `/opt/prover/`.
- **Not mounted:** the repository checkout, `receipts/`, SSH keys, GitHub credentials, `/var/run/docker.sock`, or any non-search MCP server.
- **Dual-network helper (stock Docker CLI only):** attach the container to both the default outbound bridge (for model API calls) and `corvis-math-search` (for local HTTP MCP):
  ```sh
  run_prover_container() {
    local cid
    cid="$(docker create --init \
      --read-only --cap-drop=ALL --security-opt=no-new-privileges:true \
      --user "$(id -u):$(id -g)" \
      --cpus 4 --memory 12g --memory-swap 12g --pids-limit 512 \
      --label io.corvis.fleet.probe=session \
      --tmpfs /tmp:rw,exec,nosuid,nodev,size=4g \
      -v "$STAGE/home:/home/prover:rw" \
      -v "$STAGE/workspace:/workspace:rw" \
      -v "$STATEMENT_DIR/Statement.lean:/workspace/Statement.lean:ro" \
      -v "$STATEMENT_DIR/lock.json:/workspace/lock.json:ro" \
      -v "$REPO/lemmas/CheckedLemmas.lean:/workspace/CheckedLemmas.lean:ro" \
      -w /workspace \
      -e HOME=/home/prover -e TMPDIR=/tmp \
      -e SSL_CERT_FILE=/etc/ssl/certs/ca-certificates.crt \
      "$@")"
    trap 'docker rm -f "'"$cid"'" >/dev/null 2>&1 || true' RETURN
    docker network connect corvis-math-search "$cid"
    docker start -a "$cid"
  }
  ```

## 3. Shared prompt and checked-lemma instruction

All four arms receive the same prompt naming `/workspace/Statement.lean`,
`/workspace/Proof.lean`, `/opt/erdos-lean`, the local MCP tools
(`lean_loogle`, `search_summary`, `get_source_code`), and this checked-lemma
rule:

> Before inventing a helper, inspect `/workspace/CheckedLemmas.lean`; reuse only a lemma whose hypotheses fit this goal by copying its declaration into `/workspace/Proof.lean` (never import `CheckedLemmas`; keep `/workspace/Statement.lean` unchanged).

`lemmas/CheckedLemmas.lean` contains 31 declarations (25 theorems and 6
definitions) extracted from proofs already verified by both Lean 4.33.1 and
`nanoda_bin` using only the three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`), each tagged with its source campaign and
receipt hashes.

## 4. One command per harness

### Login handling and token-renewal behavior

- **Claude (`claude`, Opus & Fable):** pass the leased setup token via
  `--env-file` (`CLAUDE_CODE_OAUTH_TOKEN`) and mount **no** `.credentials.json`.
  Copying `.credentials.json` into a throwaway container home causes OAuth
  token refresh inside the container to rotate and invalidate the host copy.
- **Gemini (`agy`):** verified unchanged on short runs (`TOK_CHANGED=no`), but
  bind-mount the leased token file directly (`:rw`) rather than copying so any
  OAuth refresh updates the leased profile in place without invalidating it.
- **Codex (`codex`):** verified unchanged on short runs (`TOK_CHANGED=no`), and
  similarly bind-mount the leased `auth.json` directly (`:rw`) so any token
  refresh persists to the leased profile rather than leaving it stale.

### Gemini (`agy`)

Write `$STAGE/home/.gemini/config/mcp_config.json` with `"serverUrl"` entries
for `http://corvis-math-search-explore:8000/mcp` and
`http://corvis-math-search-loogle:8000/mcp`, and copy
`docker/prover/pilot-prover.md` to
`$STAGE/home/.gemini/config/agents/pilot-prover.md`:

```sh
run_prover_container \
  -v "$AGY_BIN:/opt/prover/agy:ro" \
  -v "$AGY_TOKEN:/home/prover/.gemini/antigravity-cli/antigravity-oauth-token-unified:rw" \
  "$VERIFIER_IMAGE" \
  /opt/prover/agy --no-server --disable-slash-commands --agent pilot-prover \
    --model "Gemini Helium (Medium)" --dangerously-skip-permissions \
    --print-timeout "${TIMEOUT}s" --output-format stream-json -p "$PROMPT"
```

### Codex (`codex`)

Write `$STAGE/home/.codex/config.toml` with `web_search = "disabled"`,
`[features] multi_agent = false`, and `url = "http://corvis-math-search-{explore,loogle}:8000/mcp"`
with `required = true`. Mount the static musl `bin/` directory (`codex` and
sibling `codex-code-mode-host`):

```sh
run_prover_container \
  -e CODEX_HOME=/home/prover/.codex \
  -v "$CODEX_AUTH:/home/prover/.codex/auth.json:rw" \
  -v "$CODEX_BIN_DIR:/opt/prover/codex-bin:ro" \
  "$VERIFIER_IMAGE" \
  timeout "${TIMEOUT}s" /opt/prover/codex-bin/codex exec \
    --ephemeral --skip-git-repo-check --disable code_mode \
    --dangerously-bypass-approvals-and-sandbox -C /workspace "$PROMPT"
```

### Opus (`claude`)

Write `$STAGE/home/mcp_config.json` with `"type": "http"` and `"url"` entries
for both endpoints, and pass `CLAUDE_CODE_OAUTH_TOKEN` via a mode-600
`--env-file` (deleted on exit):

```sh
run_prover_container \
  --env-file "$CLAUDE_ENV_FILE" \
  -v "$CLAUDE_BIN:/opt/prover/claude:ro" \
  "$VERIFIER_IMAGE" \
  timeout "${TIMEOUT}s" /opt/prover/claude -p \
    --model opus --effort high \
    --mcp-config /home/prover/mcp_config.json --strict-mcp-config \
    --disallowedTools WebSearch,WebFetch \
    --permission-mode bypassPermissions --no-session-persistence "$PROMPT"
```

### Fable (`claude`)

Identical to Opus except `--model`:

```sh
run_prover_container \
  --env-file "$CLAUDE_ENV_FILE" \
  -v "$CLAUDE_BIN:/opt/prover/claude:ro" \
  "$VERIFIER_IMAGE" \
  timeout "${TIMEOUT}s" /opt/prover/claude -p \
    --model fable --effort high \
    --mcp-config /home/prover/mcp_config.json --strict-mcp-config \
    --disallowedTools WebSearch,WebFetch \
    --permission-mode bypassPermissions --no-session-persistence "$PROMPT"
```

### Lines that differ between harnesses (and why)

| Difference | Harness | Reason |
| --- | --- | --- |
| `--agent pilot-prover`, `serverUrl` in `mcp_config.json`, `--no-server` | Gemini (`agy`) | `agy` disables web tools via agent frontmatter (`tools:` allowlist), uses `serverUrl` for HTTP MCP, and runs standalone with `--no-server`. |
| `CODEX_HOME`, `config.toml` (`url`), `bin/` dir mount, `--disable code_mode` | Codex (`codex`) | `codex` reads HTTP MCP and `web_search = "disabled"` from `config.toml` and resolves sibling helper binaries relative to its directory. |
| `--env-file` (`CLAUDE_CODE_OAUTH_TOKEN`), `--mcp-config --strict-mcp-config`, `--disallowedTools WebSearch,WebFetch`, `--model opus\|fable` | Opus / Fable (`claude`) | `claude` accepts OAuth token via env var (avoiding `.credentials.json` rotation), configures HTTP MCP and tool disables via CLI flags, and switches between Opus and Fable with `--model`. |
| `--print-timeout` vs `timeout` | Gemini vs Codex/Claude | `agy` has a built-in `--print-timeout` flag; `codex` and `claude` use GNU `timeout`. |

## 5. Offline execution and final dual-kernel check (unchanged)

After the model finishes, review its command log for any unintended web fetches
and note any hit beside the result. Any model-written search program runs
strictly offline via `scripts/run_in_container.py` (`--network=none`), and
every candidate `Proof.lean` is checked independently inside `--network=none`
`erdos-pilot-verifier:v4.33.1` using `scripts/check_proof.py` (Lean 4.33.1 +
`nanoda_bin`, 3 standard axioms only, zero `sorry`):

```sh
python3 scripts/run_in_container.py --host local --image-digest "$VERIFIER_IMAGE" \
  --ro-input-dir "$OUT_DIR" --writable-subdir "campaigns/$SLUG" --pull-receipts \
  "PYTHONPATH=src /opt/venv/bin/python3 scripts/check_proof.py \
    --project /input --lock-sha256 $LOCK_SHA --proof-sha256 $PROOF_SHA \
    --out /workspace/campaigns/$SLUG/check"
```
