# Shared local mathematical search

This deployment serves read-only lemma search only. Each proof retains its own
Lean project and independent dual-kernel check (`scripts/check_proof.py`).

The sole start recipe is `docker/warm-search/compose.yaml`. LeanExplore 1.3.0
offers stdio; `mcp-proxy` 0.15.4 keeps that process alive over Streamable HTTP
with `--allowed-host=corvis-math-search-explore:8000`. Lean LSP MCP 0.33.0
serves Loogle through its native Streamable HTTP mode with every other tool
disabled. Both services attach only to the `internal: true` Docker network
`corvis-math-search`; neither publishes a host port and neither can reach the
internet.

Third-party tools: [LeanExplore](https://github.com/lean-explore/lean-explore)
(Apache-2.0), [Lean LSP MCP](https://github.com/oOo0oOo/lean-lsp-mcp) (MIT),
[Loogle](https://github.com/nomeata/loogle) (Apache-2.0),
[mcp-proxy](https://github.com/sparfenyuk/mcp-proxy) (MIT), and Docker Compose
(Apache-2.0).

Build the bridge overlay images separately and record their immutable IDs in
`docker/warm-search/images.env`:

```sh
docker build --target explore --build-arg BASE_IMAGE=<lean-explore-base> -t corvis-math-search-explore:1.3.0 docker/warm-search
docker build --target loogle --build-arg BASE_IMAGE=<lean-lsp-base> -t corvis-math-search-loogle:0.33.0 docker/warm-search
docker image inspect --format '{{.Id}}' corvis-math-search-explore:1.3.0
docker image inspect --format '{{.Id}}' corvis-math-search-loogle:0.33.0
```

Set `EXPLORE_DATA`, `EXPLORE_HF`, `LOOGLE_DATA`, and `LOOGLE_PROJECT` in
`docker/warm-search/images.env` (the Loogle index is keyed to `/project`, so
keep that read-only mount path and prebuilt Mathlib index). Validate and start:

```sh
docker compose --env-file docker/warm-search/images.env -f docker/warm-search/compose.yaml config --quiet
docker compose --env-file docker/warm-search/images.env -f docker/warm-search/compose.yaml up -d --no-build --pull never
```

Containers attached to `corvis-math-search` connect directly over Streamable
HTTP MCP (see [docs/prover-container.md](prover-container.md)):

- `http://corvis-math-search-explore:8000/mcp`
- `http://corvis-math-search-loogle:8000/mcp`

Stop explicitly with:

```sh
docker compose --env-file docker/warm-search/images.env -f docker/warm-search/compose.yaml down
```
