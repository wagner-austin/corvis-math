"""Targeted immutable source capture and offline preparation through the shared host launcher."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import shlex
import shutil
import tempfile
from pathlib import Path

from scripts.host_catalog_fetch import CaptureMetadata, fetch_to_cache
from scripts.host_launcher import (
    REPO_ROOT,
    RUNNER_SCRIPT,
    _copy_regular_file,
    _invoke_container,
    resolve_git_provenance,
    sanitize_key_segment,
)


def _captured_metadata(metadata: CaptureMetadata) -> dict[str, object]:
    return {
        "url": metadata["url"], "status_code": metadata["status_code"],
        "body_file": metadata["body_file"], "body_sha256": metadata["body_sha256"],
        "retrieved_utc": metadata["retrieved_utc"],
    }


def capture_selected_sources(
    *, queue_path: Path, keys: tuple[str, ...], revision: str, cache_dir: Path,
    declarations: dict[str, str],
) -> Path:
    """Capture selected numbered files and original pages; all parsing occurs offline."""
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise ValueError("Source revision must be an immutable 40-hex commit")
    if not keys or len(keys) != len(set(keys)):
        raise ValueError("Select at least one unique Erdos key")
    if set(declarations) - set(keys):
        raise ValueError("Declaration selection names an unselected problem")
    for key in keys:
        if not re.fullmatch(r"erdos:[1-9][0-9]{0,4}", key):
            raise ValueError(f"Invalid Erdos key: {key}")
    capture_dir = Path(tempfile.mkdtemp(prefix="capture-", dir=cache_dir))
    selections: list[dict[str, object]] = []
    for key in keys:
        number = key.split(":")[1]
        lean_url = (
            "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
            f"{revision}/FormalConjectures/ErdosProblems/{number}.lean"
        )
        lean, _ = fetch_to_cache(
            venue_id="formal_conjectures", url=lean_url, cache_dir=capture_dir,
        )
        informal, _ = fetch_to_cache(
            venue_id="erdos_problems", url=f"https://www.erdosproblems.com/{number}",
            cache_dir=capture_dir,
        )
        selections.append({
            "problem_key": key, "declaration": declarations.get(key, f"erdos_{number}"),
            "lean": _captured_metadata(lean), "informal": _captured_metadata(informal),
        })
    bundle = {
        "schema_version": 1, "upstream_revision": revision,
        "queue_file_sha256": hashlib.sha256(queue_path.read_bytes()).hexdigest(),
        "selections": selections,
    }
    output = capture_dir / "bundle.json"
    output.write_text(json.dumps(bundle, indent=2) + "\n", encoding="utf-8")
    return output


def launch_prepare(
    *, queue_path: Path, keys: tuple[str, ...], revision: str, run_id: str,
    host: str = "local", timeout_seconds: float = 120.0,
    declarations: dict[str, str] | None = None, cache_dir: Path,
    cpus: str = "4", memory: str = "8g", repo_root: Path = REPO_ROOT,
    runner_script: Path = RUNNER_SCRIPT,
) -> int:
    """Fetch on the host, then compile and retain evidence inside an offline pinned container."""
    safe_run = sanitize_key_segment(run_id)
    if not math.isfinite(timeout_seconds) or timeout_seconds <= 0:
        raise ValueError("Preparation budget must be positive and finite")
    work = f"campaigns/source-preparation/{safe_run}"
    output = repo_root / work
    if output.exists() or output.is_symlink():
        raise FileExistsError(f"Preparation run already exists: {output}")
    head, dirty, diff_sha = resolve_git_provenance(repo_root)
    cache_dir.mkdir(parents=True, exist_ok=True)
    capture = capture_selected_sources(
        queue_path=queue_path, keys=keys, revision=revision, cache_dir=cache_dir,
        declarations=declarations or {},
    )
    with tempfile.TemporaryDirectory(prefix="prepare-input-", dir=cache_dir) as temp:
        stage = Path(temp)
        _copy_regular_file(queue_path, stage / "queue.json")
        shutil.copytree(capture.parent, stage / "capture")
        inner = (
            "PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=src python3 -m math_engine prepare "
            "--queue /input/queue.json --capture /input/capture/bundle.json "
            f"--out-dir /workspace/{shlex.quote(work)}/result --head-sha {head} "
            f"--timeout-seconds {timeout_seconds}"
        )
        if dirty:
            inner += f" --source-dirty --source-diff-sha256 {diff_sha}"
        return _invoke_container(
            runner_script=runner_script, host=host, cpus=cpus, memory=memory,
            timeout_seconds=math.ceil(timeout_seconds) + 30, inner_cmd=inner,
            writable_subdir=work, pull_receipts=True, ro_input_dir=stage,
        )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--queue", type=Path, required=True)
    parser.add_argument("--keys", required=True, help="Comma-separated erdos:N identities")
    parser.add_argument("--revision", required=True, help="Exact upstream commit in pinned image")
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--host", default="local")
    parser.add_argument("--timeout-seconds", type=float, default=120.0)
    parser.add_argument("--cpus", default="4")
    parser.add_argument("--memory", default="8g")
    parser.add_argument("--declaration", action="append", default=[], metavar="erdos:N=theorem")
    parser.add_argument("--cache-dir", type=Path,
                        default=Path.home() / ".cache/erdos-pilot/source-preparation")
    args = parser.parse_args()
    declarations: dict[str, str] = {}
    for value in args.declaration:
        key, separator, declaration = value.partition("=")
        if not separator or not declaration or key in declarations:
            parser.error("--declaration requires a unique erdos:N=theorem pair")
        declarations[key] = declaration
    return launch_prepare(
        queue_path=args.queue, keys=tuple(args.keys.split(",")), revision=args.revision,
        run_id=args.run_id, host=args.host, timeout_seconds=args.timeout_seconds,
        declarations=declarations, cache_dir=args.cache_dir, cpus=args.cpus, memory=args.memory,
    )


if __name__ == "__main__":
    raise SystemExit(main())
