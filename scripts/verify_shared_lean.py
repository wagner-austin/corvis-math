"""Clean-room shared Lean 4.33.1 library builder and ProofAudit.lean + leanchecker gate."""

from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path

from erdos_verifier.runner import discover_lean_library_paths


def verify_shared_lean_library(
    *,
    lean_dir: Path,
    lean_base_dir: Path = Path("/opt/erdos-lean"),
) -> int:
    """Compile `Conjectures.Shared.Basic`, run `ProofAudit.lean`, and replay via `leanchecker`."""
    lib_dirs = discover_lean_library_paths(lean_base_dir)
    with tempfile.TemporaryDirectory(prefix="shared-lean-audit-") as tmp:
        work = Path(tmp)
        shutil.copytree(lean_dir, work / "lean")
        root = work / "lean"
        lean_path = ":".join(str(p) for p in (root, *lib_dirs))
        env_prefix = ["env", f"LEAN_PATH={lean_path}"]

        steps = [
            (
                "compile Conjectures.Shared.Basic",
                [
                    *env_prefix,
                    "lean",
                    "-o",
                    str(root / "Conjectures" / "Shared" / "Basic.olean"),
                    "--root",
                    str(root),
                    str(root / "Conjectures" / "Shared" / "Basic.lean"),
                ],
            ),
            (
                "compile Conjectures",
                [
                    *env_prefix,
                    "lean",
                    "-o",
                    str(root / "Conjectures.olean"),
                    "--root",
                    str(root),
                    str(root / "Conjectures.lean"),
                ],
            ),
            (
                "run ProofAudit.lean",
                [
                    *env_prefix,
                    "lean",
                    "--root",
                    str(root),
                    str(root / "ProofAudit.lean"),
                ],
            ),
            (
                "replay Conjectures.Shared.Basic via stock leanchecker",
                [
                    *env_prefix,
                    "leanchecker",
                    "Conjectures.Shared.Basic",
                ],
            ),
        ]

        for label, cmd in steps:
            proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
            if proc.stdout:
                sys.stdout.write(proc.stdout)
            if proc.stderr:
                sys.stderr.write(proc.stderr)
            if proc.returncode != 0:
                sys.stderr.write(f"FAILED step {label!r} (exit {proc.returncode})\n")
                return proc.returncode
            if label == "run ProofAudit.lean" and "PROOF_AUDIT_SHARED_OK" not in proc.stdout:
                sys.stderr.write("FAILED ProofAudit.lean did not emit PROOF_AUDIT_SHARED_OK\n")
                return 1
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Compile and audit the shared Lean 4.33.1 Conjectures library."
    )
    parser.parse_args(list(argv) if argv is not None else [])
    repo_root = Path(__file__).resolve().parent.parent
    return verify_shared_lean_library(lean_dir=repo_root / "lean")


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
