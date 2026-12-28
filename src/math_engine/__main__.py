"""Module entrypoint enabling `python3 -m math_engine ...` execution."""

from __future__ import annotations

from collections.abc import Sequence

from math_engine.cli import main


def run(argv: Sequence[str] | None = None) -> int:
    """Execute the canonical `math-engine` CLI and return its POSIX exit status."""
    return main(argv)


if __name__ == "__main__":
    raise SystemExit(run())
