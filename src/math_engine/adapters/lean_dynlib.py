"""Single source of truth for opt-in Lean-SMT `libcvc5_cvc5.so` dynlib resolution and validation."""

from __future__ import annotations

import hashlib
import re
from pathlib import Path

from erdos_verifier.lean_audit import strip_lean_comments_and_strings
from erdos_verifier.lean_gate_cache import PINNED_SMT_DYNLIB, PINNED_SMT_DYNLIB_SHA256

CVC5_DYNLIB_REL_PATH = Path(".lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.so")

_SMT_IMPORT_RE = re.compile(r"(?m)^\s*(?:public\s+)?import\s+Smt(?:\.[A-Za-z0-9_.]+)?(?=\s|$)")


class SmtDynlibMissingError(RuntimeError):
    """Raised fail-closed when opt-in Lean-SMT requires `libcvc5_cvc5.so` and it is absent."""


def proof_requires_smt_dynlib(proof_source: str) -> bool:
    """Return True iff `proof_source` imports `Smt` outside comments and string literals."""
    stripped = strip_lean_comments_and_strings(proof_source)
    return _SMT_IMPORT_RE.search(stripped) is not None


def resolve_smt_dynlib(
    hammer_dir: Path | None,
    *,
    explicit_dynlib: Path | None = None,
) -> Path | None:
    """Return resolved non-symlink `libcvc5_cvc5.so` path if present, else None."""
    cand = (
        explicit_dynlib
        if explicit_dynlib is not None
        else (hammer_dir / CVC5_DYNLIB_REL_PATH if hammer_dir is not None else None)
    )
    if cand is None or cand.is_symlink() or not cand.is_file():
        return None
    return cand.resolve()


def resolve_proof_dynlibs(
    proof_source: str,
    hammer_dir: Path | None,
    *,
    require_smt: bool = False,
    explicit_dynlib: Path | None = None,
) -> tuple[Path, ...]:
    """Resolve required Lean dynlibs for `proof_source`; fail closed when SMT dynlib is absent."""
    if not (require_smt or proof_requires_smt_dynlib(proof_source)):
        return ()
    dynlib = resolve_smt_dynlib(hammer_dir, explicit_dynlib=explicit_dynlib)
    if dynlib is None:
        expected_path = (
            explicit_dynlib
            if explicit_dynlib is not None
            else (
                hammer_dir / CVC5_DYNLIB_REL_PATH
                if hammer_dir is not None
                else CVC5_DYNLIB_REL_PATH
            )
        )
        raise SmtDynlibMissingError(
            f"SMT_DYNLIB_MISSING: opt-in Lean-SMT requires regular non-symlink "
            f"libcvc5_cvc5.so at {expected_path}"
        )
    return (dynlib,)


def validate_dynlib_paths(dynlibs: tuple[Path, ...]) -> tuple[Path, ...]:
    """Verify every requested dynlib path is an existing regular non-symlink file."""
    validated: list[Path] = []
    for path in dynlibs:
        if (
            path.is_symlink() or not path.is_file() or path.resolve() != PINNED_SMT_DYNLIB
            or hashlib.sha256(path.read_bytes()).hexdigest() != PINNED_SMT_DYNLIB_SHA256
        ):
            raise SmtDynlibMissingError(
                f"SMT_DYNLIB_MISSING: requested dynlib is not the pinned regular library: {path}"
            )
        validated.append(path.resolve())
    return tuple(validated)
