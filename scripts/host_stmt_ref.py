"""Host-owned trusted statement-only and core-primitives NDJSON reference exporters (g2, B1-k, s1).

Builds Lean 4 `lean4export` references strictly from host-owned inputs (sealed `Statement.lean`
or pinned `Init` kernel-trusted constants) inside fresh `--network=none --read-only` containers
with zero scratch or model mounts — or locally ONLY when `lean` / `lean4export` match their
pinned SHA-256 digests and `/opt/erdos-lean` pins its toolchain & lake-manifest.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import secrets
import shlex
import shutil
import sys
import tempfile
import time
from collections.abc import Mapping, Sequence
from pathlib import Path
from typing import Final

from scripts.host_lean_driver import (
    DriverBundle,
    ensure_src_on_path,
    resolve_statement_rel_paths,
    snapshot_driver,
    statement_compile_command,
    statement_export_command,
    statement_input,
    statement_module_names,
)
from scripts.host_stmt_exec import run_pinned_export_container, run_tree_bounded

_PINNED_DIGEST_RE: Final[re.Pattern[str]] = re.compile(r"^sha256:[0-9a-f]{64}$")
_DEFAULT_CACHE_DIR: Final[Path] = (
    Path.home() / ".cache" / "corvis-math" / "statement_ref_exports"
)
_DEFAULT_CORE_CACHE_DIR: Final[Path] = (
    Path.home() / ".cache" / "corvis-math" / "core_primitives_exports"
)
_LEAN_BASE_DIR: Final[Path] = Path("/opt/erdos-lean")

# Pinned verifier image digest -> expected nanoda_bin SHA-256 (all built from nanoda_lib@3a240721).
PINNED_IMAGE_DIGEST_NATIVE_PROOF: Final[str] = (
    "sha256:ecd3c5ecbdf3406262128be5274b118b4ed0c8604ef5fdf6ed899ef67f4e9ba8"
)
PINNED_IMAGE_DIGEST_XDIST: Final[str] = (
    "sha256:cd62767b2a1a08ab6efaf49a1345adbd838ab57c070f9a1b04ea48d548f94739"
)
PINNED_IMAGE_DIGEST_UV: Final[str] = (
    "sha256:b704dc91b00f6e3261dad65623b36e5aac2f2068de27644ce11faf63f7b2f2ea"
)
PINNED_IMAGE_DIGEST_BASE: Final[str] = (
    "sha256:6b2f6f748f9011cbd0697d537de653aa39428a20580d57f53e8d7cf0d864aac5"
)
PINNED_NANODA_BIN_SHA256: Final[str] = (
    "6116acfd96a23d52397a4e424c7c5d262f91028262d05dad4c8c833e84aa802f"
)
PINNED_RETAINED_NANODA_BIN_SHA256: Final[str] = (
    "e4be41c6c79e1e33f9abd4217a45fae1fd59419d161518c6dde47c29807f94a0"
)
PINNED_IMAGE_NANODA_SHA256: Final[Mapping[str, str]] = {
    PINNED_IMAGE_DIGEST_NATIVE_PROOF: PINNED_NANODA_BIN_SHA256,
    PINNED_IMAGE_DIGEST_XDIST: PINNED_NANODA_BIN_SHA256,
    PINNED_IMAGE_DIGEST_UV: PINNED_RETAINED_NANODA_BIN_SHA256,
    PINNED_IMAGE_DIGEST_BASE: PINNED_RETAINED_NANODA_BIN_SHA256,
}
PINNED_LEAN4EXPORT_SHA256: Final[str] = (
    "805ab4cc6a88dcef109644d201c3142261f524aecaf58b04913a9f029e21e9b5"
)
PINNED_LEAN_BIN_SHA256: Final[str] = (
    "674e7425922f6c337df38afb90d0ea81903e99edd1eb57a13520dafa6b82b7ca"
)
# Checked-in content digest of `lean4export Init -- <37 kernel-trusted constants>` in pinned image.
PINNED_CORE_REF_SHA256: Final[str] = (
    "3b55fc6bc7bcada1c470d17c0bdcddd836ed055d959646e60ca95ae176e6502a"
)
_CORE_PRIMITIVE_DECLS: Final[tuple[str, ...]] = (
    "propext", "Classical.choice", "Quot.sound",
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    "Eq", "eagerReduce",
    "Nat", "Nat.zero", "Nat.succ",
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.mod", "Nat.div",
    "Nat.beq", "Nat.ble", "Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "Nat.log2",
    "Bool", "Bool.true", "Bool.false",
    "Char", "Char.ofNat",
    "List", "List.nil", "List.cons",
    "String", "String.ofList",
)


class HostVerificationError(RuntimeError):
    """Raised fail-closed when host-side kernel-only verification fails."""


def sha256_regular_file(path: Path) -> str:
    """Compute SHA-256 of a regular non-symlink file, failing closed otherwise."""
    if path.is_symlink() or not path.is_file():
        raise HostVerificationError(f"Expected regular file: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_expected_nanoda_sha256(image_ref: str | None) -> str:
    """Resolve the pinned nanoda_bin SHA-256 bound to image_ref (or ERDOS_IMAGE_DIGEST)."""
    active_image = image_ref if image_ref is not None else os.environ.get("ERDOS_IMAGE_DIGEST")
    if active_image is None:
        return PINNED_NANODA_BIN_SHA256
    expected = PINNED_IMAGE_NANODA_SHA256.get(active_image)
    if expected is None:
        raise HostVerificationError(
            f"Unpinned verifier image digest for local nanoda_bin: {active_image!r}"
        )
    return expected


def resolve_pinned_local_binary(name: str, expected_sha256: str) -> str | None:
    """Return local PATH binary iff it matches its pinned SHA-256; fail closed on mismatch."""
    found = shutil.which(name)
    if found is None:
        return None
    resolved = Path(found).resolve()
    actual = sha256_regular_file(resolved)
    if actual != expected_sha256:
        raise HostVerificationError(
            f"Unpinned local binary {name!r} at {resolved}: "
            f"sha256={actual}, expected={expected_sha256}"
        )
    return str(resolved)


def require_pinned_digest(image_ref: str | None, *, purpose: str) -> str:
    """Require an immutable `sha256:<64-hex>` image digest before launching a container."""
    if image_ref is None or _PINNED_DIGEST_RE.fullmatch(image_ref) is None:
        raise HostVerificationError(
            f"{purpose} requires an immutable pinned sha256:<64-hex> digest, got {image_ref!r}"
        )
    return image_ref


def _resolve_pinned_env_key(*, host: str, image_ref: str | None, purpose: str) -> str:
    """Return pinned image digest OR pinned local Lean/Mathlib environment hash (never unpinned)."""
    if image_ref is not None:
        return require_pinned_digest(image_ref, purpose=purpose)
    if host != "local":
        return require_pinned_digest(image_ref, purpose=purpose)
    tc_path = _LEAN_BASE_DIR / "lean-toolchain"
    mf_path = _LEAN_BASE_DIR / "lake-manifest.json"
    if not (_LEAN_BASE_DIR.is_dir() and tc_path.is_file() and mf_path.is_file()):
        raise HostVerificationError(
            f"{purpose}: local mode requires pinned /opt/erdos-lean toolchain & lake-manifest.json"
        )
    tc_sha = sha256_regular_file(tc_path)
    mf_sha = sha256_regular_file(mf_path)
    pin_blob = f"{tc_sha}\n{mf_sha}\n{PINNED_LEAN_BIN_SHA256}\n{PINNED_LEAN4EXPORT_SHA256}\n"
    return "local-pinned:" + hashlib.sha256(pin_blob.encode()).hexdigest()


def _statement_files_digest(
    live_campaign_dir: Path, stmt_rels: Sequence[str]
) -> tuple[str, list[tuple[str, Path]]]:
    resolved_live = live_campaign_dir.resolve()
    pairs: list[tuple[str, Path]] = []
    h = hashlib.sha256()
    for rel in sorted(dict.fromkeys(stmt_rels)):
        rel_p = Path(rel)
        if rel_p.is_absolute() or ".." in rel_p.parts:
            raise HostVerificationError(f"Unsafe statement_relative_paths entry: {rel!r}")
        raw = live_campaign_dir / rel_p
        full = raw.resolve()
        if raw.is_symlink() or not full.is_file():
            raise HostVerificationError(f"Sealed statement file missing or symlink: {rel}")
        if not full.is_relative_to(resolved_live):
            raise HostVerificationError(f"Sealed statement file escapes campaign dir: {rel}")
        file_sha = hashlib.sha256(full.read_bytes()).hexdigest()
        h.update(f"{rel}:{file_sha}\n".encode())
        pairs.append((rel, full))
    return h.hexdigest(), pairs


def compute_canonical_statement_sha256(
    live_campaign_dir: Path, spec_dict: dict[str, object]
) -> str:
    """Return SHA-256 of the host-owned statement file matching `canonical_module`."""
    cmod = str(spec_dict.get("canonical_module") or "Statement").strip()
    stmt_rels = resolve_statement_rel_paths(spec_dict)
    _, stmt_pairs = _statement_files_digest(live_campaign_dir, stmt_rels)
    for rel, full in stmt_pairs:
        if ".".join(Path(rel).with_suffix("").parts) == cmod:
            return sha256_regular_file(full)
    raise HostVerificationError(
        f"Canonical module {cmod!r} not found in sealed statement_relative_paths"
    )


def _cache_meta_matches(
    ndjson_path: Path, meta_path: Path, expected: Mapping[str, object]
) -> bool:
    if any(p.is_symlink() or not p.is_file() for p in (ndjson_path, meta_path)):
        return False
    try:
        meta: object = json.loads(meta_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return False
    return (
        isinstance(meta, dict)
        and all(meta.get(k) == v for k, v in expected.items())
        and sha256_regular_file(ndjson_path) == meta.get("ndjson_sha256")
    )


def _atomic_write_cache(
    ndjson_path: Path, meta_path: Path, tmp_nd: Path, meta: Mapping[str, object]
) -> None:
    tmp_meta = meta_path.with_name(f".{meta_path.name}.{secrets.token_hex(4)}.tmp")
    tmp_meta.write_text(json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(tmp_nd, ndjson_path)
    os.replace(tmp_meta, meta_path)


def _local_lean_lib_dirs(lean_base: Path) -> list[Path]:
    lib_dirs = [lean_base / ".lake" / "build" / "lib" / "lean"]
    pkgs = lean_base / ".lake" / "packages"
    if pkgs.is_dir():
        lib_dirs.extend(sorted(p for p in pkgs.glob("*/.lake/build/lib/lean") if p.is_dir()))
    return lib_dirs


def _run_pinned_export_container(
    *,
    host: str,
    pinned: str,
    inner_cmd: str,
    timeout_seconds: int,
    purpose: str,
    input_files: Sequence[tuple[str, bytes]] | None = None,
) -> bytes:
    return run_pinned_export_container(
        host=host, pinned=pinned, inner_cmd=inner_cmd, timeout_seconds=timeout_seconds,
        purpose=purpose, input_files=input_files, error_cls=HostVerificationError,
    )


def _run_statement_reference_export(
    *,
    stmt_pairs: Sequence[tuple[str, Path]],
    driver: DriverBundle,
    statement_sha256: str,
    canonical_module: str,
    canonical_prop: str,
    host: str,
    image_ref: str | None,
    timeout_seconds: int,
) -> bytes:
    stmt_rels = [rel for rel, _ in stmt_pairs]
    try:
        input_files = statement_input(stmt_pairs, driver, statement_sha256)
    except ValueError as exc:
        raise HostVerificationError(str(exc)) from exc
    local_lean = (
        resolve_pinned_local_binary("lean", PINNED_LEAN_BIN_SHA256) if host == "local" else None
    )
    local_exp = (
        resolve_pinned_local_binary("lean4export", PINNED_LEAN4EXPORT_SHA256)
        if host == "local" else None
    )
    if local_lean is not None and local_exp is not None and _LEAN_BASE_DIR.is_dir():
        with tempfile.TemporaryDirectory(prefix="corvis-stmt-ref-") as td:
            sdir = Path(td)
            for rel, data in input_files:
                dst = sdir / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(data)
            env = dict(
                os.environ,
                LEAN_PATH=":".join(str(p) for p in (sdir, *_local_lean_lib_dirs(_LEAN_BASE_DIR))),
                PYTHONPATH=str(sdir / "_driver"),
            )
            local_imports = statement_module_names(stmt_rels)
            deadline = time.monotonic() + float(timeout_seconds)
            for rel in stmt_rels:
                olean = sdir / Path(rel).with_suffix(".olean")
                olean.parent.mkdir(parents=True, exist_ok=True)
                c_rc, c_out, c_err = run_tree_bounded(
                    statement_compile_command(
                        sdir, rel, local_imports=local_imports, python_executable=sys.executable
                    ),
                    timeout_seconds=max(0.0, deadline - time.monotonic()),
                    env=env,
                )
                if c_rc != 0:
                    detail = (c_err or c_out).decode("utf-8", errors="replace").strip()[-240:]
                    raise HostVerificationError(
                        f"Sealed statement compile failed (rc={c_rc}): {detail}"
                    )
            e_rc, e_out, e_err = run_tree_bounded(
                [local_exp, canonical_module, "--", canonical_prop],
                timeout_seconds=max(0.0, deadline - time.monotonic()),
                env=env,
            )
            if e_rc != 0 or not e_out.strip():
                raise HostVerificationError(
                    f"Sealed statement lean4export failed (rc={e_rc}): "
                    f"{e_err.decode('utf-8', errors='replace').strip()[:240]}"
                )
            return e_out

    pinned = require_pinned_digest(image_ref, purpose="Statement reference export container")
    return _run_pinned_export_container(
        host=host, pinned=pinned,
        inner_cmd=statement_export_command(stmt_rels, canonical_module, canonical_prop),
        timeout_seconds=timeout_seconds,
        purpose="Statement reference export container", input_files=input_files,
    )


def export_sealed_statement_reference(
    *,
    live_campaign_dir: Path,
    spec_dict: dict[str, object],
    host: str,
    image_ref: str | None,
    repo_root: Path,
    cache_dir: Path | None = None,
    timeout_seconds: int = 180,
) -> Path:
    """Return a host-verified cached reference NDJSON built ONLY from sealed `Statement.lean`."""
    cmod = str(spec_dict.get("canonical_module") or "Statement").strip()
    cprop = str(spec_dict.get("canonical_prop") or "").strip()
    if not cmod or not cprop:
        raise HostVerificationError("Host spec.json missing canonical_module or canonical_prop")
    stmt_rels = resolve_statement_rel_paths(spec_dict)
    stmt_sha, stmt_pairs = _statement_files_digest(live_campaign_dir, stmt_rels)
    driver = snapshot_driver(repo_root)
    env_key = _resolve_pinned_env_key(
        host=host, image_ref=image_ref, purpose="Statement reference export"
    )
    cache_key = hashlib.sha256(
        f"{cmod}\n{cprop}\n{stmt_sha}\n{env_key}\n{driver.sha256}\n".encode()
    ).hexdigest()

    active_cache = cache_dir if cache_dir is not None else _DEFAULT_CACHE_DIR
    active_cache.mkdir(parents=True, exist_ok=True)
    ndjson_path = active_cache / f"{cache_key}.ndjson"
    meta_path = active_cache / f"{cache_key}.meta.json"
    expected_meta: dict[str, object] = {
        "cache_key": cache_key, "statement_sha256": stmt_sha,
        "native_driver_sha256": driver.sha256,
        "image_digest": env_key, "canonical_module": cmod, "canonical_prop": cprop,
    }
    ensure_src_on_path(repo_root)
    from erdos_verifier.ndjson_parse import (
        ExportCertificateError,
        dotted_to_segments,
        parse_lean4export_ndjson,
    )

    cprop_segs = dotted_to_segments(cprop)
    if _cache_meta_matches(ndjson_path, meta_path, expected_meta):
        try:
            if cprop_segs in parse_lean4export_ndjson(ndjson_path).decls:
                return ndjson_path
        except ExportCertificateError:
            pass

    ndjson_bytes = _run_statement_reference_export(
        stmt_pairs=stmt_pairs, canonical_module=cmod, canonical_prop=cprop,
        driver=driver, statement_sha256=stmt_sha,
        host=host, image_ref=image_ref, timeout_seconds=timeout_seconds,
    )
    tmp_nd = active_cache / f".{cache_key}.{secrets.token_hex(4)}.ndjson.tmp"
    tmp_nd.write_bytes(ndjson_bytes)
    try:
        parsed = parse_lean4export_ndjson(tmp_nd)
    except ExportCertificateError as exc:
        tmp_nd.unlink(missing_ok=True)
        raise HostVerificationError(f"Rebuilt statement reference failed parsing: {exc}") from exc
    if cprop_segs not in parsed.decls:
        tmp_nd.unlink(missing_ok=True)
        raise HostVerificationError(
            f"Rebuilt statement reference missing sealed declaration {cprop!r}"
        )
    _atomic_write_cache(
        ndjson_path, meta_path, tmp_nd, {**expected_meta, "ndjson_sha256": parsed.sha256}
    )
    return ndjson_path


def _run_core_primitives_export(
    *, host: str, image_ref: str | None, timeout_seconds: int
) -> bytes:
    local_exp = (
        resolve_pinned_local_binary("lean4export", PINNED_LEAN4EXPORT_SHA256)
        if host == "local" else None
    )
    if local_exp is not None and _LEAN_BASE_DIR.is_dir():
        env = dict(
            os.environ, LEAN_PATH=":".join(str(p) for p in _local_lean_lib_dirs(_LEAN_BASE_DIR))
        )
        e_rc, e_out, e_err = run_tree_bounded(
            [local_exp, "Init", "--", *_CORE_PRIMITIVE_DECLS],
            timeout_seconds=float(timeout_seconds),
            env=env,
        )
        if e_rc != 0 or not e_out.strip():
            raise HostVerificationError(
                f"Core primitives lean4export failed (rc={e_rc}): "
                f"{e_err.decode('utf-8', errors='replace').strip()[:240]}"
            )
        return e_out

    pinned = require_pinned_digest(image_ref, purpose="Core primitives export container")
    decl_args = " ".join(shlex.quote(d) for d in _CORE_PRIMITIVE_DECLS)
    inner_cmd = (
        'set -euo pipefail; LP="/opt/erdos-lean/.lake/build/lib/lean"; '
        'for p in /opt/erdos-lean/.lake/packages/*/.lake/build/lib/lean; do '
        '[ -d "$p" ] && LP="$LP:$p"; done; '
        f'LEAN_PATH="$LP" lean4export Init -- {decl_args}'
    )
    return _run_pinned_export_container(
        host=host, pinned=pinned, inner_cmd=inner_cmd,
        timeout_seconds=timeout_seconds, purpose="Core primitives export container",
    )


def export_core_primitives_reference(
    *,
    host: str,
    image_ref: str | None,
    repo_root: Path,
    cache_dir: Path | None = None,
    timeout_seconds: int = 180,
) -> Path:
    """Return NDJSON of Lean's 37 kernel-trusted constants verified against repo-pinned SHA-256."""
    _resolve_pinned_env_key(host=host, image_ref=image_ref, purpose="Core primitives export")
    active_cache = cache_dir if cache_dir is not None else _DEFAULT_CORE_CACHE_DIR
    active_cache.mkdir(parents=True, exist_ok=True)
    ndjson_path = active_cache / f"core-{PINNED_CORE_REF_SHA256}.ndjson"

    if (
        not ndjson_path.is_symlink()
        and ndjson_path.is_file()
        and sha256_regular_file(ndjson_path) == PINNED_CORE_REF_SHA256
    ):
        return ndjson_path

    ndjson_bytes = _run_core_primitives_export(
        host=host, image_ref=image_ref, timeout_seconds=timeout_seconds
    )
    actual_sha = hashlib.sha256(ndjson_bytes).hexdigest()
    if actual_sha != PINNED_CORE_REF_SHA256:
        raise HostVerificationError(
            f"Rebuilt core primitives reference SHA-256 mismatch: "
            f"got {actual_sha}, expected repo-pinned {PINNED_CORE_REF_SHA256}"
        )
    ensure_src_on_path(repo_root)
    from erdos_verifier.ndjson_parse import ExportCertificateError, parse_lean4export_ndjson_bytes

    try:
        parse_lean4export_ndjson_bytes(ndjson_bytes, source_label="<core_ref>")
    except ExportCertificateError as exc:
        raise HostVerificationError(f"Rebuilt core reference failed parsing: {exc}") from exc
    tmp_nd = active_cache / f".core-{PINNED_CORE_REF_SHA256}.{secrets.token_hex(4)}.ndjson.tmp"
    tmp_nd.write_bytes(ndjson_bytes)
    os.replace(tmp_nd, ndjson_path)
    return ndjson_path
