"""Pinned Lean 4.33.1 toolchain verification and N1-hardened fd-verified gate binary cache."""

from __future__ import annotations

import contextlib
import fcntl
import hashlib
import os
import stat
import subprocess
import tempfile
from pathlib import Path
from typing import Final

__all__ = [
    "PINNED_LEAN_BIN_SHA256",
    "PINNED_LEAN_TOOLCHAIN",
    "LeanParserGateError",
    "lean_lib_path",
    "open_verified_gate_binary",
    "resolve_pinned_lean",
]

PINNED_LEAN_TOOLCHAIN: Final[str] = "leanprover/lean4:v4.33.1"
PINNED_LEAN_BIN_SHA256: Final[str] = (
    "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550"
)
_GATE_AST_FILE: Final[Path] = Path(__file__).resolve().with_name("lean_syntax_ast.lean")
_GATE_EMIT_FILE: Final[Path] = Path(__file__).resolve().with_name("lean_syntax_emit.lean")
_FRONTEND_FILE: Final[Path] = Path(__file__).resolve().with_name("lean_frontend.lean")
_GATE_MIXFIX_FILE: Final[Path] = Path(__file__).resolve().with_name("lean_syntax_mixfix.lean")
_GATE_SYMBOLS_FILE: Final[Path] = Path(__file__).resolve().with_name("lean_mixfix_symbols.json")
_GATE_REGISTRY_FILE: Final[Path] = Path(__file__).resolve().with_name("lean_term_kinds.json")
_LEAN_BASE_DIR: Final[Path] = Path("/opt/erdos-lean")
_HAMMER_BASE_DIR: Final[Path] = Path("/opt/erdos-hammer")
_PINNED_TOOLCHAIN_LEAN_BIN: Final[Path] = Path(
    "/opt/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
)
PINNED_SMT_DYNLIB: Final[Path] = Path(
    "/opt/erdos-hammer/.lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.so"
)
PINNED_SMT_DYNLIB_SHA256: Final[str] = (
    "95a1e707c1693ec79f78218cd2764895505654b9ab89e332204192553c2e5855"
)
_NOFOLLOW_DIR_FLAGS: Final[int] = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
_NOFOLLOW_READ_FLAGS: Final[int] = os.O_RDONLY | os.O_NOFOLLOW


class LeanParserGateError(RuntimeError):
    """Raised fail-closed when the pinned Lean parser gate cannot run or parse."""


def resolve_pinned_lean() -> str:
    """Verify pinned Lean 4.33.1 toolchain file and regular binary SHA-256."""
    if not _LEAN_BASE_DIR.is_dir():
        raise LeanParserGateError("Pinned Lean parser gate unavailable outside verifier container")
    tc_path = _LEAN_BASE_DIR / "lean-toolchain"
    if tc_path.is_symlink() or not tc_path.is_file():
        raise LeanParserGateError(f"Missing regular lean-toolchain file: {tc_path}")
    tc_text = tc_path.read_text(encoding="utf-8").strip()
    if tc_text != PINNED_LEAN_TOOLCHAIN:
        raise LeanParserGateError(
            f"Unpinned lean-toolchain {tc_text!r}, expected {PINNED_LEAN_TOOLCHAIN!r}"
        )
    if _PINNED_TOOLCHAIN_LEAN_BIN.is_symlink() or not _PINNED_TOOLCHAIN_LEAN_BIN.is_file():
        raise LeanParserGateError(
            f"Pinned toolchain lean binary missing or symlink: {_PINNED_TOOLCHAIN_LEAN_BIN}"
        )
    actual = hashlib.sha256(_PINNED_TOOLCHAIN_LEAN_BIN.read_bytes()).hexdigest()
    if actual != PINNED_LEAN_BIN_SHA256:
        raise LeanParserGateError(
            f"Unpinned lean at {_PINNED_TOOLCHAIN_LEAN_BIN}: "
            f"sha256={actual}, expected={PINNED_LEAN_BIN_SHA256}"
        )
    return str(_PINNED_TOOLCHAIN_LEAN_BIN)


def lean_lib_path() -> str:
    """Assemble `LEAN_PATH` from `/opt/erdos-lean` and `/opt/erdos-hammer` build dirs."""
    dirs: list[Path] = []
    for base in (_LEAN_BASE_DIR, _HAMMER_BASE_DIR):
        if not base.is_dir():
            continue
        build_lib = base / ".lake" / "build" / "lib" / "lean"
        if build_lib.is_dir():
            dirs.append(build_lib)
        pkgs = base / ".lake" / "packages"
        if pkgs.is_dir():
            dirs.extend(sorted(p for p in pkgs.glob("*/.lake/build/lib/lean") if p.is_dir()))
    return ":".join(str(p) for p in dirs)


def _read_all_fd(fd: int) -> bytes:
    os.lseek(fd, 0, os.SEEK_SET)
    chunks: list[bytes] = []
    while True:
        chunk = os.read(fd, 65536)
        if not chunk:
            break
        chunks.append(chunk)
    os.lseek(fd, 0, os.SEEK_SET)
    return b"".join(chunks)


def open_verified_smt_dynlib() -> int:
    """Open the sole pinned SMT library by inode; no caller supplies a library path."""
    fd = os.open(PINNED_SMT_DYNLIB, _NOFOLLOW_READ_FLAGS)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise LeanParserGateError("SMT library is not a regular file")
        if hashlib.sha256(_read_all_fd(fd)).hexdigest() != PINNED_SMT_DYNLIB_SHA256:
            raise LeanParserGateError("SMT library does not match its pinned hash")
        return fd
    except BaseException:
        os.close(fd)
        raise


def _open_private_cache_dir(uid: int) -> tuple[int, Path]:
    """Open or atomically create a UID-private 0o700 cache dir without following symlinks (N1)."""
    cache_dir = Path(tempfile.gettempdir()) / f"corvis_lean_frontend_v1_{uid}"
    with contextlib.suppress(FileExistsError):
        os.mkdir(cache_dir, 0o700)
    try:
        dir_fd = os.open(cache_dir, _NOFOLLOW_DIR_FLAGS)
    except OSError:
        dir_fd = -1
    if dir_fd >= 0:
        st = os.fstat(dir_fd)
        if stat.S_ISDIR(st.st_mode) and st.st_uid == uid and stat.S_IMODE(st.st_mode) == 0o700:
            return dir_fd, cache_dir
        os.close(dir_fd)
    fresh = Path(tempfile.mkdtemp(prefix=f"corvis_lean_gate_{uid}_"))
    return os.open(fresh, _NOFOLLOW_DIR_FLAGS), fresh


def _open_verified_cached_bin(dir_fd: int, bin_name: str, sha_name: str, uid: int) -> int | None:
    """Open cached gate binary with `O_NOFOLLOW`, verify fstat + SHA-256 on open fd, return fd."""
    bin_fd = -1
    sha_fd = -1
    try:
        bin_fd = os.open(bin_name, _NOFOLLOW_READ_FLAGS, dir_fd=dir_fd)
        sha_fd = os.open(sha_name, _NOFOLLOW_READ_FLAGS, dir_fd=dir_fd)
        bst = os.fstat(bin_fd)
        sst = os.fstat(sha_fd)
        valid_meta = (
            stat.S_ISREG(bst.st_mode)
            and bst.st_uid == uid
            and stat.S_IMODE(bst.st_mode) == 0o700
            and stat.S_ISREG(sst.st_mode)
            and sst.st_uid == uid
        )
        if not valid_meta:
            os.close(bin_fd)
            return None
        expected = _read_all_fd(sha_fd).decode("utf-8").strip()
        actual = hashlib.sha256(_read_all_fd(bin_fd)).hexdigest()
        if actual != expected:
            os.close(bin_fd)
            return None
        return bin_fd
    except OSError:
        if bin_fd >= 0:
            os.close(bin_fd)
        return None
    finally:
        if sha_fd >= 0:
            os.close(sha_fd)


def open_verified_gate_binary(lean_bin: str) -> tuple[int, str, str]:
    """Compile the native frontend once per content hash and return its verified descriptor.

    The returned file descriptor points to the verified regular inode opened under the lock with
    `O_NOFOLLOW`, eliminating symlink races and post-lock path swaps (N1). Caller must close `fd`.
    """
    lean_path = Path(lean_bin).resolve()
    leanc_path = lean_path.parent / "leanc"
    sysroot = str(lean_path.parent.parent)
    lib_dir = str(lean_path.parent.parent / "lib" / "lean")
    if not leanc_path.is_file():
        raise LeanParserGateError(f"Pinned Lean C compiler not found: {leanc_path}")
    main_file = _FRONTEND_FILE
    digest = hashlib.sha256(
        hashlib.sha256(main_file.read_bytes()).digest()
        + hashlib.sha256(_GATE_AST_FILE.read_bytes()).digest()
        + hashlib.sha256(_GATE_EMIT_FILE.read_bytes()).digest()
        + hashlib.sha256(_GATE_MIXFIX_FILE.read_bytes()).digest()
        + hashlib.sha256(_GATE_SYMBOLS_FILE.read_bytes()).digest()
        + hashlib.sha256(_GATE_REGISTRY_FILE.read_bytes()).digest()
        + str(lean_path).encode("utf-8")
    ).hexdigest()[:24]
    uid = os.getuid()
    bin_name = f"gate_{digest}"
    sha_name = f"gate_{digest}.sha256"
    lock_name = f"gate_{digest}.lock"

    dir_fd, cache_dir = _open_private_cache_dir(uid)
    try:
        lock_fd = os.open(lock_name, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600, dir_fd=dir_fd)
        try:
            fcntl.flock(lock_fd, fcntl.LOCK_EX)
            verified_fd = _open_verified_cached_bin(dir_fd, bin_name, sha_name, uid)
            if verified_fd is not None:
                return verified_fd, str(cache_dir / bin_name), sysroot

            env = dict(os.environ, LEAN_PATH=lean_lib_path(), LEAN_SYSROOT=sysroot)
            with tempfile.TemporaryDirectory(dir=cache_dir, prefix="build_") as tmp:
                ast_dir = Path(tmp) / "erdos_verifier"
                ast_dir.mkdir()
                ast_olean = ast_dir / "lean_syntax_ast.olean"
                ast_c = Path(tmp) / "ast.c"
                mixfix_olean = ast_dir / "lean_syntax_mixfix.olean"
                mixfix_c = Path(tmp) / "mixfix.c"
                emit_olean = ast_dir / "lean_syntax_emit.olean"
                emit_c = Path(tmp) / "emit.c"
                c_file = Path(tmp) / "gate.c"
                out_bin = Path(tmp) / "gate"
                env["LEAN_PATH"] = f"{tmp}:{env['LEAN_PATH']}"
                for step, cmd in (
                    (
                        "lean AST",
                        [str(lean_path), "--root", str(_GATE_AST_FILE.parent.parent),
                         "-o", str(ast_olean), "-c", str(ast_c), str(_GATE_AST_FILE)],
                    ),
                    (
                        "lean mixfix",
                        [str(lean_path), "--root", str(_GATE_MIXFIX_FILE.parent.parent),
                         "-o", str(mixfix_olean), "-c", str(mixfix_c), str(_GATE_MIXFIX_FILE)],
                    ),
                    (
                        "lean emitter",
                        [str(lean_path), "--root", str(_GATE_EMIT_FILE.parent.parent),
                         "-o", str(emit_olean), "-c", str(emit_c), str(_GATE_EMIT_FILE)],
                    ),
                    (
                        "lean -c",
                        [
                            str(lean_path),
                            "--root",
                            str(main_file.parent.parent),
                            "-c",
                            str(c_file),
                            str(main_file),
                        ],
                    ),
                    (
                        "leanc",
                        [
                            str(leanc_path),
                            "-O0",
                            "-rdynamic",
                            "-l:libleanshared.so",
                            f"-Wl,-rpath,{lib_dir}",
                            str(ast_c),
                            str(mixfix_c),
                            str(emit_c),
                            str(c_file),
                            "-o",
                            str(out_bin),
                        ],
                    ),
                ):
                    proc = subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)
                    if proc.returncode != 0:
                        raise LeanParserGateError(
                            f"Lean parser gate build ({step}) failed: "
                            f"{proc.stdout[:1800]}{proc.stderr[:240]}"
                        )
                out_bin.chmod(0o700)
                out_sha = Path(tmp) / "gate.sha256"
                out_sha.write_text(
                    hashlib.sha256(out_bin.read_bytes()).hexdigest() + "\n", encoding="utf-8"
                )
                out_sha.chmod(0o600)
                os.replace(out_bin, cache_dir / bin_name)
                os.replace(out_sha, cache_dir / sha_name)
            verified_fd = _open_verified_cached_bin(dir_fd, bin_name, sha_name, uid)
            if verified_fd is None:
                raise LeanParserGateError(
                    f"Failed to verify rebuilt Lean parser gate binary: {cache_dir / bin_name}"
                )
            return verified_fd, str(cache_dir / bin_name), sysroot
        finally:
            os.close(lock_fd)
    finally:
        os.close(dir_fd)
