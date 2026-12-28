from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from math_engine.graph_tools_receipt import (
    GraphToolReceipt,
    RunPlace,
    ToolStep,
    parse_print_axioms,
    result_kind_of,
)

LEAN_437_BIN: Final[Path] = Path("/opt/elan/toolchains/leanprover--lean4---v4.37.0/bin/lean")
LRAT_CATCHER_LIB: Final[Path] = Path("/opt/lrat-catcher/.lake/build/lib/lean")
DEFAULT_EXAMPLES_ROOT: Final[Path] = Path("/opt/leansms-examples")
DEFAULT_VERSION_FILE: Final[Path] = Path("/opt/erdos-graph-tool-version.json")
RUP_CHUNK_SIZE: Final[int] = 50
LRAT_BAD_PROOF_MARKERS: Final[tuple[str, ...]] = (
    "lrat_reflect +rup: step ",
    "lrat_reflect +rup: the certificate ",
    "lrat_reflect: LRAT parse error",
)


@dataclass(frozen=True)
class LeanRunOutput:
    exit_code: int
    stdout: str
    stderr: str
    wall_ms: float
    peak_memory_mb: float


LeanRunner = Callable[[Path, Path], LeanRunOutput]


def _active_addition_indices(lines: list[str]) -> list[int]:
    by_cid: dict[str, tuple[int, list[str]]] = {}
    empty_cids: list[str] = []
    for idx, line in enumerate(lines):
        toks = line.split()
        if len(toks) < 2 or toks[1] == "d":
            continue
        zeros = [j for j, tok in enumerate(toks) if tok == "0"]
        if len(zeros) < 2:
            continue
        cid = toks[0]
        hints = [h.lstrip("-") for h in toks[zeros[0] + 1 : zeros[1]]]
        by_cid[cid] = (idx, hints)
        if zeros[0] == 1:
            empty_cids.append(cid)
    active: set[str] = set()
    stack = list(empty_cids[-1:])
    while stack:
        cid = stack.pop()
        if cid in active or cid not in by_cid:
            continue
        active.add(cid)
        stack.extend(by_cid[cid][1])
    return sorted(by_cid[cid][0] for cid in active)


def damage_lrat_text(text: str, drop_count: int = 3) -> str:
    if drop_count < 1:
        raise ValueError(f"drop_count must be >= 1, got {drop_count}")
    lines = text.splitlines(keepends=True)
    non_empty = [idx for idx, line in enumerate(lines) if line.strip()]
    if len(non_empty) <= drop_count:
        raise ValueError(
            f"LRAT file has only {len(non_empty)} non-empty lines; cannot drop {drop_count}"
        )
    active = _active_addition_indices(lines)
    candidates = active if len(active) > drop_count else non_empty
    start = (len(candidates) - drop_count) // 2
    drop_indices = frozenset(candidates[start : start + drop_count])
    return "".join(line for idx, line in enumerate(lines) if idx not in drop_indices)


def render_lrat_lean_file(theorem_name: str, cnf_path: Path, lrat_path: Path) -> str:
    cnf_str = json.dumps(str(cnf_path))
    lrat_str = json.dumps(str(lrat_path))
    return (
        "import LRATCatcher.RupCmd\n\n"
        f"lrat_reflect +rup {theorem_name} {cnf_str} {lrat_str} {RUP_CHUNK_SIZE}\n"
        f"#print axioms {theorem_name}\n"
    )


def run_lean_437(lean_file: Path, work_dir: Path) -> LeanRunOutput:
    env = dict(os.environ)
    env["LEAN_PATH"] = str(LRAT_CATCHER_LIB)
    env["PATH"] = f"{LEAN_437_BIN.parent}:{env.get('PATH', '')}"
    out_file = work_dir / f"{lean_file.stem}.stdout"
    err_file = work_dir / f"{lean_file.stem}.stderr"
    t0 = time.monotonic()
    with out_file.open("wb") as out_h, err_file.open("wb") as err_h:
        proc = subprocess.Popen(
            [str(LEAN_437_BIN), str(lean_file)],
            cwd=str(work_dir),
            stdout=out_h,
            stderr=err_h,
            env=env,
        )
        _, status, rusage = os.wait4(proc.pid, 0)
    wall_ms = round(max(0.0, (time.monotonic() - t0) * 1000.0), 3)
    exit_code = os.waitstatus_to_exitcode(status)
    peak_mb = round(max(0.0, rusage.ru_maxrss / 1024.0), 3)
    return LeanRunOutput(
        exit_code=exit_code,
        stdout=out_file.read_text(encoding="utf-8", errors="replace"),
        stderr=err_file.read_text(encoding="utf-8", errors="replace"),
        wall_ms=wall_ms,
        peak_memory_mb=peak_mb,
    )


def _discover_cases(
    from_dir: Path | None,
    examples_root: Path,
) -> tuple[tuple[str, Path, Path], ...]:
    if from_dir is not None:
        cnfs = sorted(from_dir.glob("*_extended.cnf")) or sorted(from_dir.glob("*.cnf"))
        lrats = sorted(from_dir.glob("*.lrat"))
        if len(cnfs) != 1 or len(lrats) != 1:
            raise ValueError(
                f"Expected 1 CNF and 1 LRAT in {from_dir}, "
                f"found {len(cnfs)} CNF / {len(lrats)} LRAT"
            )
        return (("from_run", cnfs[0], lrats[0]),)
    return (
        (
            "murty_simon_n5",
            examples_root / "murty_simon_n5" / "murty_simon_extended.cnf",
            examples_root / "murty_simon_n5" / "proof_sms.lrat",
        ),
        (
            "turan_n7_c4_m13",
            examples_root / "turan_n7_c4_m13" / "turan_extended.cnf",
            examples_root / "turan_n7_c4_m13" / "proof_sms.lrat",
        ),
    )


def _read_version_meta(version_file: Path) -> dict[str, object]:
    data = json.loads(version_file.read_text(encoding="utf-8"))
    if not isinstance(data, dict):
        raise ValueError(f"Expected JSON object in {version_file}")
    return data


def _require_str(meta: dict[str, object], key: str) -> str:
    val = meta.get(key)
    if not isinstance(val, str) or not val:
        raise ValueError(f"Missing string metadata field {key!r}")
    return val


def is_lrat_proof_refusal(out: LeanRunOutput) -> bool:
    if out.exit_code != 1:
        return False
    combined = f"{out.stdout}\n{out.stderr}"
    return any(marker in combined for marker in LRAT_BAD_PROOF_MARKERS)


def _resolve_image_size_bytes(explicit: int | None) -> int:
    if explicit is not None:
        if explicit <= 0:
            raise ValueError(f"image_size_bytes must be > 0, got {explicit}")
        return explicit
    raw = os.environ.get("ERDOS_IMAGE_SIZE_BYTES", "").strip()
    if not raw:
        raise ValueError(
            "image_size_bytes is required (--image-size-bytes or ERDOS_IMAGE_SIZE_BYTES)"
        )
    try:
        parsed = int(raw)
    except ValueError as exc:
        raise ValueError(f"Invalid ERDOS_IMAGE_SIZE_BYTES {raw!r}") from exc
    if parsed <= 0:
        raise ValueError(f"ERDOS_IMAGE_SIZE_BYTES must be > 0, got {parsed}")
    return parsed


def run_lrat_checks(
    *,
    from_dir: Path | None = None,
    examples_root: Path = DEFAULT_EXAMPLES_ROOT,
    version_file: Path = DEFAULT_VERSION_FILE,
    place: RunPlace = "fleet",
    image_digest: str | None = None,
    image_size_bytes: int | None = None,
    runner: LeanRunner | None = None,
) -> tuple[GraphToolReceipt, bool]:
    active_runner = runner if runner is not None else run_lean_437
    meta = _read_version_meta(version_file)
    resolved_digest = image_digest or os.environ.get("ERDOS_IMAGE_DIGEST", "")
    resolved_size = _resolve_image_size_bytes(image_size_bytes)
    cases = _discover_cases(from_dir, examples_root)
    steps: list[ToolStep] = []
    all_ok = True

    with tempfile.TemporaryDirectory(prefix="lrat-check-") as tmp:
        tmp_dir = Path(tmp)
        for case_name, cnf_path, lrat_path in cases:
            if not cnf_path.is_file() or not lrat_path.is_file():
                raise FileNotFoundError(f"Missing CNF or LRAT file: {cnf_path}, {lrat_path}")
            ok_lean = tmp_dir / f"{case_name}_ok.lean"
            ok_lean.write_text(
                render_lrat_lean_file(case_name, cnf_path, lrat_path),
                encoding="utf-8",
            )
            ok_out = active_runner(ok_lean, tmp_dir)
            ok_axioms = (
                parse_print_axioms(ok_out.stdout, case_name) if ok_out.exit_code == 0 else None
            )
            ok_kind = result_kind_of(exit_code=ok_out.exit_code, axioms=ok_axioms)
            if ok_out.exit_code != 0 or ok_kind != "kernel proof":
                all_ok = False
            steps.append(
                ToolStep(
                    name=f"{case_name}_rup",
                    exit_code=ok_out.exit_code,
                    wall_ms=ok_out.wall_ms,
                    peak_memory_mb=ok_out.peak_memory_mb,
                    axioms=ok_axioms,
                    expected="accepted",
                    result_kind=ok_kind,
                )
            )

            damaged_lrat = tmp_dir / f"{case_name}_damaged.lrat"
            damaged_lrat.write_text(
                damage_lrat_text(lrat_path.read_text(encoding="utf-8")),
                encoding="utf-8",
            )
            bad_name = f"{case_name}_damaged"
            bad_lean = tmp_dir / f"{bad_name}.lean"
            bad_lean.write_text(
                render_lrat_lean_file(bad_name, cnf_path, damaged_lrat),
                encoding="utf-8",
            )
            bad_out = active_runner(bad_lean, tmp_dir)
            if not is_lrat_proof_refusal(bad_out):
                raise ValueError(
                    f"Damaged proof {bad_name} was not refused by lrat-catcher "
                    f"(exit_code={bad_out.exit_code}, stderr={bad_out.stderr.strip()[:200]!r}, "
                    f"stdout={bad_out.stdout.strip()[:200]!r})"
                )
            refusal_line = next(
                (
                    ln.strip()
                    for ln in f"{bad_out.stdout}\n{bad_out.stderr}".splitlines()
                    if any(marker in ln for marker in LRAT_BAD_PROOF_MARKERS)
                ),
                "",
            )
            sys.stderr.write(f"LRAT_REFUSAL {bad_name}: {refusal_line}\n")
            bad_kind = result_kind_of(exit_code=bad_out.exit_code, axioms=None)
            steps.append(
                ToolStep(
                    name=bad_name,
                    exit_code=bad_out.exit_code,
                    wall_ms=bad_out.wall_ms,
                    peak_memory_mb=bad_out.peak_memory_mb,
                    axioms=None,
                    expected="refused",
                    result_kind=bad_kind,
                )
            )

    total_wall = round(sum(s.wall_ms for s in steps), 3)
    peak_mem = round(max(s.peak_memory_mb for s in steps), 3)
    receipt = GraphToolReceipt(
        tool="lrat_catcher",
        place=place,
        upstream_commit=_require_str(meta, "upstream_commit"),
        upstream_tree=_require_str(meta, "upstream_tree"),
        spdx_license=_require_str(meta, "spdx_license"),
        lean_version=_require_str(meta, "lean_version"),
        image_digest=resolved_digest,
        image_size_bytes=resolved_size,
        wall_ms=total_wall,
        peak_memory_mb=peak_mem,
        steps=tuple(steps),
    )
    return receipt, all_ok


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(prog="graph_tools_lrat")
    parser.add_argument("--from", dest="from_dir", type=Path, default=None)
    parser.add_argument("--examples-root", type=Path, default=DEFAULT_EXAMPLES_ROOT)
    parser.add_argument("--version-file", type=Path, default=DEFAULT_VERSION_FILE)
    parser.add_argument("--place", choices=("fleet", "hpc3"), default="fleet")
    parser.add_argument("--image-digest", default=None)
    parser.add_argument("--image-size-bytes", type=int, default=None)
    parser.add_argument("--out", type=Path, default=None)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _build_parser().parse_args(list(argv) if argv is not None else None)
    try:
        receipt, all_ok = run_lrat_checks(
            from_dir=args.from_dir,
            examples_root=args.examples_root,
            version_file=args.version_file,
            place=args.place,
            image_digest=args.image_digest,
            image_size_bytes=args.image_size_bytes,
        )
    except (FileNotFoundError, ValueError) as exc:
        sys.stderr.write(f"LRAT_CHECK_FAILED: {exc}\n")
        return 1
    payload = receipt.model_dump_json()
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(receipt.model_dump_json(indent=2) + "\n", encoding="utf-8")
    sys.stdout.write(f"GRAPH_TOOL_RESULT {payload}\n")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
