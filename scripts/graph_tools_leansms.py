"""Reproduce upstream Murty-Simon n=5 through the bounded exploration lane."""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections.abc import Sequence
from pathlib import Path
from typing import Literal

# explore.py copies this entry point into its receipt directory; the read-only
# repository at cwd supplies the existing LRAT damage helper and receipt model.
sys.path.insert(0, str(Path.cwd()))
sys.path.insert(0, str(Path.cwd() / "src"))

from pydantic import BaseModel, ConfigDict

from math_engine.graph_tools_receipt import (
    GraphToolReceipt,
    RunPlace,
    ToolStep,
    parse_print_axioms,
    result_kind_of,
)
from scripts.graph_tools_lrat import LeanRunOutput, damage_lrat_text

TOOLCHAIN = Path("/opt/elan/toolchains/leanprover--lean4---v4.24.0-rc1/bin")
ROOT = Path("/opt/leansms")
VERSION_FILE = Path("/opt/erdos-graph-tool-version.json")
THEOREM = "MurtySimon5.murtySimon5_no_exists_classical"


class LeanSMSVersion(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True, frozen=True)

    tool: Literal["leansms"]
    upstream_commit: Literal["8fa708e4c8a00a8951dadc5c0f68863d057fcfab"]
    upstream_tree: Literal["362320787de778bd273ae0973fe7f6bf3613aa80"]
    lean_version: Literal["leanprover/lean4:v4.24.0-rc1"]
    spdx_license: Literal["Apache-2.0"]


def run_command(argv: Sequence[str], cwd: Path, name: str) -> LeanRunOutput:
    env = dict(os.environ)
    libraries = [ROOT / ".lake/build/lib/lean"]
    libraries.extend(sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
    env["PATH"] = f"{TOOLCHAIN}:{env.get('PATH', '')}"
    stdout, stderr = cwd / f"{name}.stdout", cwd / f"{name}.stderr"
    started = time.monotonic()
    with stdout.open("wb") as out, stderr.open("wb") as err:
        proc = subprocess.Popen(list(argv), cwd=cwd, env=env, stdout=out, stderr=err)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    return LeanRunOutput(
        exit_code=proc.returncode,
        stdout=stdout.read_text(errors="replace"),
        stderr=stderr.read_text(errors="replace"),
        wall_ms=round((time.monotonic() - started) * 1000, 3),
        peak_memory_mb=round(usage.ru_maxrss / 1024, 3),
    )


def is_certificate_refusal(output: LeanRunOutput) -> bool:
    # Lean 4.24 ElabTerm.elabNativeDecide diagnoses a false proposition with
    # this message. A crash, missing import, or failed native compilation is
    # not evidence that the LRAT certificate was checked and rejected.
    diagnostic = output.stdout + "\n" + output.stderr
    return output.exit_code == 1 and re.search(
        r"Tactic `native_decide` evaluated that the proposition\s+"
        r"LRAT\.checkProof lratProofParsed combinedCNF = true\s+is false",
        diagnostic,
    ) is not None


def _step(
    name: str, output: LeanRunOutput, *, refused: bool = False,
    axioms: tuple[str, ...] | None = None,
) -> ToolStep:
    return ToolStep(
        name=name, exit_code=output.exit_code, wall_ms=output.wall_ms,
        peak_memory_mb=output.peak_memory_mb, axioms=axioms,
        expected="refused" if refused else "accepted",
        result_kind=result_kind_of(exit_code=output.exit_code, axioms=axioms),
    )


def reproduce(
    *, out_dir: Path, place: RunPlace, image_digest: str, image_size_bytes: int,
) -> GraphToolReceipt:
    version = LeanSMSVersion.model_validate_json(VERSION_FILE.read_text())
    out_dir.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="leansms-") as directory:
        work = Path(directory)
        generated = run_command(
            [str(ROOT / ".lake/build/bin/murty-simon-generate"), "5"], work, "generate",
        )
        if generated.exit_code != 0:
            raise ValueError(
                f"generator exited {generated.exit_code}: {generated.stdout}\n{generated.stderr}",
            )
        certificates = work / "examples/murty_simon_n5"
        for filename in (
            "murty_simon.cnf", "murty_simon_extended.cnf", "symmetry.json", "proof_sms.lrat",
        ):
            if not (certificates / filename).is_file():
                raise ValueError(f"generator did not produce {filename}")
        shutil.copytree(certificates, out_dir / "certificates")
        source = work / "LeanSMS/Theorems/MurtySimon5.lean"
        source.parent.mkdir(parents=True)
        source.write_text(
            (ROOT / "LeanSMS/Theorems/MurtySimon5.lean").read_text()
            + f"\n#print axioms {THEOREM}\n",
        )
        argv = [str(TOOLCHAIN / "lean"), str(source)]
        positive = run_command(argv, work, "theorem")
        axioms = parse_print_axioms(positive.stdout, THEOREM)
        if positive.exit_code != 0 or axioms is None:
            raise ValueError(f"upstream theorem failed: {positive.stdout}\n{positive.stderr}")
        proof = certificates / "proof_sms.lrat"
        proof.write_text(damage_lrat_text(proof.read_text()))
        damaged = run_command(argv, work, "damaged")
        for log in work.glob("*.std*"):
            shutil.copy2(log, out_dir / log.name)
        if not is_certificate_refusal(damaged):
            raise ValueError(
                f"damaged LRAT was not refused by its checker (exit {damaged.exit_code}): "
                f"{damaged.stdout}\n{damaged.stderr}",
            )
        steps = (
            _step("murty-simon-n5.generate", generated),
            _step("murty-simon-n5.theorem", positive, axioms=axioms),
            _step("murty-simon-n5.damaged", damaged, refused=True),
        )
        receipt = GraphToolReceipt(
            **version.model_dump(), place=place, image_digest=image_digest,
            image_size_bytes=image_size_bytes, steps=steps,
            wall_ms=sum(step.wall_ms for step in steps),
            peak_memory_mb=max(step.peak_memory_mb for step in steps),
        )
        (out_dir / "receipt.json").write_text(receipt.model_dump_json(indent=2) + "\n")
        return receipt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=Path(__file__).parent / "leansms")
    parser.add_argument("--place", choices=("fleet", "hpc3"), default="fleet")
    parser.add_argument("--image-digest", default=os.environ.get("ERDOS_IMAGE_DIGEST"))
    parser.add_argument("--image-size-bytes", type=int,
                        default=os.environ.get("ERDOS_IMAGE_SIZE_BYTES"))
    args = parser.parse_args(argv)
    try:
        if not args.image_digest or not args.image_size_bytes or args.image_size_bytes < 1:
            raise ValueError("image digest and actual image size are required")
        receipt = reproduce(out_dir=args.out_dir, place=args.place,
                            image_digest=args.image_digest, image_size_bytes=args.image_size_bytes)
    except (OSError, ValueError) as exc:
        sys.stderr.write(f"LEANSMS_CHECK_FAILED: {exc}\n")
        return 1
    print(f"GRAPH_TOOL_RESULT {receipt.model_dump_json()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
