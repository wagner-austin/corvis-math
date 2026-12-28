"""Mantel-only HiGHS certificate producer, a candidate for upstream integration.

This bounded exploration script uses upstream's unchanged certificate checker.
Other cases require upstream's flag_enumeration.py and a separate experiment.
"""

from __future__ import annotations

import argparse
import itertools
import math
import os
import re
import resource
import subprocess
import sys
import tempfile
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Literal

sys.path.insert(0, str(Path.cwd()))
sys.path.insert(0, str(Path.cwd() / "src"))

import highspy
from pydantic import BaseModel, ConfigDict

from math_engine.graph_tools_receipt import (
    GraphToolReceipt,
    RunPlace,
    ToolStep,
    parse_print_axioms,
    result_kind_of,
)
from scripts.graph_tools_lrat import LeanRunOutput

ROOT = Path("/opt/flag-algebras")
VERSION_FILE = Path("/opt/erdos-graph-tool-version.json")
TOOLCHAIN = Path("/opt/elan/toolchains/leanprover--lean4---v4.27.0/bin")
CERTIFICATE = "LeanFlagAlgebras/Flagmatic/Certificates/Mantel_cert.json"
THEOREM = "Mantel.Mantel_turanDensity"
Graph = tuple[tuple[int, int], ...]


class FlagVersion(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True, frozen=True)
    tool: Literal["flag_algebras"]
    upstream_commit: Literal["439d3e64e02ff044a5e8b2b01937f8d7f36c84b6"]
    upstream_tree: Literal["7749976b045bd1b9f5a0e6d4e9b50a0e480e2af5"]
    lean_version: Literal["leanprover/lean4:v4.27.0"]
    spdx_license: Literal["Apache-2.0"]


class MantelCertificate(BaseModel):
    model_config = ConfigDict(extra="forbid", strict=True, frozen=True)
    description: Literal["2-graph; maximize 2:12 density; forbid 3:121323"]
    bound: str
    order_of_admissible_graphs: Literal[3]
    number_of_admissible_graphs: Literal[3]
    admissible_graphs: tuple[Literal["3:"], Literal["3:12"], Literal["3:1213"]]
    number_of_types: Literal[1]
    types: tuple[Literal["1:"]]
    numbers_of_flags: tuple[Literal[2]]
    flags: tuple[tuple[Literal["2:(1)"], Literal["2:12(1)"]]]
    qdash_matrices: tuple[tuple[tuple[str | int, ...], ...], ...]
    r_matrices: tuple[tuple[tuple[str | int, ...], ...], ...]
    admissible_graph_densities: tuple[Literal[0], Literal["1/3"], Literal["2/3"]]


@dataclass(frozen=True)
class MantelSolution:
    bound: Fraction
    matrix: tuple[Fraction, Fraction, Fraction]
    cuts: int


def pair_density(graph: Graph, i: int, j: int) -> Fraction:
    hits = sum(
        (((min(r, a), max(r, a)) in graph) == bool(i))
        and (((min(r, b), max(r, b)) in graph) == bool(j))
        for r, a, b in itertools.permutations(range(3))
    )
    return Fraction(hits, 6)


def solve_mantel() -> MantelSolution:
    # The three triangle-free graphs on three vertices, in the certificate's order.
    graphs: tuple[Graph, ...] = ((), ((0, 1),), ((0, 1), (0, 2)))
    densities = [Fraction(len(graph), 3) for graph in graphs]
    pairs = [tuple(pair_density(graph, i, j) for i, j in ((0, 0), (0, 1), (1, 1)))
             for graph in graphs]
    new_highs: Callable[[], highspy.Highs] = highspy.Highs
    highs = new_highs()
    if highs.version() != "1.16.1":
        raise ValueError("HiGHS version differs from pinned 1.16.1")
    for key, value in (("output_flag", False), ("threads", 1), ("time_limit", 10.0)):
        if highs.setOptionValue(key, value) != highspy.HighsStatus.kOk:
            raise ValueError(f"HiGHS option refused: {key}")
    bound_var = highs.addVariable(lb=0, ub=1, obj=1)
    q00, q01, q11 = (highs.addVariable(lb=-10, ub=10, obj=0) for _ in range(3))
    for density, (p00, p01, p11) in zip(densities, pairs, strict=True):
        highs.addConstr(bound_var - float(p00) * q00 - float(2 * p01) * q01
                        - float(p11) * q11 >= float(density))
    for cut_count in range(201):
        cuts = cut_count
        if highs.run() != highspy.HighsStatus.kOk:
            raise ValueError("HiGHS run failed")
        if highs.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            raise ValueError("HiGHS did not return an optimum")
        values = highs.getSolution().col_value
        a, b, c = values[1:4]
        low = (a + c) / 2 - math.hypot((a - c) / 2, b)
        if low > -1e-9:
            break
        x, y = (b, low - a) if abs(b) > 1e-12 else (
            (1.0, 0.0) if a < c else (0.0, 1.0)
        )
        norm = math.hypot(x, y)
        x, y = x / norm, y / norm
        highs.addConstr(x * x * q00 + 2 * x * y * q01 + y * y * q11 >= 0)
    # The bounded floating search only proposes a matrix. At the cut limit we
    # still require the following exact PSD and all three density inequalities.
    bound = Fraction(values[0]).limit_denominator(100)
    aa, bb, cc = (Fraction(value).limit_denominator(100) for value in (a, b, c))
    if aa <= 0 or aa * cc - bb * bb < 0:
        raise ValueError("reconstructed rational matrix is not positive semidefinite")
    for density, (p00, p01, p11) in zip(densities, pairs, strict=True):
        if density + p00 * aa + 2 * p01 * bb + p11 * cc > bound:
            raise ValueError("reconstructed certificate violates a density inequality")
    return MantelSolution(bound, (aa, bb, cc), cuts)


def make_certificate(template: MantelCertificate, solution: MantelSolution) -> MantelCertificate:
    a, b, c = solution.matrix
    rest = c - b * b / a
    r = (("1",), (str(b / a),)) if rest == 0 else (("1", "0"), (str(b / a), "1"))
    q = ((str(a),),) if rest == 0 else ((str(a), "0"), (str(rest),))
    return template.model_copy(update={
        "bound": str(solution.bound), "r_matrices": (r,), "qdash_matrices": (q,),
    })


def damage_certificate(certificate: MantelCertificate) -> MantelCertificate:
    if certificate.r_matrices != ((("1",), ("-1",)),):
        raise ValueError("unexpected Mantel factorization for negative control")
    return certificate.model_copy(update={"r_matrices": ((("1",), ("-2/3",)),)})


def is_certificate_refusal(output: LeanRunOutput) -> bool:
    diagnostic = output.stdout + "\n" + output.stderr
    # Upstream flag_nonneg closes the exact coefficient inequalities with this
    # lemma. Import errors, timeouts and malformed JSON do not count as refusal.
    return output.exit_code == 1 and re.search(
        r"error: Tactic `apply` failed[\s\S]*positiveHom_basisVector_ge_zero",
        diagnostic,
    ) is not None


def run_lean(source: Path, work: Path, name: str) -> LeanRunOutput:
    env = dict(os.environ)
    libraries = [ROOT / ".lake/build/lib/lean"]
    libraries.extend(sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
    env["PATH"] = f"{TOOLCHAIN}:{env.get('PATH', '')}"
    out, err = work / f"{name}.stdout", work / f"{name}.stderr"
    start = time.monotonic()
    with out.open("wb") as stdout, err.open("wb") as stderr:
        proc = subprocess.Popen([str(TOOLCHAIN / "lean"), str(source)], cwd=work,
                                env=env, stdout=stdout, stderr=stderr)
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
    return LeanRunOutput(proc.returncode, out.read_text(errors="replace"),
                         err.read_text(errors="replace"),
                         (time.monotonic() - start) * 1000, usage.ru_maxrss / 1024)


def reproduce(*, out_dir: Path, place: RunPlace, image_digest: str,
              image_size_bytes: int) -> GraphToolReceipt:
    version = FlagVersion.model_validate_json(VERSION_FILE.read_text())
    template = MantelCertificate.model_validate_json((ROOT / CERTIFICATE).read_text())
    out_dir.mkdir(parents=True, exist_ok=False)
    start = time.monotonic()
    solution = solve_mantel()
    certificate = make_certificate(template, solution)
    generated = ToolStep(
        name="mantel.highs", exit_code=0, axioms=None, expected="accepted",
        result_kind=result_kind_of(exit_code=0, axioms=None),
        wall_ms=(time.monotonic() - start) * 1000,
        peak_memory_mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024,
    )
    (out_dir / "certificate.json").write_text(certificate.model_dump_json(indent=2) + "\n")
    steps = [generated]
    with tempfile.TemporaryDirectory(prefix="flag-") as directory:
        work = Path(directory)
        cert_path = work / "certificate.json"
        cert_path.write_text(certificate.model_dump_json())
        source = work / "Mantel.lean"
        text = (ROOT / "LeanFlagAlgebras/Flagmatic/Mantel.lean").read_text()
        if text.count(f'"{CERTIFICATE}"') != 1:
            raise ValueError("upstream Mantel certificate call changed")
        source.write_text(text.replace(f'"{CERTIFICATE}"', '"certificate.json"')
                          + f"\n#print axioms {THEOREM}\n")
        accepted = run_lean(source, work, "accepted")
        axioms = parse_print_axioms(accepted.stdout, THEOREM)
        if result_kind_of(exit_code=accepted.exit_code, axioms=axioms) != "kernel proof":
            raise ValueError(
                f"Mantel was not kernel-accepted: {accepted.stdout}\n{accepted.stderr}",
            )
        steps.append(ToolStep(name="mantel.theorem", exit_code=0, axioms=axioms,
                              expected="accepted",
                              result_kind=result_kind_of(exit_code=0, axioms=axioms),
                              wall_ms=accepted.wall_ms, peak_memory_mb=accepted.peak_memory_mb))
        damaged = damage_certificate(certificate)
        (out_dir / "damaged-certificate.json").write_text(damaged.model_dump_json(indent=2) + "\n")
        cert_path.write_text(damaged.model_dump_json())
        refused = run_lean(source, work, "damaged")
        for log in work.glob("*.std*"):
            (out_dir / log.name).write_bytes(log.read_bytes())
        if not is_certificate_refusal(refused):
            raise ValueError(
                f"damaged certificate was not refused by its checker (exit {refused.exit_code}): "
                f"{refused.stdout}\n{refused.stderr}",
            )
        steps.append(ToolStep(
            name="mantel.damaged", exit_code=refused.exit_code, axioms=None,
            expected="refused",
            result_kind=result_kind_of(exit_code=refused.exit_code, axioms=None),
            wall_ms=refused.wall_ms, peak_memory_mb=refused.peak_memory_mb,
        ))
    receipt = GraphToolReceipt(
        **version.model_dump(), place=place, image_digest=image_digest,
        image_size_bytes=image_size_bytes, steps=tuple(steps),
        wall_ms=sum(step.wall_ms for step in steps),
        peak_memory_mb=max(step.peak_memory_mb for step in steps),
    )
    (out_dir / "receipt.json").write_text(receipt.model_dump_json(indent=2) + "\n")
    return receipt


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out-dir", type=Path, default=Path(__file__).parent / "flag")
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
        sys.stderr.write(f"FLAG_CHECK_FAILED: {exc}\n")
        return 1
    print(f"GRAPH_TOOL_RESULT {receipt.model_dump_json()}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
