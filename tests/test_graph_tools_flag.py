from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import pytest

from math_engine.graph_tools_receipt import GraphToolReceipt
from scripts import graph_tools_flag as flag
from scripts.graph_tools_lrat import LeanRunOutput

BAD_PROOF = (
    "Mantel.lean:18:2: error: Tactic `apply` failed: could not unify the conclusion of\n"
    "positiveHom_basisVector_ge_zero\nwith the goal"
)


def template() -> flag.MantelCertificate:
    return flag.MantelCertificate(
        description="2-graph; maximize 2:12 density; forbid 3:121323", bound="1/2",
        order_of_admissible_graphs=3, number_of_admissible_graphs=3,
        admissible_graphs=("3:", "3:12", "3:1213"), number_of_types=1, types=("1:",),
        numbers_of_flags=(2,), flags=(("2:(1)", "2:12(1)"),),
        qdash_matrices=(((2,),),), r_matrices=((("1/2",), ("-1/2",)),),
        admissible_graph_densities=(0, "1/3", "2/3"),
    )


def test_mantel_certificate_is_exact() -> None:
    solution = flag.solve_mantel()
    assert solution.bound == Fraction(1, 2)
    assert solution.matrix == (Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2))
    assert 0 < solution.cuts <= 200
    cert = flag.make_certificate(template(), solution)
    assert cert.r_matrices == ((("1",), ("-1",)),)
    assert cert.qdash_matrices == ((("1/2",),),)
    damaged = flag.damage_certificate(cert)
    assert damaged.r_matrices == ((("1",), ("-2/3",)),)
    assert cert.model_dump(exclude={"r_matrices"}) == damaged.model_dump(exclude={"r_matrices"})
    with pytest.raises(ValueError, match="unexpected Mantel factorization"):
        flag.damage_certificate(template())


@pytest.mark.parametrize("code,message,refused", [
    (1, BAD_PROOF, True), (0, BAD_PROOF, False), (-9, BAD_PROOF, False),
    (1, "unknown module prefix 'LeanFlagAlgebras'", False),
    (1, "error: invalid JSON certificate", False),
    (1, "maximum recursion depth has been reached", False),
])
def test_only_exact_checker_failure_counts(code: int, message: str, refused: bool) -> None:
    assert flag.is_certificate_refusal(LeanRunOutput(code, message, "", 1, 1)) is refused


def test_fresh_generated_certificate_and_proof_receipt(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str],
) -> None:
    root = tmp_path / "upstream"
    source = root / "LeanFlagAlgebras/Flagmatic/Mantel.lean"
    source.parent.mkdir(parents=True)
    source.write_text(f'example : True := by flag_certificate "{flag.CERTIFICATE}" K3\n')
    cert_path = root / flag.CERTIFICATE
    cert_path.parent.mkdir(parents=True)
    cert_path.write_text(template().model_dump_json())
    version = tmp_path / "version.json"
    version.write_text(flag.FlagVersion(
        tool="flag_algebras", upstream_commit="439d3e64e02ff044a5e8b2b01937f8d7f36c84b6",
        upstream_tree="7749976b045bd1b9f5a0e6d4e9b50a0e480e2af5",
        lean_version="leanprover/lean4:v4.27.0", spdx_license="Apache-2.0",
    ).model_dump_json())
    monkeypatch.setattr(flag, "ROOT", root)
    monkeypatch.setattr(flag, "VERSION_FILE", version)
    monkeypatch.setattr(flag, "solve_mantel", lambda: flag.MantelSolution(
        Fraction(1, 2), (Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2)), 10,
    ))
    calls: list[str] = []

    def runner(lean: Path, work: Path, name: str) -> LeanRunOutput:
        calls.append(name)
        assert lean.read_text() == source.read_text().replace(
            flag.CERTIFICATE, "certificate.json",
        ) + f"\n#print axioms {flag.THEOREM}\n"
        cert = flag.MantelCertificate.model_validate_json((work / "certificate.json").read_text())
        if name == "accepted":
            assert cert.r_matrices == ((("1",), ("-1",)),)
            return LeanRunOutput(0, f"'{flag.THEOREM}' depends on axioms: "
                                 "[propext, Classical.choice, Quot.sound]", "", 3, 4)
        assert cert.r_matrices == ((("1",), ("-2/3",)),)
        return LeanRunOutput(1, BAD_PROOF, "", 2, 5)

    monkeypatch.setattr(flag, "run_lean", runner)
    out = tmp_path / "result"
    args = ["--out-dir", str(out), "--image-digest", "sha256:" + "c" * 64,
            "--image-size-bytes", "32000000000"]
    assert flag.main(args) == 0
    receipt = GraphToolReceipt.model_validate_json(
        capsys.readouterr().out.removeprefix("GRAPH_TOOL_RESULT "),
    )
    assert calls == ["accepted", "damaged"]
    assert receipt == GraphToolReceipt.model_validate_json((out / "receipt.json").read_text())
    assert [step.result_kind for step in receipt.steps] == [
        "search result", "kernel proof", "search result",
    ]
    assert flag.main(args) == 1
