"""Upstream compiled-code graph proofs remain outside campaign verification."""

from pathlib import Path

import pytest

from erdos_verifier.lean_frontend import compile_lean_source

FIXTURE = Path(__file__).parent / "fixtures/leansms/MurtySimon5.lean"


@pytest.mark.lean
@pytest.mark.parametrize("first_theorem,code", [
    (False, "FORBIDDEN_IMPORT"), (True, "FORBIDDEN_NATIVE_DECIDE"),
])
def test_upstream_graph_proof_is_refused(
    tmp_path: Path, first_theorem: bool, code: str,
) -> None:
    source = FIXTURE.read_text()
    if first_theorem:
        start = source.index("theorem murtySimon5_no_exists_classical")
        end = source.index("/-- No-exists formulation", start)
        source = "import Mathlib\n" + source[start:end]
    output = tmp_path / "Candidate.olean"
    result = compile_lean_source(
        source, module="Candidate", role="proof", policy="untrusted",
        output=output, timeout_seconds=60,
    )
    assert any(finding[0] == code for finding in result.findings), result
    assert not output.exists()
