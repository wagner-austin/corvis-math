"""Graph nauty receipts replayed at the consumer boundary: false claims refused, true ones pass."""

from __future__ import annotations

from pathlib import Path

from erdos_verifier.lock import compute_sha256
from math_engine.adapters.verifiers import preserve_exact_witness_receipt
from math_engine.catalog.models import SolverFamily
from math_engine.solvers.contracts import (
    ClaimScope,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    compute_payload_sha256,
)
from math_engine.solvers.graph_nauty_verify import (
    GraphNautyArtifact,
    GraphNautyRawOutput,
    GraphNautySpec,
    build_nauty_geng_args,
    verify_graph_nauty_receipt_on_disk,
)
from math_engine.solvers.receipt_verify import verify_receipt_for_request_budgeted

HEAD_SHA = "1" * 40


def _graph6(n: int, edges: tuple[tuple[int, int], ...]) -> str:
    bits = [int((i, j) in edges) for j in range(1, n) for i in range(j)]
    bits.extend([0] * (-len(bits) % 6))
    return chr(n + 63) + "".join(
        chr(63 + sum(bits[s + k] << (5 - k) for k in range(6))) for s in range(0, len(bits), 6)
    )


def _replay_graph_consumer(tmp_path: Path, artifact: GraphNautyArtifact) -> tuple[bool, str]:
    tmp_path.mkdir(parents=True, exist_ok=True)
    req = SolverInput(
        run_id="boundary-audit",
        head_sha=HEAD_SHA,
        problem_key=artifact.problem_key,
        statement_summary="Consumer boundary graph replay test",
        work_dir=str(tmp_path),
        timeout_seconds=10.0,
        payload_json=artifact.spec.model_dump_json(),
    )
    art_p = tmp_path / "graph_nauty_artifact.json"
    pay_p = tmp_path / "solver_input_payload.json"
    rec_p = tmp_path / "receipt.json"
    art_p.write_text(artifact.model_dump_json(), encoding="utf-8")
    pay_p.write_text(req.payload_json, encoding="utf-8")
    rec = preserve_exact_witness_receipt(
        run_id=req.run_id,
        head_sha=HEAD_SHA,
        problem_id=req.problem_key,
        artifact_path=art_p,
        independent_verifier=lambda p: verify_graph_nauty_receipt_on_disk(str(p), str(pay_p)),
        out_receipt_path=rec_p,
    )
    if not rec.verified:
        return False, rec.detail
    result = SolverResult(
        solver_id="graph_nauty_isomorph_free",
        family=SolverFamily.FINITE_COUNTEREXAMPLE,
        capability=SolverCapability.CERTIFIER,
        problem_key=req.problem_key,
        run_id=req.run_id,
        head_sha=HEAD_SHA,
        payload_sha256=compute_payload_sha256(req.payload_json),
        outcome=SolverOutcomeStatus.VERIFIED,
        claim_scope=(
            ClaimScope.FINITE_WITNESS
            if artifact.raw_output.found
            else ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
        ),
        producer_claimed_hit=True,
        independently_verified=True,
        verified_receipt_path=str(rec_p),
        receipt_sha256=compute_sha256(rec_p),
        detail="boundary probe",
    )
    out = verify_receipt_for_request_budgeted(
        result, req=req, expected_solver_id=result.solver_id, expected_family=result.family
    )
    return out.verified, out.detail


def test_graph_receipt_consumer_rejects_false_obstruction_and_nonplanar_k33(tmp_path: Path) -> None:
    # False exhaustive obstruction: P3 exists (n=3, C3-free, m=2)
    spec_p3 = GraphNautySpec(
        mode="extremal_forbid",
        vertices=3,
        forbidden_subgraph="C3",
        target_min_edges=2,
        class_coverage_justification="All simple graphs on exactly three vertices.",
    )
    art_false = GraphNautyArtifact(
        problem_key="audit:p3-exists",
        spec=spec_p3,
        raw_output=GraphNautyRawOutput(
            mode="extremal_forbid", checked_graphs=4, found=False, n=3, edges=0
        ),
        exhaustive_class_count=4,
        nauty_geng_args=build_nauty_geng_args(spec_p3),
        checker_binary_sha256="0" * 64,
    )
    ok_false, msg_false = _replay_graph_consumer(tmp_path / "p3_obs", art_false)
    assert ok_false is False, msg_false

    # Nonplanar K3,3 under planar=True MUST be rejected at receipt replay
    k33 = tuple((i, j) for i in range(3) for j in range(3, 6))
    spec_k33 = GraphNautySpec(
        mode="extremal_forbid",
        vertices=6,
        planar=True,
        forbidden_subgraph="C3",
        target_min_edges=9,
        class_coverage_justification="Only planar simple graphs on exactly six vertices.",
    )
    art_k33 = GraphNautyArtifact(
        problem_key="audit:nonplanar",
        spec=spec_k33,
        raw_output=GraphNautyRawOutput(
            mode="extremal_forbid",
            checked_graphs=1,
            found=True,
            n=6,
            edges=9,
            witness_graph6=_graph6(6, k33),
            adjacency_edges=k33,
        ),
        nauty_geng_args=build_nauty_geng_args(spec_k33),
        checker_binary_sha256="0" * 64,
    )
    ok_k33, msg_k33 = _replay_graph_consumer(tmp_path / "k33", art_k33)
    assert ok_k33 is False, msg_k33

    # Positive control: valid P3 witness passes consumer boundary
    p3_edges = ((0, 1), (1, 2))
    art_valid = GraphNautyArtifact(
        problem_key="audit:valid-p3",
        spec=spec_p3,
        raw_output=GraphNautyRawOutput(
            mode="extremal_forbid",
            checked_graphs=3,
            found=True,
            n=3,
            edges=2,
            witness_graph6=_graph6(3, p3_edges),
            adjacency_edges=p3_edges,
        ),
        nauty_geng_args=build_nauty_geng_args(spec_p3),
        checker_binary_sha256="0" * 64,
    )
    ok_valid, msg_valid = _replay_graph_consumer(tmp_path / "p3_ok", art_valid)
    assert ok_valid is True, msg_valid
