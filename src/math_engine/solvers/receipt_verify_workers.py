"""Bounded subprocess replay helpers and exact-witness receipt checkers for solver plugins."""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path

from erdos_verifier.lock import compute_sha256
from erdos_verifier.process_tree import (
    run_process_group_bounded_detailed as _run_process_group_bounded_detailed,
)
from math_engine.adapters.verifiers import PreservedReceipt
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
)
from math_engine.solvers.graph_nauty_verify import (
    GraphNautyArtifact,
    GraphNautySpec,
    verify_graph_nauty_receipt_on_disk,
)
from math_engine.solvers.graph_sms_encoding import SmsArtifact, SmsGraphSpec
from math_engine.solvers.graph_sms_verify import (
    verify_sms_artifact,
    verify_sms_receipt_on_disk,
)
from math_engine.solvers.registration import ReceiptReplay, ReceiptReplayOutcome, ReplayMode
from math_engine.solvers.sat_lrat_models import (
    classify_replay_memory_error,
    classify_replay_os_error,
    is_resource_limit_failure,
    is_tool_crash_failure,
)

_BOUNDED_REPLAY_CMD = (
    "import json, sys; from math_engine.solvers.receipt_verify import dispatch_replay_mode\n"
    "try:\n"
    "    ok, msg = dispatch_replay_mode(sys.argv[1], sys.argv[2], sys.argv[3])\n"
    "    print(json.dumps({'ok': ok, 'msg': msg}))\n"
    "except MemoryError as exc:\n"
    "    print(json.dumps({'ok': False, 'msg': str(exc) or 'MemoryError', 'memory_error': True}))\n"
    "except OSError as exc:\n"
    "    print(json.dumps({'ok': False, 'msg': str(exc), 'errno': exc.errno}))\n"
)


def check_regular_sha(path: Path, expected_sha: str, label: str) -> tuple[bool, str]:
    """Verify `path` is a regular non-symlink file matching `expected_sha`."""
    if path.is_symlink() or not path.is_file():
        return False, f"{label} missing or symlink: {path.name!r}"
    actual = compute_sha256(path)
    if actual != expected_sha:
        return False, f"{label} SHA-256 mismatch: expected {expected_sha[:16]} got {actual[:16]}"
    return True, "ok"


def parse_and_check_preserved_receipt(
    receipt_file: Path,
    req: SolverInput,
    allowed_kinds: frozenset[str],
) -> tuple[PreservedReceipt | None, str]:
    """Parse a PreservedReceipt and verify identity binding against `req`."""
    receipt = PreservedReceipt.model_validate_json(receipt_file.read_text(encoding="utf-8"))
    if not receipt.verified:
        return None, "PreservedReceipt has verified=False"
    if receipt.kind not in allowed_kinds:
        return None, f"PreservedReceipt kind={receipt.kind!r} not in {sorted(allowed_kinds)}"
    if receipt.run_id != req.run_id:
        return None, f"PreservedReceipt run_id={receipt.run_id!r} != {req.run_id!r}"
    if receipt.head_sha != req.head_sha:
        return None, f"PreservedReceipt head_sha={receipt.head_sha!r} != {req.head_sha!r}"
    if receipt.problem_id != req.problem_key:
        return None, f"PreservedReceipt problem_id={receipt.problem_id!r} != {req.problem_key!r}"
    return receipt, "ok"


def run_bounded_replay(
    mode: str,
    artifact_path: Path,
    payload_path: Path,
    budget: MonotonicBudget,
    max_memory_mb: int,
) -> ReceiptReplayOutcome:
    """Run CPU-bound verification replay in a bounded subprocess (thread-safe, no fork)."""
    rem = budget.remaining()
    if rem <= 0.0:
        return ReceiptReplayOutcome.timeout(
            "Combined wall-time budget exhausted before verification check"
        )
    env = dict(os.environ)
    src_dir = str(Path(__file__).resolve().parents[2])
    env["PYTHONPATH"] = f"{src_dir}:{env.get('PYTHONPATH', '')}".rstrip(":")
    env["CORVIS_REPLAY_TIMEOUT_SECONDS"] = str(rem)
    env["CORVIS_REPLAY_MAX_MEMORY_MB"] = str(max_memory_mb)
    rc, out_b, err_b, capped = _run_process_group_bounded_detailed(
        [sys.executable, "-c", _BOUNDED_REPLAY_CMD, mode, str(artifact_path), str(payload_path)],
        timeout_seconds=rem,
        max_memory_mb=max_memory_mb,
        env=env,
    )
    if rc == 124 or budget.exhausted():
        return ReceiptReplayOutcome.timeout(
            f"Verification replay ({mode}) exceeded combined wall-time budget"
        )
    if rc != 0:
        err_full = err_b.decode("utf-8", errors="replace").strip()
        err_tail = err_full[-160:]
        if is_resource_limit_failure(rc, err_full, 0.0, max_memory_mb, output_capped=capped):
            return ReceiptReplayOutcome.resource_limit(
                f"Verification replay ({mode}) hit resource limit (exit={rc}): {err_tail}",
                failure_metadata={
                    "resource_exceeded": "true",
                    "failed_tool": mode,
                    "failed_exit_code": str(rc),
                },
            )
        if is_tool_crash_failure(rc):
            return ReceiptReplayOutcome.error(
                f"Verification replay ({mode}) crashed on signal (exit={rc}): {err_tail}",
                failure_metadata={"failed_tool": mode, "failed_exit_code": str(rc)},
            )
        return ReceiptReplayOutcome.rejected(
            f"Verification replay ({mode}) failed (exit={rc}): {err_tail}"
        )
    parsed = json.loads(out_b.decode("utf-8"))
    if bool(parsed.get("memory_error")):
        return classify_replay_memory_error(str(parsed["msg"]), tool=mode)
    if "errno" in parsed:
        raw_errno = parsed["errno"]
        err_no = raw_errno if isinstance(raw_errno, int) else None
        return classify_replay_os_error(err_no, str(parsed["msg"]), tool=mode)
    if bool(parsed["ok"]):
        return ReceiptReplayOutcome.verified_ok(str(parsed["msg"]))
    return ReceiptReplayOutcome.rejected(str(parsed["msg"]))


def refuse_unless_scope(
    solver_id: str, claimed_scope: ClaimScope, required_scope: ClaimScope
) -> ReceiptReplayOutcome | None:
    """Return a refusal when a fixed-scope solver claims any scope but its own, else None."""
    if claimed_scope is required_scope:
        return None
    return ReceiptReplayOutcome.rejected(
        f"Solver {solver_id!r} cannot claim scope {claimed_scope.value!r} "
        f"(required: {required_scope.value!r})"
    )


def verify_graph_nauty_receipt(
    receipt_file: Path,
    req: SolverInput,
    claimed_scope: ClaimScope,
    budget: MonotonicBudget,
) -> ReceiptReplayOutcome:
    """Semantically verify a nauty + C++20 witness or exhaustive obstruction receipt."""
    if claimed_scope not in {ClaimScope.FINITE_WITNESS, ClaimScope.CERTIFIED_FINITE_OBSTRUCTION}:
        return ReceiptReplayOutcome.rejected(
            f"Solver 'graph_nauty_isomorph_free' cannot verify scope={claimed_scope.value!r}"
        )
    receipt, msg = parse_and_check_preserved_receipt(
        receipt_file, req, frozenset({"exact_witness"})
    )
    if receipt is None:
        return ReceiptReplayOutcome.rejected(msg)
    art_file = receipt_file.parent / "graph_nauty_artifact.json"
    ok_sha, sha_msg = check_regular_sha(art_file, receipt.artifact_sha256, "Graph nauty artifact")
    if not ok_sha:
        return ReceiptReplayOutcome.rejected(sha_msg)
    art = GraphNautyArtifact.model_validate_json(art_file.read_text(encoding="utf-8"))
    spec = GraphNautySpec.model_validate_json(req.payload_json)
    if art.problem_key != req.problem_key or art.spec != spec:
        return ReceiptReplayOutcome.rejected(
            "Sealed graph_nauty artifact does not match requested SolverInput"
        )
    expected_scope = (
        ClaimScope.FINITE_WITNESS
        if art.raw_output.found
        else ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    )
    if claimed_scope is not expected_scope:
        return ReceiptReplayOutcome.rejected(
            f"graph_nauty claim_scope={claimed_scope.value!r} != {expected_scope.value!r}"
        )
    return run_bounded_replay(
        "graph_nauty",
        art_file,
        receipt_file.parent / "solver_input_payload.json",
        budget,
        req.max_memory_mb,
    )


def verify_graph_sms_receipt(
    receipt_file: Path,
    req: SolverInput,
    claimed_scope: ClaimScope,
    budget: MonotonicBudget,
) -> ReceiptReplayOutcome:
    """Semantically verify an SMS (smsg v2.2.0) witness, UNSAT, or Lean disproof receipt on disk."""
    if claimed_scope not in {
        ClaimScope.FINITE_WITNESS,
        ClaimScope.CERTIFIED_FINITE_OBSTRUCTION,
        ClaimScope.COMPLETE_THEOREM,
    }:
        return ReceiptReplayOutcome.rejected(
            f"Solver 'graph_sms_isomorph_free' cannot verify scope={claimed_scope.value!r}"
        )
    receipt, msg = parse_and_check_preserved_receipt(
        receipt_file, req, frozenset({"exact_witness"})
    )
    if receipt is None:
        return ReceiptReplayOutcome.rejected(msg)
    art_file = receipt_file.parent / "graph_sms_artifact.json"
    ok_sha, sha_msg = check_regular_sha(art_file, receipt.artifact_sha256, "Graph SMS artifact")
    if not ok_sha:
        return ReceiptReplayOutcome.rejected(sha_msg)
    art = SmsArtifact.model_validate_json(art_file.read_text(encoding="utf-8"))
    spec = SmsGraphSpec.model_validate_json(req.payload_json)
    if art.problem_key != req.problem_key or art.spec != spec:
        return ReceiptReplayOutcome.rejected(
            "Sealed graph_sms artifact does not match requested SolverInput"
        )
    if art.outcome_kind == "sat_witness" and spec.lean_disproof_target is not None:
        expected_scope = ClaimScope.COMPLETE_THEOREM
    elif art.outcome_kind == "sat_witness":
        expected_scope = ClaimScope.FINITE_WITNESS
    else:
        expected_scope = ClaimScope.CERTIFIED_FINITE_OBSTRUCTION
    if claimed_scope is not expected_scope:
        return ReceiptReplayOutcome.rejected(
            f"graph_sms claim_scope={claimed_scope.value!r} != {expected_scope.value!r}"
        )
    if spec.lean_disproof_target is not None:
        ok_sms, msg_sms = verify_sms_artifact(
            art,
            spec,
            art_file.parent,
            timeout_seconds=max(0.05, budget.remaining()),
            max_memory_mb=req.max_memory_mb,
            replay_lean=True,
        )
        if not ok_sms:
            if budget.exhausted():
                return ReceiptReplayOutcome.timeout(msg_sms)
            return ReceiptReplayOutcome.rejected(msg_sms)
        return ReceiptReplayOutcome.verified_ok(msg_sms)
    return run_bounded_replay(
        "graph_sms",
        art_file,
        receipt_file.parent / "solver_input_payload.json",
        budget,
        req.max_memory_mb,
    )


GRAPH_NAUTY_RECEIPT_REPLAY = ReceiptReplay(
    verify=verify_graph_nauty_receipt,
    modes=(ReplayMode("graph_nauty", verify_graph_nauty_receipt_on_disk),),
)
GRAPH_SMS_RECEIPT_REPLAY = ReceiptReplay(
    verify=verify_graph_sms_receipt, modes=(ReplayMode("graph_sms", verify_sms_receipt_on_disk),)
)
