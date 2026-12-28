"""One registration entry adds a backend: it dispatches, replays and lists at the real CLI.

The synthetic `test_square_root` backend lives only here (never in src) and is injected through
`cli.main(solver_registry=...)`, the launcher's own dependency seam. Its claim is easy to check
independently: the receipt names an integer whose square is the payload's target. Expected
values (7 for 49) are worked out by hand, never copied from the code's output.
"""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import ClassVar

import pytest
from pydantic import BaseModel, ConfigDict

from math_engine.catalog.models import SolverFamily
from math_engine.cli import main as cli_main
from math_engine.solvers import (
    ReceiptReplay,
    ReceiptReplayOutcome,
    ReplayMode,
    SolverRegistration,
    SolverRegistry,
    UnknownReplayModeError,
    UnknownSolverError,
    build_default_solver_registry,
    verify_receipt_for_request_budgeted,
)
from math_engine.solvers.contracts import (
    ClaimScope,
    MonotonicBudget,
    SolverCapability,
    SolverInput,
    SolverOutcomeStatus,
    SolverResult,
    SolverSpec,
    compute_payload_sha256,
)
from math_engine.solvers.receipt_verify import dispatch_replay_mode
from math_engine.solvers.receipt_verify_exact import (
    verify_lp_receipt,
    verify_native_receipt,
    verify_symbolic_receipt,
)
from math_engine.solvers.receipt_verify_workers import refuse_unless_scope
from math_engine.solvers.registration import ReceiptVerify

SOLVER_ID = "test_square_root"
HEAD_SHA = "c" * 40


class _SquarePayload(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)

    target: int


class _SquareReceipt(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True)

    root: int
    witness_sha256: str


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


@dataclass
class _SquareRootProducer:
    """Untrusted producer: claims VERIFIED; `offset` makes it lie about the root."""

    offset: int = 0
    payload_model: ClassVar[type[BaseModel]] = _SquarePayload

    @property
    def spec(self) -> SolverSpec:
        return SolverSpec(
            solver_id=SOLVER_ID,
            family=SolverFamily.FINITE_COUNTEREXAMPLE,
            capability=SolverCapability.CERTIFIER,
            description="Synthetic test backend: integer square root witness.",
        )

    def solve(self, req: SolverInput, *, budget: MonotonicBudget | None = None) -> SolverResult:
        target = _SquarePayload.model_validate_json(req.payload_json).target
        root = next(r for r in range(target + 1) if r * r >= target) + self.offset
        work = Path(req.work_dir)
        work.mkdir(parents=True, exist_ok=True)
        (work / "solver_input_payload.json").write_text(req.payload_json, encoding="utf-8")
        witness = work / "witness.txt"
        witness.write_text(f"{root}\n", encoding="utf-8")
        receipt = work / "receipt.json"
        receipt.write_text(
            _SquareReceipt(root=root, witness_sha256=_sha(witness)).model_dump_json(),
            encoding="utf-8",
        )
        return SolverResult(
            solver_id=SOLVER_ID,
            family=SolverFamily.FINITE_COUNTEREXAMPLE,
            capability=SolverCapability.CERTIFIER,
            problem_key=req.problem_key,
            run_id=req.run_id,
            head_sha=req.head_sha,
            payload_sha256=compute_payload_sha256(req.payload_json),
            outcome=SolverOutcomeStatus.VERIFIED,
            claim_scope=ClaimScope.FINITE_WITNESS,
            producer_claimed_hit=True,
            independently_verified=True,
            verified_receipt_path=str(receipt),
            receipt_sha256=_sha(receipt),
            detail="producer says verified",
        )


@dataclass
class _SquareReplay:
    """Trusted consumer replay, separate from the producer; records each call."""

    calls: list[str] = field(default_factory=list)

    def verify(
        self, receipt_file: Path, req: SolverInput, scope: ClaimScope, budget: MonotonicBudget
    ) -> ReceiptReplayOutcome:
        self.calls.append(receipt_file.name)
        refused = refuse_unless_scope(SOLVER_ID, scope, ClaimScope.FINITE_WITNESS)
        if refused is not None:
            return refused
        receipt = _SquareReceipt.model_validate_json(receipt_file.read_text(encoding="utf-8"))
        witness = receipt_file.parent / "witness.txt"
        if _sha(witness) != receipt.witness_sha256:
            return ReceiptReplayOutcome.rejected("witness hash mismatch")
        target = _SquarePayload.model_validate_json(req.payload_json).target
        if int(witness.read_text(encoding="utf-8")) ** 2 != target:
            return ReceiptReplayOutcome.rejected(f"root {receipt.root} does not square to {target}")
        return ReceiptReplayOutcome.verified_ok("square root replayed")


def _square_check(art_path: str, payload_path: str) -> tuple[bool, str]:
    return True, f"{art_path}:{payload_path}"


def _registry(producer: _SquareRootProducer, replay: _SquareReplay) -> SolverRegistry:
    """The default declaration plus exactly one synthetic entry: the whole cost of a backend."""
    return SolverRegistry(
        (
            *build_default_solver_registry().registrations(),
            SolverRegistration(
                producer,
                ReceiptReplay(replay.verify, (ReplayMode("test_square", _square_check),)),
            ),
        )
    )


def _solve(tmp_path: Path, registry: SolverRegistry, target: int) -> tuple[int, Path]:
    payload = tmp_path / "payload.json"
    payload.write_text(_SquarePayload(target=target).model_dump_json(), encoding="utf-8")
    out = tmp_path / "result.json"
    rc = cli_main(
        [
            "solve",
            "--solver",
            SOLVER_ID,
            "--problem-key",
            "synthetic:square",
            "--payload",
            str(payload),
            "--work-dir",
            str(tmp_path / "work"),
            "--out",
            str(out),
            "--head-sha",
            HEAD_SHA,
        ],
        solver_registry=registry,
    )
    return rc, out


def test_registered_dummy_backend_dispatches_and_replays_at_cli(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    replay = _SquareReplay()
    rc, out = _solve(tmp_path, _registry(_SquareRootProducer(), replay), 49)
    assert rc == 0
    result = SolverResult.model_validate_json(out.read_text(encoding="utf-8"))
    assert result.outcome is SolverOutcomeStatus.VERIFIED and result.independently_verified
    assert (tmp_path / "work" / "witness.txt").read_text(encoding="utf-8") == "7\n"
    assert replay.calls == ["receipt.json"]
    assert result.trace is not None
    assert [s.stage for s in result.trace.spans] == ["consumer_verify_replay"]
    assert "verified=True" in capsys.readouterr().out


def test_self_asserted_verified_result_is_never_printed_verified(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    replay = _SquareReplay()
    rc, out = _solve(tmp_path, _registry(_SquareRootProducer(offset=1), replay), 49)
    assert rc == 1
    result = SolverResult.model_validate_json(out.read_text(encoding="utf-8"))
    assert result.outcome is SolverOutcomeStatus.REJECTED
    assert result.independently_verified is False and result.verified_receipt_path is None
    assert "root 8 does not square to 49" in result.detail
    assert replay.calls == ["receipt.json"]
    printed = capsys.readouterr().out
    assert "outcome=rejected verified=False" in printed and "verified=True" not in printed


def test_tampered_identity_artifact_receipt_payload_or_scope_fail(tmp_path: Path) -> None:
    replay = _SquareReplay()
    registry = _registry(_SquareRootProducer(), replay)
    rc, out = _solve(tmp_path, registry, 49)
    assert rc == 0
    good = SolverResult.model_validate_json(out.read_text(encoding="utf-8"))
    req = SolverInput(
        run_id="solve-cli",
        head_sha=HEAD_SHA,
        problem_key="synthetic:square",
        statement_summary="tamper probes",
        work_dir=str(tmp_path / "work"),
        timeout_seconds=10.0,
        payload_json=_SquarePayload(target=49).model_dump_json(),
    )

    def check(result: SolverResult, *, solver_id: str = SOLVER_ID) -> tuple[bool, str]:
        out_r = verify_receipt_for_request_budgeted(
            result,
            req=req,
            expected_solver_id=solver_id,
            expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
            registry=registry,
        )
        return out_r.verified, out_r.detail

    assert check(good) == (True, "square root replayed")
    # Identity: another registered backend's id cannot vouch for this receipt.
    renamed = good.model_copy(update={"solver_id": "native_cpp_combinatorial"})
    assert check(renamed, solver_id="native_cpp_combinatorial")[0] is False
    assert check(good, solver_id="native_cpp_combinatorial")[0] is False
    # Scope: the replay owns its fixed scope.
    wide = good.model_copy(update={"claim_scope": ClaimScope.COMPLETE_THEOREM})
    assert check(wide) == (
        False,
        "Solver 'test_square_root' cannot claim scope 'complete_theorem' "
        "(required: 'finite_witness')",
    )
    # Family: a result relabelled to another family cannot borrow this registration.
    relabelled = good.model_copy(update={"family": SolverFamily.SAT_DRAT_SYMMETRY})
    rel_out = verify_receipt_for_request_budgeted(
        relabelled,
        req=req,
        expected_solver_id=SOLVER_ID,
        expected_family=SolverFamily.SAT_DRAT_SYMMETRY,
        registry=registry,
    )
    assert (rel_out.verified, rel_out.detail) == (
        False,
        "Registered solver family does not match the expected request family",
    )
    work = tmp_path / "work"
    # Artifact: a changed witness no longer matches the sealed receipt.
    (work / "witness.txt").write_text("8\n", encoding="utf-8")
    assert check(good) == (False, "witness hash mismatch")
    (work / "witness.txt").write_text("7\n", encoding="utf-8")
    # Sealed payload: rewriting the sealed request copy breaks the binding.
    sealed = work / "solver_input_payload.json"
    sealed.write_text(_SquarePayload(target=64).model_dump_json(), encoding="utf-8")
    assert check(good)[0] is False
    sealed.write_text(req.payload_json, encoding="utf-8")
    # Receipt: any byte change breaks the receipt hash before replay runs.
    calls_before = len(replay.calls)
    receipt = work / "receipt.json"
    receipt.write_text(receipt.read_text(encoding="utf-8") + " ", encoding="utf-8")
    assert check(good)[0] is False
    assert len(replay.calls) == calls_before


@pytest.mark.parametrize(
    ("verify", "solver_id", "claimed", "required"),
    [
        (verify_lp_receipt, "exact_rational_lp_cert", "finite_witness",
         "certified_finite_obstruction"),
        (verify_symbolic_receipt, "symbolic_det_elimination", "finite_witness",
         "certified_finite_obstruction"),
        (verify_native_receipt, "native_cpp_combinatorial", "complete_theorem", "finite_witness"),
    ],
)
def test_fixed_scope_replays_refuse_any_other_scope_before_reading(
    tmp_path: Path, verify: ReceiptVerify, solver_id: str, claimed: str, required: str
) -> None:
    """Each fixed-scope replay owns its scope: a wider or different claim never reaches disk."""
    req = SolverInput(
        run_id="scope",
        head_sha=HEAD_SHA,
        problem_key="synthetic:scope",
        statement_summary="scope probe",
        work_dir=str(tmp_path),
        payload_json="{}",
    )
    absent = tmp_path / "no_such_receipt.json"
    assert verify(
        absent, req, ClaimScope(claimed), MonotonicBudget.start(5.0)
    ) == ReceiptReplayOutcome.rejected(
        f"Solver {solver_id!r} cannot claim scope {claimed!r} (required: {required!r})"
    )


def test_removing_the_entry_leaves_no_residue(tmp_path: Path) -> None:
    registry = _registry(_SquareRootProducer(), _SquareReplay())
    rc, out = _solve(tmp_path, registry, 49)
    assert rc == 0
    good = SolverResult.model_validate_json(out.read_text(encoding="utf-8"))
    default = build_default_solver_registry()
    assert SOLVER_ID not in {spec.solver_id for spec in default.specs()}
    rem_out = verify_receipt_for_request_budgeted(
        good,
        req=SolverInput(
            run_id="solve-cli",
            head_sha=HEAD_SHA,
            problem_key="synthetic:square",
            statement_summary="removed backend",
            work_dir=str(tmp_path / "work"),
            timeout_seconds=10.0,
            payload_json=_SquarePayload(target=49).model_dump_json(),
        ),
        expected_solver_id=SOLVER_ID,
        expected_family=SolverFamily.FINITE_COUNTEREXAMPLE,
        registry=default,
    )
    assert (rem_out.verified, rem_out.detail) == (
        False,
        "Unsupported solver_id for semantic receipt verification: 'test_square_root'",
    )
    # The subprocess replay entry resolves modes from the canonical declaration only.
    assert dispatch_replay_mode("test_square", "a", "b") == (
        False,
        "Unknown replay mode: 'test_square'",
    )


def test_unknown_solver_is_refused_at_cli(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    payload = tmp_path / "p.json"
    payload.write_text("{}", encoding="utf-8")
    rc = cli_main(
        [
            "solve",
            "--solver",
            SOLVER_ID,
            "--problem-key",
            "synthetic:square",
            "--payload",
            str(payload),
            "--work-dir",
            str(tmp_path / "w"),
            "--out",
            str(tmp_path / "o.json"),
        ]
    )
    assert rc == 2
    assert "SOLVE_REFUSED code=unknown_solver solver=test_square_root" in capsys.readouterr().err
    assert not (tmp_path / "o.json").exists()


def test_duplicate_solver_or_replay_mode_registration_refuses() -> None:
    entry = SolverRegistration(
        _SquareRootProducer(),
        ReceiptReplay(_SquareReplay().verify, (ReplayMode("test_square", _square_check),)),
    )
    registry = SolverRegistry((entry,))
    with pytest.raises(ValueError, match=f"Duplicate solver plugin registration: '{SOLVER_ID}'"):
        registry.register(entry)
    taken = build_default_solver_registry().registrations()[0].replay.modes[0].name
    clash = SolverRegistration(
        _SquareRootProducer(),
        ReceiptReplay(_SquareReplay().verify, (ReplayMode(taken, _square_check),)),
    )
    with pytest.raises(ValueError, match=f"Duplicate replay mode registration: '{taken}'"):
        build_default_solver_registry().register(clash)
    twice = SolverRegistration(
        _SquareRootProducer(),
        ReceiptReplay(
            _SquareReplay().verify,
            (ReplayMode("same", _square_check), ReplayMode("same", _square_check)),
        ),
    )
    with pytest.raises(ValueError, match="Duplicate replay mode registration: 'same'"):
        SolverRegistry((twice,))


def test_solver_catalog_lists_the_entry_with_its_replay(
    capsys: pytest.CaptureFixture[str],
) -> None:
    registry = _registry(_SquareRootProducer(), _SquareReplay())
    assert cli_main(["solvers", "--json"], solver_registry=registry) == 0
    doc = json.loads(capsys.readouterr().out)
    assert [row["solver_id"] for row in doc] == [s.solver_id for s in registry.specs()]
    row = next(r for r in doc if r["solver_id"] == SOLVER_ID)
    assert row["replay_modes"] == ["test_square"]
    assert row["replay_verify"].endswith("_SquareReplay.verify")
    assert row["payload_model"] == "_SquarePayload"

    assert cli_main(["solvers", "--solver", SOLVER_ID], solver_registry=registry) == 0
    assert "modes=(test_square)" in capsys.readouterr().out
    assert cli_main(["solvers", "--solver", "absent_backend"], solver_registry=registry) == 2
    assert "Unknown solver plugin: 'absent_backend'" in capsys.readouterr().err


def test_default_roster_is_derived_from_the_declaration(
    capsys: pytest.CaptureFixture[str],
) -> None:
    """Every declared producer has one replay, every mode resolves, and the catalog lists each."""
    registry = build_default_solver_registry()
    registrations = registry.registrations()
    assert registrations
    assert cli_main(["solvers", "--json"]) == 0
    listed = json.loads(capsys.readouterr().out)
    assert [row["solver_id"] for row in listed] == [r.plugin.spec.solver_id for r in registrations]
    modes = [mode for r in registrations for mode in r.replay.modes]
    assert len({mode.name for mode in modes}) == len(modes)
    for mode in modes:
        assert registry.replay_check(mode.name) is mode.check
    assert all(row["replay_verify"] for row in listed)


def test_replay_check_for_enforces_owner_registration() -> None:
    """replay_check_for requires both a registered solver and a mode owned by that registration."""
    registry = _registry(_SquareRootProducer(), _SquareReplay())
    assert registry.replay_check_for(SOLVER_ID, "test_square") is _square_check
    with pytest.raises(UnknownSolverError):
        registry.replay_check_for("absent_solver", "test_square")
    with pytest.raises(UnknownReplayModeError):
        registry.replay_check_for(SOLVER_ID, "exact_sdp")
    with pytest.raises(UnknownSolverError):
        SolverRegistry(()).replay_check_for(SOLVER_ID, "test_square")
