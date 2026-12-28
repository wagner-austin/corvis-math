"""Registry-wide metadata conformance and Phase 5C behavioral budget/sentinel conformance."""

from __future__ import annotations

import time
from pathlib import Path

import pytest
from pydantic import BaseModel

from math_engine.cli_workspace import build_solver_catalog_entries, example_payload_rel_path
from math_engine.solvers import (
    ClaimScope,
    MonotonicBudget,
    SolverInput,
    SolverOutcomeStatus,
    build_default_solver_registry,
)
from tests.mantel_fixture import load_mantel_flag_algebra_problem


def test_default_solver_registry_declarative_conformance() -> None:
    """Every registered plugin has unique solver_id and non-empty declarative metadata spec."""
    registry = build_default_solver_registry()
    plugins = registry.list_plugins()
    assert len(plugins) >= 1
    seen_ids: set[str] = set()
    for plugin in plugins:
        spec = plugin.spec
        assert spec.solver_id not in seen_ids
        seen_ids.add(spec.solver_id)
        assert spec.description.strip()
        assert registry.get(spec.solver_id) is plugin


@pytest.mark.parametrize(
    ("solver_id", "valid_payload", "refused_payload"),
    [
        (
            "exact_rational_sdp_cert",
            load_mantel_flag_algebra_problem().model_dump_json(),
            load_mantel_flag_algebra_problem()
            .model_copy(update={"requested_claim_scope": ClaimScope.COMPLETE_THEOREM})
            .model_dump_json(),
        ),
    ],
)
def test_phase5c_plugins_shared_budget_and_sentinel_conformance(
    tmp_path: Path,
    solver_id: str,
    valid_payload: str,
    refused_payload: str,
) -> None:
    """Shared contract: expired budget -> TIMEOUT, refused solve preserves sentinel payload."""
    plugin = build_default_solver_registry().get(solver_id)
    work = tmp_path / solver_id
    work.mkdir()
    sentinel = work / "solver_input_payload.json"
    sentinel.write_bytes(b"immutable-sentinel\n")

    expired = MonotonicBudget(started_monotonic=time.monotonic() - 10.0, budget_seconds=1.0)
    res_to = plugin.solve(
        SolverInput(
            run_id="conf-to",
            head_sha="a" * 40,
            problem_key="conf-to",
            statement_summary="conformance timeout",
            work_dir=str(work),
            payload_json=valid_payload,
            timeout_seconds=10.0,
            max_memory_mb=512,
        ),
        budget=expired,
    )
    assert res_to.outcome is SolverOutcomeStatus.TIMEOUT
    assert res_to.trace is not None and res_to.trace.budget_exhausted is True
    assert sentinel.read_bytes() == b"immutable-sentinel\n"

    res_ref = plugin.solve(
        SolverInput(
            run_id="conf-ref",
            head_sha="a" * 40,
            problem_key="conf-ref",
            statement_summary="conformance refusal",
            work_dir=str(work),
            payload_json=refused_payload,
            timeout_seconds=10.0,
            max_memory_mb=512,
        )
    )
    assert res_ref.outcome is SolverOutcomeStatus.REJECTED
    assert sentinel.read_bytes() == b"immutable-sentinel\n"


def test_solver_registry_payload_schemas_and_example_files() -> None:
    """Every registered plugin exposes a Pydantic payload_model & valid example under receipts/."""
    repo_root = Path(__file__).resolve().parent.parent
    local_dir = repo_root / "receipts" / "solver_examples"
    examples_dir = local_dir if local_dir.is_dir() else Path("/input")
    assert examples_dir.is_dir(), f"Missing solver examples directory at {local_dir} or /input"

    registry = build_default_solver_registry()
    entries = build_solver_catalog_entries(registry)
    assert len(entries) == len(registry.list_plugins())

    for plugin, entry in zip(registry.list_plugins(), entries, strict=True):
        sid = plugin.spec.solver_id
        assert entry.solver_id == sid
        assert issubclass(plugin.payload_model, BaseModel)
        schema = plugin.payload_model.model_json_schema()
        assert isinstance(schema, dict) and "properties" in schema
        assert entry.example_payload_path == example_payload_rel_path(sid)

        example_file = examples_dir / f"{sid}.json"
        assert example_file.is_file(), f"Missing example payload for {sid}: {example_file}"
        validated = plugin.payload_model.model_validate_json(
            example_file.read_text(encoding="utf-8")
        )
        assert isinstance(validated, plugin.payload_model)
