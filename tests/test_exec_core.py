from __future__ import annotations

import pytest
from pydantic import ValidationError

from math_engine.exec_core import (
    BudgetLedger,
    Capability,
    Catalog,
    SideEffectClass,
)


def _catalog() -> Catalog:
    return Catalog(
        version="v1",
        capabilities=(
            Capability(
                name="read_op",
                side_effect=SideEffectClass.READ,
                idempotent=True,
                description="Read-only query",
            ),
            Capability(
                name="rev_idem",
                side_effect=SideEffectClass.REVERSIBLE_WRITE,
                idempotent=True,
                description="Idempotent reversible scratch write",
            ),
            Capability(
                name="rev_nonidem",
                side_effect=SideEffectClass.REVERSIBLE_WRITE,
                idempotent=False,
                description="Non-idempotent reversible write",
            ),
            Capability(
                name="irrev_seal",
                side_effect=SideEffectClass.IRREVERSIBLE_WRITE,
                idempotent=False,
                description="Irreversible external publication or lock",
            ),
        ),
    )


def _budget(
    *,
    max_actions: int = 10,
    used_actions: int = 0,
    max_wall: float = 60.0,
    used_wall: float = 0.0,
    max_storage: int = 1000,
    used_storage: int = 0,
    max_tokens: int = 1000,
    used_tokens: int = 0,
) -> BudgetLedger:
    return BudgetLedger(
        max_actions=max_actions,
        used_actions=used_actions,
        max_wall_seconds=max_wall,
        used_wall_seconds=used_wall,
        max_storage_bytes=max_storage,
        used_storage_bytes=used_storage,
        max_tokens=max_tokens,
        used_tokens=used_tokens,
    )


def test_catalog_and_budget_contracts() -> None:
    cat = _catalog()
    assert cat.lookup("read_op") is not None
    assert cat.lookup("missing") is None
    with pytest.raises(ValidationError):
        Catalog(
            version="v1",
            capabilities=(cat.capabilities[0], cat.capabilities[0]),
        )

    b = _budget()
    assert b.exceeded_reason() is None
    b2 = b.consume(actions=2, wall_seconds=1.5, storage_bytes=10, tokens=5)
    assert b2.used_actions == 2
    assert b2.used_wall_seconds == 1.5
    with pytest.raises(ValueError, match="non-negative"):
        b.consume(actions=-1)
    assert "actions" in (_budget(max_actions=1, used_actions=1).exceeded_reason() or "")
    assert "wall_seconds" in (_budget(max_wall=1.0, used_wall=1.0).exceeded_reason() or "")
    assert "storage_bytes" in (_budget(max_storage=1, used_storage=1).exceeded_reason() or "")
    assert "tokens" in (_budget(max_tokens=1, used_tokens=1).exceeded_reason() or "")
