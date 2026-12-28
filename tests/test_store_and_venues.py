from __future__ import annotations

from pathlib import Path

import pytest

from erdos_verifier.models import FileHashEntry, StatementLock
from math_engine.adapters import (
    CampaignStore,
    CanonicalHostMismatchError,
    ConcurrentRevisionConflictError,
    StoreError,
)
from math_engine.brain import CampaignState, GoalDAG, GoalNode
from math_engine.exec_core import (
    BudgetLedger,
    Intent,
    Receipt,
    ReceiptStatus,
    SideEffectClass,
)

SHA_A = "a" * 64
SHA_B = "b" * 64
SHA_MAN = "c" * 64


def _state(*, host: str = "worker-a", rev: int = 0, used_actions: int = 0) -> CampaignState:
    return CampaignState(
        slug="store-test",
        canonical_writer_host=host,
        statement_lock=StatementLock(
            problem_id="store-test",
            variant="main",
            canonical_module="Statement",
            canonical_prop="Target",
            lean_toolchain="leanprover/lean4:v4.33.1",
            lake_manifest_sha256=SHA_MAN,
            statement_files=(FileHashEntry(path="Statement.lean", sha256=SHA_A),),
            primary_source_url="https://example.org/p",
            primary_source_locator="Sec 1",
        ),
        goal_dag=GoalDAG(
            root_id="root", nodes=(GoalNode(node_id="root", kind="root", statement="T"),)
        ),
        budget_ledger=BudgetLedger(
            max_actions=20,
            used_actions=used_actions,
            max_wall_seconds=100.0,
            max_storage_bytes=10000,
            max_tokens=1000,
        ),
        revision=rev,
    )


def _intent(
    seq: int = 1, *, se: SideEffectClass = SideEffectClass.IRREVERSIBLE_WRITE, idem: bool = False
) -> Intent:
    return Intent(
        run_id="r1",
        sequence_id=seq,
        capability="seal",
        target_id="root",
        statement_sha256=SHA_A,
        epoch=0,
        revision=0,
        payload_json="{}",
        side_effect=se,
        idempotent=idem,
    )


def _receipt(seq: int = 1, *, sha: str = SHA_A) -> Receipt:
    return Receipt(
        run_id="r1",
        intent_sequence_id=seq,
        capability="seal",
        target_id="root",
        statement_sha256=sha,
        epoch=0,
        status=ReceiptStatus.SUCCEEDED,
        detail="ok",
        elapsed_seconds=0.1,
    )


def test_campaign_store_cas_monotonic_budget_host_lock_and_atomic_restore(tmp_path: Path) -> None:
    store = CampaignStore(tmp_path / "c1", current_host="worker-a")
    assert store.state_path == tmp_path / "c1" / "state.json"
    assert store.journal_path == tmp_path / "c1" / "journal.jsonl"
    assert store.read_journal() == ()

    with pytest.raises(StoreError, match="does not exist"):
        store.load_state()
    with pytest.raises(CanonicalHostMismatchError):
        CampaignStore(tmp_path / "c1", current_host="worker-b").initialize_state(_state())

    s0 = store.initialize_state(_state(used_actions=2))
    assert s0.revision == 0
    with pytest.raises(StoreError, match="already exists"):
        store.initialize_state(_state())

    with pytest.raises(ConcurrentRevisionConflictError):
        store.save_state(s0.model_copy(update={"revision": 2}), expected_revision=1)
    with pytest.raises(StoreError, match="expected_revision \\+ 1"):
        store.save_state(s0.model_copy(update={"revision": 5}), expected_revision=0)
    with pytest.raises(StoreError, match="monotonically non-decreasing"):
        store.save_state(_state(rev=1, used_actions=0), expected_revision=0)

    from pydantic import ValidationError

    from math_engine.adapters.store import JournalEntry

    with pytest.raises(ValidationError):
        JournalEntry(kind="intent")
    with pytest.raises(ValidationError):
        JournalEntry(kind="receipt")

    def _failing_replace(_src: Path, _dst: Path) -> None:
        raise OSError("disk full during rename")

    def _unlink_then_fail(src: Path, _dst: Path) -> None:
        src.unlink()
        raise OSError("failed after unlinking tmp")

    bad_store = CampaignStore(tmp_path / "c1", current_host="worker-a", replace_fn=_failing_replace)
    with pytest.raises(StoreError, match="previous state restored"):
        bad_store.save_state(s0.model_copy(update={"revision": 1}), expected_revision=0)
    bad_store2 = CampaignStore(
        tmp_path / "c1", current_host="worker-a", replace_fn=_unlink_then_fail
    )
    with pytest.raises(StoreError, match="previous state restored"):
        bad_store2.save_state(s0.model_copy(update={"revision": 1}), expected_revision=0)
    assert store.load_state().revision == 0

    s1 = store.save_state(
        s0.model_copy(
            update={
                "revision": 1,
                "last_committed_sequence_id": 5,
                "budget_ledger": s0.budget_ledger.consume(actions=1),
            }
        ),
        expected_revision=0,
    )
    assert s1.revision == 1 and s1.budget_ledger.used_actions == 3
    with pytest.raises(StoreError, match="last_committed_sequence_id"):
        store.save_state(
            s1.model_copy(update={"revision": 2, "last_committed_sequence_id": 2}),
            expected_revision=1,
        )

    def _noop_replace(_src: Path, _dst: Path) -> None:
        return None

    noop_store = CampaignStore(tmp_path / "c1", current_host="worker-a", replace_fn=_noop_replace)
    with pytest.raises(StoreError, match="Post-write state verification failed"):
        noop_store.save_state(s1.model_copy(update={"revision": 2}), expected_revision=1)

    bad_init = CampaignStore(tmp_path / "c2", current_host="worker-a", replace_fn=_failing_replace)
    with pytest.raises(StoreError):
        bad_init.initialize_state(_state())

    foreign = CampaignStore(tmp_path / "c1", current_host="worker-b")
    with pytest.raises(CanonicalHostMismatchError):
        foreign.append_intent(_intent(1), canonical_writer_host="worker-b")

    pre_store = CampaignStore(tmp_path / "c3", current_host="worker-a")
    pre_store.append_intent(
        _intent(1, se=SideEffectClass.READ, idem=True), canonical_writer_host="worker-a"
    )
    assert len(pre_store.recover_unpaired_intents().unpaired_intents) == 1
    assert len(pre_store.recover_unpaired_intents().ambiguous_irreversible_intents) == 0

    store.append_intent(_intent(1), canonical_writer_host="worker-a")
    store.append_intent(_intent(2), canonical_writer_host="worker-a")
    store.append_receipt(_receipt(1, sha=SHA_B), canonical_writer_host="worker-a")
    store.append_receipt(_receipt(2, sha=SHA_A), canonical_writer_host="worker-a")
    with store.journal_path.open("a", encoding="utf-8") as h:
        h.write("\n")
    rec = store.recover_unpaired_intents()
    assert len(rec.unpaired_intents) == 1
    assert rec.unpaired_intents[0].sequence_id == 1
    assert len(rec.ambiguous_irreversible_intents) == 1
    assert len(rec.synthesized_unknown_receipts) == 1
    assert rec.synthesized_unknown_receipts[0].status is ReceiptStatus.UNKNOWN
    assert len(rec.mismatched_receipts) == 1

    store.append_intent(_intent(9), canonical_writer_host="worker-a")
    store.append_receipt(_receipt(9, sha=SHA_A), canonical_writer_host="worker-a")
    rec_uncommitted = store.recover_unpaired_intents()
    assert len(rec_uncommitted.uncommitted_receipts) == 1
    assert rec_uncommitted.uncommitted_receipts[0].intent_sequence_id == 9
