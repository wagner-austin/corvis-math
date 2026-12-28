"""Single-writer CAS campaign store with flock, write-ahead journal, and atomic swap-restore."""

from __future__ import annotations

import fcntl
import os
import shutil
import socket
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, Field, ValidationError, model_validator

from math_engine.brain.state import CampaignState
from math_engine.exec_core.contracts import (
    STRICT_CONFIG,
    Intent,
    Receipt,
    ReceiptStatus,
    SideEffectClass,
)


class StoreError(RuntimeError):
    """Base error for campaign state persistence and recovery invariants."""


class CanonicalHostMismatchError(StoreError):
    """Raised when a non-canonical host attempts to mutate a single-writer campaign."""


class ConcurrentRevisionConflictError(StoreError):
    """Raised when a CAS save detects that on-disk revision advanced concurrently."""


class CampaignInputFormatError(StoreError):
    """A persisted `state.json` or journal record does not validate at this revision."""


class JournalEntry(BaseModel):
    """Single write-ahead journal line recording either a dispatched Intent or its Receipt."""

    model_config = STRICT_CONFIG

    kind: Literal["intent", "receipt"]
    intent: Intent | None = None
    receipt: Receipt | None = None

    @model_validator(mode="after")
    def _validate_payload(self) -> JournalEntry:
        if self.kind == "intent" and (self.intent is None or self.receipt is not None):
            raise ValueError("kind='intent' requires intent and forbids receipt")
        if self.kind == "receipt" and (self.receipt is None or self.intent is not None):
            raise ValueError("kind='receipt' requires receipt and forbids intent")
        return self


class RecoveryReport(BaseModel):
    """Summary of unpaired intents, uncommitted receipts, and mismatched journal rows."""

    model_config = STRICT_CONFIG

    unpaired_intents: tuple[Intent, ...]
    ambiguous_irreversible_intents: tuple[Intent, ...]
    synthesized_unknown_receipts: tuple[Receipt, ...]
    mismatched_receipts: tuple[Receipt, ...] = ()
    uncommitted_receipts: tuple[Receipt, ...] = ()
    total_journal_entries: int = Field(ge=0)


def _fsync_file(path: Path) -> None:
    with path.open("rb") as handle:
        os.fsync(handle.fileno())


class CampaignStore:
    """Concurrency-safe persistent store for `campaigns/<slug>/state.json` and `journal.jsonl`.

    Enforces:
    - Single canonical writer host check (flock is host-local).
    - Exclusive flock around state and journal mutations.
    - Compare-And-Swap (CAS) on monotonic `CampaignState.revision`.
    - Write-ahead `Intent -> Receipt` journal where unpaired `IRREVERSIBLE_WRITE` intents
      recover strictly as `ReceiptStatus.UNKNOWN` (never auto-replayed).
    - `state-change-verified` atomic write -> validate -> fsync -> backup -> replace ->
      restore-on-failure semantics.
    """

    def __init__(
        self,
        campaign_dir: Path,
        *,
        current_host: str | None = None,
        replace_fn: Callable[[Path, Path], None] | None = None,
    ) -> None:
        self._dir = campaign_dir
        self._current_host = current_host if current_host is not None else socket.gethostname()
        self._replace_fn: Callable[[Path, Path], None] = (
            replace_fn if replace_fn is not None else os.replace
        )
        self._state_path = self._dir / "state.json"
        self._backup_path = self._dir / "state.json.bak"
        self._tmp_path = self._dir / "state.json.tmp"
        self._journal_path = self._dir / "journal.jsonl"
        self._lock_path = self._dir / ".lock"

    @property
    def state_path(self) -> Path:
        return self._state_path

    @property
    def journal_path(self) -> Path:
        return self._journal_path

    @contextmanager
    def _exclusive_lock(self) -> Iterator[None]:
        self._dir.mkdir(parents=True, exist_ok=True)
        with self._lock_path.open("a+", encoding="utf-8") as lock_file:
            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
            try:
                yield
            finally:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)

    def _assert_canonical_host(self, canonical_writer_host: str) -> None:
        if canonical_writer_host != self._current_host:
            raise CanonicalHostMismatchError(
                f"Campaign writer host is {canonical_writer_host!r}; "
                f"refusing mutation from host {self._current_host!r}"
            )

    def load_state(self) -> CampaignState:
        """Read and strictly validate the persisted `state.json` snapshot."""
        if not self._state_path.is_file():
            raise StoreError(f"Campaign state file does not exist: {self._state_path}")
        try:
            # Bytes, so a file that is not UTF-8 is an input error rather than a decode traceback.
            return CampaignState.model_validate_json(self._state_path.read_bytes())
        except ValidationError as exc:
            raise CampaignInputFormatError(
                f"{self._state_path} does not validate ({exc.error_count()} error(s))"
            ) from exc

    def initialize_state(self, initial_state: CampaignState) -> CampaignState:
        """Persist the initial snapshot for a brand-new campaign (fails if already exists)."""
        self._assert_canonical_host(initial_state.canonical_writer_host)
        with self._exclusive_lock():
            if self._state_path.exists():
                raise StoreError(f"Campaign state already exists: {self._state_path}")
            self._write_validated_atomic(initial_state)
            return self.load_state()

    def save_state(self, new_state: CampaignState, *, expected_revision: int) -> CampaignState:
        """Atomically persist `new_state` iff on-disk revision equals `expected_revision`."""
        self._assert_canonical_host(new_state.canonical_writer_host)
        with self._exclusive_lock():
            current = self.load_state()
            self._assert_canonical_host(current.canonical_writer_host)
            if current.revision != expected_revision:
                raise ConcurrentRevisionConflictError(
                    f"CONCURRENT_REVISION_CONFLICT: expected revision {expected_revision}, "
                    f"found on-disk revision {current.revision}"
                )
            if new_state.revision != expected_revision + 1:
                raise StoreError(
                    f"New state revision must be expected_revision + 1 ({expected_revision + 1}), "
                    f"got {new_state.revision}"
                )
            if (
                new_state.budget_ledger.used_actions < current.budget_ledger.used_actions
                or new_state.budget_ledger.used_wall_seconds
                < current.budget_ledger.used_wall_seconds
                or new_state.budget_ledger.used_storage_bytes
                < current.budget_ledger.used_storage_bytes
                or new_state.budget_ledger.used_tokens < current.budget_ledger.used_tokens
            ):
                raise StoreError(
                    "BudgetLedger cumulative usage counters must be monotonically non-decreasing"
                )
            if new_state.last_committed_sequence_id < current.last_committed_sequence_id:
                raise StoreError("last_committed_sequence_id must be monotonically non-decreasing")
            self._write_validated_atomic(new_state)
            verified = self.load_state()
            if verified.revision != new_state.revision:
                raise StoreError(
                    f"Post-write state verification failed: expected revision "
                    f"{new_state.revision}, read {verified.revision}"
                )
            return verified

    def _write_validated_atomic(self, state: CampaignState) -> None:
        payload = state.model_dump_json(indent=2) + "\n"
        # Validate serialization round-trip before touching the live state file.
        CampaignState.model_validate_json(payload)

        with self._tmp_path.open("w", encoding="utf-8") as tmp_handle:
            tmp_handle.write(payload)
            tmp_handle.flush()
            os.fsync(tmp_handle.fileno())

        # Re-read temp file from disk to verify written bytes parse identically.
        CampaignState.model_validate_json(self._tmp_path.read_text(encoding="utf-8"))

        had_existing = self._state_path.is_file()
        if had_existing:
            shutil.copy2(self._state_path, self._backup_path)
            _fsync_file(self._backup_path)

        try:
            self._replace_fn(self._tmp_path, self._state_path)
        except Exception as exc:
            if had_existing and self._backup_path.is_file():
                shutil.copy2(self._backup_path, self._state_path)
                _fsync_file(self._state_path)
                # Verify restored state is intact.
                CampaignState.model_validate_json(self._state_path.read_text(encoding="utf-8"))
            if self._tmp_path.is_file():
                self._tmp_path.unlink()
            raise StoreError(
                f"Atomic state replacement failed and previous state restored: {exc}"
            ) from exc

    def append_intent(self, intent: Intent, *, canonical_writer_host: str) -> None:
        """Durably append an Intent to the write-ahead journal BEFORE adapter execution."""
        self._assert_canonical_host(canonical_writer_host)
        self._append_journal_entry(JournalEntry(kind="intent", intent=intent))

    def append_receipt(self, receipt: Receipt, *, canonical_writer_host: str) -> None:
        """Durably append a verified Receipt to the write-ahead journal AFTER execution."""
        self._assert_canonical_host(canonical_writer_host)
        self._append_journal_entry(JournalEntry(kind="receipt", receipt=receipt))

    def _append_journal_entry(self, entry: JournalEntry) -> None:
        line = entry.model_dump_json() + "\n"
        with self._exclusive_lock():
            if self._state_path.is_file():
                persisted = self.load_state()
                self._assert_canonical_host(persisted.canonical_writer_host)
            with self._journal_path.open("a", encoding="utf-8") as handle:
                handle.write(line)
                handle.flush()
                os.fsync(handle.fileno())

    def read_journal(self) -> tuple[JournalEntry, ...]:
        """Parse every write-ahead journal record strictly."""
        if not self._journal_path.is_file():
            return ()
        entries: list[JournalEntry] = []
        lines = self._journal_path.read_bytes().splitlines()
        for number, raw in enumerate(lines, start=1):
            line = raw.strip()
            if not line:
                continue
            try:
                entries.append(JournalEntry.model_validate_json(line))
            except ValidationError as exc:
                raise CampaignInputFormatError(
                    f"{self._journal_path} line {number} does not validate "
                    f"({exc.error_count()} error(s))"
                ) from exc
        return tuple(entries)

    def recover_unpaired_intents(
        self,
        *,
        last_committed_sequence_id: int | None = None,
    ) -> RecoveryReport:
        """Detect crash-orphaned intents, mismatched receipts, and uncommitted journal receipts.

        A Receipt pairs with an Intent ONLY if (run_id, sequence_id, epoch, capability,
        target_id, statement_sha256) ALL match. When `last_committed_sequence_id` is supplied
        (or read from persisted state.json), paired receipts with sequence_id greater than
        `last_committed_sequence_id` are reported in `uncommitted_receipts` so a receipt-before-
        state crash gap is never silently ignored.
        """
        entries = self.read_journal()
        committed_seq = last_committed_sequence_id
        if committed_seq is None and self._state_path.is_file():
            committed_seq = self.load_state().last_committed_sequence_id
        intents_by_key: dict[tuple[str, int], Intent] = {}
        receipts_by_key: dict[tuple[str, int], list[Receipt]] = {}

        for entry in entries:
            if entry.kind == "intent":
                assert entry.intent is not None
                key = (entry.intent.run_id, entry.intent.sequence_id)
                intents_by_key[key] = entry.intent
            else:
                assert entry.receipt is not None
                key = (entry.receipt.run_id, entry.receipt.intent_sequence_id)
                receipts_by_key.setdefault(key, []).append(entry.receipt)

        unpaired: list[Intent] = []
        ambiguous_irreversible: list[Intent] = []
        synthesized: list[Receipt] = []
        mismatched: list[Receipt] = []
        uncommitted: list[Receipt] = []

        for key in sorted(intents_by_key):
            intent = intents_by_key[key]
            candidates = receipts_by_key.get(key, [])
            matched_receipt: Receipt | None = None
            for receipt in candidates:
                if (
                    receipt.epoch == intent.epoch
                    and receipt.capability == intent.capability
                    and receipt.target_id == intent.target_id
                    and receipt.statement_sha256 == intent.statement_sha256
                ):
                    matched_receipt = receipt
                else:
                    mismatched.append(receipt)
            if matched_receipt is not None:
                if committed_seq is not None and matched_receipt.intent_sequence_id > committed_seq:
                    uncommitted.append(matched_receipt)
                continue
            unpaired.append(intent)
            if intent.side_effect is SideEffectClass.IRREVERSIBLE_WRITE or not intent.idempotent:
                ambiguous_irreversible.append(intent)
                synthesized.append(
                    Receipt(
                        run_id=intent.run_id,
                        intent_sequence_id=intent.sequence_id,
                        capability=intent.capability,
                        target_id=intent.target_id,
                        statement_sha256=intent.statement_sha256,
                        epoch=intent.epoch,
                        status=ReceiptStatus.UNKNOWN,
                        detail=(
                            "Crash recovery: unpaired write-ahead Intent with non-idempotent/"
                            "irreversible side effect must not be auto-replayed"
                        ),
                        elapsed_seconds=0.0,
                    )
                )

        return RecoveryReport(
            unpaired_intents=tuple(unpaired),
            ambiguous_irreversible_intents=tuple(ambiguous_irreversible),
            synthesized_unknown_receipts=tuple(synthesized),
            mismatched_receipts=tuple(mismatched),
            uncommitted_receipts=tuple(uncommitted),
            total_journal_entries=len(entries),
        )
