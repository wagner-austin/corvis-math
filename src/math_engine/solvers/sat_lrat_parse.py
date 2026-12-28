"""Pure-kernel LRAT parsing, Lean statement/proof rendering, and RSS/wall subprocess runner."""

from __future__ import annotations

import contextlib
import os
import select
import shutil
import subprocess
import time
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from erdos_verifier.process_tree import (
    append_wall_clock_timeout_bytes,
    format_wall_clock_timeout,
)
from erdos_verifier.process_tree import (
    kill_and_reap_process_group as _kill_and_reap_process_group,
)
from math_engine.adapters.second_kernel import WhichFn
from math_engine.solvers.contracts import (
    MAX_CHILD_STREAM_BYTES,
    make_rlimit_preexec,
)
from math_engine.solvers.sat_lrat_rup_term import render_rup_proof_term_lean

LratProofStrategy = Literal["rup_proof_term", "lrat_kernel_decide"]
LratReceiptProofStrategy = Literal["rup_proof_term", "lrat_kernel_decide", "custom_lean_source"]
CADICAL_DRAT_CMD_PREFIX: tuple[str, ...] = ("cadical", "--no-binary")

_KERNEL_LIB_PATH = Path(__file__).resolve().parent / "lean_lrat" / "CorvisLratKernel.lean"
STATEMENT_MODULE = "Statement"
STATEMENT_PROP = "targetProp"
PROOF_MODULE = "LratUnsatProof"
PROOF_DECLARATION = "lrat_unsat_theorem"
SECOND_KERNEL_LRAT_DIR = "second_kernel_lrat"
REQUIRED_KERNEL_LRAT_BINARIES: tuple[str, ...] = (
    "lrat-check",
    "lean",
    "leanchecker",
    "lean4export",
    "nanoda_bin",
)


@dataclass(frozen=True)
class LratCompactedAction:
    """One parsed and densely re-indexed LRAT action ready for Lean rendering."""

    kind: Literal["addEmpty", "addRup", "addRat", "del"]
    step_id: int
    clause: tuple[int, ...] = ()
    pivot: int | None = None
    rup_hints: tuple[int, ...] = ()
    rat_hints: tuple[tuple[int, tuple[int, ...]], ...] = ()
    del_ids: tuple[int, ...] = ()


@dataclass(frozen=True)
class MeasuredCommandResult:
    """Subprocess exit status, captured output, wall ms, child peak RSS (MiB), and cap flag."""

    exit_code: int
    stdout: str
    stderr: str
    wall_ms: float
    peak_rss_mb: float
    output_capped: bool = False


MeasuredRunner = Callable[[Sequence[str]], MeasuredCommandResult]


def check_required_binaries(
    names: Sequence[str], *, which_fn: WhichFn = shutil.which
) -> str | None:
    """Return a refusal message naming the first missing binary, or None if all exist."""
    for binary in names:
        if which_fn(binary) is None:
            return f"Missing required binary {binary!r}; refusing fail-closed"
    return None


def render_cnf_statement_lean(
    num_vars: int,
    clauses: tuple[tuple[int, ...], ...],
    *,
    cnf_sha256: str,
) -> str:
    """Render `Statement.lean` importing ONLY `Std.Sat.CNF.Basic` for the hashed DIMACS CNF.

    Variable convention: DIMACS variable `k` (`1 <= k <= num_vars`) maps to `k - 1` in
    `Std.Sat.CNF Nat` (so DIMACS variable 1 lands at `0 : Nat`, `+k` -> `(k - 1, true)`,
    `-k` -> `(k - 1, false)`). `Statement.lean` never imports or names `KernelLrat`.
    """
    if num_vars < 1:
        raise ValueError(f"num_vars must be >= 1, got {num_vars}")
    clause_lines: list[str] = []
    for c_idx, clause in enumerate(clauses, start=1):
        rendered_lits: list[str] = []
        for lit in clause:
            var = abs(lit)
            if var < 1 or var > num_vars:
                raise ValueError(
                    f"CNF literal {lit} in clause {c_idx} outside 1..{num_vars}"
                )
            pol = "true" if lit > 0 else "false"
            rendered_lits.append(f"({var - 1}, {pol})")
        clause_lines.append("  [" + ", ".join(rendered_lits) + "]")
    body = ",\n".join(clause_lines)
    return (
        "import Std.Sat.CNF.Basic\n\n"
        f"-- Canonical DIMACS CNF SHA-256: {cnf_sha256}\n"
        "open Std.Sat\n\n"
        "def targetCnf : CNF Nat := ⟨#[\n"
        f"{body}\n"
        "]⟩\n\n"
        "def targetProp : Prop := targetCnf.Unsat\n"
    )


def parse_and_compact_lrat(
    lrat_text: str,
    *,
    num_cnf_clauses: int,
    num_vars: int,
) -> tuple[int, tuple[LratCompactedAction, ...]]:
    """Strictly parse text LRAT and compact non-consecutive lemma IDs to dense M+1, M+2, ...

    `drat-trim -L` omits unused lemma IDs, leaving gaps, whereas `DefaultFormula.insert` appends
    densely at `clauses.push`. RAT/BVA steps may introduce fresh extension variables `v > num_vars`,
    so this returns `(max_var, actions)` with `max_var >= num_vars`. Compaction is untrusted
    preprocessing: every compacted step is still re-checked inside Lean and `nanoda_bin`.
    """
    if num_cnf_clauses < 1 or num_vars < 1:
        raise ValueError("num_cnf_clauses and num_vars must both be >= 1")
    id_map: dict[int, int] = {i: i for i in range(1, num_cnf_clauses + 1)}
    next_id = num_cnf_clauses + 1
    max_var = num_vars
    actions: list[LratCompactedAction] = []
    saw_empty = False
    for line_no, raw_line in enumerate(lrat_text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("c"):
            continue
        toks = stripped.split()
        if len(toks) < 3 or toks[-1] != "0":
            raise ValueError(f"Malformed LRAT line {line_no}: expected trailing 0")
        step_id = int(toks[0])
        if step_id < 1:
            raise ValueError(f"Malformed LRAT line {line_no}: non-positive step_id {step_id}")
        if toks[1] == "d":
            del_ids: list[int] = []
            for tok in toks[2:-1]:
                cid = int(tok)
                if cid <= 0:
                    raise ValueError(f"Malformed LRAT deletion id {cid} on line {line_no}")
                if cid in id_map:
                    del_ids.append(id_map[cid])
            if del_ids:
                actions.append(
                    LratCompactedAction(kind="del", step_id=step_id, del_ids=tuple(del_ids))
                )
            continue
        if "0" not in toks[1:-1]:
            raise ValueError(f"Malformed LRAT line {line_no}: missing clause/hint separator 0")
        sep = toks.index("0", 1)
        lits: list[int] = []
        for tok in toks[1:sep]:
            lit = int(tok)
            if lit == 0:
                raise ValueError(f"Zero LRAT literal on line {line_no}")
            if abs(lit) > max_var:
                max_var = abs(lit)
            lits.append(lit)
        rup: list[int] = []
        rat: list[tuple[int, tuple[int, ...]]] = []
        cur_neg: int | None = None
        cur_rat_ids: list[int] = []
        for tok in toks[sep + 1 : -1]:
            hint = int(tok)
            if hint == 0:
                raise ValueError(f"Unexpected 0 inside LRAT hints on line {line_no}")
            if hint < 0:
                neg_cid = -hint
                if neg_cid not in id_map:
                    raise ValueError(f"Unknown negative LRAT hint {neg_cid} on line {line_no}")
                if cur_neg is not None:
                    rat.append((cur_neg, tuple(cur_rat_ids)))
                cur_neg = id_map[neg_cid]
                cur_rat_ids = []
            else:
                if hint not in id_map:
                    raise ValueError(f"Unknown LRAT hint clause id {hint} on line {line_no}")
                mapped = id_map[hint]
                if cur_neg is None:
                    rup.append(mapped)
                else:
                    cur_rat_ids.append(mapped)
        if cur_neg is not None:
            rat.append((cur_neg, tuple(cur_rat_ids)))
        new_id = next_id
        id_map[step_id] = new_id
        next_id += 1
        if not lits:
            if rat:
                raise ValueError(f"LRAT empty clause on line {line_no} cannot carry RAT hints")
            saw_empty = True
            actions.append(
                LratCompactedAction(kind="addEmpty", step_id=new_id, rup_hints=tuple(rup))
            )
        elif not rat:
            actions.append(
                LratCompactedAction(
                    kind="addRup", step_id=new_id, clause=tuple(lits), rup_hints=tuple(rup)
                )
            )
        else:
            actions.append(
                LratCompactedAction(
                    kind="addRat",
                    step_id=new_id,
                    clause=tuple(lits),
                    pivot=lits[0],
                    rup_hints=tuple(rup),
                    rat_hints=tuple(rat),
                )
            )
    if not saw_empty:
        raise ValueError("LRAT proof does not derive the empty clause")
    return max_var, tuple(actions)


def _format_lean_action(action: LratCompactedAction) -> str:
    if action.kind == "del":
        return f"  .del #[{', '.join(str(i) for i in action.del_ids)}]"
    rup_s = "#[" + ", ".join(str(i) for i in action.rup_hints) + "]"
    if action.kind == "addEmpty":
        return f"  .addEmpty {action.step_id} {rup_s}"
    lits_s = (
        "["
        + ", ".join(f"({abs(lit)}, {'true' if lit > 0 else 'false'})" for lit in action.clause)
        + "]"
    )
    if action.kind == "addRup":
        return f"  .addRup {action.step_id} {lits_s} {rup_s}"
    assert action.pivot is not None
    piv_s = f"({abs(action.pivot)}, {'true' if action.pivot > 0 else 'false'})"
    rat_s = (
        "#["
        + ", ".join(
            f"({cid}, #[{', '.join(str(r) for r in rids)}])" for cid, rids in action.rat_hints
        )
        + "]"
    )
    return f"  .addRat {action.step_id} {lits_s} {piv_s} {rup_s} {rat_s}"


def build_cadical_drat_cmd(cnf_path: Path, drat_path: Path) -> list[str]:
    """Build the canonical CaDiCaL text-DRAT command shared across SAT UNSAT routes."""
    return [*CADICAL_DRAT_CMD_PREFIX, str(cnf_path), str(drat_path)]


def select_lrat_proof_strategy(actions: Sequence[LratCompactedAction]) -> LratProofStrategy:
    """Select the Lean replay strategy strictly from the parsed LRAT certificate actions."""
    if any(action.kind == "addRat" for action in actions):
        return "lrat_kernel_decide"
    return "rup_proof_term"


def _render_kernel_decide_lrat_lean(
    *,
    num_vars: int,
    actions: Sequence[LratCompactedAction],
) -> str:
    lib_lines = [
        ln
        for ln in _KERNEL_LIB_PATH.read_text(encoding="utf-8").splitlines()
        if not ln.startswith("import ")
    ]
    lib_body = "\n".join(lib_lines)
    rendered_actions = ",\n".join(_format_lean_action(a) for a in actions)
    return (
        f"import {STATEMENT_MODULE}\n"
        "import Std.Tactic.BVDecide.LRAT.Internal.LRATCheckerSound\n"
        "import Std.Tactic.BVDecide.LRAT.Internal.Formula.Instance\n"
        "import Std.Tactic.BVDecide.LRAT.Internal.Convert\n\n"
        f"{lib_body}\n\n"
        "private def rawProof : List KernelLrat.RawAction := [\n"
        f"{rendered_actions}\n"
        "]\n\n"
        f"theorem {PROOF_DECLARATION} : {STATEMENT_PROP} :=\n"
        f"  KernelLrat.checkKernel_sound {num_vars + 1} rawProof targetCnf (by decide +kernel)\n"
    )


def render_lrat_proof_lean(
    *,
    num_vars: int,
    clauses: Sequence[tuple[int, ...]],
    actions: Sequence[LratCompactedAction],
) -> tuple[LratProofStrategy, str]:
    """Render untrusted `LratUnsatProof.lean` via proof-term RUP (0 RAT) or `checkKernel_sound`."""
    strategy = select_lrat_proof_strategy(actions)
    if strategy == "rup_proof_term":
        return strategy, render_rup_proof_term_lean(
            clauses=clauses,
            actions=actions,
            statement_module=STATEMENT_MODULE,
            statement_prop=STATEMENT_PROP,
            proof_declaration=PROOF_DECLARATION,
        )
    return strategy, _render_kernel_decide_lrat_lean(num_vars=num_vars, actions=actions)


def run_command_measured(
    cmd: Sequence[str],
    *,
    timeout_seconds: float,
    max_memory_mb: int | None = None,
    max_stdout_bytes: int = MAX_CHILD_STREAM_BYTES,
    max_stderr_bytes: int = MAX_CHILD_STREAM_BYTES,
) -> MeasuredCommandResult:
    """Run one bounded subprocess and measure exact wall_ms and child ru_maxrss (MiB)."""
    if timeout_seconds <= 0.0:
        msg = f"outer wall-time budget exhausted ({format_wall_clock_timeout(0.0)})"
        return MeasuredCommandResult(124, "", msg, 0.0, 0.0)
    t0 = time.monotonic()
    preexec = (
        make_rlimit_preexec(max_memory_mb, new_session=True)
        if max_memory_mb is not None
        else None
    )
    proc = subprocess.Popen(
        list(cmd),
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        preexec_fn=preexec,
        start_new_session=preexec is None,
    )
    assert proc.stdout is not None and proc.stderr is not None
    deadline = t0 + timeout_seconds
    out_buf = bytearray()
    err_buf = bytearray()
    open_r: dict[int, tuple[bytearray, int, bytes]] = {
        proc.stdout.fileno(): (out_buf, max_stdout_bytes, b"stdout cap exceeded"),
        proc.stderr.fileno(): (err_buf, max_stderr_bytes, b"stderr cap exceeded"),
    }
    for fd in open_r:
        os.set_blocking(fd, False)
    timed_out = False
    capped = False
    rusage_maxrss_kb = 0
    exit_code = 124
    reaped = False
    try:
        while open_r:
            rem = deadline - time.monotonic()
            if rem <= 0.0:
                timed_out = True
                break
            ready, _, _ = select.select(list(open_r), [], [], min(0.05, rem))
            for fd in ready:
                chunk = os.read(fd, 65536)
                if not chunk:
                    open_r.pop(fd, None)
                    continue
                buf, cap, cap_msg = open_r[fd]
                if len(buf) + len(chunk) > cap:
                    err_buf.extend(b"\n" + cap_msg)
                    capped = True
                    break
                buf.extend(chunk)
            if capped:
                break
        while not timed_out and not capped and not reaped:
            rem = deadline - time.monotonic()
            if rem <= 0.0:
                timed_out = True
                break
            pid, status, rusage = os.wait4(proc.pid, os.WNOHANG)
            if pid != 0:
                reaped = True
                rusage_maxrss_kb = int(rusage.ru_maxrss)
                exit_code = os.waitstatus_to_exitcode(status)
                proc.returncode = exit_code
            else:
                time.sleep(min(0.01, max(0.0, deadline - time.monotonic())))
    finally:
        if timed_out or capped or not reaped:
            _kill_and_reap_process_group(proc)
        with contextlib.suppress(OSError):
            proc.stdout.close()
        with contextlib.suppress(OSError):
            proc.stderr.close()
    wall_ms = round(max(0.0, (time.monotonic() - t0) * 1000.0), 3)
    rss_mb = round(max(0.0, rusage_maxrss_kb / 1024.0), 3)
    out_str = out_buf.decode("utf-8", errors="replace")
    err_str = err_buf.decode("utf-8", errors="replace")
    if timed_out:
        err_out = append_wall_clock_timeout_bytes(bytes(err_buf), timeout_seconds).decode(
            "utf-8", errors="replace"
        )
        return MeasuredCommandResult(124, out_str, err_out, wall_ms, rss_mb)
    if capped:
        return MeasuredCommandResult(1, out_str, err_str, wall_ms, rss_mb, output_capped=True)
    return MeasuredCommandResult(exit_code, out_str, err_str, wall_ms, rss_mb)
