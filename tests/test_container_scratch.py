"""Broken-invariant tests for scratch-workspace isolation, container-ID check, and allow-list."""

from __future__ import annotations

import hashlib
import json
import subprocess
from pathlib import Path

import pytest

from scripts.host_stmt_ref import HostVerificationError


def _synthetic_cert_pair(
    tmp_path: Path, *, include_forbidden: bool = False
) -> tuple[Path, Path]:
    """Create a matching synthetic `(stmt_ref_ndjson, export_ndjson)` pair for unit tests."""
    stmt_recs: list[object] = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "True"}},
        {"in": 2, "str": {"pre": 1, "str": "intro"}},
        {"in": 3, "str": {"pre": 0, "str": "canonicalProp"}},
        {"ie": 0, "sort": 0},
        {"ie": 1, "const": {"name": 1, "us": []}},
        {"ie": 2, "const": {"name": 2, "us": []}},
        {"axiom": {"name": 1, "levelParams": [], "type": 0, "isUnsafe": False}},
        {"def": {"name": 3, "levelParams": [], "type": 0, "value": 1, "safety": "safe"}},
    ]
    # Replace True axiom with inductive so closure has zero disallowed axioms.
    stmt_recs[7] = {
        "inductive": {
            "types": [
                {
                    "name": 1, "levelParams": [], "type": 0, "numParams": 0, "numIndices": 0,
                    "all": [1], "ctors": [2], "isRec": False, "isReflexive": False,
                }
            ],
            "ctors": [
                {
                    "name": 2, "levelParams": [], "type": 1, "induct": 1, "cidx": 0,
                    "numParams": 0, "numFields": 0,
                }
            ],
            "recs": [],
        }
    }
    ref_p = tmp_path / "synth_stmt_ref.ndjson"
    ref_p.write_text("\n".join(json.dumps(r) for r in stmt_recs) + "\n", encoding="utf-8")

    exp_recs = list(stmt_recs)
    exp_recs.extend(
        [
            {"in": 10, "str": {"pre": 0, "str": "_erdos_verifier_target"}},
            {"ie": 10, "const": {"name": 3, "us": []}},
        ]
    )
    proof_val = 2
    if include_forbidden:
        exp_recs.extend(
            [
                {"in": 11, "str": {"pre": 0, "str": "Nat.add_comm"}},
                {"ie": 11, "const": {"name": 11, "us": []}},
                {"thm": {"name": 11, "levelParams": [], "type": 1, "value": 2}},
            ]
        )
        proof_val = 11
    exp_recs.append(
        {"thm": {"name": 10, "levelParams": [], "type": 10, "value": proof_val}}
    )
    exp_p = tmp_path / f"synth_export_{'forb' if include_forbidden else 'ok'}.ndjson"
    exp_p.write_text("\n".join(json.dumps(r) for r in exp_recs) + "\n", encoding="utf-8")
    return ref_p, exp_p


def _synthetic_core_ref(tmp_path: Path) -> Path:
    from erdos_verifier.ndjson_cert import CORE_PRIMITIVE_DECLARATIONS

    recs: list[object] = [
        {"meta": {"format": {"version": "3.1.0"}}},
        {"in": 1, "str": {"pre": 0, "str": "u"}},
        {"ie": 0, "sort": 0},
    ]
    nids: dict[tuple[str, ...], int] = {(): 0}
    next_id = 10
    q_kinds = {"Quot": "type", "Quot.mk": "ctor", "Quot.lift": "lift", "Quot.ind": "ind"}
    for name in CORE_PRIMITIVE_DECLARATIONS:
        cur: tuple[str, ...] = ()
        for part in name.split("."):
            nxt = (*cur, part)
            if nxt not in nids:
                recs.append({"in": next_id, "str": {"pre": nids[cur], "str": part}})
                nids[nxt] = next_id
                next_id += 1
            cur = nxt
        nid = nids[cur]
        if name in {"propext", "Classical.choice", "Quot.sound"}:
            recs.append({"axiom": {"name": nid, "levelParams": [], "type": 0}})
        elif name in q_kinds:
            q_rec = {"name": nid, "levelParams": [1], "type": 0, "kind": q_kinds[name]}
            recs.append({"quot": q_rec})
        else:
            d_rec = {"name": nid, "levelParams": [], "type": 0, "value": 0, "safety": "safe"}
            recs.append({"def": d_rec})
    p = tmp_path / "synth_core_ref.ndjson"
    p.write_text("\n".join(json.dumps(r) for r in recs) + "\n", encoding="utf-8")
    return p


def test_verify_certified_scratch_bundle_host_kernel_only_and_broken_invariants(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """(B1, B2, g2, g4, g5, s2, s3) Host kernel-only verify, pinned bins, real claim enums."""
    from math_engine.exec_core.contracts import Mode, StopCode
    from math_engine.scorecard_models import OutcomeClass
    from scripts import host_nanoda_runner, host_nanoda_verify, host_stmt_ref

    assert Mode.COMPLETE.value == host_nanoda_verify._MODE_COMPLETE == "COMPLETE"
    assert StopCode.GOAL_VERIFIED.value == host_nanoda_verify._STOP_GOAL_VERIFIED
    assert OutcomeClass.COMPLETE_THEOREM.value == host_nanoda_verify._OUTCOME_COMPLETE_THEOREM
    nanoda_cfg = json.loads(host_nanoda_verify._host_nanoda_config_json())
    assert nanoda_cfg["unpermitted_axiom_hard_error"] is True

    repo_root = Path(__file__).resolve().parents[1]
    live = tmp_path / "live_cert"
    scratch = tmp_path / "scratch_cert"
    live.mkdir()
    scratch.mkdir()
    stmt_file = live / "Statement.lean"
    stmt_file.write_text("def canonicalProp : Prop := ∀ n : Nat, n + 0 = n\n", encoding="utf-8")
    spec_obj: dict[str, object] = {
        "slug": "cert_demo",
        "problem_id": "mathlib_prereg:nat_add_comm",
        "variant": "Nat.add_comm",
        "primary_source_url": "mathlib://v4.33.1/Init/Data/Nat/Basic.lean",
        "primary_source_locator": "Init/Data/Nat/Basic.lean#Nat.add_comm@sha256:abcd",
        "canonical_module": "Statement",
        "canonical_prop": "canonicalProp",
        "statement_relative_paths": ["Statement.lean"],
        "proposer_id": "model_sketch_proposer",
    }
    (live / "spec.json").write_text(json.dumps(spec_obj), encoding="utf-8")

    ref_nd, ok_nd = _synthetic_cert_pair(tmp_path, include_forbidden=False)
    _, forb_nd = _synthetic_cert_pair(tmp_path, include_forbidden=True)
    core_nd = _synthetic_core_ref(tmp_path)

    proof_src = "import Statement\ntheorem p : canonicalProp := trivial\n"
    proof_sha = hashlib.sha256(proof_src.encode("utf-8")).hexdigest()
    (scratch / "sealed_artifacts").mkdir()
    (scratch / "sealed_artifacts" / f"{proof_sha}.blob").write_text(proof_src, encoding="utf-8")
    cert_dir = scratch / "second_kernel_artifacts"
    cert_dir.mkdir()
    (cert_dir / "_TargetExport.ndjson").write_bytes(ok_nd.read_bytes())
    (scratch / "lean_verification_receipt.json").write_text(
        json.dumps({"passed": False, "forbidden_constants_checked": []}), encoding="utf-8"
    )
    state_dict: dict[str, object] = {
        "revision": 6,
        "mode": Mode.COMPLETE.value,
        "sealed_artifact_sha256": proof_sha,
        "sealed_blob_rel_path": f"sealed_artifacts/{proof_sha}.blob",
        "dual_kernel_receipt": {"dual_kernel_certified": True, "proof_artifact_sha256": proof_sha},
    }
    (scratch / "state.json").write_text(json.dumps(state_dict), encoding="utf-8")

    def _ok_nanoda(
        export_bytes: bytes, *, host: str, image_ref: str | None, timeout_seconds: int = 120
    ) -> str:
        assert export_bytes
        return "Checked 3 declarations with no typechecker errors"

    def _ok_ref(
        *, live_campaign_dir: Path, spec_dict: dict[str, object], host: str,
        image_ref: str | None, repo_root: Path, cache_dir: Path | None = None,
        timeout_seconds: int = 180,
    ) -> Path:
        return ref_nd

    def _ok_core(
        *, host: str, image_ref: str | None, repo_root: Path,
        cache_dir: Path | None = None, timeout_seconds: int = 180,
    ) -> Path:
        return core_nd

    # 1) Valid kernel export passes on host even with bogus container lean_verification_receipt.json
    verdict = host_nanoda_verify.verify_certified_scratch_bundle(
        scratch_dir=scratch, live_campaign_dir=live, repo_root=repo_root,
        nanoda_checker=_ok_nanoda, statement_exporter=_ok_ref, core_exporter=_ok_core,
        expected_core_ref_sha256=None,
    )
    assert verdict.verified and verdict.claimed_certified and verdict.proof_blob_sha256 == proof_sha
    assert verdict.statement_sha256 == hashlib.sha256(stmt_file.read_bytes()).hexdigest()
    assert verdict.core_ref_sha256 == hashlib.sha256(core_nd.read_bytes()).hexdigest()

    # 2) Compromised container forges ALL receipts while export uses forbidden Nat.add_comm
    (scratch / "lean_verification_receipt.json").write_text(
        json.dumps({"passed": True, "forbidden_constants_checked": ["Nat.add_comm"]}), "utf-8"
    )
    (cert_dir / "_TargetExport.ndjson").write_bytes(forb_nd.read_bytes())
    with pytest.raises(HostVerificationError, match=r"Nat\.add_comm"):
        host_nanoda_verify.verify_certified_scratch_bundle(
            scratch_dir=scratch, live_campaign_dir=live, repo_root=repo_root,
            nanoda_checker=_ok_nanoda, statement_exporter=_ok_ref, core_exporter=_ok_core,
            expected_core_ref_sha256=None,
        )
    (cert_dir / "_TargetExport.ndjson").write_bytes(ok_nd.read_bytes())

    # 3) Host nanoda rejection refuses bundle even with valid NDJSON structure
    def _reject_nanoda(
        export_bytes: bytes, *, host: str, image_ref: str | None, timeout_seconds: int = 120
    ) -> str:
        raise host_stmt_ref.HostVerificationError("Host nanoda_bin rejected certificate")

    with pytest.raises(HostVerificationError, match="nanoda_bin rejected"):
        host_nanoda_verify.verify_certified_scratch_bundle(
            scratch_dir=scratch, live_campaign_dir=live, repo_root=repo_root,
            nanoda_checker=_reject_nanoda, statement_exporter=_ok_ref, core_exporter=_ok_core,
            expected_core_ref_sha256=None,
        )

    # (s4) Enum AST reader reads exact values and fails loud on missing file or member
    contracts_p = repo_root / "src" / "math_engine" / "exec_core" / "contracts.py"
    read_enum = host_nanoda_runner._read_enum_literal_from_source
    assert read_enum(contracts_p, "Mode", "COMPLETE") == "COMPLETE"
    with pytest.raises(host_stmt_ref.HostVerificationError, match="missing"):
        read_enum(tmp_path / "nope.py", "Mode", "COMPLETE")
    with pytest.raises(host_stmt_ref.HostVerificationError, match="not found"):
        read_enum(contracts_p, "Mode", "NO_SUCH")

    # 6) (g5, s2) Missing state.json & real serialized claim markers (COMPLETE, list goal_dag.nodes)
    empty_s = tmp_path / "empty_s"
    empty_s.mkdir()
    unv = host_nanoda_verify.verify_certified_scratch_bundle(
        scratch_dir=empty_s, live_campaign_dir=live, repo_root=repo_root
    )
    assert unv.verified is False and unv.claimed_certified is False
    with pytest.raises(HostVerificationError, match=r"Missing state\.json"):
        host_nanoda_verify.verify_certified_scratch_bundle(
            scratch_dir=empty_s, live_campaign_dir=live, repo_root=repo_root,
            require_state_present=True,
        )
    (empty_s / "scorecard.json").write_text(
        json.dumps({"outcome_class": OutcomeClass.COMPLETE_THEOREM.value}), encoding="utf-8"
    )
    with pytest.raises(HostVerificationError, match=r"Missing state\.json"):
        host_nanoda_verify.verify_certified_scratch_bundle(
            scratch_dir=empty_s, live_campaign_dir=live, repo_root=repo_root
        )

    proved_node = {"id": "r", "kind": "formalization", "status": "proved"}
    for idx, state_payload in enumerate((
        {"revision": 3, "mode": "COMPLETE"},
        {"revision": 3, "active_activity": "ADVERSARIAL_AUDIT"},
        {"revision": 3, "final_audit_passed": True},
        {"revision": 3, "goal_dag": {"nodes": [proved_node], "edges": []}},
        {"revision": 3, "dual_kernel_receipt": {"dual_kernel_certified": False}},
    )):
        sneaky = tmp_path / f"sneaky_{idx}"
        sneaky.mkdir()
        (sneaky / "state.json").write_text(json.dumps(state_payload), encoding="utf-8")
        with pytest.raises(HostVerificationError, match=r"without regular _TargetExport\.ndjson"):
            host_nanoda_verify.verify_certified_scratch_bundle(
                scratch_dir=sneaky, live_campaign_dir=live, repo_root=repo_root
            )

    # Pure uncertified intermediate state (open formalization node + ACTIVE mode) = verified=False
    inter = tmp_path / "inter_s"
    inter.mkdir()
    open_node = {"id": "r", "kind": "formalization", "status": "open"}
    (inter / "state.json").write_text(
        json.dumps({
            "revision": 2, "mode": "ACTIVE", "active_activity": "EXPLORATION",
            "final_audit_passed": False,
            "goal_dag": {"nodes": [open_node], "edges": []},
        }),
        encoding="utf-8",
    )
    v_inter = host_nanoda_verify.verify_certified_scratch_bundle(
        scratch_dir=inter, live_campaign_dir=live, repo_root=repo_root
    )
    assert v_inter.verified is False and v_inter.claimed_certified is False
    with pytest.raises(HostVerificationError, match="uncertified"):
        host_nanoda_verify.verify_certified_scratch_bundle(
            scratch_dir=inter, live_campaign_dir=live, repo_root=repo_root, require_verified=True
        )

    # 7) (g2, B1) Host statement-ref & core-primitives caches verify on read and REBUILD on tamper!
    cache_d = tmp_path / "stmt_cache"
    rebuilds = 0
    core_rebuilds = 0

    def _fake_export(**_kw: object) -> bytes:
        nonlocal rebuilds
        rebuilds += 1
        return ref_nd.read_bytes()

    def _fake_core_export(**_kw: object) -> bytes:
        nonlocal core_rebuilds
        core_rebuilds += 1
        return core_nd.read_bytes()

    monkeypatch.setattr(host_stmt_ref, "_run_statement_reference_export", _fake_export)
    monkeypatch.setattr(host_stmt_ref, "_run_core_primitives_export", _fake_core_export)
    img_pin = "sha256:" + ("a" * 64)
    p1 = host_stmt_ref.export_sealed_statement_reference(
        live_campaign_dir=live, spec_dict=spec_obj, host="local",
        image_ref=img_pin, repo_root=repo_root, cache_dir=cache_d,
    )
    p2 = host_stmt_ref.export_sealed_statement_reference(
        live_campaign_dir=live, spec_dict=spec_obj, host="local",
        image_ref=img_pin, repo_root=repo_root, cache_dir=cache_d,
    )
    assert p1 == p2 and rebuilds == 1
    p1.write_text('{"tampered":true}\n', encoding="utf-8")
    p3 = host_stmt_ref.export_sealed_statement_reference(
        live_campaign_dir=live, spec_dict=spec_obj, host="local",
        image_ref=img_pin, repo_root=repo_root, cache_dir=cache_d,
    )
    assert p3 == p1 and rebuilds == 2 and p3.read_bytes() == ref_nd.read_bytes()

    # (s1) Core ref cache verifies directly against checked-in PINNED_CORE_REF_SHA256!
    core_sha = hashlib.sha256(core_nd.read_bytes()).hexdigest()
    monkeypatch.setattr(host_stmt_ref, "PINNED_CORE_REF_SHA256", core_sha)
    c1 = host_stmt_ref.export_core_primitives_reference(
        host="local", image_ref=img_pin, repo_root=repo_root, cache_dir=cache_d
    )
    c2 = host_stmt_ref.export_core_primitives_reference(
        host="local", image_ref=img_pin, repo_root=repo_root, cache_dir=cache_d
    )
    assert c1 == c2 and core_rebuilds == 1
    c1.write_text('{"tampered":true}\n', encoding="utf-8")
    c3 = host_stmt_ref.export_core_primitives_reference(
        host="local", image_ref=img_pin, repo_root=repo_root, cache_dir=cache_d
    )
    assert c3 == c1 and core_rebuilds == 2 and c3.read_bytes() == core_nd.read_bytes()
    # Wrong rebuilt core digest fails closed!
    monkeypatch.setattr(host_stmt_ref, "PINNED_CORE_REF_SHA256", "0" * 64)
    with pytest.raises(host_stmt_ref.HostVerificationError, match="SHA-256 mismatch"):
        host_stmt_ref.export_core_primitives_reference(
            host="local", image_ref=img_pin, repo_root=repo_root, cache_dir=cache_d
        )
    monkeypatch.undo()

    # 8) (g4, s3) Pinned digest + unpinned local binary SHA-256 refusal + remote hard-error config
    import shutil

    rogue_bin = tmp_path / "rogue_nanoda"
    rogue_bin.write_text("#!/bin/sh\necho no typechecker errors\n", encoding="utf-8")
    monkeypatch.setattr(shutil, "which", lambda _n: str(rogue_bin))
    with pytest.raises(host_stmt_ref.HostVerificationError, match="Unpinned local binary"):
        host_stmt_ref.resolve_pinned_local_binary(
            "nanoda_bin", host_stmt_ref.PINNED_NANODA_BIN_SHA256
        )

    # Image -> nanoda binary binding at the consumer entrypoint run_host_nanoda_check:
    # old/old and new/new accept; old/new, new/old, foreign binary, and unknown image refuse.
    def _fake_local_nanoda(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[bytes]:
        assert cmd[0] == str(rogue_bin.resolve())
        return subprocess.CompletedProcess(
            cmd, 0, b"Checked 3 declarations with no typechecker errors\n", b""
        )

    monkeypatch.setattr(subprocess, "run", _fake_local_nanoda)
    old_base = host_stmt_ref.PINNED_IMAGE_DIGEST_BASE
    old_img = host_stmt_ref.PINNED_IMAGE_DIGEST_UV
    new_img = host_stmt_ref.PINNED_IMAGE_DIGEST_XDIST
    native_img = host_stmt_ref.PINNED_IMAGE_DIGEST_NATIVE_PROOF
    old_hash = host_stmt_ref.PINNED_RETAINED_NANODA_BIN_SHA256
    new_hash = host_stmt_ref.PINNED_NANODA_BIN_SHA256
    for img_ref, bin_hash, allowed in (
        (old_base, old_hash, True),
        (old_img, old_hash, True),
        (new_img, new_hash, True),
        (native_img, new_hash, True),
        (native_img, old_hash, False),
        (native_img, "0" * 64, False),
        (old_base, new_hash, False),
        (old_img, new_hash, False),
        (new_img, old_hash, False),
        (new_img, "0" * 64, False),
        ("sha256:" + ("f" * 64), new_hash, False),
    ):
        monkeypatch.setattr(host_stmt_ref, "sha256_regular_file", lambda _p, h=bin_hash: h)
        if allowed:
            local_out = host_nanoda_verify.run_host_nanoda_check(
                ok_nd.read_bytes(), host="local", image_ref=img_ref
            )
            assert "no typechecker errors" in local_out
        else:
            with pytest.raises(host_stmt_ref.HostVerificationError):
                host_nanoda_verify.run_host_nanoda_check(
                    ok_nd.read_bytes(), host="local", image_ref=img_ref
                )
    monkeypatch.setenv("ERDOS_IMAGE_DIGEST", old_img)
    monkeypatch.setattr(host_stmt_ref, "sha256_regular_file", lambda _p: old_hash)
    assert "no typechecker errors" in host_nanoda_verify.run_host_nanoda_check(
        ok_nd.read_bytes(), host="local", image_ref=None
    )
    monkeypatch.setattr(host_stmt_ref, "sha256_regular_file", lambda _p: new_hash)
    with pytest.raises(host_stmt_ref.HostVerificationError):
        host_nanoda_verify.run_host_nanoda_check(
            ok_nd.read_bytes(), host="local", image_ref=None
        )
    monkeypatch.undo()

    with pytest.raises(host_stmt_ref.HostVerificationError, match="pinned sha256"):
        host_nanoda_verify.run_host_nanoda_check(
            ok_nd.read_bytes(), host="worker-a", image_ref="erdos-pilot-verifier:latest"
        )
    seen_ssh: list[list[str]] = []

    def _fake_remote_nanoda(cmd: list[str], **_kw: object) -> subprocess.CompletedProcess[bytes]:
        seen_ssh.append(cmd)
        return subprocess.CompletedProcess(
            cmd, 0, b"Checked 3 declarations with no typechecker errors\n", b""
        )

    monkeypatch.setattr(subprocess, "run", _fake_remote_nanoda)
    out = host_nanoda_verify.run_host_nanoda_check(
        ok_nd.read_bytes(), host="worker-a", image_ref="sha256:" + ("c" * 64)
    )
    assert "no typechecker errors" in out
    remote_cmd_str = seen_ssh[0][-1]
    assert "--network=none" in remote_cmd_str and "--read-only" in remote_cmd_str
    assert "--entrypoint /usr/local/bin/nanoda_bin" in remote_cmd_str
    assert ":rw" not in remote_cmd_str and "docker image inspect" in remote_cmd_str
    assert '"unpermitted_axiom_hard_error": true' in remote_cmd_str


def test_host_stmt_exec_kills_session_child_and_cleans_containers(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """host_stmt_exec kills start_new_session descendants and cleans named containers on failure."""
    import os
    import signal
    import sys
    import time

    from scripts import host_stmt_exec

    pid_file = tmp_path / "stmt_child.pid"
    hang_code = (
        "import pathlib, subprocess, sys, time; "
        "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'], "
        "start_new_session=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL); "
        f"pathlib.Path({str(pid_file)!r}).write_text(str(p.pid), encoding='utf-8'); "
        "time.sleep(30)"
    )
    rc, _out_b, err_b = host_stmt_exec.run_tree_bounded(
        [sys.executable, "-c", hang_code], timeout_seconds=0.5
    )
    assert rc == 124 and b"wall_clock budget expired after" in err_b
    cpid = int(pid_file.read_text(encoding="utf-8").strip())
    pstat = Path(f"/proc/{cpid}/stat")
    cstate = "gone"
    reap_deadline = time.monotonic() + 1.0
    while True:
        cstate = pstat.read_text(encoding="utf-8").split()[2] if pstat.exists() else "gone"
        if cstate in {"Z", "gone"} or time.monotonic() >= reap_deadline:
            break
        time.sleep(0.02)
    if cstate not in {"Z", "gone"}:
        os.killpg(cpid, signal.SIGKILL)
    assert cstate in {"Z", "gone"}

    seen_cmds: list[list[str]] = []

    # Local and remote export containers embed inner timeout --kill-after=5 under --rm --init.
    def _ok_tree(cmd: list[str], **_kw: object) -> tuple[int, bytes, bytes]:
        seen_cmds.append(list(cmd))
        return 0, b"ok-ndjson\n", b""

    monkeypatch.setattr(host_stmt_exec, "run_tree_bounded", _ok_tree)
    pin = "sha256:" + ("a" * 64)
    assert (
        host_stmt_exec.run_pinned_export_container(
            host="local", pinned=pin, inner_cmd="echo hi", timeout_seconds=15,
            purpose="test", input_files=[("Statement.lean", b"def T := True\n")],
            error_cls=RuntimeError,
        )
        == b"ok-ndjson\n"
    )
    assert (
        host_stmt_exec.run_pinned_export_container(
            host="local", pinned=pin, inner_cmd="echo hi", timeout_seconds=15,
            purpose="test", input_files=None, error_cls=RuntimeError,
        )
        == b"ok-ndjson\n"
    )
    assert (
        host_stmt_exec.run_pinned_export_container(
            host="worker-a", pinned=pin, inner_cmd="echo hi", timeout_seconds=15,
            purpose="test", input_files=[("Statement.lean", b"def T := True\n")],
            error_cls=RuntimeError,
        )
        == b"ok-ndjson\n"
    )
    assert "--name" in seen_cmds[0] and "--rm" in seen_cmds[0] and "--init" in seen_cmds[0]
    assert seen_cmds[0][-6:-2] == ["timeout", "--kill-after=5", "15", "bash"]
    assert f"{pin} timeout --kill-after=5 15 bash -lc 'echo hi'" in seen_cmds[2][-1]

    def _to_tree(cmd: list[str], **_kw: object) -> tuple[int, bytes, bytes]:
        seen_cmds.append(list(cmd))
        return 124, b"", b"wall_clock budget expired after 15.000s"

    monkeypatch.setattr(host_stmt_exec, "run_tree_bounded", _to_tree)
    with pytest.raises(RuntimeError, match=r"wall_clock budget expired after 15\.000s"):
        host_stmt_exec.run_pinned_export_container(
            host="worker-a", pinned=pin, inner_cmd="sleep 60", timeout_seconds=15,
            purpose="test", input_files=None, error_cls=RuntimeError,
        )
