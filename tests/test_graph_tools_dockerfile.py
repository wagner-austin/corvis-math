from __future__ import annotations

import re
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
DOCKERFILE = REPO_ROOT / "docker" / "Dockerfile"
_STAGE_RE = re.compile(r"(?m)^FROM\s+.+?\s+AS\s+([A-Za-z0-9_-]+)\s*$")


def _split_stages(text: str) -> dict[str, str]:
    matches = list(_STAGE_RE.finditer(text))
    stages: dict[str, str] = {}
    for idx, match in enumerate(matches):
        name = match.group(1)
        start = match.end()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(text)
        stages[name] = text[start:end]
    return stages


def test_pins() -> None:
    text = DOCKERFILE.read_text(encoding="utf-8")
    stages = _split_stages(text)
    assert "verifier" in stages
    assert "lrat-catcher" in stages

    verifier_body = stages["verifier"]
    for forbidden in ("lrat-catcher", "leansms", "flag-algebras", "LRATCatcher"):
        assert forbidden not in verifier_body

    lrat_body = stages["lrat-catcher"]
    assert "6b1b7ded2d3c36a3f04a07611fb59752097e384e" in lrat_body
    assert "8e42cb47110924a831f7ea1821328269249ed6ed" in lrat_body
    assert "8fa708e4c8a00a8951dadc5c0f68863d057fcfab" in lrat_body
    assert "362320787de778bd273ae0973fe7f6bf3613aa80" in lrat_body
    assert "git rev-parse HEAD^{tree}" in lrat_body
    assert "--branch" not in lrat_body
    assert " -b " not in lrat_body
    assert "mathlib" not in lrat_body.lower()
    assert "cache get" not in lrat_body.lower()
    assert "/opt/erdos-graph-tool-version.json" in lrat_body

    sms_body = stages["leansms"]
    assert "8fa708e4c8a00a8951dadc5c0f68863d057fcfab" in sms_body
    assert "362320787de778bd273ae0973fe7f6bf3613aa80" in sms_body
    assert "git rev-parse HEAD^{tree}" in sms_body
    assert "v4.24.0-rc1/bin/lake" in sms_body
    assert "lake build LeanSMS LeanSMS.Theorems.MurtySimonGeneral murty-simon-generate" in sms_body
    assert "chmod -R a+rX /opt/elan " not in sms_body

    flag_body = stages["flag-algebras"]
    assert "439d3e64e02ff044a5e8b2b01937f8d7f36c84b6" in flag_body
    assert "7749976b045bd1b9f5a0e6d4e9b50a0e480e2af5" in flag_body
    assert "git rev-parse HEAD^{tree}" in flag_body
    assert "v4.27.0/bin" in flag_body
    assert "lake build LeanFlagAlgebras.Automation.FlagCertificate" in flag_body
    assert "lake build LeanFlagAlgebras.Flagmatic.Mantel" in flag_body
