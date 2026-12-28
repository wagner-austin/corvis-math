from __future__ import annotations

import pytest


@pytest.fixture(autouse=True)
def _default_test_docker_hosts(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("CORVIS_MATH_DOCKER_HOSTS", "worker-a,worker-b,worker-c")
