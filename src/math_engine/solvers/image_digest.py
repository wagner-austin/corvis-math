"""Pinned container image digest enforcement shared across native solver adapters.

Ensures that solvers requiring a pinned container image digest fail closed when
`ERDOS_IMAGE_DIGEST` is absent, malformed, or mismatched — both at solve time and
during independent disk receipt replay.
"""

from __future__ import annotations

import os
import re
from collections.abc import Callable

DIGEST_RE = re.compile(r"^sha256:[0-9a-f]{64}$")
EnvGetter = Callable[[str], str | None]


def resolve_runtime_image_digest(
    *,
    expected_image_digest: str | None,
    require_image_digest: bool,
    env_getter: EnvGetter = os.environ.get,
) -> tuple[str | None, bool, str]:
    """Read and validate `ERDOS_IMAGE_DIGEST` against pinned digest requirements."""
    raw = (env_getter("ERDOS_IMAGE_DIGEST") or "").strip()
    if raw and not DIGEST_RE.fullmatch(raw):
        return None, False, f"Malformed runtime ERDOS_IMAGE_DIGEST: {raw!r}"
    active = raw or None
    if expected_image_digest is not None:
        if active is None:
            return (
                None,
                False,
                f"Pinned image digest {expected_image_digest[:23]}... required, "
                "but runtime ERDOS_IMAGE_DIGEST is unset",
            )
        if active != expected_image_digest:
            return (
                None,
                False,
                f"Runtime ERDOS_IMAGE_DIGEST {active[:23]}... != "
                f"expected {expected_image_digest[:23]}...",
            )
    elif require_image_digest and active is None:
        return None, False, "Spec requires pinned image digest, but ERDOS_IMAGE_DIGEST is unset"
    return active, True, "ok"


def verify_artifact_image_digest(
    artifact_digest: str | None,
    *,
    expected_image_digest: str | None,
    require_image_digest: bool,
) -> tuple[bool, str]:
    """Verify a sealed artifact's `image_digest` against spec pinning constraints."""
    if artifact_digest is not None and not DIGEST_RE.fullmatch(artifact_digest):
        return False, f"Malformed artifact image_digest: {artifact_digest!r}"
    if expected_image_digest is not None:
        if artifact_digest != expected_image_digest:
            return (
                False,
                f"Artifact image_digest {artifact_digest!r} != "
                f"expected {expected_image_digest!r}",
            )
    elif require_image_digest and artifact_digest is None:
        return False, "Spec requires pinned image_digest, but artifact image_digest is missing"
    return True, "ok"
