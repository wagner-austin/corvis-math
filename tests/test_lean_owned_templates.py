"""Fixed-template execution preserves type pins and rejects source injection."""

from pathlib import Path

import pytest

from erdos_verifier.lean_owned_templates import (
    TypePinTemplate,
    run_owned_lean_template,
)
from erdos_verifier.runner import default_command_runner


@pytest.mark.parametrize("name", ["True\n#eval IO.println 1", " True", "A..B", "A\"B"])
def test_owned_template_rejects_non_names_before_writing(tmp_path: Path, name: str) -> None:
    template = TypePinTemplate((), (), name, "True.intro", "target")
    with pytest.raises(ValueError):
        run_owned_lean_template(template, module="Owned", directory=tmp_path, lean_path="",
                                runner=default_command_runner)
    assert not (tmp_path / "Owned.lean").exists()
