"""Execute fixed verifier templates parameterized only by validated Lean names."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Literal

from erdos_verifier.lean_constant_audit import (
    build_owned_constant_audit_meta_block,
    validate_forbidden_constants,
)
from erdos_verifier.lean_owned_retrieval import RetrievalTemplate
from erdos_verifier.sat_verify import CommandResult, CommandRunner

_DECL_LINE_PREFIX = "MATHLIB_DECL_JSON:"
_NON_THM_PREFIX = "MATHLIB_NON_THM_COUNT:"
_EXPOSED_PREFIX = "ISOLATION_EXPOSED:"
AST_BINDING_PASS_MARKER = "MATH_ENGINE_AST_BINDING_PASS"


def _names(values: tuple[str, ...]) -> tuple[str, ...]:
    # Retain ordering and duplicates (hypotheses may repeat), rejecting normalization.
    for value in values:
        if validate_forbidden_constants((value,)) != (value,):
            raise ValueError(f"Noncanonical Lean name: {value!r}")
    return values


@dataclass(frozen=True)
class TypePinTemplate:
    """An exact-type wrapper over declarations in already verified modules."""

    imports: tuple[str, ...]
    hypotheses: tuple[str, ...]
    conclusion: str
    proof: str
    theorem: str
    negated: bool = False

    def render(self) -> str:
        _names((*self.imports, *self.hypotheses, self.conclusion, self.proof, self.theorem))
        imports = "\n".join(f"import {module}" for module in self.imports)
        conclusion = f"¬ {self.conclusion}" if self.negated else self.conclusion
        arrow = " → ".join((*self.hypotheses, conclusion))
        return f"{imports}\n\ntheorem {self.theorem} : {arrow} := {self.proof}\n"


@dataclass(frozen=True)
class AuditTemplate:
    """Fixed all-owned expression audit, optionally including an exact-type wrapper."""

    imports: tuple[str, ...]
    owned_modules: tuple[str, ...]
    entry: str
    sentinel: str
    forbidden_constants: tuple[str, ...]
    target: TypePinTemplate | None = None

    def render(self) -> str:
        _names((*self.imports, *self.owned_modules, self.entry, self.sentinel,
                *self.forbidden_constants))
        imports = "\n".join(f"import {module}" for module in self.imports)
        header = self.target.render() if self.target is not None else f"{imports}\n"
        audit = build_owned_constant_audit_meta_block(
            owned_modules=self.owned_modules, entry_declaration=self.entry,
            sentinel=self.sentinel, forbidden_constants=self.forbidden_constants,
        )
        return f"import Lean\n{header}\n{audit}"


@dataclass(frozen=True)
class EnumerateTemplate:
    """Inspect theorem declarations in a pinned imported module."""

    module: str

    def render(self) -> str:
        _names((self.module,))
        return (
            f"import {self.module}\n"
            "open Lean Meta\n\n"
            "#eval show MetaM Unit from do\n"
            "  let env ← getEnv\n"
            f'  let some modIdx := env.getModuleIdx? `{self.module} | throwError "missing module"\n'
            "  let mut nonThm : Nat := 0\n"
            "  let mut lines : Array String := #[]\n"
            "  for (name, cinfo) in env.constants.map₁.toList do\n"
            "    if env.getModuleIdxFor? name == some modIdx then\n"
            "      if !name.isInternal && !name.isInternalDetail then\n"
            "        match cinfo with\n"
            "        | .thmInfo val =>\n"
            "          if val.levelParams.isEmpty then\n"
            "            let fmt ← withOptions (fun o =>\n"
            "              o.setBool `pp.universes false\n"
            "                |>.setBool `pp.funBinderTypes true\n"
            "                |>.setBool `pp.coercions true\n"
            "                |>.setBool `pp.coercions.types true\n"
            "                |>.setBool `pp.numericTypes true) do\n"
            "              ppExpr val.type\n"
            '            let rendered := fmt.pretty.replace "\\n" " "\n'
            f'            lines := lines.push s!"{_DECL_LINE_PREFIX}{{name}}|{{rendered}}"\n'
            "        | _ => nonThm := nonThm + 1\n"
            f'  IO.println s!"{_NON_THM_PREFIX}{{nonThm}}"\n'
            "  for ln in lines.qsort (· < ·) do\n"
            "    IO.println ln\n"
        )


@dataclass(frozen=True)
class IsolationTemplate:
    """Check whether named constants are exposed by a fixed import closure."""

    imports: tuple[str, ...]
    declarations: tuple[str, ...]

    def render(self) -> str:
        _names((*self.imports, *self.declarations))
        imports = "\n".join(f"import {module}" for module in self.imports)
        checks = "\n".join(
            f'  if (env.find? `{name}).isSome then IO.println "{_EXPOSED_PREFIX}{name}"'
            for name in self.declarations
        )
        return (
            f"{imports}\nopen Lean\n\n#eval show CoreM Unit from do\n"
            f"  let env ← getEnv\n{checks}\n"
        )


@dataclass(frozen=True)
class EquivalenceTemplate:
    """Kernel equality between named propositions or an imported theorem's type."""

    imports: tuple[str, ...]
    left: str
    right: str
    sentinel: str
    kind: Literal["iff", "original_type"] = "iff"

    def render(self) -> str:
        _names((*self.imports, self.left, self.right, self.sentinel))
        header = "\n".join(f"import {module}" for module in self.imports)
        if self.kind == "original_type":
            body = (
                "private def _fcTypeOf {p : Prop} (_ : p) : Prop := p\n"
                f"private theorem _fc_orig_equiv_check : _fcTypeOf @{self.left}"
                f" = {self.right} := rfl\n"
            )
        else:
            body = f"theorem _verif_ast_binding : {self.left} ↔ {self.right} := Iff.rfl\n"
        return (
            f"{header}\n\n{body}\n"
            f'#eval IO.println "{AST_BINDING_PASS_MARKER}"\n'
            f'#eval IO.println "{self.sentinel}"\n'
        )


OwnedTemplate = (
    TypePinTemplate
    | AuditTemplate
    | EnumerateTemplate
    | IsolationTemplate
    | RetrievalTemplate
    | EquivalenceTemplate
)


def run_owned_lean_template(
    template: OwnedTemplate,
    *,
    module: str,
    directory: Path,
    lean_path: str,
    runner: CommandRunner,
    emit_artifact: bool = False,
) -> CommandResult:
    """Run a fixed template; this privileged execution boundary accepts no source text."""
    _names((module,))
    source = directory / Path(*module.split(".")).with_suffix(".lean")
    artifact = source.with_suffix(".olean")
    if source.exists() or source.is_symlink() or artifact.exists() or artifact.is_symlink():
        raise ValueError("Owned template requires fresh source and artifact paths")
    rendered = (template.render(directory / "_baseline_premises.jsonl")
                if isinstance(template, RetrievalTemplate) else template.render())
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text(rendered, encoding="utf-8")
    return runner([
        "env", f"LEAN_PATH={lean_path}", "lean", "--trust=0",
        "-DmaxHeartbeats=400000", "-DElab.async=false",
        *(["-o", str(artifact)] if emit_artifact else []),
        "--root", str(directory), str(source),
    ])
