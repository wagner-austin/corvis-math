"""Single canonical stdlib-only Lean 4.33.1 transitive owned-constant & forbidden-premise audit."""

from __future__ import annotations

import re
from collections.abc import Sequence
from dataclasses import dataclass
from typing import Final

ALL_OWNED_PASS_MARKER: Final[str] = "MATH_ENGINE_ALL_OWNED_AUDIT_PASS"

_LEAN_CONST_NAME_RE: Final[re.Pattern[str]] = re.compile(
    r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$"
)


def validate_forbidden_constants(forbidden_constants: Sequence[str]) -> tuple[str, ...]:
    """Validate and deduplicate Lean constant names before splicing into a Lean audit module."""
    cleaned: list[str] = []
    seen: set[str] = set()
    for raw in forbidden_constants:
        name = raw.strip()
        if not name or _LEAN_CONST_NAME_RE.fullmatch(name) is None:
            raise ValueError(f"Invalid forbidden Lean constant name: {raw!r}")
        if name not in seen:
            seen.add(name)
            cleaned.append(name)
    return tuple(cleaned)


def is_mathlib_target_identity(
    *,
    problem_id: str,
    primary_source_url: str | None = None,
) -> bool:
    """Return True when `problem_id` or `primary_source_url` identifies a Mathlib target."""
    base_pid = problem_id.split("::", 1)[0].strip()
    return base_pid.startswith(("mathlib:", "mathlib_prereg")) or (
        primary_source_url is not None and primary_source_url.strip().startswith("mathlib://")
    )


def campaign_requires_forbidden_constants(
    *,
    is_model_arm: bool,
    problem_id: str,
    primary_source_url: str | None = None,
    excluded_premises: Sequence[str] | None = None,
) -> bool:
    """Return True iff the campaign requires a non-empty forbidden-constants set."""
    return (
        is_model_arm
        or is_mathlib_target_identity(
            problem_id=problem_id, primary_source_url=primary_source_url
        )
        or bool(excluded_premises)
    )


def _extract_locator_declaration(primary_source_locator: str | None) -> str | None:
    if not primary_source_locator or "#" not in primary_source_locator:
        return None
    frag = primary_source_locator.split("#", 1)[1].split("@", 1)[0].strip()
    if frag and _LEAN_CONST_NAME_RE.fullmatch(frag) is not None:
        return frag
    return None


def extract_target_lean_declarations(
    *,
    problem_id: str,
    variant: str | None = None,
    primary_source_url: str | None = None,
    primary_source_locator: str | None = None,
    source_declaration: str | None = None,
    canonical_prop: str | None = None,
) -> tuple[str, ...]:
    """Derive target Lean declaration(s) from lock/manifest identity (one canonical owner)."""
    candidates: list[str] = []
    base_pid = problem_id.split("::", 1)[0].strip()
    is_mathlib = is_mathlib_target_identity(
        problem_id=problem_id, primary_source_url=primary_source_url
    )

    def _add(raw: str | None) -> None:
        if raw is None:
            return
        name = raw.strip()
        if (
            name
            and name != canonical_prop
            and _LEAN_CONST_NAME_RE.fullmatch(name) is not None
        ):
            candidates.append(name)

    if source_declaration is not None and (is_mathlib or "." in source_declaration):
        _add(source_declaration)

    if base_pid.startswith("mathlib:"):
        _add(base_pid[len("mathlib:") :])
    elif "." in base_pid:
        _add(base_pid)

    if is_mathlib:
        _add(_extract_locator_declaration(primary_source_locator))
        if variant is not None and "." in variant:
            _add(variant)
        if not candidates:
            raise ValueError(
                f"Mathlib target {problem_id!r} has no extractable target Lean declaration "
                f"(variant={variant!r}, locator={primary_source_locator!r})"
            )

    return validate_forbidden_constants(candidates)


@dataclass(frozen=True)
class CampaignForbiddenConstants:
    """Target declarations (full-closure gate) separated from excluded premises (proof border)."""

    target_constants: tuple[str, ...]
    excluded_premises: tuple[str, ...]

    @property
    def all_constants(self) -> tuple[str, ...]:
        return tuple(dict.fromkeys((*self.target_constants, *self.excluded_premises)))


def split_campaign_forbidden_constants(
    *,
    problem_id: str,
    excluded_premises: Sequence[str] | None = None,
    variant: str | None = None,
    primary_source_url: str | None = None,
    primary_source_locator: str | None = None,
    source_declaration: str | None = None,
    canonical_prop: str | None = None,
    require_non_empty: bool = False,
) -> CampaignForbiddenConstants:
    """Derive target declarations and excluded premises separately through the single owner."""
    targets = extract_target_lean_declarations(
        problem_id=problem_id,
        variant=variant,
        primary_source_url=primary_source_url,
        primary_source_locator=primary_source_locator,
        source_declaration=source_declaration,
        canonical_prop=canonical_prop,
    )
    target_set = frozenset(targets)
    validated_excl = (
        validate_forbidden_constants(excluded_premises)
        if excluded_premises is not None
        else ()
    )
    excluded_only = tuple(name for name in validated_excl if name not in target_set)
    result = CampaignForbiddenConstants(
        target_constants=targets,
        excluded_premises=excluded_only,
    )
    if require_non_empty and not (result.target_constants or result.excluded_premises):
        raise ValueError(
            f"Campaign {problem_id!r} requires a non-empty forbidden_constants set "
            "(provide a Mathlib target lock declaration or retrieval_excluded_premises)"
        )
    return result


def collect_campaign_forbidden_constants(
    *,
    problem_id: str,
    excluded_premises: Sequence[str] | None = None,
    variant: str | None = None,
    primary_source_url: str | None = None,
    primary_source_locator: str | None = None,
    source_declaration: str | None = None,
    canonical_prop: str | None = None,
    require_non_empty: bool = False,
) -> tuple[str, ...]:
    """Collect target declaration(s) plus all excluded premises; optionally refuse empty set."""
    return split_campaign_forbidden_constants(
        problem_id=problem_id,
        excluded_premises=excluded_premises,
        variant=variant,
        primary_source_url=primary_source_url,
        primary_source_locator=primary_source_locator,
        source_declaration=source_declaration,
        canonical_prop=canonical_prop,
        require_non_empty=require_non_empty,
    ).all_constants


def build_owned_constant_audit_meta_block(
    *,
    owned_modules: tuple[str, ...],
    entry_declaration: str,
    sentinel: str,
    forbidden_constants: Sequence[str] = (),
) -> str:
    """Build the single shared Lean 4.33.1 `run_meta` owned-constant and axiom audit block."""
    validated_forbidden = validate_forbidden_constants(forbidden_constants)
    mod_list = ", ".join(f"`{m}" for m in owned_modules)
    forb_list = ", ".join(f"`{c}" for c in validated_forbidden)
    return (
        "open Lean in\n"
        "run_meta do\n"
        "  let env ← getEnv\n"
        "  let privEnv := env.setExporting false\n"
        "  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]\n"
        "  let forbiddenRaw : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]\n"
        f"  let forbiddenPremises : List Name := [{forb_list}]\n"
        f"  let ownedMods : List Name := [{mod_list}]\n"
        "  let mut ownedModIdxs : List ModuleIdx := []\n"
        f"  let mut queue : List Name := [`{entry_declaration}]\n"
        "  for modName in ownedMods do\n"
        "    let some modIdx := privEnv.getModuleIdx? modName\n"
        '      | throwError m!"MATH_ENGINE_AUDIT_ERROR: module {modName} missing"\n'
        "    ownedModIdxs := modIdx :: ownedModIdxs\n"
        "    let some modData := privEnv.header.moduleData[modIdx.toNat]?\n"
        '      | throwError m!"MATH_ENGINE_AUDIT_ERROR: moduleData missing for {modName}"\n'
        "    for declName in modData.constNames do\n"
        "      queue := declName :: queue\n"
        "  let mut visited : NameSet := {}\n"
        "  while !queue.isEmpty do\n"
        "    match queue with\n"
        "    | [] => break\n"
        "    | declName :: rest =>\n"
        "      queue := rest\n"
        "      if visited.contains declName then\n"
        "        continue\n"
        "      visited := visited.insert declName\n"
        "      if forbiddenPremises.contains declName then\n"
        '        throwError m!"MATH_ENGINE_AUDIT_ERROR: forbidden constant {declName}"\n'
        "      let some cinfo := privEnv.find? declName | continue\n"
        "      let isOwned := match privEnv.getModuleIdxFor? declName with\n"
        "        | some idx => ownedModIdxs.contains idx\n"
        f"        | none => declName == `{entry_declaration}\n"
        "      if isOwned then\n"
        "        match cinfo with\n"
        "        | .axiomInfo _ =>\n"
        '          throwError m!"MATH_ENGINE_AUDIT_ERROR: custom owned axiom {declName}"\n'
        "        | _ => pure ()\n"
        "        let axs ← Lean.collectAxioms declName\n"
        "        for ax in axs do\n"
        "          if !allowed.contains ax then\n"
        '            throwError m!"MATH_ENGINE_AUDIT_ERROR: axiom {ax} in owned {declName}"\n'
        "        for used in cinfo.type.getUsedConstants do\n"
        "          if forbiddenRaw.contains used then\n"
        '            throwError m!"MATH_ENGINE_AUDIT_ERROR: raw Expr {used} in type {declName}"\n'
        "          if forbiddenPremises.contains used then\n"
        '            throwError m!"MATH_ENGINE_AUDIT_ERROR: forbidden constant {used} '
        'in type {declName}"\n'
        "          if !visited.contains used then\n"
        "            if let some uidx := privEnv.getModuleIdxFor? used then\n"
        "              if ownedModIdxs.contains uidx then\n"
        "                queue := used :: queue\n"
        "        let valOpt : Option Expr := match cinfo with\n"
        "          | .thmInfo v => some v.value\n"
        "          | .defnInfo v => some v.value\n"
        "          | .opaqueInfo v => some v.value\n"
        "          | _ => none\n"
        "        if let some val := valOpt then\n"
        "          for used in val.getUsedConstants do\n"
        "            if forbiddenRaw.contains used then\n"
        '              throwError m!"MATH_ENGINE_AUDIT_ERROR: raw Expr {used} in val {declName}"\n'
        "            if forbiddenPremises.contains used then\n"
        '              throwError m!"MATH_ENGINE_AUDIT_ERROR: forbidden constant {used} '
        'in val {declName}"\n'
        "            if !visited.contains used then\n"
        "              if let some uidx := privEnv.getModuleIdxFor? used then\n"
        "                if ownedModIdxs.contains uidx then\n"
        "                  queue := used :: queue\n"
        f'  IO.println "{ALL_OWNED_PASS_MARKER}"\n\n'
        f'#eval IO.println "{sentinel}"\n'
        f"#print axioms {entry_declaration}\n"
    )
