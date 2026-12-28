import Lean
import Conjectures

/-!
# ProofAudit

Whole-library compiler-level axiom and raw-`Expr` auditor for `Conjectures.*` modules.
Uses Lean 4.33.1 `Lean.collectAxioms` and `Environment.setExporting false` to inspect every
owned declaration (theorems, `def`, `opaque`, `private`) in each target module against
forbidden raw constants (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`), custom axioms,
and transitive axiom dependencies outside `{propext, Classical.choice, Quot.sound}`.
-/

namespace ProofAudit

open Lean

def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

def forbiddenRawConstants : List Name :=
  [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

def auditModuleDeclarations (modName : Name) : CoreM Nat := do
  let env ← getEnv
  let privEnv := env.setExporting false
  let some modIdx := privEnv.getModuleIdx? modName
    | throwError m!"module {modName} not imported in environment"
  let some modData := privEnv.header.moduleData[modIdx.toNat]?
    | throwError m!"moduleData missing for {modName}"
  let mut checked : Nat := 0
  for declName in modData.constNames do
    let some cinfo := privEnv.find? declName | continue
    match cinfo with
    | .axiomInfo _ => throwError m!"custom owned axiom forbidden: {declName}"
    | _ => pure ()
    for used in cinfo.type.getUsedConstants do
      if forbiddenRawConstants.contains used then
        throwError m!"forbidden raw Expr constant {used} in type of {declName}"
    if let some val := cinfo.value? then
      for used in val.getUsedConstants do
        if forbiddenRawConstants.contains used then
          throwError m!"forbidden raw Expr constant {used} in value of {declName}"
    let axs ← Lean.collectAxioms declName
    for ax in axs do
      if !allowedAxioms.contains ax then
        throwError m!"disallowed axiom {ax} in owned declaration {declName}"
    checked := checked + 1
  return checked

run_meta do
  let count ← auditModuleDeclarations `Conjectures.Shared.Basic
  IO.println s!"PROOF_AUDIT_SHARED_OK count={count}"

end ProofAudit
