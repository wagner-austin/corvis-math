module

public import problems.erdos_64.Statement
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace Erdos64

def Lower64 : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ ∃ s : Letter → G,
    Triple s ∧ Subgroup.derivedSeries G 3 = ⊥ ∧
    (∀ w : Word, w ≠ [] → w.length < 36 → w.IsChain (· ≠ ·) → value s w ≠ 1) ∧
    ∀ k : ℕ, 2 ≤ k → k < 6 → ¬ HasCycle s (2 ^ k)

end Erdos64
