import problems.nine_quarters.Statement

open SimpleGraph Finset

namespace NineQuarters
variable {n : ℕ}

def OneCyclic (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ v : Fin n, (∀ w, w ∉ ({v} : Finset (Fin n)) → w ∈ boundary G {v}) ∨
    ¬ (G.induce (↑(boundary G {v}) : Set (Fin n))).IsAcyclic

def TriangleJoin (G : SimpleGraph (Fin n)) : Prop :=
  ∃ T : Finset (Fin n), T.card = 3 ∧
    ∀ a b, G.Adj a b ↔ a ≠ b ∧ (a ∈ T ∨ b ∈ T)

end NineQuarters
