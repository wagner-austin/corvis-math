import problems.nine_quarters.Statement
open SimpleGraph Finset

namespace NineQuarters
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def Octa (S : Finset (Fin n)) : Prop :=
  S.card = 3 ∧ (∀ x ∈ S, G.degree x = 4) ∧
  (boundary G S).card = 3 ∧ (∀ x ∈ boundary G S, G.degree x = 5)

def Nonpayer (x : Fin n) : Prop :=
  G.degree x = 4 ∨
  (G.degree x = 5 ∧ ∃ t, G.Adj x t ∧ G.degree t = 3) ∨
  (G.degree x = 6 ∧ ∃ t u w, t ≠ u ∧ t ≠ w ∧ u ≠ w ∧
    G.Adj x t ∧ G.Adj x u ∧ G.Adj x w ∧
    G.degree t = 3 ∧ G.degree u = 3 ∧ G.degree w = 3) ∨
  (G.degree x = 6 ∧ ∃ t a b, G.Adj x t ∧ G.degree t = 3 ∧
    G.Adj t a ∧ G.degree a = 4 ∧ G.Adj t b ∧ G.degree b = 5) ∨
  (G.degree x = 6 ∧ ∃ t a u, G.Adj x t ∧ G.degree t = 3 ∧
    G.Adj t a ∧ G.degree a = 4 ∧ G.Adj x u ∧ G.degree u = 3 ∧ t ≠ u) ∨
  (∃ S, Octa G S ∧ x ∈ boundary G S)

end NineQuarters
