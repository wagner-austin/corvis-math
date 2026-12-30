module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace Erdos600

open scoped Classical

noncomputable def book {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) : ℕ :=
  ∑ z, if G.Adj x z ∧ G.Adj y z then 1 else 0

def Admissible {n : ℕ} (r : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x y, G.Adj x y → 1 ≤ book G x y ∧ book G x y < r

noncomputable def edges {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  G.edgeFinset.card

def sizes (n r : ℕ) : Set ℕ :=
  {m | ∃ G : SimpleGraph (Fin n), Admissible r G ∧ edges G = m}

noncomputable def extremal (n r : ℕ) : ℕ := sSup (sizes n r)

noncomputable def threshold (n r : ℕ) : ℕ := extremal n r + 1

def FirstQuestion : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    threshold n r + k ≤ threshold n (r + 1)

def AdjacentOrders : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ n : ℕ, 1 ≤ n →
    (n + 2) * extremal n r ≤ n * extremal (n + 1) (r + 1)

def UnboundedGivenGrowth : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∀ C N : ℕ, ∃ n ≥ N, C * n < extremal n r) →
    (∀ D N : ℕ, ∃ n ≥ N, D * extremal n r < n * n) →
    ∀ k N : ℕ, ∃ n ≥ N, threshold n r + k ≤ threshold n (r + 1)

end Erdos600
