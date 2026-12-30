module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace WoW3GT9

open SimpleGraph

def diamond : SimpleGraph (Fin 4) :=
  fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3)}

def bull : SimpleGraph (Fin 5) :=
  fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 4)}

variable {n : ℕ}

def RainbowDominating (G : SimpleGraph (Fin n)) (f : Fin n → Finset (Fin 3)) : Prop :=
  ∀ v, f v = ∅ → ∀ c : Fin 3, ∃ u, G.Adj v u ∧ c ∈ f u

def weight (f : Fin n → Finset (Fin 3)) : ℕ := ∑ v, (f v).card

open scoped Classical in
noncomputable def energy (G : SimpleGraph (Fin n)) : ℝ :=
  ((G.adjMatrix ℝ).charpoly.roots.map (fun x => |x|)).sum

def TargetProp : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (f : Fin n → Finset (Fin 3)) (q : ℤ),
    G.Connected ∧ ¬ (diamond ⊴ G) ∧ ¬ (bull ⊴ G) ∧
    RainbowDominating G f ∧ (∀ v, (f v).card ≤ 1) ∧
    (∀ g, RainbowDominating G g → weight f ≤ weight g) ∧
    |(q : ℝ) - energy G| < 1 / 2 ∧
    (5 : ℝ) / 2 * (weight f : ℝ) + 1 < (q : ℝ)

end WoW3GT9
