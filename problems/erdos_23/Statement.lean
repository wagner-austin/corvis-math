module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos23

def Question : Prop :=
  ∀ (n : ℕ) (A : Fin (5 * n) → Fin (5 * n) → Bool),
    (∀ u v, A u v = A v u) → (∀ u, A u u = false) →
    (∀ u v z, A u v → A v z → A z u = false) →
    ∃ cut : Fin (5 * n) → Bool,
      (∑ u, ∑ v, if A u v ∧ cut u = cut v then 1 else 0) ≤ 2 * n ^ 2

structure Tripartite (V : Type) [Fintype V] where
  w : V → ℝ
  nonneg : ∀ u, 0 ≤ w u
  total : ∑ u, w u = 1
  col : V → Fin 3
  edge : V → V → ℝ
  binary : ∀ u v, edge u v = 0 ∨ edge u v = 1
  cyclic : ∀ u v, edge u v = 1 → col v = col u + 1
  free : ∀ u v z, edge u v * edge v z * edge z u = 0

namespace Tripartite

variable {V : Type} [Fintype V] (G : Tripartite V)

def mean (f : V → ℝ) := ∑ u, G.w u * f u

def outDeg (u : V) := G.mean (G.edge u)

def inDeg (u : V) := G.mean fun v => G.edge v u

def lost (cut : V → Bool) :=
  G.mean fun u => G.mean fun v => if cut u = cut v then G.edge u v else 0

end Tripartite

def NearBalance : Prop :=
  ∀ (V : Type) [Fintype V] (G : Tripartite V),
    (∀ u, 10 * |G.outDeg u - G.inDeg u| ≤ G.outDeg u + G.inDeg u) →
    ∃ cut : V → Bool, G.lost cut ≤ 1 / 25

end Erdos23
