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

namespace Erdos128

def Question : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → Bool),
    (∀ u v, A u v = A v u) → (∀ u, A u u = false) →
    (∀ u v z, A u v → A v z → A z u = false) →
    ∃ S : Finset (Fin n), n / 2 ≤ S.card ∧
      25 * (∑ u ∈ S, ∑ v ∈ S, if A u v then 1 else 0) ≤ n ^ 2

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

def inside (f : V → ℝ) :=
  G.mean fun u => G.mean fun v => f u * f v * G.edge u v

def Eligible : Prop :=
  (∀ i : Fin 3, (G.mean fun u => if G.col u = i then 1 else 0) = 1 / 3) ∧
  (∃ D : ℝ, ∀ u, G.outDeg u + G.inDeg u = D) ∧
  (∀ u, 10 * |G.outDeg u - G.inDeg u| ≤ G.outDeg u + G.inDeg u)

end Tripartite

def WeightedHalf : Prop :=
  ∀ (V : Type) [Fintype V] (G : Tripartite V), G.Eligible →
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧ 1 / 2 ≤ G.mean f ∧
      G.inside f ≤ 1 / 50

def UniformHalf : Prop :=
  ∀ (V : Type) [Fintype V] (G : Tripartite V), G.Eligible →
    (∀ u, G.w u = (Fintype.card V : ℝ)⁻¹) →
    ∃ S : Finset V, Fintype.card V / 2 ≤ S.card ∧
      50 * (∑ u ∈ S, ∑ v ∈ S, G.edge u v) ≤ (Fintype.card V : ℝ) ^ 2

end Erdos128
