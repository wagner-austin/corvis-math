module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group

@[expose] public section

namespace Erdos64

def Question : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (E : V → V → Prop),
    (∀ x y, E x y → E y x) → (∀ x, ¬ E x x) →
    (∀ x, ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ E x a ∧ E x b ∧ E x c) →
    ∃ (k : ℕ) (v : V) (p : List V), 2 ≤ k ∧ (v :: p).length = 2 ^ k ∧
      (v :: p).Nodup ∧ ((v :: p) ++ [v]).IsChain E

inductive Letter where
  | a | b | c
deriving DecidableEq

abbrev Word := List Letter

variable {G : Type} [Group G]

def Triple (s : Letter → G) :=
  Function.Injective s ∧ (∀ i, s i ≠ 1) ∧ ∀ i, s i * s i = 1

def value (s : Letter → G) (w : Word) := (w.map s).prod

def visits (s : Letter → G) : G → Word → List G
  | _, [] => []
  | g, i :: w => g :: visits s (g * s i) w

def HasCycle (s : Letter → G) (n : ℕ) : Prop :=
  ∃ w : Word, w.length = n ∧ value s w = 1 ∧ (visits s 1 w).Nodup

def Upper64 : Prop :=
  ∀ (G : Type) [Group G] (s : Letter → G), Triple s → Subgroup.derivedSeries G 3 = ⊥ →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ 6 ∧ HasCycle s (2 ^ k)

def Separated (s : Letter → G) :=
  ∀ w : Word, w ≠ [] → w.length ≤ 12 → w.IsChain (· ≠ ·) →
    value s w ∉ Subgroup.derivedSeries G 2

def LargeGirth : Prop :=
  ∀ (G : Type) [Group G] (s : Letter → G), Triple s → Subgroup.derivedSeries G 3 = ⊥ →
    Separated s → HasCycle s 16 ∨ HasCycle s 32 ∨ HasCycle s 64

end Erdos64
