module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos850

def Question : Prop :=
  ∃ x y : ℕ, 0 < x ∧ x < y ∧ x.primeFactors = y.primeFactors ∧
    (x + 1).primeFactors = (y + 1).primeFactors ∧
    (x + 2).primeFactors = (y + 2).primeFactors

def Outer (x y : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y.primeFactors ⊆ x.primeFactors ∧
    (y + 2).primeFactors ⊆ (x + 2).primeFactors

def numerator (x y : ℕ) : ℕ := y / x.gcd y

def Split (x y n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
    p ∣ numerator x y ∧ q ∣ numerator (x + 2) (y + 2) ∧ p ∣ n ∧ q ∣ n

def RationalGap : Prop :=
  ∀ x y t s : ℕ, Outer x y → 0 < t →
    t * (y - x) = s * x * (x + 1) * (x + 2) → Split x y (t + 2 * s)

def IntegralGap : Prop :=
  ∀ x y s : ℕ, Outer x y →
    2 * (y - x) = s * x * (x + 1) * (x + 2) → Split x y (s + 1)

end Erdos850
