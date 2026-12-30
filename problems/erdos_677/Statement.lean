module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic

@[expose] public section

namespace Erdos677

def block (n k : ℕ) : ℕ := (Finset.Ioc n (n + k)).lcm id

def Question : Prop :=
  ∀ n m k : ℕ, 0 < k → n + k ≤ m → block n k ≠ block m k

def DifferenceBound : Prop :=
  ∀ n m k : ℕ, 0 < k → n + k ≤ m → block n k = block m k →
    block m k ∣ block (m - n - k) (2 * k - 1)

def BinomialBound : Prop :=
  ∀ n m k : ℕ, 0 < k → n + k ≤ m → block n k = block m k →
    k * (m + k).choose k ∣ block (m - n - k) (2 * k - 1)

end Erdos677
