import Mathlib.Data.Nat.Prime.Basic

namespace CalibrationEuclid

def TargetProp : Prop := ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p

end CalibrationEuclid
