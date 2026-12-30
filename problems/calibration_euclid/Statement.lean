import Mathlib.Data.Nat.Prime.Basic

namespace CalibrationEuclid

/-- Canonical Euclid calibration proposition (known theorem; calibration_mode=True). -/
def TargetProp : Prop := ∀ n : ℕ, ∃ p : ℕ, n ≤ p ∧ Nat.Prime p

end CalibrationEuclid
