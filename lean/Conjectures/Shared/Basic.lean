import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

namespace Conjectures.Shared

/-- Reusable parity helper lemma shared across problem modules. -/
theorem even_mul_succ (n : Nat) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k * (2 * k + 1), ?_⟩
    ring
  · refine ⟨(2 * k + 1) * (k + 1), ?_⟩
    ring

/-- Reusable odd-square congruence lemma shared across number-theory targets. -/
theorem odd_sq_mod_four (k : Nat) : ((2 * k + 1) ^ 2) % 4 = 1 := by
  have h : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  omega

end Conjectures.Shared
