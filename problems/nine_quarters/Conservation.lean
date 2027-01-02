import problems.nine_quarters.Frame
import Mathlib.Tactic.Ring

open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ}

theorem payments_preserve (f : Fin n → ℚ) (w : Fin n → Fin n → ℚ) :
    (∑ v, after f w v) = ∑ v, f v := by
  unfold after
  rw [sum_sub_distrib, sum_add_distrib, sum_comm (f := fun v u => w u v)]
  exact add_sub_cancel_right _ _

theorem sum_initial (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, initial G v) = 4 * (G.edgeFinset.card : ℚ) - 9 * (n : ℚ) := by
  unfold initial
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem bound_of_charge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℚ) (total : (∑ v, f v) = ∑ v, initial G v) (ok : ∀ v, 0 ≤ f v) :
    9 * n ≤ 4 * G.edgeFinset.card := by
  have h : 0 ≤ ∑ v, f v := sum_nonneg fun v _ => ok v
  rw [total,sum_initial] at h
  exact_mod_cast (sub_nonneg.mp h)

end NineQuarters
