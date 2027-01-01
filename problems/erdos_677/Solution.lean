module

public import problems.erdos_677.Statement

namespace Erdos677

private lemma member_dvd {n k x : ℕ} (lo : n < x) (hi : x ≤ n + k) :
    x ∣ block n k :=
  Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr ⟨lo, hi⟩)

private lemma block_ne_zero (n k : ℕ) : block n k ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  exact Nat.ne_of_gt (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hx).1)

public theorem difference_bound : DifferenceBound := by
  intro n m k hk sep eq
  let W := block (m - n - k) (2 * k - 1)
  apply Finset.lcm_dvd
  intro y hy
  obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp hy
  obtain ⟨q, hq⟩ := member_dvd lo hi
  have pos : 0 < q := Nat.pos_of_ne_zero (by
    intro h
    exact block_ne_zero m k (by rw [hq, h, Nat.mul_zero]))
  change y ∣ W
  apply Nat.dvd_of_mul_dvd_mul_right pos
  rw [← hq, ← eq]
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨a, b⟩ := Finset.mem_Ioc.mp hx
  have hd : y - x ∣ W := member_dvd (by omega) (by omega)
  have hxy : x ∣ y * q := by rw [← hq, ← eq]; exact member_dvd a b
  have hdiff : x ∣ (y - x) * q := by
    rw [Nat.mul_sub_right_distrib]
    exact Nat.dvd_sub hxy (Nat.dvd_mul_right _ _)
  exact hdiff.trans (Nat.mul_dvd_mul_right hd q)

private lemma choose_dvd (n k L : ℕ) (hk : 0 < k)
    (all : ∀ x, n < x → x ≤ n + k → x ∣ L) :
    k * (n + k).choose k ∣ L := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    rw [Nat.one_mul, Nat.choose_one_right]
    exact all _ (by omega) le_rfl
  | succ k hk ih =>
    have left := ih n (fun x a b => all x a (by omega))
    have right := ih (n+1) (fun x a b => all x (by omega) (by omega))
    rw [show n + 1 + k = n + k + 1 by omega] at right
    have u := Nat.mul_dvd_mul_right left (n + k + 1)
    have v := Nat.mul_dvd_mul_right right (n + 1)
    rw [Nat.mul_assoc] at u v
    have shift := Nat.choose_mul_succ_eq (n+k) k
    rw [show n + k + 1 - k = n + 1 by omega] at shift
    rw [← shift] at v
    have step := Nat.dvd_sub u v
    rw [← Nat.mul_sub_left_distrib, show n + k + 1 - (n + 1) = k by omega,
      Nat.mul_comm L, Nat.mul_comm ((n+k).choose k), Nat.add_one_mul_choose_eq,
      Nat.mul_comm _ (k+1)] at step
    exact (Nat.mul_dvd_mul_iff_left hk).mp step

public theorem binomial_bound : BinomialBound := by
  intro n m k hk sep eq
  exact (choose_dvd m k (block m k) hk (fun _ => member_dvd)).trans
    (difference_bound n m k hk sep eq)

end Erdos677
