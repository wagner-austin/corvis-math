module

public import problems.erdos_850.Statement

namespace Erdos850

private theorem numerator_prime {x y t c : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : y.primeFactors ⊆ x.primeFactors) (he : t * y = x * c) :
    ∃ p : ℕ, p.Prime ∧ p ∣ numerator x y ∧ p * p ∣ y ∧ p ∣ x ∧ p ∣ c := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  have hxg := Nat.gcd_dvd_left x y
  have hyg := Nat.gcd_dvd_right x y
  have hne : y / x.gcd y ≠ 1 := by
    intro h
    have e := Nat.mul_div_cancel' hyg
    rw [h, Nat.mul_one] at e
    have := Nat.le_of_dvd hx hxg
    omega
  obtain ⟨p, hp, hn⟩ := Nat.exists_prime_and_dvd hne
  have hy := Nat.dvd_trans hn (Nat.div_dvd_of_dvd hyg)
  have hpx := (Nat.mem_primeFactors.mp (hs (Nat.mem_primeFactors.mpr
    ⟨hp, hy, by omega⟩))).2.1
  have hsq := Nat.mul_dvd_mul (Nat.dvd_gcd hpx hy) hn
  rw [Nat.mul_div_cancel' hyg] at hsq
  refine ⟨p, hp, hn, hsq, hpx, Nat.dvd_trans hn ?_⟩
  apply (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left
  have eq : x / x.gcd y * c = t * (y / x.gcd y) := by
    apply Nat.mul_left_cancel hg
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hxg, Nat.mul_left_comm, Nat.mul_div_cancel' hyg, he]
  rw [eq]
  exact Nat.dvd_mul_left _ _

public theorem rational_gap : RationalGap := by
  rintro x y t s ⟨hx, hxy, h₀, h₂⟩ _ he
  rw [Nat.mul_sub, Nat.sub_eq_iff_eq_add (Nat.mul_le_mul_left t hxy.le)] at he
  have e₀ : t * y = x * (t + 2 * s + x * (s * (x + 3))) := by
    rw [he]
    ring
  have e₂ : t * (y + 2) = (x + 2) * (t + s * x * (x + 1)) := by
    rw [Nat.mul_add, he]
    ring
  obtain ⟨p, hp, hn, hp2, hpx, hpc⟩ := numerator_prime hx hxy h₀ e₀
  obtain ⟨q, hq, hm, hq2, hqx, hqc⟩ := numerator_prime (by omega) (by omega) h₂ e₂
  refine ⟨p, q, hp, hq, ?_, hn, hm, ?_, ?_⟩
  · rintro rfl
    have h := (Nat.dvd_add_iff_right hp2).mpr hq2
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    have := Nat.mul_le_mul hp.two_le hp.two_le
    omega
  · exact (Nat.dvd_add_iff_left (Nat.dvd_trans hpx (Nat.dvd_mul_right _ _))).mpr hpc
  · have h := Nat.dvd_add hqc (Nat.dvd_trans hqx (Nat.dvd_mul_right _ s))
    rw [show t + s * x * (x + 1) + (x + 2) * s =
        t + 2 * s + (x + 2) * (x * s) by ring] at h
    exact (Nat.dvd_add_iff_left (Nat.dvd_trans hqx (Nat.dvd_mul_right _ _))).mpr h

public theorem integral_gap : IntegralGap := by
  intro x y s ho he
  by_cases hs : 2 ∣ s
  · obtain ⟨k, rfl⟩ := hs
    have e : 1 * (y - x) = k * x * (x + 1) * (x + 2) := by
      apply Nat.mul_left_cancel (by decide : 0 < 2)
      rw [Nat.one_mul, he]
      ring
    rw [Nat.add_comm (2 * k) 1]
    exact rational_gap x y 1 k ho (by decide) e
  · have cancel (p : ℕ) (hp : p.Prime) (h : p ∣ 2 + 2 * s) : p ∣ s + 1 := by
      rw [show 2 + 2 * s = 2 * (s + 1) by ring] at h
      rcases hp.dvd_mul.mp h with h | h
      · have := (Nat.dvd_prime Nat.prime_two).mp h
        rcases this with h | rfl
        · exact absurd h hp.ne_one
        · omega
      · exact h
    obtain ⟨p, q, hp, hq, hne, hn, hm, h, h'⟩ := rational_gap x y 2 s ho (by decide) he
    exact ⟨p, q, hp, hq, hne, hn, hm, cancel p hp h, cancel q hq h'⟩

end Erdos850
