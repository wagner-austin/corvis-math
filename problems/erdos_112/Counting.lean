import problems.erdos_112.PriceStatement
import problems.erdos_112.High
import Mathlib.Tactic.LinearCombination

namespace Ramsey112

open Finset High

namespace Count

variable {n : Nat} {G : Oriented n}

def tri (G : Oriented n) (x y z : Fin n) : Nat := a G x y * a G y z * a G x z

def common (G : Oriented n) (x y : Fin n) : Nat := ∑ z, a G x z * a G y z

theorem a_le (x y : Fin n) : a G x y ≤ 1 := by unfold a; split_ifs <;> omega

theorem a_cases (x y : Fin n) : a G x y = 0 ∨ a G x y = 1 := by
  have := a_le (G := G) x y; omega

theorem a_eq_one {x y : Fin n} : a G x y = 1 ↔ adj G x y = true := by
  unfold a; split_ifs with h <;> simp [h]

theorem tri_turn (ht : NoTransitive G) (x y z : Fin n) : tri G x y z =
    (if G.arc x y = true ∧ G.arc y z = true ∧ G.arc z x = true then 1 else 0) +
      (if G.arc x z = true ∧ G.arc z y = true ∧ G.arc y x = true then 1 else 0) := by
  have t₁ := ht x y z; have t₂ := ht x z y; have t₃ := ht y x z
  have t₄ := ht y z x; have t₅ := ht z x y; have t₆ := ht z y x
  have s₁ := G.asymmetric x y; have s₂ := G.asymmetric y z; have s₃ := G.asymmetric x z
  unfold tri a adj
  revert t₁ t₂ t₃ t₄ t₅ t₆ s₁ s₂ s₃
  cases G.arc x y <;> cases G.arc y x <;> cases G.arc x z <;> cases G.arc z x <;>
    cases G.arc y z <;> cases G.arc z y <;> simp

theorem sum_turns (ht : NoTransitive G) : ∑ x, ∑ y, ∑ z, tri G x y z = 2 * turns G := by
  have h : turns G = ∑ x, ∑ y, ∑ z,
      if G.arc x y = true ∧ G.arc y z = true ∧ G.arc z x = true then 1 else 0 := by
    rw [turns, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => Fintype.sum_prod_type _
  have h' : turns G = ∑ x, ∑ y, ∑ z,
      if G.arc x z = true ∧ G.arc z y = true ∧ G.arc y x = true then 1 else 0 := by
    rw [h]; exact sum_congr rfl fun x _ => sum_comm
  simp only [tri_turn ht, sum_add_distrib]
  omega

theorem tri_common (x : Fin n) : ∑ y, ∑ z, tri G x y z = ∑ y, a G x y * common G x y := by
  refine sum_congr rfl fun y _ => ?_
  rw [common, mul_sum]
  exact sum_congr rfl fun z _ => by unfold tri; ring

theorem four_zero (ht : NoTransitive G) (v x y z : Fin n) :
    tri G x y z * (a G v x * a G v y * a G v z) = 0 := by
  by_contra h
  have h₁ : tri G x y z ≠ 0 := fun e => h (by rw [e, zero_mul])
  have h₂ : a G v x * a G v y * a G v z ≠ 0 := fun e => h (by rw [e, mul_zero])
  unfold tri at h₁
  simp only [ne_eq, mul_eq_zero, not_or] at h₁ h₂
  have one : ∀ p q : Fin n, ¬ a G p q = 0 → adj G p q = true := fun p q h => by
    by_contra e; exact h (a_zero (by simpa using e))
  have ne : ∀ p q : Fin n, adj G p q = true → p ≠ q := fun p q h e => by
    rw [e, adj_self] at h; exact Bool.noConfusion h
  have xy := one _ _ h₁.1.1; have yz := one _ _ h₁.1.2; have xz := one _ _ h₁.2
  have vx := one _ _ h₂.1.1; have vy := one _ _ h₂.1.2; have vz := one _ _ h₂.2
  have := clique ht (K := {v, x, y, z}) (by
    intro p hp q hq pq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact (pq rfl).elim | assumption | (rw [adj_comm]; assumption))
  rw [card_insert_of_notMem (by simp [ne _ _ vx, ne _ _ vy, ne _ _ vz]),
    card_insert_of_notMem (by simp [ne _ _ xy, ne _ _ xz]),
    card_insert_of_notMem (by simp [ne _ _ yz]), card_singleton] at this
  omega

def off (G : Oriented n) (v x : Fin n) : Int := 1 - a G v x

theorem inside_turns (ht : NoTransitive G) (v : Fin n) :
    ∑ x, ∑ y, ∑ z, (tri G x y z : Int) * (off G v x * off G v y * off G v z) =
      ∑ x, ∑ y, ∑ z, (tri G x y z : Int) - 3 * ∑ x, (a G v x : Int) * ∑ y, ∑ z, (tri G x y z : Int) +
        3 * ∑ x, ∑ y, (a G v x : Int) * a G v y * (a G x y * common G x y) := by
  have expand : ∀ x y z, (tri G x y z : Int) * (off G v x * off G v y * off G v z) =
      tri G x y z - (a G v x * tri G x y z + a G v y * tri G x y z + a G v z * tri G x y z) +
        (a G v x * a G v y * tri G x y z + a G v x * a G v z * tri G x y z +
          a G v y * a G v z * tri G x y z) := by
    intro x y z
    have := four_zero ht v x y z
    have : (tri G x y z : Int) * (a G v x * a G v y * a G v z) = 0 := by exact_mod_cast this
    unfold off
    linear_combination (-1 : Int) * this
  have s₁ : ∀ x y z, tri G x y z = tri G y x z := fun x y z => by
    unfold tri; rw [a_comm x y]; ring
  have s₂ : ∀ x y z, tri G x y z = tri G x z y := fun x y z => by
    unfold tri; rw [a_comm y z]; ring
  have r₁ : ∑ x, ∑ y, ∑ z, (a G v y : Int) * tri G x y z = ∑ x, ∑ y, ∑ z, (a G v x : Int) * tri G x y z := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [s₁]
  have r₂ : ∑ x, ∑ y, ∑ z, (a G v z : Int) * tri G x y z = ∑ x, ∑ y, ∑ z, (a G v x : Int) * tri G x y z := by
    rw [← r₁]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [s₂]
  have r₃ : ∑ x, ∑ y, ∑ z, (a G v x : Int) * a G v z * tri G x y z =
      ∑ x, ∑ y, ∑ z, (a G v x : Int) * a G v y * tri G x y z := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [s₂]
  have r₄ : ∑ x, ∑ y, ∑ z, (a G v y : Int) * a G v z * tri G x y z =
      ∑ x, ∑ y, ∑ z, (a G v x : Int) * a G v y * tri G x y z := by
    rw [← r₃, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [s₁]
  have r₅ : ∑ x, ∑ y, ∑ z, (a G v x : Int) * a G v y * tri G x y z =
      ∑ x, ∑ y, (a G v x : Int) * a G v y * (a G x y * common G x y) := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    congr 1
    unfold tri common
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun z _ => by ring
  have r₆ : ∑ x, ∑ y, ∑ z, (a G v x : Int) * tri G x y z =
      ∑ x, (a G v x : Int) * ∑ y, ∑ z, (tri G x y z : Int) :=
    sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [mul_sum]
  simp only [expand, sum_add_distrib, sum_sub_distrib]
  rw [r₁, r₂, r₃, r₄, r₅, r₆]
  ring

theorem off_pair (v x y : Fin n) : (if x ∈ away G v ∧ y ∈ away G v then (a G x y : Int) else 0) =
    off G v x * off G v y * a G x y := by
  have square : ∀ z, (a G v z : Int) * (1 - a G v z) = 0 := fun z => by
    rcases a_cases (G := G) v z with h | h <;> simp [h]
  by_cases xv : x = v
  · subst xv
    rw [ite_eq_right fun h => (mem_away.mp h.1).1 rfl]
    unfold off
    linear_combination (-(1 - (a G x x : Int))) * square y
  by_cases yv : y = v
  · subst yv
    rw [ite_eq_right fun h => (mem_away.mp h.2).1 rfl, a_comm x y]
    unfold off
    linear_combination (-(1 - (a G y y : Int))) * square x
  have m : ∀ z, z ≠ v → (z ∈ away G v ↔ a G v z = 0) := fun z hz => by
    rw [mem_away, a]; simp [hz]
  simp only [m x xv, m y yv]
  unfold off
  rcases a_cases (G := G) v x with h | h <;> rcases a_cases (G := G) v y with h' | h' <;> simp [h, h']

theorem cut_int (s : Finset (Fin n)) : (cut G s s : Int) =
    ∑ x, ∑ y, if x ∈ s ∧ y ∈ s then (a G x y : Int) else 0 := by
  have h : ∀ x, (∑ y, if x ∈ s ∧ y ∈ s then (a G x y : Int) else 0) =
      if x ∈ s then ∑ y ∈ s, (a G x y : Int) else 0 := fun x => by
    by_cases hx : x ∈ s <;> simp [hx]
  simp only [h, sum_ite_mem, univ_inter, cut]
  push_cast
  rfl

theorem inside_arcs (v : Fin n) :
    (cut G (away G v) (away G v) : Int) + 2 * ∑ y, (a G v y : Int) * degree G y =
      ∑ x, (degree G x : Int) + ∑ y, (a G v y : Int) * common G v y := by
  have e₁ : (cut G (away G v) (away G v) : Int) = ∑ x, ∑ y, off G v x * off G v y * a G x y := by
    rw [cut_int]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => off_pair v x y
  have e₂ : ∀ x y, off G v x * off G v y * a G x y =
      a G x y - a G v x * a G x y - a G v y * a G x y + a G v x * (a G v y * a G x y) := fun x y => by
    unfold off; ring
  have d : ∀ x, (degree G x : Int) = ∑ y, (a G x y : Int) := fun x => by
    rw [degree_sum]; push_cast; rfl
  have c : ∀ y, (common G v y : Int) = ∑ z, (a G v z : Int) * a G y z := fun y => by
    rw [common]; push_cast; rfl
  have r : ∑ x, ∑ y, (a G v y : Int) * a G x y = ∑ x, ∑ y, (a G v x : Int) * a G x y := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_comm x y]
  rw [e₁]
  simp only [e₂, d, c, sum_add_distrib, sum_sub_distrib, mul_sum]
  rw [r]
  simp only [← mul_sum]
  ring

end Count

end Ramsey112
