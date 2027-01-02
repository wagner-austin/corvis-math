import problems.erdos_112.Local

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

def beyond (M : Matrix55) (s : Side) : Sign → Fin 5 → Nat
  | .backward, _ => 1
  | .forward, i => crossDegree M s i

theorem crossDegree_le (M : Matrix55) (s : Side) (i : Fin 5) : crossDegree M s i ≤ 5 := by
  unfold crossDegree
  exact (card_filter_le _ _).trans (by simp)

theorem outer_root (hr : Rooted M G) {x : Fin 30} (hx : x ∈ outer) :
    G.arc root x = false ∧ G.arc x root = false := by
  have := mem_outer.mp hx
  refine ⟨?_, ?_⟩
  · rw [hr.leaving]; exact decide_eq_false (by omega)
  · rw [hr.entering]; exact decide_eq_false (by omega)

theorem contact_root (hr : Rooted M G) (s : Side) (d : Sign) (i : Fin 5) :
    contact G s d i root = true ↔ d = .backward := by
  have h := root_member hr i
  have h₁ := G.asymmetric _ _ h.1
  have h₂ := G.asymmetric _ _ h.2
  cases s <;> cases d <;> simp [contact, h, h₁, h₂]

theorem contact_same (hc : Candidate G) (hr : Rooted M G) (s : Side) (d : Sign) (i j : Fin 5) :
    contact G s d i (member s j) = false := by
  cases s <;> cases d <;> exact side_indep hc.1 hr _ _ _

theorem contact_opposite (hc : Candidate G) (hr : Rooted M G) (s : Side) (d : Sign)
    (i j : Fin 5) :
    contact G s d i (member (opposite s) j) = true ↔ d = .forward ∧ meets M s i j = true := by
  cases s <;> cases d <;>
    simp [contact, opposite, meets, back_cross hc.1 hr, hr.cross]

theorem fullCard (hc : Candidate G) (hr : Rooted M G) (s : Side) (d : Sign) (i : Fin 5) :
    (univ.filter fun x => contact G s d i x = true).card = reached G s d i + beyond M s d i := by
  have split : (univ.filter fun x => contact G s d i x = true) =
      (outer.filter fun x => contact G s d i x = true) ∪
        (outerᶜ.filter fun x => contact G s d i x = true) := by
    rw [← filter_union, union_compl]
  rw [split, card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right)]
  unfold reached
  congr 1
  cases d
  · have : (outerᶜ.filter fun x => contact G s .backward i x = true) = {root} := by
      ext x
      rw [mem_filter, mem_compl, mem_singleton]
      constructor
      · rintro ⟨hx, h⟩
        rcases vertex_cases s x with h' | h' | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact (hx h').elim
        · exact h'
        · rw [contact_same hc hr] at h; exact (Bool.false_ne_true h).elim
        · exact (by simpa using ((contact_opposite hc hr s _ i j).mp h).1)
      · rintro rfl
        exact ⟨root_not_outer, (contact_root hr s _ i).mpr rfl⟩
    rw [this]
    rfl
  · have : (outerᶜ.filter fun x => contact G s .forward i x = true) =
        (univ.filter fun j => meets M s i j = true).map
          ⟨member (opposite s), member_inj _⟩ := by
      ext x
      rw [mem_filter, mem_compl, mem_map]
      constructor
      · rintro ⟨hx, h⟩
        rcases vertex_cases s x with h' | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact (hx h').elim
        · exact (by simpa using (contact_root hr s _ i).mp h)
        · rw [contact_same hc hr] at h; exact (Bool.false_ne_true h).elim
        · exact ⟨j, mem_filter.mpr ⟨mem_univ _, ((contact_opposite hc hr s _ i j).mp h).2⟩, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨member_not_outer _ j,
          (contact_opposite hc hr s _ i j).mpr ⟨rfl, (mem_filter.mp hj).2⟩⟩
    rw [this, card_map]
    rfl

theorem full_le (hc : Candidate G) (s : Side) (d : Sign) (i : Fin 5) :
    (univ.filter fun x => contact G s d i x = true).card ≤ 5 :=
  card_le_five hc.2 _ fun _ hx _ hy _ =>
    contact_indep hc.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem degree_split (s : Side) (i : Fin 5) : degree G (member s i) =
    (univ.filter fun x => contact G s .backward i x = true).card +
      (univ.filter fun x => contact G s .forward i x = true).card := by
  rw [degree_eq]
  cases s
  · exact Nat.add_comm _ _
  · rfl

theorem full_ge (hc : Candidate G) (hd : ∀ v, 8 ≤ degree G v) (s : Side) (d : Sign) (i : Fin 5) :
    3 ≤ (univ.filter fun x => contact G s d i x = true).card := by
  have h := hd (member s i)
  rw [degree_split] at h
  have h₁ := full_le hc s .backward i
  have h₂ := full_le hc s .forward i
  cases d <;> omega

theorem capacity_beyond (M : Matrix55) (s : Side) (d : Sign) (i : Fin 5) :
    capacity M s d i + beyond M s d i = 5 := by
  have := crossDegree_le M s i
  cases d
  · rfl
  · simp only [capacity, beyond]; omega

theorem notAbove (hc : Candidate G) (hr : Rooted M G) (s : Side) (d : Sign) (i : Fin 5) :
    reached G s d i ≤ capacity M s d i := by
  have h₁ := full_le hc s d i
  rw [fullCard hc hr] at h₁
  have := capacity_beyond M s d i
  omega

theorem notFarBelow (hc : Candidate G) (hr : Rooted M G) (hd : ∀ v, 8 ≤ degree G v) (s : Side)
    (d : Sign) (i : Fin 5) : capacity M s d i ≤ reached G s d i + 2 := by
  have h₁ := full_ge hc hd s d i
  rw [fullCard hc hr] at h₁
  have := capacity_beyond M s d i
  omega

theorem sum_crossDegree (M : Matrix55) (s : Side) : ∑ i, crossDegree M s i = triangles M := by
  unfold crossDegree triangles
  simp only [card_filter]
  rw [Fintype.sum_prod_type]
  cases s
  · rfl
  · rw [sum_comm]; rfl

theorem sum_capacity (M : Matrix55) (s : Side) :
    (∑ i, ∑ d, capacity M s d i) + triangles M = 45 := by
  rw [← sum_crossDegree M s, ← sum_add_distrib]
  have : ∀ i ∈ (univ : Finset (Fin 5)), ∑ d, capacity M s d i + crossDegree M s i = 9 := by
    intro i _
    have := crossDegree_le M s i
    rw [sumSign]
    simp only [capacity]
    omega
  rw [sum_congr rfl this]
  simp

theorem sum_reached (s : Side) :
    ∑ i, ∑ d, reached G s d i = ∑ x ∈ outer, contacts G s x := by
  simp only [reached, card_filter]
  have : ∀ i : Fin 5, (∑ d, ∑ x ∈ outer, if contact G s d i x = true then 1 else 0) =
      ∑ x ∈ outer, ∑ d, if contact G s d i x = true then 1 else 0 := fun i => sum_comm
  simp only [this]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => contactSum s x

theorem sum_filled (s : Side) : ∑ i, ∑ d, filled G s d i =
    ∑ x ∈ outer, if contacts G s x = 1 then 1 else 0 := by
  have h : ∀ i d, filled G s d i = ∑ x ∈ outer, if contacts G s x = 1 then
      (if contact G s d i x = true then 1 else 0) else 0 := by
    intro i d
    rw [filled_eq, card_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp_all
  simp only [h]
  have : ∀ i : Fin 5, (∑ d, ∑ x ∈ outer, if contacts G s x = 1 then
      (if contact G s d i x = true then 1 else 0) else 0) =
      ∑ x ∈ outer, ∑ d, if contacts G s x = 1 then
      (if contact G s d i x = true then 1 else 0) else 0 := fun i => sum_comm
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : contacts G s x = 1
  · simp only [hx, ite_true]
    rw [contactSum, hx]
  · simp [hx]

theorem outer_card : outer.card = 19 := by decide

theorem slack (hc : Candidate G) (hr : Rooted M G) (s : Side) :
    (∑ i, ∑ d, (capacity M s d i - reached G s d i)) +
    (∑ i, ∑ d, (1 - filled G s d i)) +
    (∑ x ∈ outer, (contacts G s x - 2)) + triangles M = 17 := by
  have h₁ : (∑ i, ∑ d, (capacity M s d i - reached G s d i)) + ∑ i, ∑ d, reached G s d i =
      ∑ i, ∑ d, capacity M s d i := by
    simp only [← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun d _ =>
      Nat.sub_add_cancel (notAbove hc hr s d i)
  have h₂ : (∑ i : Fin 5, ∑ d, (1 - filled G s d i)) + ∑ i, ∑ d, filled G s d i = 10 := by
    simp only [← sum_add_distrib]
    rw [sum_congr rfl fun i _ => sum_congr rfl fun d _ =>
      Nat.sub_add_cancel (oneRole hc hr s d i)]
    simp [show Fintype.card Sign = 2 from rfl]
  have h₃ : (∑ x ∈ outer, contacts G s x) + (∑ x ∈ outer, if contacts G s x = 1 then 1 else 0) =
      (∑ x ∈ outer, (contacts G s x - 2)) + 38 := by
    have : (38 : Nat) = ∑ x ∈ outer, 2 := by rw [sum_const, outer_card]; rfl
    rw [this, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have := touched hc hr s hx
    split_ifs <;> omega
  have h₄ := sum_capacity M s
  rw [sum_reached] at h₁
  rw [sum_filled] at h₂
  omega

end Ramsey112
