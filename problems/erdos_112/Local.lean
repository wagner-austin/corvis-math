import problems.erdos_112.Statement

namespace Ramsey112

open Finset

section Basic

variable {n : Nat} {G : Oriented n}

theorem card_le_five (h : NoSix G) (s : Finset (Fin n))
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.arc x y = false) : s.card ≤ 5 := by
  have := h s.toList s.nodup_toList
    (fun x hx y hy => hs x (by simpa using hx) y (by simpa using hy))
  simpa using this

theorem false_of_not {b : Bool} (h : b = true → False) : b = false := by
  cases b
  · rfl
  · exact (h rfl).elim

theorem same_out (ht : NoTransitive G) {v x y : Fin n} (hx : G.arc v x = true)
    (hy : G.arc v y = true) : G.arc x y = false :=
  false_of_not fun h => by have := ht v x y hx h; simp_all

theorem same_in (ht : NoTransitive G) {v x y : Fin n} (hx : G.arc x v = true)
    (hy : G.arc y v = true) : G.arc x y = false :=
  false_of_not fun h => by have := ht x y v h hy; simp_all

theorem adj_comm (x y : Fin n) : adj G x y = adj G y x := by
  simp [adj, Bool.or_comm]

theorem adj_self (x : Fin n) : adj G x x = false := by
  have : G.arc x x = false := false_of_not fun h => by
    have := G.asymmetric x x h; simp_all
  simp [adj, this]

theorem adj_false {x y : Fin n} : adj G x y = false ↔ G.arc x y = false ∧ G.arc y x = false := by
  simp [adj]

theorem degree_eq (v : Fin n) : degree G v =
    (univ.filter fun x => G.arc v x = true).card + (univ.filter fun x => G.arc x v = true).card := by
  have key : ∀ p : Fin n → Bool, ((List.finRange n).filter p).length =
      (univ.filter fun x => p x = true).card := by
    intro p
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
    congr 1
    ext x
    simp
  simp only [degree, outSide, inSide, key]

end Basic

theorem sumSign (f : Sign → Nat) : ∑ d, f d = f .backward + f .forward := by
  have : (univ : Finset Sign) = {.backward, .forward} := by decide
  rw [this, sum_pair (by decide)]

theorem member_inj (s : Side) : Function.Injective (member s) := by
  intro i j h
  cases s <;> simp only [member, Fin.mk.injEq] at h <;> exact Fin.ext (by omega)

theorem mem_outer {x : Fin 30} : x ∈ outer ↔ 10 ≤ x.val ∧ x.val < 29 := by
  simp [outer]

theorem member_not_outer (s : Side) (i : Fin 5) : member s i ∉ outer := by
  cases s <;> simp only [mem_outer, member] <;> omega

theorem root_not_outer : root ∉ outer := by simp [mem_outer, root]

theorem member_ne_root (s : Side) (i : Fin 5) : member s i ≠ root := by
  cases s <;> simp only [member, root, ne_eq, Fin.ext_iff] <;> simp <;> omega

theorem member_opposite_ne (s : Side) (i j : Fin 5) : member (opposite s) i ≠ member s j := by
  cases s <;> simp only [member, opposite, ne_eq, Fin.ext_iff] <;> omega

theorem vertex_cases (s : Side) (x : Fin 30) : x ∈ outer ∨ x = root ∨ (∃ i, x = member s i) ∨
    ∃ i, x = member (opposite s) i := by
  have hx := x.isLt
  by_cases h₁ : 10 ≤ x.val ∧ x.val < 29
  · exact .inl (mem_outer.mpr h₁)
  by_cases h₂ : x.val = 29
  · exact .inr (.inl (Fin.ext h₂))
  by_cases h₃ : x.val < 5
  · cases s
    · exact .inr (.inr (.inl ⟨⟨x.val, h₃⟩, Fin.ext rfl⟩))
    · exact .inr (.inr (.inr ⟨⟨x.val, h₃⟩, Fin.ext rfl⟩))
  · have h : 5 + (x.val - 5) = x.val := by omega
    cases s
    · exact .inr (.inr (.inr ⟨⟨x.val - 5, by omega⟩, Fin.ext h.symm⟩))
    · exact .inr (.inr (.inl ⟨⟨x.val - 5, by omega⟩, Fin.ext h.symm⟩))

section Rooted

variable {M : Matrix55} {G : Oriented 30}

theorem contact_indep (ht : NoTransitive G) {s : Side} {d : Sign} {i : Fin 5} {x y : Fin 30}
    (hx : contact G s d i x = true) (hy : contact G s d i y = true) : G.arc x y = false := by
  cases s <;> cases d <;> simp only [contact] at hx hy
  · exact same_in ht hx hy
  · exact same_out ht hx hy
  · exact same_out ht hx hy
  · exact same_in ht hx hy

theorem root_member (hr : Rooted M G) (i : Fin 5) :
    G.arc root (member .A i) = true ∧ G.arc (member .B i) root = true := by
  refine ⟨?_, ?_⟩
  · rw [hr.leaving]; simp [member]
  · rw [hr.entering]
    exact decide_eq_true (show 5 ≤ 5 + i.val ∧ 5 + i.val < 10 by omega)

theorem side_indep (ht : NoTransitive G) (hr : Rooted M G) (s : Side) (i j : Fin 5) :
    G.arc (member s i) (member s j) = false := by
  cases s
  · exact same_out ht (root_member hr i).1 (root_member hr j).1
  · exact same_in ht (root_member hr i).2 (root_member hr j).2

theorem back_cross (ht : NoTransitive G) (hr : Rooted M G) (i j : Fin 5) :
    G.arc (member .B j) (member .A i) = false :=
  ht _ _ _ (root_member hr j).2 (root_member hr i).1

theorem mixed (hc : Candidate G) (hr : Rooted M G) (s : Side) (T : Finset (Fin 30))
    (J : Finset (Fin 5)) (away : ∀ x ∈ T, ∀ i, x ≠ member s i)
    (indep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.arc x y = false)
    (miss : ∀ x ∈ T, ∀ j ∈ J, adj G x (member s j) = false) : T.card + J.card ≤ 5 := by
  have hd : Disjoint T (J.map ⟨member s, member_inj s⟩) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hy
    exact away _ hx i rfl
  have := card_le_five hc.2 (T ∪ J.map ⟨member s, member_inj s⟩) (by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact indep x hx y hy hxy
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact (adj_false.mp (miss x hx j hj)).1
    · obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      exact (adj_false.mp (miss y hy j hj)).2
    · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      obtain ⟨j, _, rfl⟩ := mem_map.mp hy
      exact side_indep hc.1 hr s i j)
  rwa [card_union_of_disjoint hd, card_map] at this

theorem outer_away {x : Fin 30} (hx : x ∈ outer) (s : Side) (i : Fin 5) : x ≠ member s i := by
  rintro rfl
  exact member_not_outer s i hx

theorem touched (hc : Candidate G) (hr : Rooted M G) (s : Side) {x : Fin 30} (hx : x ∈ outer) :
    1 ≤ contacts G s x := by
  by_contra h
  have h0 : contacts G s x = 0 := by omega
  rw [contacts, card_eq_zero, filter_eq_empty_iff] at h0
  have := mixed hc hr s {x} univ (by simpa using fun i => outer_away hx s i)
    (by simp +contextual) (by
      intro y hy j _
      rw [mem_singleton.mp hy]
      simpa using h0 (mem_univ j))
  simp at this

theorem contact_adj {s : Side} {d : Sign} {i : Fin 5} {x : Fin 30}
    (h : contact G s d i x = true) : adj G x (member s i) = true := by
  cases s <;> cases d <;> simp_all [contact, adj]

theorem contact_split (s : Side) (i : Fin 5) (x : Fin 30) :
    (if adj G x (member s i) = true then 1 else 0) =
      (if contact G s .backward i x = true then 1 else 0) +
      (if contact G s .forward i x = true then 1 else 0) := by
  cases s
  · have h₁ := G.asymmetric x (member .A i)
    cases h₂ : G.arc x (member .A i) <;> cases h₃ : G.arc (member .A i) x <;>
      simp_all [contact, adj]
  · have h₁ := G.asymmetric x (member .B i)
    cases h₂ : G.arc x (member .B i) <;> cases h₃ : G.arc (member .B i) x <;>
      simp_all [contact, adj]

theorem contactSum (s : Side) (x : Fin 30) :
    ∑ i, ∑ d, (if contact G s d i x = true then 1 else 0) = contacts G s x := by
  rw [contacts, card_filter]
  exact sum_congr rfl fun i _ => by rw [sumSign, contact_split]

theorem adj_contact {s : Side} {i : Fin 5} {x : Fin 30} (h : adj G x (member s i) = true) :
    ∃ d, contact G s d i x = true := by
  have := contact_split (G := G) s i x
  by_cases h₁ : contact G s .backward i x = true
  · exact ⟨_, h₁⟩
  · by_cases h₂ : contact G s .forward i x = true
    · exact ⟨_, h₂⟩
    · simp [h, h₁, h₂] at this

theorem only_contact {s : Side} {x : Fin 30} (hp : IsPrivate G s x) {i j : Fin 5}
    (hi : adj G x (member s i) = true) (hj : adj G x (member s j) = true) : i = j := by
  obtain ⟨k, hk⟩ := card_eq_one.mp hp
  have hi' : i ∈ ({k} : Finset (Fin 5)) := hk ▸ by simpa using hi
  have hj' : j ∈ ({k} : Finset (Fin 5)) := hk ▸ by simpa using hj
  rw [mem_singleton] at hi' hj'
  rw [hi', hj']

theorem filled_eq (s : Side) (d : Sign) (i : Fin 5) : filled G s d i =
    (outer.filter fun x => contacts G s x = 1 ∧ contact G s d i x = true).card := by
  classical
  unfold filled
  congr 1
  ext x
  exact ⟨fun h => mem_filter.mpr (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_univ _, mem_filter.mp h⟩⟩

theorem oneRole (hc : Candidate G) (hr : Rooted M G) (s : Side) (d : Sign) (i : Fin 5) :
    filled G s d i ≤ 1 := by
  rw [filled_eq]
  have := mixed hc hr s (outer.filter fun x => contacts G s x = 1 ∧ contact G s d i x = true)
    (univ.erase i) (fun x hx => outer_away (mem_filter.mp hx).1 s)
    (fun x hx y hy _ => contact_indep hc.1 (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)
    (by
      intro x hx j hj
      have hx := (mem_filter.mp hx).2
      exact false_of_not fun h => (mem_erase.mp hj).1
        (only_contact hx.1 h (contact_adj hx.2)))
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  omega

theorem blocked (hc : Candidate G) (hr : Rooted M G) (s : Side) (i j : Fin 5)
    (hm : meets M s i j = true) (hone : crossDegree M (opposite s) j = 1) :
    filled G s .forward i = 0 := by
  rw [filled_eq, card_eq_zero, filter_eq_empty_iff]
  rintro x hx ⟨hp, hcon⟩
  have meet : ∀ k, meets M s k j = meets M (opposite s) j k := by intro k; cases s <;> rfl
  have only : ∀ k, meets M s k j = true → k = i := by
    intro k hk
    obtain ⟨l, hl⟩ := card_eq_one.mp hone
    have h₁ : k ∈ ({l} : Finset (Fin 5)) := hl ▸ by simpa [← meet] using hk
    have h₂ : i ∈ ({l} : Finset (Fin 5)) := hl ▸ by simpa [← meet] using hm
    rw [mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  have cross : ∀ k, adj G (member (opposite s) j) (member s k) = meets M s k j := by
    intro k
    cases s
    · simp only [adj, opposite, meets, back_cross hc.1 hr k j, hr.cross k j, Bool.false_or]
    · simp only [adj, opposite, meets, back_cross hc.1 hr j k, hr.cross j k, Bool.or_false]
  have hcon' : contact G s .forward i (member (opposite s) j) = true := by
    cases s
    · simpa only [contact, opposite, hr.cross i j, meets] using hm
    · simpa only [contact, opposite, hr.cross j i, meets] using hm
  have hne : x ≠ member (opposite s) j := outer_away hx _ _
  have := mixed hc hr s {x, member (opposite s) j} (univ.erase i)
    (by
      intro y hy k
      rcases mem_insert.mp hy with rfl | hy
      · exact outer_away hx s k
      · rw [mem_singleton.mp hy]; exact member_opposite_ne s j k)
    (by
      have all : ∀ y ∈ ({x, member (opposite s) j} : Finset (Fin 30)),
          contact G s .forward i y = true := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hcon
        · rw [mem_singleton.mp hy]; exact hcon'
      exact fun y hy z hz _ => contact_indep hc.1 (all y hy) (all z hz))
    (by
      intro y hy k hk
      rcases mem_insert.mp hy with rfl | hy
      · exact false_of_not fun h => (mem_erase.mp hk).1 (only_contact hp h (contact_adj hcon))
      · rw [mem_singleton.mp hy, cross]
        exact false_of_not fun h => (mem_erase.mp hk).1 (only k h))
  rw [card_pair hne, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
  omega

theorem pair (hc : Candidate G) (hr : Rooted M G) (s : Side) (d : Sign) {i j : Fin 5}
    (hij : i ≠ j) : shared G s d i j + filled G s d i ≤ 2 := by
  rw [filled_eq, shared, ← card_union_of_disjoint]
  · have := mixed hc hr s
      ((outer.filter fun x => contact G s d i x = true ∧ adj G x (member s j) = true ∧
          contacts G s x ≤ 2) ∪
        outer.filter fun x => contacts G s x = 1 ∧ contact G s d i x = true)
      ((univ.erase i).erase j)
      (by
        intro x hx
        rcases mem_union.mp hx with hx | hx <;> exact outer_away (mem_filter.mp hx).1 s)
      (by
        have all : ∀ y ∈ ((outer.filter fun x => contact G s d i x = true ∧
            adj G x (member s j) = true ∧ contacts G s x ≤ 2) ∪
            outer.filter fun x => contacts G s x = 1 ∧ contact G s d i x = true),
            contact G s d i y = true := by
          intro y hy
          rcases mem_union.mp hy with hy | hy
          · exact (mem_filter.mp hy).2.1
          · exact (mem_filter.mp hy).2.2
        exact fun y hy z hz _ => contact_indep hc.1 (all y hy) (all z hz))
      (by
        intro x hx k hk
        obtain ⟨hkj, hki⟩ := mem_erase.mp hk
        have hki := (mem_erase.mp hki).1
        refine false_of_not fun h => ?_
        rcases mem_union.mp hx with hx | hx
        · obtain ⟨h₁, h₂, h₃⟩ := (mem_filter.mp hx).2
          have sub : ({i, j, k} : Finset (Fin 5)) ⊆
              univ.filter fun l => adj G x (member s l) = true := by
            intro l hl
            simp only [mem_insert, mem_singleton] at hl
            rcases hl with rfl | rfl | rfl <;> simp [h, h₂, contact_adj h₁]
          have := card_le_card sub
          rw [card_eq_three.mpr ⟨i, j, k, hij, Ne.symm hki, Ne.symm hkj, rfl⟩] at this
          unfold contacts at h₃
          omega
        · obtain ⟨h₁, h₂⟩ := (mem_filter.mp hx).2
          exact hki (only_contact h₁ h (contact_adj h₂)))
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at this
    omega
  · rw [disjoint_left]
    intro x hx hy
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    exact hij (only_contact h₂.1 (contact_adj h₂.2) h₁.2.1)

end Rooted

end Ramsey112
