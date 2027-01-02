import problems.erdos_112.Emit
import problems.erdos_112.Removed

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

theorem ones_filter {α : Type} (l : List α) (f : α → Bool) :
    ones (l.map f) = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    unfold ones at ih ⊢
    cases h : f a <;> simp [h, ih]

theorem ones_card {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (f : α → Bool) :
    ones (l.map f) = (l.toFinset.filter fun a => f a = true).card := by
  rw [ones_filter, ← List.toFinset_filter, List.toFinset_card_of_nodup (h.filter _)]

theorem ones_append (b c : List Bool) : ones (b ++ c) = ones b + ones c := List.count_append

theorem ones_or {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = true → g a = false) :
    ones (l.map fun a => f a || g a) = ones (l.map f) + ones (l.map g) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    unfold ones at ih ⊢
    cases h₁ : f a <;> cases h₂ : g a <;> simp_all <;> omega

theorem written_nodup : written.Nodup := (List.nodup_finRange 30).filter _
theorem outers_nodup : outers.Nodup := (List.nodup_finRange 30).filter _
theorem outers_set : outers.toFinset = outer := by decide

theorem mem_written {x : Fin 30} : x ∈ written ↔ x.val < 29 := by
  simp [written, List.mem_filter]

theorem mem_outers {x : Fin 30} : x ∈ outers ↔ x ∈ outer := by
  rw [mem_outer]; simp [outers, List.mem_filter]

theorem outers_written {x : Fin 30} (h : x ∈ outers) : x ∈ written :=
  mem_written.mpr (mem_outer.mp (mem_outers.mp h)).2

theorem member_written (s : Side) (i : Fin 5) : member s i ∈ written := by
  rw [mem_written]
  cases s <;> simp only [member] <;> omega

theorem member_near (s : Side) (i : Fin 5) : (member s i).val < 10 := by
  cases s <;> simp only [member] <;> omega

theorem near_member {x : Fin 30} (h : x.val < 10) :
    (∃ i, x = member .A i) ∨ ∃ i, x = member .B i := by
  by_cases h₁ : x.val < 5
  · exact .inl ⟨⟨x.val, h₁⟩, rfl⟩
  · exact .inr ⟨⟨x.val - 5, by omega⟩, Fin.ext (show x.val = 5 + (x.val - 5) by omega)⟩

theorem near_arc (ht : NoTransitive G) (hr : Rooted M G) {x y : Fin 30} (hx : x.val < 10)
    (hy : y.val < 10) : G.arc x y = crossing M x y := by
  rcases near_member hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases near_member hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [side_indep ht hr]
    unfold crossing
    rw [dite_eq_right (by simp only [member]; omega)]
  · rw [hr.cross]
    unfold crossing
    rw [dite_eq_left (by simp only [member]; omega)]
    simp only [member, Nat.add_sub_cancel_left]
  · rw [back_cross ht hr]
    unfold crossing
    rw [dite_eq_right (by simp only [member]; omega)]
  · rw [side_indep ht hr]
    unfold crossing
    rw [dite_eq_right (by simp only [member]; omega)]

theorem near_adj (ht : NoTransitive G) (hr : Rooted M G) {x y : Fin 30} (hx : x.val < 10)
    (hy : y.val < 10) : adj G x y = crossed M x y := by
  unfold adj crossed
  rw [near_arc ht hr hx hy, near_arc ht hr hy hx]

def Named (G : Oriented 30) (N : Names) (W : World) : Prop :=
  ∀ x ∈ written, ∀ y ∈ written, x ≠ y → Val W (N.arc x y) (G.arc x y) ∧ Val W (N.adj x y) (adj G x y)

theorem Named.mono {N : Names} {W V : World} (h : Named G N W) (e : Ext W V) : Named G N V :=
  fun x hx y hy hxy => ⟨(h x hx y hy hxy).1.mono e, (h x hx y hy hxy).2.mono e⟩

theorem place_get : ∀ i j : Fin 30, 10 ≤ i.val → i.val < 29 → j < i →
    pairs[place i j]? = some (i, j) := by decide +kernel

theorem related_get {α β : Type} {P : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ P l r) : ∀ {k : Nat} {a : α}, l[k]? = some a →
      ∃ b, r[k]? = some b ∧ P a b := by
  induction h with
  | nil => intro k a h; simp at h
  | @cons a b l r hab _ ih =>
    intro k c hc
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      exact ⟨b, by simp, hc ▸ hab⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hc ⊢
      exact ih hc

def Triple (G : Oriented 30) (p : Fin 30 × Fin 30) (t : Int × Int × Int) (W : World) : Prop :=
  Val W t.1 (G.arc p.1 p.2) ∧ Val W t.2.1 (G.arc p.2 p.1) ∧ Val W t.2.2 (adj G p.1 p.2)

theorem Triple.mono {p : Fin 30 × Fin 30} {t : Int × Int × Int} {W V : World}
    (h : Triple G p t W) (e : Ext W V) : Triple G p t V :=
  ⟨h.1.mono e, h.2.1.mono e, h.2.2.mono e⟩

theorem wp_arcs (G : Oriented 30) (W : World) :
    Wp arcs W fun t V => List.Forall₂ (fun p q => Triple G p q V) pairs t := by
  refine wp_gather (Triple G) (fun _ _ _ _ e h => h.mono e) pairs fun p _ V _ => ?_
  refine (wp_fresh V (G.arc p.1 p.2)).bind fun x V₁ _ hx => ?_
  refine (wp_fresh V₁ (G.arc p.2 p.1)).bind fun y V₂ e₂ hy => ?_
  have hx := hx.mono e₂
  refine (wp_two hx.neg hy.neg (by
    have := G.asymmetric p.1 p.2
    cases h : G.arc p.1 p.2 <;> simp_all)).bind fun _ V₃ e₃ _ => ?_
  have hx := hx.mono e₃
  have hy := hy.mono e₃
  refine (wp_either hx hy).bind fun z V₄ e₄ hz => Wp.pure ⟨hx.mono e₄, hy.mono e₄, hz⟩

theorem named (ht : NoTransitive G) (hr : Rooted M G) {t : List (Int × Int × Int)} {W : World}
    (base : Base W) (h : List.Forall₂ (fun p q => Triple G p q W) pairs t) :
    Named G (names M t.toArray) W := by
  have get : ∀ i j : Fin 30, 10 ≤ i.val → i.val < 29 → j < i →
      Triple G (i, j) (t.toArray.getD (place i j) (0, 0, 0)) W := by
    intro i j h₁ h₂ h₃
    obtain ⟨b, hb, hp⟩ := related_get h (place_get i j h₁ h₂ h₃)
    have : t.toArray.getD (place i j) (0, 0, 0) = b := by
      simp [Array.getD_eq_getD_getElem?, hb]
    rw [this]
    exact hp
  intro x hx y hy hxy
  have hx := mem_written.mp hx
  have hy := mem_written.mp hy
  by_cases near : x.val < 10 ∧ y.val < 10
  · simp only [names, near, and_self, ite_true]
    rw [near_arc ht hr near.1 near.2, near_adj ht hr near.1 near.2]
    unfold crossed
    refine ⟨?_, ?_⟩
    · cases crossing M x y
      · exact base.no
      · exact base.yes
    · cases crossing M x y || crossing M y x
      · exact base.no
      · exact base.yes
  · simp only [names, near, ite_false]
    by_cases hlt : y < x
    · simp only [hlt, ite_true]
      have := get x y (by
        have : y.val < x.val := hlt
        omega) hx hlt
      exact ⟨this.1, this.2.2⟩
    · simp only [hlt, ite_false]
      have hlt : x < y := lt_of_le_of_ne (not_lt.mp hlt) hxy
      have := get y x (by
        have : x.val < y.val := hlt
        omega) hy hlt
      exact ⟨this.2.1, adj_comm (G := G) y x ▸ this.2.2⟩

theorem wp_triples (ht : NoTransitive G) {N : Names} {W : World} (h : Named G N W) :
    Wp (triples N) W Any := by
  refine wp_each _ fun i hi V e => wp_each _ fun j hj V₁ e₁ => ?_
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    exact Wp.pure trivial
  · rw [ite_eq_right hij]
    refine wp_each _ fun k hk V₂ e₂ => ?_
    by_cases hk' : i = k ∨ j = k
    · rw [ite_eq_left hk']
      exact Wp.pure trivial
    · rw [ite_eq_right hk']
      push Not at hk'
      have h := h.mono (e.trans (e₁.trans e₂))
      refine wp_three (h i hi j hj hij).1.neg (h j hj k hk hk'.2).1.neg (h i hi k hk hk'.1).1.neg ?_
      have := ht i j k
      cases h₁ : G.arc i j <;> cases h₂ : G.arc j k <;> simp_all

theorem arc_self (x : Fin 30) : G.arc x x = false := (adj_false.mp (adj_self x)).1

theorem rest_count {i : Fin 30} (f : Fin 30 → Bool) (hf : f i = false) :
    ones ((written.filter fun j => i ≠ j).map f) =
      (univ.filter fun y => y ≠ root ∧ f y = true).card := by
  rw [ones_card (written_nodup.filter _)]
  congr 1
  ext y
  have hroot : y ≠ root ↔ y.val < 29 := by
    rw [Ne, Fin.ext_iff]
    show ¬ y.val = 29 ↔ _
    omega
  simp only [mem_filter, List.mem_toFinset, List.mem_filter, mem_written, mem_univ, true_and,
    hroot, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · exact fun h => ⟨⟨h.1, fun e => by rw [← e, hf] at h; exact Bool.false_ne_true h.2⟩, h.2⟩

theorem wp_degrees (hm : Removed G) {N : Names} {W : World} (h : Named G N W) :
    Wp (degrees N) W Any := by
  refine wp_each _ fun i hi V e => ?_
  have h := h.mono e
  have mem : ∀ j ∈ written.filter fun j => i ≠ j, j ∈ written ∧ i ≠ j := fun j hj => by
    simpa using List.mem_filter.mp hj
  have out : ones ((written.filter fun j => i ≠ j).map fun j => G.arc i j) = leaves G i :=
    rest_count _ (arc_self i)
  have inn : ones ((written.filter fun j => i ≠ j).map fun j => G.arc j i) = enters G i :=
    rest_count _ (arc_self i)
  have both : ones ((written.filter fun j => i ≠ j).map fun j => adj G i j) =
      leaves G i + enters G i := by
    rw [← out, ← inn]
    exact ones_or fun j _ => G.asymmetric i j
  have v₁ : Vals V ((written.filter fun j => i ≠ j).map fun j => N.arc i j) _ :=
    vals_map fun j hj => (h i hi j (mem j hj).1 (mem j hj).2).1
  have v₂ : Vals V ((written.filter fun j => i ≠ j).map fun j => N.arc j i) _ :=
    vals_map fun j hj => (h j (mem j hj).1 i hi (mem j hj).2.symm).1
  have v₃ : Vals V ((written.filter fun j => i ≠ j).map fun j => N.adj i j) _ :=
    vals_map fun j hj => (h i hi j (mem j hj).1 (mem j hj).2).2
  have v₄ : Vals V (((written.filter fun j => i ≠ j).filter fun j => 10 ≤ j.val).map
      fun j => N.adj i j) _ :=
    vals_map fun j hj => (h i hi j (mem j (List.mem_filter.mp hj).1).1
      (mem j (List.mem_filter.mp hj).1).2).2
  have bounds : (3 - (if 5 ≤ i.val ∧ i.val < 10 then 1 else 0 : Int) ≤ leaves G i ∧
      (leaves G i : Int) ≤ 5 - (if 5 ≤ i.val ∧ i.val < 10 then 1 else 0 : Int)) ∧
      (3 - (if i.val < 5 then 1 else 0 : Int) ≤ enters G i ∧
      (enters G i : Int) ≤ 5 - (if i.val < 5 then 1 else 0 : Int)) ∧
      (8 - ((if i.val < 5 then 1 else 0 : Int) + (if 5 ≤ i.val ∧ i.val < 10 then 1 else 0 : Int)) ≤
        leaves G i + enters G i ∧ (leaves G i + enters G i : Int) ≤
        10 - ((if i.val < 5 then 1 else 0 : Int) +
          (if 5 ≤ i.val ∧ i.val < 10 then 1 else 0 : Int))) := by
    by_cases h₁ : i.val < 10
    · rcases near_member h₁ with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have := hm.successor j
        rw [ite_eq_right (by simp only [member]; omega), ite_eq_left (by simp only [member]; omega)]
        omega
      · have := hm.predecessor j
        rw [ite_eq_left (by simp only [member]; omega), ite_eq_right (by simp only [member]; omega)]
        omega
    · have := hm.outside i (mem_outer.mpr ⟨by omega, mem_written.mp hi⟩)
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  refine (wp_between v₁ (by rw [out]; exact bounds.1.1) (by rw [out]; exact bounds.1.2)).bind
    fun _ V₁ e₁ _ => ?_
  refine (wp_between (v₂.mono e₁) (by rw [inn]; exact bounds.2.1.1)
    (by rw [inn]; exact bounds.2.1.2)).bind fun _ V₂ e₂ _ => ?_
  refine (wp_between (v₃.mono (e₁.trans e₂)) (by rw [both]; push_cast; exact bounds.2.2.1)
    (by rw [both]; push_cast; exact bounds.2.2.2)).bind fun _ V₃ e₃ _ => ?_
  by_cases h₁ : 10 ≤ i.val
  · rw [ite_eq_left h₁]
    have count : ones (((written.filter fun j => i ≠ j).filter fun j => 10 ≤ j.val).map
        fun j => adj G i j) = inside G i := by
      rw [ones_card ((written_nodup.filter _).filter _)]
      unfold inside
      congr 1
      ext y
      simp only [mem_filter, List.mem_toFinset, List.mem_filter, mem_written, mem_outer,
        decide_eq_true_eq]
      constructor
      · exact fun h => ⟨⟨h.1.2, h.1.1.1⟩, h.2⟩
      · exact fun h => ⟨⟨⟨h.1.2, fun e => by
          rw [← e, adj_self] at h; exact Bool.false_ne_true h.2⟩, h.1.1⟩, h.2⟩
    have := hm.insideDegree i (mem_outer.mpr ⟨h₁, mem_written.mp hi⟩)
    exact wp_between (v₄.mono (e₁.trans (e₂.trans e₃))) (by rw [count]; omega) (by rw [count]; omega)
  · rw [ite_eq_right h₁]
    exact Wp.pure trivial

end Ramsey112
