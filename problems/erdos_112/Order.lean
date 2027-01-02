import problems.erdos_112.Tallies

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

def Falling : List (Bool × Bool) → Prop
  | [] => True
  | (a, b) :: r => (b = true → a = true) ∧ (a = b → Falling r)

def marks (x y : Fin 30) : List (Fin 39) :=
  (List.finRange 39).filter fun k => k.val < 20 ∨ (k.val - 10 ≠ x.val ∧ k.val - 10 ≠ y.val)

theorem falling (x y : Fin 30) (h : NotBelow G x y) : ∀ (r l : List (Fin 39)),
    marks x y = l ++ r → (∀ m ∈ l, bit G x m = bit G y m) →
      Falling (r.map fun k => (bit G x k, bit G y k)) := by
  intro r
  induction r with
  | nil => intro _ _ _; trivial
  | cons k r ih =>
    intro l hl same
    have sorted : (marks x y).Pairwise (· < ·) := (List.pairwise_lt_finRange 39).filter _
    have mem : ∀ m, m ∈ marks x y ↔ Compared x y m := fun m => by
      simp [marks, Compared]
    refine ⟨h k ((mem k).mp (hl ▸ by simp)) fun m hm hc => ?_, fun e => ?_⟩
    · have hm' := (mem m).mpr hc
      rw [hl] at hm' sorted
      rcases List.mem_append.mp hm' with hm' | hm'
      · exact same m hm'
      · have tail := (List.pairwise_append.mp sorted).2.1
        rcases List.mem_cons.mp hm' with rfl | hm'
        · exact (lt_irrefl _ hm).elim
        · exact (lt_asymm hm ((List.pairwise_cons.mp tail).1 m hm')).elim
    · refine ih (l ++ [k]) (by rw [hl, List.append_assoc]; rfl) fun m hm => ?_
      rcases List.mem_append.mp hm with hm | hm
      · exact same m hm
      · rw [List.mem_singleton.mp hm]
        exact e

def low (c : Nat) (h : c ≤ 15) (j : Fin 5) : Fin 39 := ⟨j.val + c, by omega⟩

theorem marks_split : ∀ x y : Fin 30, marks x y =
    (List.finRange 5).map (low 0 (by omega)) ++ (List.finRange 5).map (low 5 (by omega)) ++
    (List.finRange 5).map (low 10 (by omega)) ++ (List.finRange 5).map (low 15 (by omega)) ++
    ((outers.filter fun j => j ≠ x ∧ j ≠ y).map fun j =>
      if h : j.val < 29 then ⟨j.val + 10, by omega⟩ else 0) := by
  decide +kernel

theorem key_vals {N : Names} {W : World} (h : Named G N W) {x y z : Fin 30} (hz : z ∈ outers)
    (hzz : z = x ∨ z = y) : Vals W (key N x y z) ((marks x y).map (bit G z)) := by
  have hz' := outers_written hz
  have near := fun s i => h z hz' _ (member_written s i) (outer_ne_member hz s i)
  rw [marks_split]
  simp only [List.map_append, key, members, List.map_map]
  refine Vals.append (Vals.append (Vals.append (Vals.append ?_ ?_) ?_) ?_) ?_
  · refine vals_map fun i _ => ?_
    have : bit G z (low 0 (by omega) i) = adj G z (member .A i) := by
      unfold bit low
      simp only [Nat.add_zero, i.isLt, dite_true, member]
    rw [Function.comp_apply, Function.comp_apply, this]
    exact (near .A i).2
  · refine vals_map fun i _ => ?_
    have : bit G z (low 5 (by omega) i) = G.arc z (member .A i) := by
      unfold bit low
      simp only [show ¬ i.val + 5 < 5 by omega, show i.val + 5 < 10 by omega, dite_true,
        dite_false, member, Nat.add_sub_cancel]
    rw [Function.comp_apply, Function.comp_apply, this]
    exact (near .A i).1
  · refine vals_map fun i _ => ?_
    have : bit G z (low 10 (by omega) i) = adj G z (member .B i) := by
      unfold bit low
      simp only [show ¬ i.val + 10 < 5 by omega, show ¬ i.val + 10 < 10 by omega,
        show i.val + 10 < 15 by omega, dite_true, dite_false, member]
      congr 1
      exact Fin.ext (show i.val + 10 - 5 = 5 + i.val by omega)
    rw [Function.comp_apply, Function.comp_apply, this]
    exact (near .B i).2
  · refine vals_map fun i _ => ?_
    have : bit G z (low 15 (by omega) i) = G.arc z (member .B i) := by
      unfold bit low
      simp only [show ¬ i.val + 15 < 5 by omega, show ¬ i.val + 15 < 10 by omega,
        show ¬ i.val + 15 < 15 by omega, show i.val + 15 < 20 by omega, dite_true, dite_false,
        member]
      congr 1
      exact Fin.ext (show i.val + 15 - 10 = 5 + i.val by omega)
    rw [Function.comp_apply, Function.comp_apply, this]
    exact (near .B i).1
  · refine vals_map fun j hj => ?_
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hj
    simp only [decide_eq_true_eq] at h₂
    have ho := mem_outers.mp h₁
    simp only [Function.comp_apply, (mem_outer.mp ho).2, dite_true]
    rw [bit_high z j ho]
    refine (h z hz' j (outers_written h₁) ?_).2
    rcases hzz with rfl | rfl
    · exact h₂.1.symm
    · exact h₂.2.symm

theorem related_zip {W : World} {ks : List (Fin 39)} {f g : Fin 39 → Bool} :
    ∀ {l r : List Int}, Vals W l (ks.map f) → Vals W r (ks.map g) →
      List.Forall₂ (fun p b => Val W p.1 b.1 ∧ Val W p.2 b.2) (l.zip r)
        (ks.map fun k => (f k, g k)) := by
  induction ks with
  | nil =>
    intro l r h k
    cases h
    exact .nil
  | cons a s ih =>
    intro l r h k
    cases h with
    | cons h₁ h₂ =>
      cases k with
      | cons k₁ k₂ => exact .cons ⟨h₁, k₁⟩ (ih h₂ k₂)

theorem wp_notBelow {N : Names} {W : World} (h : Named G N W) {x y : Fin 30} (hx : x ∈ outers)
    (hy : y ∈ outers) {condition : Int} {b : Bool} (hb : Val W condition b)
    (order : b = true → NotBelow G x y) : Wp (notBelow N x y condition) W Any := by
  let P : List (Int × Int) → Int → World → Prop := fun suffix pre V =>
    ∃ bits : List (Bool × Bool),
      List.Forall₂ (fun p b => Val V p.1 b.1 ∧ Val V p.2 b.2) suffix bits ∧
      ∃ b, Val V pre b ∧ (b = true → Falling bits)
  refine (wp_along P _ (b := condition) ?_ ?_).bind fun _ _ _ _ => Wp.pure trivial
  · exact ⟨_, related_zip (key_vals h hx (.inl rfl)) (key_vals h hy (.inr rfl)), b, hb,
      fun e => falling x y (order e) (marks x y) [] rfl (by simp)⟩
  · rintro ⟨p, q⟩ r pre V _ ⟨bits, hbits, b, hpre, hf⟩
    cases hbits with
    | @cons _ d _ rest hd hrest =>
      obtain ⟨u, v⟩ := d
      obtain ⟨hp, hq⟩ := hd
      refine (wp_three hpre.neg hp hq.neg (by
        cases b
        · rfl
        · have := (hf rfl).1
          cases u <;> cases v <;> simp_all)).bind fun _ V₁ e₁ _ => ?_
      refine (wp_either (hp.mono e₁).neg (hq.mono e₁)).bind fun w V₂ e₂ hw => ?_
      refine (wp_both (hpre.mono (e₁.trans e₂)) hw).weaken fun s V₃ e₃ hs => ?_
      refine ⟨rest, List.Forall₂.imp (fun _ _ k => ⟨k.1.mono (e₁.trans (e₂.trans e₃)),
        k.2.mono (e₁.trans (e₂.trans e₃))⟩) hrest, _, hs, fun e => ?_⟩
      cases b
      · simp at e
      · have := hf rfl
        cases u <;> cases v <;> simp_all [Falling]

theorem vacancy_val {T : List (Fin 30 × Tally)} {W : World} (ht : Tabled G .A T W) {x : Fin 30}
    (hx : x ∈ outers) : Val W (vacancy T x) (!decide (contacts G .A x = 1)) := by
  obtain ⟨p, hp, tp⟩ := ht.find hx
  unfold vacancy
  rw [hp]
  exact tp.1.neg

theorem wp_ordering (hl : Labelled G M) {N : Names} {T : List (Fin 30 × Tally)} {W : World}
    (h : Named G N W) (ht : Tabled G .A T W) : Wp (ordering M N T) W Any := by
  have late : ∀ x : Fin 30, 20 ≤ x.val → x.val < 29 → ¬ IsPrivate G .A x := fun x h₁ h₂ hp => by
    have := hl.tail x h₁ h₂
    unfold IsPrivate at hp
    omega
  have pick : ∀ {q : Fin 30 → Prop} [DecidablePred q] {x : Fin 30},
      x ∈ outers.filter (fun x => q x) → x ∈ outers ∧ q x := fun h => by
    simpa using List.mem_filter.mp h
  refine (wp_each _ fun x hx V e => ?_).bind fun _ V e _ => wp_each _ fun x hx V' e' => ?_
  · obtain ⟨hx, h₁, h₂⟩ := pick hx
    refine Wp.withBase fun base => ?_
    have hval : (x + 1).val = x.val + 1 := by
      rw [Fin.val_add]
      show (x.val + 1) % 30 = _
      omega
    have hy : x + 1 ∈ outers := mem_outers.mpr (mem_outer.mpr (by omega))
    exact wp_notBelow (h.mono e) hx hy base.yes fun _ =>
      hl.order x (mem_outers.mp hx) _ (mem_outers.mp hy) (show x.val < (x + 1).val by omega)
        (late x h₁ (by omega)) (late _ (by omega) (by omega))
  · obtain ⟨hx, h₁⟩ := pick hx
    have h := h.mono (e.trans e')
    have ht := ht.mono (e.trans e')
    refine Wp.optional (fun _ => wp_each _ fun y hy U k => ?_) fun U k => ?_
    · obtain ⟨hy, h₂, _⟩ := pick hy
      refine (wp_both ((vacancy_val ht hx).mono k) ((vacancy_val ht hy).mono k)).bind
        fun c U' k' hc => ?_
      refine wp_notBelow (h.mono (k.trans k')) hx hy hc fun e => ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at e
      exact hl.order x (mem_outers.mp hx) y (mem_outers.mp hy) h₂ e.1 e.2
    · by_cases ht' : triangles M < 17
      · rw [ite_eq_left ht']
        have h₂ : (20 : Fin 30) ∈ outers := by decide
        refine wp_notBelow (h.mono k) hx h₂ ((vacancy_val ht hx).mono k) fun e => ?_
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at e
        exact hl.order x (mem_outers.mp hx) 20 (mem_outers.mp h₂) h₁ e
          (late 20 (by decide) (by decide))
      · rw [ite_eq_right ht']
        exact Wp.pure trivial

end Ramsey112
