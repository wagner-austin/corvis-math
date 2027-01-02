import problems.erdos_112.Foremost

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

section Emitted

theorem wp_sideParts (hl : Labelled G M) {N : Names} {W : World} (h : Named G N W) (s : Side) :
    Wp (sideParts M N s) W fun S V => Tabled G s S.1 V ∧
      List.Forall₂ (fun i r => List.Forall₂ (fun d r => Vals V r (roleBits G M s i d)) signs r)
        (List.finRange 5) S.2 := by
  refine (wp_gather (fun (x : Fin 30) (p : Fin 30 × Tally) V => p.1 = x ∧ Tallied G s x p.2 V)
    (by intro a b V U e h; exact ⟨h.1, h.2.mono e⟩) outers fun x hx V e =>
      (wp_tally hl (h.mono e) s hx).bind fun t V' _ ht => Wp.pure ⟨rfl, ht⟩).bind
    fun T V e hT => ?_
  have h := h.mono e
  have ht : Tabled G s T V := ⟨(tabled hT).1, (tabled hT).2⟩
  have grow : ∀ (i : Fin 5) (r : List (List Int)) (V U : World), Ext V U →
      List.Forall₂ (fun d r => Vals V r (roleBits G M s i d)) signs r →
      List.Forall₂ (fun d r => Vals U r (roleBits G M s i d)) signs r :=
    fun _ _ _ _ e h => List.Forall₂.imp (fun _ _ k => Vals.mono k e) h
  refine (wp_gather (fun i r V => List.Forall₂ (fun d r => Vals V r (roleBits G M s i d)) signs r)
    (fun i r V U e h => grow i r V U e h) (List.finRange 5) fun i _ V' e' =>
      wp_gather (fun d r V => Vals V r (roleBits G M s i d)) (fun _ _ _ _ e h => Vals.mono h e)
        signs fun d _ V'' e'' => wp_role hl (h.mono (e'.trans e'')) (ht.mono (e'.trans e'')) i d
      ).bind fun parts V₁ e₁ hparts => ?_
  have ht := ht.mono e₁
  have flat : Vals V₁ parts.flatten.flatten
      ((List.finRange 5).flatMap fun i => signs.flatMap (roleBits G M s i)) :=
    related_double (List.Forall₂.imp (fun _ _ k => related_flatten k) hparts)
  have first : Vals V₁ (T.flatMap fun p => p.2.excess) (T.flatMap fun p =>
      [decide (3 ≤ contacts G s p.1), decide (4 ≤ contacts G s p.1),
        decide (5 ≤ contacts G s p.1)]) := vals_flatMap fun p hp => (ht.rows p hp).2.2
  have count₁ : ones (T.flatMap fun p => [decide (3 ≤ contacts G s p.1),
      decide (4 ≤ contacts G s p.1), decide (5 ≤ contacts G s p.1)]) =
        ∑ x ∈ outer, (contacts G s x - 2) := by
    rw [ones_flatMap, ← outer_sum, ← ht.keys, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => excess_ones (contacts_le s p.1)
  have count₂ : ones ((List.finRange 5).flatMap fun i => signs.flatMap (roleBits G M s i)) =
      ∑ i, ∑ d, ((1 - filled G s d i) + (capacity M s d i - reached G s d i)) := by
    rw [ones_flatMap, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [ones_flatMap, sumSign]
    simp only [signs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      roleBits_ones hl]
  have total := hl.slack s
  have : ones ((T.flatMap fun p => [decide (3 ≤ contacts G s p.1),
      decide (4 ≤ contacts G s p.1), decide (5 ≤ contacts G s p.1)]) ++
      (List.finRange 5).flatMap fun i => signs.flatMap (roleBits G M s i)) + triangles M = 17 := by
    rw [ones_append, count₁, count₂]
    simp only [sum_add_distrib]
    omega
  refine (wp_between (first.append flat) (by omega) (by omega)).bind fun _ V₂ e₂ _ => ?_
  exact Wp.pure ⟨ht.mono e₂, List.Forall₂.imp (fun i r k => grow i r _ _ e₂ k) hparts⟩

theorem forall₂_getD {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) {k : Nat} {a : α} (ha : l[k]? = some a) (z : β) : R a (r.getD k z) := by
  induction h generalizing k with
  | nil => simp at ha
  | cons h _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      simpa using h
    | succ k => simpa using ih (by simpa using ha)

def Lacking (G : Oriented 30) (parts : List (List (List Int))) (W : World) : Prop :=
  ∀ d i, Val W (-missing parts d i) (shown G (.present d i))

theorem Lacking.mono {parts : List (List (List Int))} {W V : World} (h : Lacking G parts W)
    (e : Ext W V) : Lacking G parts V := fun d i => (h d i).mono e

theorem lacking {parts : List (List (List Int))} {W : World}
    (h : List.Forall₂ (fun i r => List.Forall₂ (fun d r => Vals W r (roleBits G M .A i d)) signs r)
      (List.finRange 5) parts) : Lacking G parts W := by
  intro d i
  have h₁ := forall₂_getD h (k := i.val) (a := i) (by simp) []
  have h₂ : Vals W ((parts.getD i.val []).getD (match d with | .backward => 0 | .forward => 1) [])
      (roleBits G M .A i d) := forall₂_getD h₁ (by cases d <;> rfl) []
  have h₃ : Val W (missing parts d i) (decide (filled G .A d i = 0)) := by
    unfold missing
    exact forall₂_getD (R := fun b x => Val W x b) h₂.flip (k := 0) (by rfl) 0
  have := h₃.neg
  rwa [show (!decide (filled G .A d i = 0)) = shown G (.present d i) by
    unfold shown
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨fun h => filled_role h, fun ⟨x, hx⟩ => filled_pos hx⟩] at this

theorem traits_apart : ∀ d i e k, Trait.joined d i e k ∈ traits → (d, i) ≠ (e, k) := by
  decide +kernel

theorem present_slot (hl : Labelled G M) {d : Sign} {i : Fin 5} :
    Shows G (.present d i) ↔ Role G .A d i (slot d i) :=
  ⟨fun ⟨x, hx⟩ => hl.ownSlot d i x hx ▸ hx, fun h => ⟨_, h⟩⟩

theorem wp_express (hl : Labelled G M) {N : Names} {parts : List (List (List Int))} {W : World}
    (h : Named G N W) (hp : Lacking G parts W) (t : Trait) (ht : t ∈ traits) :
    Wp (express N parts t) W fun v V => Val V v (shown G t) := by
  have near : ∀ d i j, Val W (N.arc (slot d i) (member .B j)) (G.arc (slot d i) (member .B j)) ∧
      Val W (N.adj (slot d i) (member .B j)) (adj G (slot d i) (member .B j)) := fun d i j =>
    have hx := mem_outers.mpr (slot_outer d i)
    h _ (outers_written hx) _ (member_written _ _) (outer_ne_member hx _ _)
  cases t with
  | present d i => exact Wp.pure (hp d i)
  | touch d i j =>
    refine (wp_both (hp d i) (near d i j).2).weaken fun v V _ hv => ?_
    rwa [show (shown G (.present d i) && adj G (slot d i) (member .B j)) =
        shown G (.touch d i j) by
      unfold shown
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [present_slot hl]
      exact ⟨fun h => ⟨_, h⟩, fun ⟨x, hx, k⟩ => hl.ownSlot d i x hx ▸ ⟨hx, k⟩⟩] at hv
  | leaving d i j =>
    refine (wp_both (hp d i) (near d i j).1).weaken fun v V _ hv => ?_
    rwa [show (shown G (.present d i) && G.arc (slot d i) (member .B j)) =
        shown G (.leaving d i j) by
      unfold shown
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [present_slot hl]
      exact ⟨fun h => ⟨_, h⟩, fun ⟨x, hx, k⟩ => hl.ownSlot d i x hx ▸ ⟨hx, k⟩⟩] at hv
  | joined d i e k =>
    have ne : slot d i ≠ slot e k := fun eq => by
      obtain ⟨h₁, h₂⟩ := slot_inj eq
      exact traits_apart d i e k ht (by rw [h₁, h₂])
    refine (wp_both (hp d i) (hp e k)).bind fun b V f hb => ?_
    have hj := (h.mono f) _ (outers_written (mem_outers.mpr (slot_outer d i))) _
      (outers_written (mem_outers.mpr (slot_outer e k))) ne
    refine (wp_both hb hj.2).weaken fun v V _ hv => ?_
    rwa [show ((shown G (.present d i) && shown G (.present e k)) && adj G (slot d i) (slot e k)) =
        shown G (.joined d i e k) by
      unfold shown
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [present_slot hl, present_slot hl]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃⟩
        exact ⟨_, _, h₁, h₂, h₃⟩
      · rintro ⟨x, y, hx, hy, h₃⟩
        obtain rfl := hl.ownSlot d i x hx
        obtain rfl := hl.ownSlot e k y hy
        exact ⟨⟨hx, hy⟩, h₃⟩] at hv

theorem wp_notLess {l : List (Int × Int)} {b : List (Bool × Bool)} {W : World}
    (h : List.Forall₂ (fun p b => Val W p.1 b.1 ∧ Val W p.2 b.2) l b) (f : Falling b) :
    Wp (notLess l) W Any := by
  refine Wp.withBase fun base => ?_
  let P : List (Int × Int) → Int → World → Prop := fun suffix pre V =>
    ∃ bits : List (Bool × Bool),
      List.Forall₂ (fun p b => Val V p.1 b.1 ∧ Val V p.2 b.2) suffix bits ∧
      ∃ b, Val V pre b ∧ (b = true → Falling bits)
  refine (wp_along P l (b := 1) ⟨b, h, true, base.yes, fun _ => f⟩ ?_).bind
    fun _ _ _ _ => Wp.pure trivial
  rintro ⟨x, y⟩ r pre V _ ⟨bits, hbits, b, hpre, hf⟩
  cases hbits with
  | @cons _ d _ rest hd hrest =>
    obtain ⟨u, v⟩ := d
    obtain ⟨hx, hy⟩ := hd
    by_cases e : x = y
    · simp only [e, ite_true]
      refine Wp.pure ⟨rest, hrest, b, hpre, fun hb => (hf hb).2 ?_⟩
      subst e
      exact hx.unique hy
    · simp only [e, ite_false]
      refine (wp_three hpre.neg hx hy.neg (by
        cases b
        · rfl
        · have := (hf rfl).1
          cases u <;> cases v <;> simp_all)).bind fun _ V₁ e₁ _ => ?_
      refine (wp_either (hx.mono e₁).neg (hy.mono e₁)).bind fun w V₂ e₂ hw => ?_
      refine (wp_both (hpre.mono (e₁.trans e₂)) hw).weaken fun s V₃ e₃ hs => ?_
      refine ⟨rest, List.Forall₂.imp (fun _ _ k => ⟨k.1.mono (e₁.trans (e₂.trans e₃)),
        k.2.mono (e₁.trans (e₂.trans e₃))⟩) hrest, _, hs, fun e => ?_⟩
      cases b
      · simp at e
      · have := hf rfl
        cases u <;> cases v <;> simp_all [Falling]

theorem looked {α : Type} [DecidableEq α] {W : World} {g : α → Bool} : ∀ {l : List α}
    {r : List Int}, List.Forall₂ (fun a v => Val W v (g a)) l r → ∀ x ∈ l,
      Val W ((((l.zip r).find? fun p => p.1 = x).map (·.2)).getD 0) (g x) := by
  intro l r h
  induction h with
  | nil => simp
  | @cons a v l r hv _ ih =>
    intro x hx
    by_cases e : a = x
    · subst e
      simpa using hv
    · rw [List.zip_cons_cons, List.find?_cons_of_neg (by simpa using e)]
      exact ih x ((List.mem_cons.mp hx).resolve_left fun k => e k.symm)

theorem traits_all : (∀ d i, Trait.present d i ∈ traits) ∧ (∀ d i j, Trait.touch d i j ∈ traits) ∧
    (∀ d i j, Trait.leaving d i j ∈ traits) ∧
      ∀ d i e k, slot d i < slot e k → Trait.joined d i e k ∈ traits := by
  decide +kernel

theorem traits_move {p q : Equiv.Perm (Fin 5)} {t : Trait} (h : t ∈ traits) :
    t.move p q ∈ traits := by
  cases t with
  | present d i => exact traits_all.1 _ _
  | touch d i j => exact traits_all.2.1 _ _ _
  | leaving d i j => exact traits_all.2.2.1 _ _ _
  | joined d i e k =>
    simp only [Trait.move]
    split_ifs with hs
    · exact traits_all.2.2.2 _ _ _ _ hs
    · refine traits_all.2.2.2 _ _ _ _ (lt_of_le_of_ne (not_lt.mp hs) fun eq => ?_)
      obtain ⟨h₁, h₂⟩ := slot_inj eq
      exact traits_apart d i e k h (by rw [h₁, p.injective h₂])

theorem wp_foremost (hl : Labelled G M) (hf : Foremost G M) {N : Names}
    {parts : List (List (List Int))} {W : World} (h : Named G N W) (hp : Lacking G parts W) :
    Wp (foremost M N parts) W Any := by
  unfold foremost
  split_ifs
  · exact Wp.pure trivial
  · refine (wp_gather (fun t v V => Val V v (shown G t)) (fun _ _ _ _ e h => h.mono e) traits
      fun t ht V e => wp_express hl (h.mono e) (hp.mono e) t ht).bind fun row V e hrow => ?_
    refine wp_each _ fun s hs U k => ?_
    have hrow : List.Forall₂ (fun t v => Val U v (shown G t)) traits row :=
      List.Forall₂.imp (fun _ _ h => h.mono k) hrow
    obtain ⟨p, q, ep, eq, _⟩ := symmetry_perms hs
    refine wp_notLess ?_ (hf s hs)
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun t ht => ⟨looked hrow t ht, looked hrow _ (ep ▸ eq ▸ traits_move ht)⟩

theorem wp_emitKept (ht : NoTransitive G) (hr : Rooted M G) (hl : Labelled G M) (hm : Removed G)
    (hf : Foremost G M) (W : World) : Wp (emitKept M) W Any := by
  refine Wp.bind (P := fun r V => Named G r.1 V ∧ Lacking G r.2 V) ?_
    fun r V _ h => wp_foremost hl hf h.1 h.2
  refine (wp_arcs G W).bind fun t V _ h => ?_
  refine Wp.withBase fun base => ?_
  have h := named ht hr base h
  refine (wp_triples ht h).bind fun _ V₁ e₁ _ => ?_
  have h := h.mono e₁
  refine (wp_degrees hm h).bind fun _ V₂ e₂ _ => ?_
  have h := h.mono e₂
  refine (wp_sideParts hl h .A).bind fun S V₃ e₃ hS => ?_
  have h := h.mono e₃
  have lack := lacking hS.2
  refine (wp_side hl h .B).bind fun _ V₄ e₄ _ => ?_
  have h := h.mono e₄
  refine (wp_ordering hl h (hS.1.mono e₄)).bind fun _ V₅ e₅ _ => ?_
  have h := h.mono e₅
  refine (wp_sixes ht hr hm h).bind fun _ V₆ e₆ _ => ?_
  exact Wp.pure ⟨h.mono e₆, lack.mono (e₄.trans (e₅.trans e₆))⟩

end Emitted

end Ramsey112
