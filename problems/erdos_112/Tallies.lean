import problems.erdos_112.Layout
import Mathlib.Algebra.BigOperators.Fin

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

theorem Wp.optional₂ {β : Type} {c : Prop} [Decidable c] {m₁ m₂ : Emit Unit}
    {k : Unit → Emit β} {W : World} {Q : β → World → Prop} (h₁ : c → Wp m₁ W Any)
    (h₂ : c → ∀ V, Ext W V → Wp m₂ V Any) (r : ∀ V, Ext W V → Wp (k ()) V Q) :
    Wp (if c then (do m₁; let u ← m₂; k u) else k ()) W Q := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact (h₁ hc).bind fun _ V e _ => (h₂ hc V e).bind fun _ U k _ => r U (e.trans k)
  · rw [ite_eq_right hc]
    exact r W (Ext.refl W)

theorem members_count (s : Side) (f : Fin 30 → Bool) :
    ones ((members s).map f) = (univ.filter fun i => f (member s i) = true).card := by
  unfold members
  rw [List.map_map, ones_card (List.nodup_finRange 5)]
  congr 1

def Tallied (G : Oriented 30) (s : Side) (x : Fin 30) (t : Tally) (W : World) : Prop :=
  Val W t.single (decide (contacts G s x = 1)) ∧
  Val W t.triple (decide (3 ≤ contacts G s x)) ∧
  Vals W t.excess [decide (3 ≤ contacts G s x), decide (4 ≤ contacts G s x),
    decide (5 ≤ contacts G s x)]

theorem Tallied.mono {s : Side} {x : Fin 30} {t : Tally} {W V : World} (h : Tallied G s x t W)
    (e : Ext W V) : Tallied G s x t V :=
  ⟨h.1.mono e, h.2.1.mono e, Vals.mono h.2.2 e⟩

theorem outer_ne_member {x : Fin 30} (hx : x ∈ outers) (s : Side) (i : Fin 5) :
    x ≠ member s i := outer_away (mem_outers.mp hx) s i

theorem wp_tally (hl : Labelled G M) {N : Names} {W : World} (h : Named G N W) (s : Side)
    {x : Fin 30} (hx : x ∈ outers) : Wp (tally N s x) W (Tallied G s x) := by
  have hx' := mem_outers.mp hx
  have touched := hl.touched s x hx'
  have v : Vals W ((members s).map fun j => N.adj x j) ((members s).map fun j => adj G x j) :=
    vals_map fun j hj => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
      exact (h x (outers_written hx) _ (member_written s i) (outer_ne_member hx s i)).2
  refine (wp_thresholds 5 v).bind fun p V e hp => ?_
  rw [members_count s (adj G x)] at hp
  change Vals V p (ramp (contacts G s x) 5) at hp
  have get : ∀ {j : Nat}, j ≤ 5 → Val V (threshold p 5 j) (decide (j ≤ contacts G s x)) :=
    fun hj => ramp_get hp hj
  refine (wp_one (by simpa [touched] using get (j := 1) (by omega))).bind fun _ V₁ e₁ _ => ?_
  refine Wp.optional (fun hc => wp_one ?_) fun V₂ e₂ => ?_
  · obtain ⟨rfl, h₂⟩ := hc
    have := hl.tail x h₂ (mem_outer.mp hx').2
    simpa [this] using (get (j := 2) (by omega)).mono e₁
  · have f := e₁.trans e₂
    refine Wp.pure ⟨?_, (get (by omega)).mono f, ?_⟩
    · have := ((get (j := 2) (by omega)).mono f).neg
      rwa [show (!decide (2 ≤ contacts G s x)) = decide (contacts G s x = 1) by
        rw [Bool.eq_iff_iff]; simp; omega] at this
    · exact .cons ((get (by omega)).mono f) (.cons ((get (by omega)).mono f)
        (.cons ((get (by omega)).mono f) .nil))

structure Tabled (G : Oriented 30) (s : Side) (T : List (Fin 30 × Tally)) (W : World) : Prop where
  keys : T.map Prod.fst = outers
  rows : ∀ p ∈ T, Tallied G s p.1 p.2 W

theorem Tabled.mono {s : Side} {T : List (Fin 30 × Tally)} {W V : World} (h : Tabled G s T W)
    (e : Ext W V) : Tabled G s T V := ⟨h.keys, fun p hp => (h.rows p hp).mono e⟩

theorem Tabled.outer {s : Side} {T : List (Fin 30 × Tally)} {W : World} (h : Tabled G s T W)
    {p : Fin 30 × Tally} (hp : p ∈ T) : p.1 ∈ outers := h.keys ▸ List.mem_map_of_mem hp

theorem Tabled.find {s : Side} {T : List (Fin 30 × Tally)} {W : World} (h : Tabled G s T W)
    {x : Fin 30} (hx : x ∈ outers) :
    ∃ p, T.find? (fun p => decide (p.1 = x)) = some p ∧ Tallied G s x p.2 W := by
  have := hx
  rw [← h.keys] at this
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp this
  cases hf : T.find? fun p => decide (p.1 = x) with
  | none =>
    have := List.find?_eq_none.mp hf p hp
    exact (this (by simpa using hpx)).elim
  | some q =>
    have h₁ : q.1 = x := by simpa using List.find?_some hf
    exact ⟨q, rfl, h₁ ▸ h.rows q (List.mem_of_find?_eq_some hf)⟩

theorem Tabled.count {s : Side} {T : List (Fin 30 × Tally)} {W : World} (h : Tabled G s T W)
    (f : Fin 30 → Bool) :
    ones (T.map fun p => f p.1) = (Ramsey112.outer.filter fun x => f x = true).card := by
  have : T.map (fun p => f p.1) = outers.map f := by
    rw [← h.keys, List.map_map]
    rfl
  rw [this, ones_card outers_nodup, outers_set]

theorem related_vals {α : Type} {W : World} {l : List α} {r : List Int} {g : α → Bool}
    (h : List.Forall₂ (fun a b => Val W b (g a)) l r) : Vals W r (l.map g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem toward_val {N : Names} {W : World} (h : Named G N W) (s : Side) (d : Sign) (i : Fin 5)
    {x : Fin 30} (hx : x ∈ outers) : Val W (toward N s d i x) (contact G s d i x) := by
  have a := outers_written hx
  have b := fun s => member_written s i
  have c := fun s => outer_ne_member hx s i
  cases s <;> cases d
  · exact (h _ a _ (b _) (c _)).1
  · exact (h _ (b _) _ a (c _).symm).1
  · exact (h _ (b _) _ a (c _).symm).1
  · exact (h _ a _ (b _) (c _)).1

noncomputable def roleBits (G : Oriented 30) (M : Matrix55) (s : Side) (i : Fin 5) (d : Sign) : List Bool :=
  [decide (filled G s d i = 0), decide (reached G s d i + 1 ≤ capacity M s d i),
    decide (reached G s d i + 2 ≤ capacity M s d i)]

theorem usedUp_filled (hl : Labelled G M) {s : Side} {i : Fin 5} (h : usedUp M s i = true) :
    filled G s .forward i = 0 := by
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hj
  exact hl.blocked s i j hj.1 hj.2

theorem filled_le_reached (s : Side) (d : Sign) (i : Fin 5) :
    filled G s d i ≤ reached G s d i := by
  rw [filled_eq]
  exact card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.2⟩

theorem filled_pos {s : Side} {d : Sign} {i : Fin 5} {x : Fin 30} (h : Role G s d i x) :
    filled G s d i ≠ 0 := by
  rw [filled_eq]
  exact card_ne_zero.mpr ⟨x, mem_filter.mpr ⟨h.1, h.2.1, h.2.2⟩⟩

theorem filled_role {s : Side} {d : Sign} {i : Fin 5} (h : filled G s d i ≠ 0) :
    ∃ x, Role G s d i x := by
  rw [filled_eq] at h
  obtain ⟨x, hx⟩ := card_ne_zero.mp h
  obtain ⟨h₁, h₂, h₃⟩ := mem_filter.mp hx
  exact ⟨x, h₁, h₂, h₃⟩

theorem wp_role (hl : Labelled G M) {N : Names} {W : World} (h : Named G N W) {s : Side}
    {T : List (Fin 30 × Tally)} (ht : Tabled G s T W) (i : Fin 5) (d : Sign) :
    Wp (role M N s T i d) W fun r V => Vals V r (roleBits G M s i d) := by
  have one := hl.oneRole s d i
  have above := hl.notAbove s d i
  have below := hl.notFarBelow s d i
  have under := filled_le_reached (G := G) s d i
  refine (wp_fresh W (decide (filled G s d i = 0))).bind fun missing V₁ e hmiss => ?_
  have h := h.mono e
  have ht := ht.mono e
  refine (wp_gather (fun (p : Fin 30 × Tally) (v : Int) V => Val V v
      (decide (contacts G s p.1 = 1) && contact G s d i p.1))
    (by intro a b V U e h; exact h.mono e) T ?_).bind fun row V₂ e hrow => ?_
  · rintro ⟨x, t⟩ hp V e
    have hx := ht.outer hp
    refine (wp_both ((ht.rows _ hp).1.mono e) (toward_val (h.mono e) s d i hx)).bind
      fun v V' e' hv => ?_
    refine Wp.optional (fun hc => wp_one ?_) fun V'' e'' => Wp.pure (hv.mono e'')
    obtain ⟨rfl, hne⟩ := hc
    have : (decide (contacts G .A x = 1) && contact G .A d i x) = false := false_of_not fun hb => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hne (hl.ownSlot d i x ⟨mem_outers.mp hx, hb.1, hb.2⟩)
    have hv := hv.neg
    rwa [show (decide (contacts G .A (x, t).1 = 1) && contact G .A d i (x, t).1) = false
      from this] at hv
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hrow := related_vals hrow
  have rowCount : ones (T.map fun p => decide (contacts G s p.1 = 1) && contact G s d i p.1) =
      filled G s d i := by
    rw [ht.count fun x => decide (contacts G s x = 1) && contact G s d i x, filled_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine Wp.optional (fun hc => wp_one ?_) fun V₃ e => ?_
  · obtain ⟨rfl, hu⟩ := hc
    simpa [usedUp_filled hl hu] using hmiss
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hrow := Vals.mono hrow e
  obtain ⟨q, hq, tq⟩ := ht.find (mem_outers.mpr (slot_outer d i))
  refine Wp.optional₂ (fun hc => ?_) (fun hc V e => ?_) fun V₄ e => ?_
  · subst hc
    rw [hq]
    refine wp_two hmiss.neg tq.1.neg ?_
    by_cases hz : filled G .A d i = 0
    · have : contacts G .A (slot d i) ≠ 1 := fun hp => filled_pos (hl.slotRole d i hp) hz
      simp [this]
    · simp [hz]
  · subst hc
    rw [hq]
    refine wp_two (hmiss.mono e) (tq.1.mono e) ?_
    by_cases hz : filled G .A d i = 0
    · simp [hz]
    · obtain ⟨x, hx⟩ := filled_role hz
      have := hl.ownSlot d i x hx
      subst this
      have : contacts G .A (slot d i) = 1 := hx.2.1
      simp [this]
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hrow := Vals.mono hrow e
  have missOne : ones [decide (filled G s d i = 0)] = 1 - filled G s d i := by
    by_cases hz : filled G s d i = 0
    · simp [hz, ones]
    · simp [hz, ones]
      omega
  have total : ones (T.map (fun p => decide (contacts G s p.1 = 1) && contact G s d i p.1) ++
      [decide (filled G s d i = 0)]) = 1 := by
    rw [ones_append, rowCount, missOne]
    omega
  refine (wp_between (hrow.append (.cons hmiss .nil)) (by rw [total]; rfl)
    (by rw [total]; rfl)).bind fun _ V₅ e _ => ?_
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  refine (wp_fresh V₅ (decide (reached G s d i + 1 ≤ capacity M s d i))).bind
    fun first V₆ e₁ hfirst => ?_
  refine (wp_fresh V₆ (decide (reached G s d i + 2 ≤ capacity M s d i))).bind
    fun second V₇ e₂ hsecond => ?_
  have e := e₁.trans e₂
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hfirst := hfirst.mono e₂
  refine (wp_two hsecond.neg hfirst (by
    by_cases h₁ : reached G s d i + 2 ≤ capacity M s d i
    · simp [show reached G s d i + 1 ≤ capacity M s d i by omega]
    · simp [h₁])).bind fun _ V₈ e _ => ?_
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hfirst := hfirst.mono e
  have hsecond := hsecond.mono e
  have inc : Vals V₈ (T.map fun p => toward N s d i p.1) (T.map fun p => contact G s d i p.1) :=
    vals_map fun p hp => toward_val h s d i (ht.outer hp)
  have full : ones (T.map (fun p => contact G s d i p.1) ++
      [decide (reached G s d i + 1 ≤ capacity M s d i),
        decide (reached G s d i + 2 ≤ capacity M s d i)]) = capacity M s d i := by
    rw [ones_append, ht.count fun x => contact G s d i x]
    change reached G s d i + _ = _
    by_cases h₁ : reached G s d i + 1 ≤ capacity M s d i <;>
      by_cases h₂ : reached G s d i + 2 ≤ capacity M s d i <;> simp [h₁, h₂, ones] <;> omega
  refine (wp_between (inc.append (.cons hfirst (.cons hsecond .nil))) (by rw [full])
    (by rw [full])).bind fun _ V₉ e _ => ?_
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hfirst := hfirst.mono e
  have hsecond := hsecond.mono e
  refine Wp.optional (fun hc => wp_one ?_) fun V e => ?_
  · simpa [show filled G s d i = 0 by omega] using hmiss
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hfirst := hfirst.mono e
  have hsecond := hsecond.mono e
  refine Wp.optional (fun hc => wp_two hfirst.neg hmiss ?_) fun V e => ?_
  · by_cases hz : reached G s d i = 0
    · simp [show filled G s d i = 0 by omega]
    · simp [show ¬ reached G s d i + 1 ≤ capacity M s d i by omega]
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hfirst := hfirst.mono e
  have hsecond := hsecond.mono e
  refine Wp.optional (fun hc => wp_two hsecond.neg hmiss ?_) fun V e => ?_
  · by_cases hz : reached G s d i = 0
    · simp [show filled G s d i = 0 by omega]
    · simp [show ¬ reached G s d i + 2 ≤ capacity M s d i by omega]
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  have hfirst := hfirst.mono e
  have hsecond := hsecond.mono e
  refine (wp_each _ fun j hj V e => ?_).bind fun _ V e _ =>
    Wp.pure (.cons (hmiss.mono e) (.cons (hfirst.mono e) (.cons (hsecond.mono e) .nil)))
  have hij : i ≠ j := by simpa using (List.mem_filter.mp hj).2
  have h := h.mono e
  have ht := ht.mono e
  have hmiss := hmiss.mono e
  refine (wp_gather (fun (p : Fin 30 × Tally) (v : Int) V => Val V v
      ((contact G s d i p.1 && adj G p.1 (member s j)) && !decide (3 ≤ contacts G s p.1)))
    (by intro a b V U e h; exact h.mono e) T ?_).bind fun sub V' e hsub => ?_
  · rintro ⟨x, t⟩ hp V e
    have hx := ht.outer hp
    refine (wp_both (toward_val (h.mono e) s d i hx) ((h.mono e) x (outers_written hx) _
      (member_written s j) (outer_ne_member hx s j)).2).bind fun u V' e' hu => ?_
    exact wp_both hu ((ht.rows _ hp).2.1.mono (e.trans e')).neg
  have hsub := related_vals hsub
  have subCount : ones (T.map (fun p => (contact G s d i p.1 && adj G p.1 (member s j)) &&
      !decide (3 ≤ contacts G s p.1)) ++ [!decide (filled G s d i = 0)]) =
        shared G s d i j + filled G s d i := by
    rw [ones_append, ht.count fun x => (contact G s d i x && adj G x (member s j)) &&
      !decide (3 ≤ contacts G s x)]
    congr 1
    · unfold shared
      congr 1
      ext x
      simp only [mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        and_assoc]
      constructor
      · exact fun h => ⟨h.1, h.2.1, h.2.2.1, by omega⟩
      · exact fun h => ⟨h.1, h.2.1, h.2.2.1, by omega⟩
    · by_cases hz : filled G s d i = 0
      · simp [hz, ones]
      · simp [hz, ones]
        omega
  have := hl.pair s d i j hij
  exact wp_between (hsub.append (.cons (hmiss.mono e).neg .nil)) (by omega)
    (by rw [subCount]; exact_mod_cast this)

theorem ones_flatMap {α : Type} (l : List α) (f : α → List Bool) :
    ones (l.flatMap f) = (l.map fun a => ones (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a r ih => rw [List.flatMap_cons, ones_append, ih, List.map_cons, List.sum_cons]

theorem vals_flatMap {α : Type} {W : World} {l : List α} {f : α → List Int} {g : α → List Bool}
    (h : ∀ a ∈ l, Vals W (f a) (g a)) : Vals W (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons a r ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem related_flatten {α : Type} {W : World} {l : List α} {r : List (List Int)}
    {g : α → List Bool} (h : List.Forall₂ (fun a b => Vals W b (g a)) l r) :
    Vals W r.flatten (l.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.flatten_cons, List.flatMap_cons]
    exact Vals.append h ih

theorem excess_ones {c : Nat} (h : c ≤ 5) :
    ones [decide (3 ≤ c), decide (4 ≤ c), decide (5 ≤ c)] = c - 2 := by
  interval_cases c <;> rfl

theorem outer_sum (f : Fin 30 → Nat) : (outers.map f).sum = ∑ x ∈ outer, f x := by
  rw [← outers_set, List.sum_toFinset f outers_nodup]

theorem contacts_le (s : Side) (x : Fin 30) : contacts G s x ≤ 5 := by
  exact card_le_univ (univ.filter fun i => adj G x (member s i) = true)

theorem roleBits_ones (hl : Labelled G M) (s : Side) (i : Fin 5) (d : Sign) :
    ones (roleBits G M s i d) =
      (1 - filled G s d i) + (capacity M s d i - reached G s d i) := by
  have one := hl.oneRole s d i
  have above := hl.notAbove s d i
  have below := hl.notFarBelow s d i
  unfold roleBits
  by_cases h₁ : filled G s d i = 0 <;>
    by_cases h₂ : reached G s d i + 1 ≤ capacity M s d i <;>
      by_cases h₃ : reached G s d i + 2 ≤ capacity M s d i <;> simp [h₁, h₂, h₃, ones] <;> omega

theorem tabled {s : Side} {W : World} {T : List (Fin 30 × Tally)} : ∀ {l : List (Fin 30)},
    List.Forall₂ (fun x p => p.1 = x ∧ Tallied G s x p.2 W) l T →
      T.map Prod.fst = l ∧ ∀ p ∈ T, Tallied G s p.1 p.2 W := by
  intro l h
  induction h with
  | nil => simp
  | cons h _ ih =>
    refine ⟨by rw [List.map_cons, h.1, ih.1], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1 ▸ h.2
    · exact ih.2 p hp

theorem related_double {α : Type} {W : World} {l : List α} {r : List (List (List Int))}
    {g : α → List Bool} (h : List.Forall₂ (fun a b => Vals W b.flatten (g a)) l r) :
    Vals W r.flatten.flatten (l.flatMap g) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.flatten_cons, List.flatten_append, List.flatMap_cons]
    exact Vals.append h ih

theorem wp_side (hl : Labelled G M) {N : Names} {W : World} (h : Named G N W) (s : Side) :
    Wp (side M N s) W (Tabled G s) := by
  refine (wp_gather (fun (x : Fin 30) (p : Fin 30 × Tally) V => p.1 = x ∧ Tallied G s x p.2 V)
    (by intro a b V U e h; exact ⟨h.1, h.2.mono e⟩) outers fun x hx V e =>
      (wp_tally hl (h.mono e) s hx).bind fun t V' _ ht => Wp.pure ⟨rfl, ht⟩).bind
    fun T V e hT => ?_
  have h := h.mono e
  have ht : Tabled G s T V := ⟨(tabled hT).1, (tabled hT).2⟩
  refine (wp_gather (fun i r V => Vals V r.flatten (signs.flatMap (roleBits G M s i)))
    (fun _ _ _ _ e h => Vals.mono h e) (List.finRange 5) fun i _ V' e' =>
      (wp_gather (fun d r V => Vals V r (roleBits G M s i d)) (fun _ _ _ _ e h => Vals.mono h e)
        signs fun d _ V'' e'' => wp_role hl (h.mono (e'.trans e'')) (ht.mono (e'.trans e'')) i d
      ).weaken fun r V'' _ hr => related_flatten hr).bind fun parts V₁ e₁ hparts => ?_
  have ht := ht.mono e₁
  have flat : Vals V₁ parts.flatten.flatten
      ((List.finRange 5).flatMap fun i => signs.flatMap (roleBits G M s i)) :=
    related_double hparts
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
  exact Wp.pure (ht.mono e₂)

end Ramsey112
