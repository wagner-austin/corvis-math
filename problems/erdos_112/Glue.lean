import problems.erdos_112.GlueStatement
import problems.erdos_112.Counting
import problems.erdos_112.Clauses

namespace Ramsey112

open Finset

namespace Glue

open Ramsey112.High Ramsey112.Count

section Counts

variable {n : Nat} {G : Oriented n}

theorem mem_pairs {p : Fin n × Fin n} : p ∈ pairsOf n ↔ p.2 < p.1 := by
  obtain ⟨x, y⟩ := p
  simp [pairsOf]

theorem pairs_nodup : (pairsOf n).Nodup :=
  ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

theorem mem_triples {p : Fin n × Fin n × Fin n} : p ∈ triplesOf n ↔ p.2.1 < p.1 ∧ p.2.2 < p.2.1 := by
  obtain ⟨x, y, z⟩ := p
  simp [triplesOf]

theorem triples_nodup : (triplesOf n).Nodup :=
  ((List.nodup_finRange n).product ((List.nodup_finRange n).product (List.nodup_finRange n))).filter _

theorem ones_pairs : ones ((pairsOf n).map fun p => adj G p.1 p.2) = arcCount G := by
  have h : ones ((pairsOf n).map fun p => adj G p.1 p.2) =
      ∑ x, ∑ y, if y < x then a G x y else 0 := by
    have set : ((pairsOf n).toFinset.filter fun p => adj G p.1 p.2 = true) =
        univ.filter fun p : Fin n × Fin n => p.2 < p.1 ∧ adj G p.1 p.2 = true := by
      ext p; simp [mem_pairs]
    rw [ones_card pairs_nodup, set, card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      by_cases h : y < x <;> simp [h, a]
  have s : ∑ x, ∑ y, (if y < x then a G x y else 0) = ∑ x, ∑ y, if x < y then a G x y else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_comm]
  have e := ends G
  have t : ∑ x, ∑ y, a G x y =
      ∑ x, ∑ y, (if y < x then a G x y else 0) + ∑ x, ∑ y, if x < y then a G x y else 0 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with h | h | h
    · simp [h, h.not_gt]
    · subst h; simp [a_self]
    · simp [h, h.not_gt]
  omega

theorem ones_triples (ht : NoTransitive G) : 3 * ones ((triplesOf n).map fun p =>
    (adj G p.1 p.2.1 && adj G p.1 p.2.2) && adj G p.2.1 p.2.2) ≤ turns G := by
  let g : Fin n → Fin n → Fin n → Nat := fun x y z => if y < x ∧ z < y then tri G x y z else 0
  have h : ones ((triplesOf n).map fun p =>
      (adj G p.1 p.2.1 && adj G p.1 p.2.2) && adj G p.2.1 p.2.2) = ∑ x, ∑ y, ∑ z, g x y z := by
    have set : ((triplesOf n).toFinset.filter fun p =>
        ((adj G p.1 p.2.1 && adj G p.1 p.2.2) && adj G p.2.1 p.2.2) = true) =
        univ.filter fun p : Fin n × Fin n × Fin n => (p.2.1 < p.1 ∧ p.2.2 < p.2.1) ∧
          ((adj G p.1 p.2.1 && adj G p.1 p.2.2) && adj G p.2.1 p.2.2) = true := by
      ext p; simp only [mem_filter, List.mem_toFinset, mem_triples, mem_univ, true_and]
    rw [ones_card triples_nodup, set, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [g]
    by_cases h : y < x ∧ z < y
    · simp only [h, and_self, true_and, ite_true]
      unfold tri a
      cases adj G x y <;> cases adj G x z <;> cases adj G y z <;> rfl
    · simp only [h, false_and, ite_false]
  have c₁ : ∑ x, ∑ y, ∑ z, g x z y = ∑ x, ∑ y, ∑ z, g x y z := sum_congr rfl fun x _ => sum_comm
  have c₂ : ∑ x, ∑ y, ∑ z, g y x z = ∑ x, ∑ y, ∑ z, g x y z := sum_comm
  have c₃ : ∑ x, ∑ y, ∑ z, g y z x = ∑ x, ∑ y, ∑ z, g x y z := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have c₄ : ∑ x, ∑ y, ∑ z, g z x y = ∑ x, ∑ y, ∑ z, g x y z := by
    have : ∀ x, ∑ y, ∑ z, g z x y = ∑ z, ∑ y, g z x y := fun x => sum_comm
    simp only [this]
    exact sum_comm
  have c₅ : ∑ x, ∑ y, ∑ z, g z y x = ∑ x, ∑ y, ∑ z, g x y z := by
    have : ∀ x, ∑ y, ∑ z, g z y x = ∑ z, ∑ y, g z y x := fun x => sum_comm
    simp only [this]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_comm
  have le : ∑ x, ∑ y, ∑ z, (g x y z + g x z y + g y x z + g y z x + g z x y + g z y x) ≤
      ∑ x, ∑ y, ∑ z, tri G x y z := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
    have e₁ : tri G x z y = tri G x y z := by unfold tri; rw [a_comm z y]; ring
    have e₂ : tri G y x z = tri G x y z := by unfold tri; rw [a_comm y x]; ring
    have e₃ : tri G y z x = tri G x y z := by unfold tri; rw [a_comm z x, a_comm y x]; ring
    have e₄ : tri G z x y = tri G x y z := by unfold tri; rw [a_comm z x, a_comm z y]; ring
    have e₅ : tri G z y x = tri G x y z := by unfold tri; rw [a_comm z y, a_comm y x, a_comm z x]; ring
    simp only [g, e₁, e₂, e₃, e₄, e₅, Fin.lt_def]
    split_ifs <;> omega
  simp only [sum_add_distrib] at le
  rw [c₁, c₂, c₃, c₄, c₅, sum_turns ht] at le
  omega

theorem ones_degree (x : Fin n) : ones ((List.finRange n).map (adj G x)) = degree G x := by
  rw [ones_card (List.nodup_finRange n), degree_sum, card_filter]
  refine sum_congr ?_ fun y _ => rfl
  ext y; simp

theorem few_set {k : Nat} (h : Few G k) {t : Finset (Fin n)} (ht : Apart' G t) : t.card ≤ k := by
  have := h t.toList t.nodup_toList fun x hx y hy ne =>
    (adj_false.mp (ht x (mem_toList.mp hx) y (mem_toList.mp hy) ne)).1
  rwa [length_toList] at this

theorem degree_le {k : Nat} (ht : NoTransitive G) (h : Few G k) (x : Fin n) : degree G x ≤ 2 * k := by
  have o := few_set h (out_apart ht x)
  have i := few_set h (into_apart ht x)
  rw [degree_eq]
  change (out G x).card + (into G x).card ≤ _
  omega

end Counts

section Names

variable {n : Nat} {G : Oriented n}

theorem wp_square {f : Fin n → Fin n → Emit Int} {g : Fin n → Fin n → Bool} {W : World}
    (h : ∀ x y V, Ext W V → Wp (f x y) V fun z U => Val U z (g x y)) :
    Wp (square f) W fun t V => ∀ x y, Val V (entry t x y) (g x y) := by
  refine (wp_gather (fun k z V => Val V z (g (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
    (fun _ _ _ _ e h => h.mono e) _ fun k _ V e => h _ _ V e).bind fun r V _ hr => Wp.pure ?_
  intro x y
  have spot : ∀ (m : Nat) (k : Fin m), (List.finRange m)[k.val]? = some k := fun m k => by
    rw [List.getElem?_eq_getElem (by simp)]; simp
  obtain ⟨b, hb, hv⟩ := related_get hr (spot _ (finProdFinEquiv (x, y)))
  rw [Equiv.symm_apply_apply] at hv
  have : entry r.toArray x y = b := by
    unfold entry
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hb]
    rfl
  rwa [this]

def Arcs (G : Oriented n) (arc adj : Fin n → Fin n → Int) (W : World) : Prop :=
  ∀ x y, Val W (arc x y) (G.arc x y) ∧ Val W (adj x y) (Ramsey112.adj G x y)

theorem Arcs.mono {arc adj : Fin n → Fin n → Int} {W V : World} (h : Arcs G arc adj W)
    (e : Ext W V) : Arcs G arc adj V := fun x y => ⟨(h x y).1.mono e, (h x y).2.mono e⟩

theorem wp_literal {W : World} (o : Option Bool) (b : Bool) (h : ∀ c, o = some c → b = c) :
    Wp (literal o) W fun z V => Val V z b := by
  refine Wp.withBase fun base => ?_
  rcases o with _ | c
  · exact wp_fresh W b
  · rw [h c rfl]
    cases c
    · exact Wp.pure base.no
    · exact Wp.pure base.yes

theorem inner_lits {f : Fin n → Fin n → Int} {W : World} (hf : ∀ a b, Lit W.last (f a b)) :
    ∀ (t : List (Fin n)), ∀ y ∈ inner f t, Lit W.last y
  | [], y, hy => by simp [inner] at hy
  | a :: r, y, hy => by
    rw [inner, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact hf a b
    · exact inner_lits hf r y hy

theorem inner_pair {f : Fin n → Fin n → Int} {a b : Fin n} (hab : a ≠ b) :
    ∀ {t : List (Fin n)}, a ∈ t → b ∈ t → f a b ∈ inner f t ∨ f b a ∈ inner f t
  | c :: r, ha, hb => by
    rw [inner]
    simp only [List.mem_append]
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact (hab (ea.trans eb.symm)).elim
    · rw [ea]; exact .inl (.inl (List.mem_map_of_mem hb))
    · rw [eb]; exact .inr (.inl (List.mem_map_of_mem ha))
    · rcases inner_pair hab ha hb with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

theorem zip_vals {α : Type} {W : World} {f g : α → Bool} : ∀ {ks : List α} {l r : List Int},
    Vals W l (ks.map f) → Vals W r (ks.map g) →
      List.Forall₂ (fun p b => Val W p.1 b.1 ∧ Val W p.2 b.2) (l.zip r) (ks.map fun k => (f k, g k))
  | [], _, _, h, k => by cases h; exact .nil
  | _ :: _, _, _, h, k => by
    cases h with
    | cons h₁ h₂ => cases k with | cons k₁ k₂ => exact .cons ⟨h₁, k₁⟩ (zip_vals h₂ k₂)

theorem wp_notLess {W : World} {p q : List Int} {bits : List (Bool × Bool)}
    (h : List.Forall₂ (fun p b => Val W p.1 b.1 ∧ Val W p.2 b.2) (p.zip q) bits)
    (order : Falling bits) : Wp (notLess p q) W Any := by
  refine Wp.withBase fun base => ?_
  let P : List (Int × Int) → Int → World → Prop := fun suffix pre V =>
    ∃ bits : List (Bool × Bool),
      List.Forall₂ (fun p b => Val V p.1 b.1 ∧ Val V p.2 b.2) suffix bits ∧
      ∃ b, Val V pre b ∧ (b = true → Falling bits)
  refine (wp_along P _ (b := 1) ⟨bits, h, true, base.yes, fun _ => order⟩ ?_).bind
    fun _ _ _ _ => Wp.pure trivial
  rintro ⟨p, q⟩ r pre V _ ⟨bits, hbits, b, hpre, hf⟩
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

theorem wp_exclude {arc adj : Fin n → Fin n → Int} {W : World} (h : Arcs G arc adj W) (g : List Nat)
    (differ : ∃ x y, x ≠ y ∧ G.arc x y ≠ look g x.val y.val) :
    Wp (clause (exclude arc adj g)) W Any := by
  refine Wp.withBase fun base => ?_
  let bit : Fin n × Fin n → Bool := fun p =>
    if look g p.1 p.2 && look g p.2 p.1 then true else if look g p.1 p.2 then !G.arc p.1 p.2
    else if look g p.2 p.1 then !G.arc p.2 p.1 else Ramsey112.adj G p.1 p.2
  have vals : ∀ p, Val W (if look g p.1 p.2 && look g p.2 p.1 then 1
      else if look g p.1 p.2 then -arc p.1 p.2
      else if look g p.2 p.1 then -arc p.2 p.1 else adj p.1 p.2) (bit p) := by
    intro p
    simp only [bit]
    split_ifs
    · exact base.yes
    · exact (h p.1 p.2).1.neg
    · exact (h p.2 p.1).1.neg
    · exact (h p.1 p.2).2
  have found : ∃ p ∈ pairsOf n, bit p = true := by
    obtain ⟨x, y, ne, d⟩ := differ
    have asym := G.asymmetric x y
    rcases lt_or_gt_of_ne ne with lt | lt
    · refine ⟨(y, x), mem_pairs.mpr lt, ?_⟩
      simp only [bit, Ramsey112.adj]
      cases h₁ : G.arc x y <;> cases h₂ : G.arc y x <;> cases h₃ : look g x y <;>
        cases h₄ : look g y x <;> simp_all
    · refine ⟨(x, y), mem_pairs.mpr lt, ?_⟩
      simp only [bit, Ramsey112.adj]
      cases h₁ : G.arc x y <;> cases h₂ : G.arc y x <;> cases h₃ : look g x y <;>
        cases h₄ : look g y x <;> simp_all
  obtain ⟨p, hp, hb⟩ := found
  refine wp_clause (fun z hz => ?_) ⟨_, List.mem_map_of_mem hp, hb ▸ vals p⟩
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  exact (vals q).1

def capped {n : Nat} (adj : Fin n → Fin n → Int) (T : Nat) : Emit Unit := do
  let tri ← gather (triplesOf n) fun p => do
    let u ← both (adj p.1 p.2.1) (adj p.1 p.2.2)
    both u (adj p.2.1 p.2.2)
  between tri 0 T

theorem wp_cap {arc adj : Fin n → Fin n → Int} {W : World} (N : Arcs G arc adj W)
    (ht : NoTransitive G) {T : Nat} (h : turns G ≤ 3 * T) : Wp (capped adj T) W Any := by
  let bit : Fin n × Fin n × Fin n → Bool := fun p =>
    (Ramsey112.adj G p.1 p.2.1 && Ramsey112.adj G p.1 p.2.2) && Ramsey112.adj G p.2.1 p.2.2
  unfold capped
  refine (wp_gather (fun p z V => Val V z (bit p)) (fun _ _ _ _ e h => h.mono e) _
    fun p _ V e => ?_).bind fun t V _ hv => ?_
  · have N := N.mono e
    refine (wp_both (N p.1 p.2.1).2 (N p.1 p.2.2).2).bind fun u U k hu => ?_
    exact wp_both hu ((N p.2.1 p.2.2).2.mono k)
  · refine wp_between (b := (triplesOf n).map bit) ?_ (by omega) ?_
    · rw [Vals, List.forall₂_map_right_iff]
      exact hv.flip.imp fun _ _ h => h
    · have h₁ := ones_triples ht
      exact_mod_cast (show ones ((triplesOf n).map bit) ≤ T by
        change 3 * ones ((triplesOf n).map bit) ≤ _ at h₁; omega)

end Names

theorem fits_statement : FitsStatement := by
  intro J G F
  have key : ∀ W, Wp (emit J) W Any := by
    intro W
    unfold emit
    refine (wp_square (g := fun x y => G.arc x y) fun x y V _ =>
      wp_literal _ _ fun c hc => F.known x y c hc).bind fun A V₁ e₁ hA => ?_
    refine (wp_square (g := fun x y => decide (y < x) && adj G x y) fun x y V e => ?_).bind
      fun D V₂ e₂ hD => ?_
    · by_cases lt : y < x
      · simp only [lt, ite_true, decide_true, Bool.true_and]
        refine (wp_two ((hA x y).mono e).neg ((hA y x).mono e).neg ?_).bind fun _ U k _ => ?_
        · have := G.asymmetric x y
          cases h₁ : G.arc x y <;> cases h₂ : G.arc y x <;> simp_all
        · exact wp_either ((hA x y).mono (e.trans k)) ((hA y x).mono (e.trans k))
      · simp only [lt, ite_false, decide_false, Bool.false_and]
        exact Wp.withBase fun base => Wp.pure base.no
    refine Wp.withBase fun base => ?_
    have N : Arcs G (entry A) (joined D) V₂ := by
      intro x y
      refine ⟨(hA x y).mono e₂, ?_⟩
      unfold joined
      split_ifs with h₁ h₂
      · have := hD x y; rwa [decide_eq_true h₁, Bool.true_and] at this
      · have := hD y x; rwa [decide_eq_true h₂, Bool.true_and, adj_comm] at this
      · have e : x = y := le_antisymm (not_lt.mp h₁) (not_lt.mp h₂)
        rw [e, adj_self]; exact base.no
    refine (wp_each _ fun x _ V e => wp_each _ fun y _ U e' => wp_each _ fun z _ X e'' => ?_).bind
      fun _ V₃ e₃ _ => ?_
    · have N := N.mono (e.trans (e'.trans e''))
      refine wp_three (N x y).1.neg (N y z).1.neg (N x z).1.neg ?_
      have := F.plain x y z
      cases h₁ : G.arc x y <;> cases h₂ : G.arc y z <;> simp_all
    have N := N.mono e₃
    refine (wp_each _ fun t ht V e => ?_).bind fun _ V₄ e₄ _ => ?_
    · have N := N.mono e
      obtain ⟨len, sub⟩ := choices_spec _ _ t ht
      have nd : t.Nodup := sub.nodup (List.nodup_finRange _)
      refine wp_clause (inner_lits (fun a b => (N a b).2.1) t) ?_
      by_contra no
      have ind : Independent G t := by
        intro x hx y hy ne
        by_contra q
        have q : adj G x y = true := by rw [adj]; simp [show G.arc x y = true by simpa using q]
        rcases inner_pair (f := joined D) ne hx hy with m | m
        · exact no ⟨_, m, q ▸ (N x y).2⟩
        · exact no ⟨_, m, by have := (N y x).2; rwa [adj_comm, q] at this⟩
      have := F.few t nd ind
      omega
    have N := N.mono e₄
    refine (wp_each _ fun x _ V e => ?_).bind fun _ V₅ e₅ _ => ?_
    · refine wp_between (vals_map fun y _ => ((N.mono e) x y).2) ?_ ?_
      · rw [ones_degree]; exact_mod_cast F.low x
      · rw [ones_degree]; exact_mod_cast degree_le F.plain F.few x
    have N := N.mono e₅
    refine (wp_between (vals_map (g := fun p => adj G p.1 p.2) fun p _ => (N p.1 p.2).2) ?_ ?_).bind
      fun _ V₆ e₆ _ => ?_
    · rw [ones_pairs]; exact_mod_cast F.least
    · rw [ones_pairs]; exact_mod_cast F.most
    have N := N.mono e₆
    have rest : ∀ V, Ext V₆ V → Wp (do
        each ((pairsOf (size J)).filter fun p => next J p.2 p.1) fun p =>
          notLess ((restOf J).map (joined D p.2)) ((restOf J).map (joined D p.1))
        each J.without fun g => clause (exclude (n := size J) (entry A) (joined D) g)) V Any := by
      intro V e
      have N := N.mono e
      refine (wp_each _ fun p hp V' e' => ?_).bind fun _ V₇ e₇ _ => ?_
      · have N := N.mono e'
        have nx := (List.mem_filter.mp hp).2
        exact wp_notLess (zip_vals (vals_map fun z _ => (N p.2 z).2) (vals_map fun z _ => (N p.1 z).2))
          (falling_value _ _ _ (F.order p.2 p.1 nx))
      · have N := N.mono e₇
        exact wp_each _ fun g hg V' e' => wp_exclude (N.mono e') g (F.other g hg)
    cases hc : J.cap with
    | none => exact (Wp.pure (b := ()) (Q := Any) trivial).bind fun _ V e _ => rest V e
    | some T =>
      exact Wp.bind (P := Any) (wp_cap N F.plain (F.cap T hc)) fun _ V e _ => rest V e
  obtain ⟨v, h, _⟩ := extract (emit J) key
  exact ⟨v, h⟩

#print axioms fits_statement

end Glue

end Ramsey112
