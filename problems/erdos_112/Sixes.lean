import problems.erdos_112.Tallies

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

theorem choices_spec {α : Type} : ∀ (k : Nat) (l : List α), ∀ t ∈ choices k l,
    t.length = k ∧ t.Sublist l
  | 0, l, t, h => by
    have : t = [] := by simpa [choices] using h
    subst this
    exact ⟨rfl, List.nil_sublist l⟩
  | k + 1, [], t, h => by simp [choices] at h
  | k + 1, a :: r, t, h => by
    rw [choices, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨h₁, h₂⟩ := choices_spec k r s hs
      exact ⟨by rw [List.length_cons, h₁], h₂.cons_cons a⟩
    · obtain ⟨h₁, h₂⟩ := choices_spec (k + 1) r t h
      exact ⟨h₁, h₂.cons a⟩

theorem later_lits {f : Fin 30 → Fin 30 → Int} {g : Fin 30 → List Int} {W : World} :
    ∀ {t : List (Fin 30)}, t.Nodup → (∀ a ∈ t, ∀ y ∈ g a, Lit W.last y) →
      (∀ a ∈ t, ∀ b ∈ t, a ≠ b → Lit W.last (f a b)) → ∀ y ∈ laterPairs f g t, Lit W.last y
  | [], _, _, _, y, hy => by simp [laterPairs] at hy
  | a :: r, hn, hg, hf, y, hy => by
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hn
    rw [laterPairs, List.mem_append, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hg a List.mem_cons_self y hy
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      exact hf a List.mem_cons_self b (List.mem_cons_of_mem _ hb) fun e => ha (e ▸ hb)
    · exact later_lits hr (fun b hb => hg b (List.mem_cons_of_mem _ hb))
        (fun b hb c hc => hf b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)) y hy

theorem later_unit {f : Fin 30 → Fin 30 → Int} {g : Fin 30 → List Int} {a : Fin 30} {y : Int}
    (hy : y ∈ g a) : ∀ {t : List (Fin 30)}, a ∈ t → y ∈ laterPairs f g t
  | b :: r, h => by
    rw [laterPairs, List.mem_append, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl (.inl hy)
    · exact .inr (later_unit hy h)

theorem later_pair {f : Fin 30 → Fin 30 → Int} {g : Fin 30 → List Int} {a b : Fin 30}
    (hab : a ≠ b) : ∀ {t : List (Fin 30)}, a ∈ t → b ∈ t →
      f a b ∈ laterPairs f g t ∨ f b a ∈ laterPairs f g t
  | c :: r, ha, hb => by
    rw [laterPairs]
    simp only [List.mem_append]
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact (hab (ea.trans eb.symm)).elim
    · rw [ea]
      exact .inl (.inl (.inr (List.mem_map_of_mem hb)))
    · rw [eb]
      exact .inr (.inl (.inr (List.mem_map_of_mem ha)))
    · rcases later_pair hab ha hb with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

theorem wp_hit {N : Names} {W : World} (h : Named G N W) {x : Fin 30} (hx : x ∈ outers)
    {s : List (Fin 30)} (hs : ∀ j ∈ s, j ∈ nears) :
    Wp (along s (-1) fun h j => either h (N.adj x j)) W fun v V =>
      Val V v (s.any fun j => adj G x j) := by
  let P : List (Fin 30) → Int → World → Prop := fun r v V => (∀ j ∈ r, j ∈ nears) ∧
    ∃ b, Val V v b ∧ (b || r.any fun j => adj G x j) = s.any fun j => adj G x j
  refine Wp.withBase fun base => ?_
  refine (wp_along P s ⟨hs, false, base.no, by simp⟩ ?_).weaken fun v V _ hv => ?_
  · rintro j r v V e ⟨hr, b, hb, hs⟩
    have hj : j.val < 10 := by simpa [nears] using hr j List.mem_cons_self
    have hx' := mem_outer.mp (mem_outers.mp hx)
    refine (wp_either hb ((h.mono e) x (outers_written hx) j (mem_written.mpr (by omega))
      fun e => by omega).2).weaken fun u V' _ hu => ?_
    exact ⟨fun i hi => hr i (List.mem_cons_of_mem _ hi), _, hu, by
      rw [← hs, List.any_cons, Bool.or_assoc]⟩
  · obtain ⟨_, b, hb, e⟩ := hv
    rw [List.any_nil, Bool.or_false] at e
    exact e ▸ hb

theorem related_find {P : Fin 30 → Int → Prop} {l : List (Fin 30)} {r : List Int}
    (h : List.Forall₂ P l r) {x : Fin 30} (hx : x ∈ l) :
    ∃ v, (l.zip r).find? (fun p => decide (p.1 = x)) = some (x, v) ∧ P x v := by
  induction h with
  | nil => simp at hx
  | @cons a b l r hab _ ih =>
    by_cases e : a = x
    · subst e
      exact ⟨b, by simp, hab⟩
    · obtain ⟨v, hv, hp⟩ := ih ((List.mem_cons.mp hx).resolve_left fun h => e h.symm)
      exact ⟨v, by rw [List.zip_cons_cons, List.find?_cons_of_neg (by simpa using e), hv], hp⟩

theorem wp_sixes (ht : NoTransitive G) (hr : Rooted M G) (hm : Removed G) {N : Names} {W : World}
    (h : Named G N W) : Wp (sixes M N) W Any := by
  refine wp_each _ fun k hk V e => wp_each _ fun s hs V₁ e₁ => ?_
  have h := h.mono (e.trans e₁)
  obtain ⟨hs, hap⟩ := List.mem_filter.mp hs
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hs
  simp only [decide_eq_true_eq] at hap
  obtain ⟨hap, hlen⟩ := hap
  have snear : ∀ j ∈ chosen m, j ∈ nears := fun j hj => (List.mem_filter.mp hj).1
  have small : ∀ {j}, j ∈ nears → j.val < 10 := fun hj => by simpa [nears] using hj
  have snodup : (chosen m).Nodup := ((List.nodup_finRange 30).filter _).filter _
  have sapart : ∀ x ∈ chosen m, ∀ y ∈ chosen m, adj G x y = false := fun x hx y hy => by
    rw [near_adj ht hr (small (snear x hx)) (small (snear y hy))]
    have := List.all_eq_true.mp (List.all_eq_true.mp hap x hx) y hy
    simpa using this
  have scard : (chosen m).toFinset.card = k := by rw [List.toFinset_card_of_nodup snodup, hlen]
  refine (wp_gather (fun x v V => Val V v ((chosen m).any fun j => adj G x j))
    (by intro a b V U e h; exact h.mono e) outers fun x hx V e =>
      wp_hit (h.mono e) hx snear).bind fun hit V₂ e₂ hhit => ?_
  have h := h.mono e₂
  refine (wp_each _ fun t htm V₃ e₃ => ?_).bind fun _ V₃ e₃ _ => ?_
  · obtain ⟨tlen, tsub⟩ := choices_spec _ _ t htm
    have h := h.mono e₃
    have tout : ∀ x ∈ t, x ∈ outers := fun x hx => tsub.subset hx
    have tnodup : t.Nodup := outers_nodup.sublist tsub
    have tset : t.toFinset ⊆ outer := fun x hx => mem_outers.mp (tout x (List.mem_toFinset.mp hx))
    have tcard : t.toFinset.card = if k = 0 then 5 else 6 - k := by
      rw [List.toFinset_card_of_nodup tnodup, tlen]
    have pairVal : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Val V₃ (N.adj a b) (adj G a b) := fun a ha b hb hab =>
      (h a (outers_written (tout a ha)) b (outers_written (tout b hb)) hab).2
    have look : ∀ a ∈ t, Val V₃ ((((outers.zip hit).find? fun p => decide (p.1 = a)).map
        (·.2)).getD 0) ((chosen m).any fun j => adj G a j) := fun a ha => by
      obtain ⟨v, hv, hp⟩ := related_find hhit (tout a ha)
      rw [hv]
      exact hp.mono e₃
    refine wp_clause (later_lits tnodup (fun a ha y hy => ?_) fun a ha b hb hab =>
      (pairVal a ha b hb hab).1) ?_
    · by_cases hz : k = 0
      · simp [hz] at hy
      · simp only [hz, ite_false, List.mem_singleton] at hy
        rw [hy]
        exact (look a ha).1
    · by_cases hin : Apart G t.toFinset
      · by_cases hz : k = 0
        · rw [ite_eq_left hz] at tcard
          exact (hm.noFive _ tset tcard hin).elim
        · rw [ite_eq_right hz] at tcard
          have hk' : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            omega
          obtain ⟨x, hx, y, hy, hxy⟩ := hm.noSixSplit (chosen m).toFinset
            (fun x hx => mem_filter.mpr ⟨mem_univ _, small (snear x (List.mem_toFinset.mp hx))⟩)
            t.toFinset tset (by omega) (by omega)
            (fun x hx y hy _ => sapart x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy)) hin
          have hx := List.mem_toFinset.mp hx
          have hy := List.mem_toFinset.mp hy
          refine ⟨_, later_unit (a := y) (by simp only [hz, ite_false]; exact List.mem_singleton_self _) hy, ?_⟩
          have := look y hy
          rwa [show ((chosen m).any fun j => adj G y j) = true from
            List.any_eq_true.mpr ⟨x, hx, adj_comm (G := G) x y ▸ hxy⟩] at this
      · unfold Apart at hin
        push Not at hin
        obtain ⟨a, ha, b, hb, hab, had⟩ := hin
        have ha := List.mem_toFinset.mp ha
        have hb := List.mem_toFinset.mp hb
        have had : adj G a b = true := by simpa using had
        rcases later_pair (f := N.adj) (g := fun x => if k = 0 then [] else
          [(((outers.zip hit).find? fun p => decide (p.1 = x)).map (·.2)).getD 0]) hab ha hb with hin | hin
        · exact ⟨_, hin, had ▸ pairVal a ha b hb hab⟩
        · exact ⟨_, hin, by
            have := pairVal b hb a ha hab.symm
            rwa [adj_comm, had] at this⟩
  · by_cases h5 : k = 5
    · rw [ite_eq_left h5]
      refine wp_each _ fun j hj _ _ => ?_
      exfalso
      obtain ⟨hj, hc⟩ := List.mem_filter.mp hj
      simp only [decide_eq_true_eq] at hc
      obtain ⟨hnot, hall⟩ := hc
      have cross : ∀ i ∈ chosen m, adj G i j = false := fun i hi => by
        rw [near_adj ht hr (small (snear i hi)) (small hj)]
        simpa using List.all_eq_true.mp hall i hi
      have hjs : j ∉ (chosen m).toFinset := fun h => hnot (List.mem_toFinset.mp h)
      obtain ⟨_, _, y, hy, _⟩ := hm.noSixSplit (insert j (chosen m).toFinset)
        (fun x hx => mem_filter.mpr ⟨mem_univ _, by
          rcases mem_insert.mp hx with rfl | hx
          · exact small hj
          · exact small (snear x (List.mem_toFinset.mp hx))⟩) ∅ (empty_subset _)
        (by rw [card_insert_of_notMem hjs]; omega)
        (by rw [card_insert_of_notMem hjs, card_empty]; omega)
        (by
          intro a ha b hb hab
          rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb
          · exact (hab (ea.trans eb.symm)).elim
          · rw [ea, adj_comm]
            exact cross b (List.mem_toFinset.mp hb)
          · rw [eb]
            exact cross a (List.mem_toFinset.mp ha)
          · exact sapart a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb))
        (by intro a ha; simp at ha)
      simp at hy
    · rw [ite_eq_right h5]
      exact Wp.pure trivial

end Ramsey112
