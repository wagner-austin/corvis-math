import problems.erdos_112.SmallCheck
import problems.erdos_112.Arrange
import problems.erdos_112.Sparse
import Mathlib.Data.List.GetD

namespace Ramsey112

open Finset

namespace Glue

open Ramsey112.High Ramsey112.Count

def Is (g : List Nat) {n : Nat} (H : Oriented n) : Prop :=
  ∃ e : Fin n → Fin n, Function.Bijective e ∧ ∀ x y, x ≠ y → H.arc (e x) (e y) = look g x.val y.val

def Covers (rests : List (List Nat)) (m k most : Nat) : Prop :=
  ∀ H : Oriented m, NoTransitive H → Few H k → arcCount H ≤ most →
    ∃ g ∈ rests, g.length = m ∧ Is g H

section General

variable {n : Nat} {H : Oriented n}

theorem copy_is {w g p : List Nat} (h : isCopy n w g p = true) (hw : Is w H) :
    g.length = n ∧ Is g H := by
  simp only [isCopy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨lg, lp, nd⟩, bound⟩, same⟩ := h
  obtain ⟨e, bij, arcs⟩ := hw
  refine ⟨lg, ?_⟩
  let f : Fin n → Fin n := fun x => ⟨p[x.val]'(by omega), bound _ (List.getElem_mem _)⟩
  have inj : Function.Injective f := fun x y q =>
    Fin.ext ((List.Nodup.getElem_inj_iff nd).mp (congrArg Fin.val q))
  have fb : Function.Bijective f := Finite.injective_iff_bijective.mp inj
  let E := Equiv.ofBijective f fb
  refine ⟨e ∘ E.symm, bij.comp E.symm.bijective, fun x y ne => ?_⟩
  have ne' : E.symm x ≠ E.symm y := fun q => ne (E.symm.injective q)
  have back : ∀ z, p.getD (E.symm z).val 0 = z.val := fun z => by
    rw [List.getD_eq_getElem _ _ (by have := (E.symm z).2; omega)]
    exact congrArg Fin.val (E.apply_symm_apply z)
  have := same (E.symm x).val (E.symm x).2 (E.symm y).val (E.symm y).2
  rw [back, back] at this
  change H.arc (e (E.symm x)) (e (E.symm y)) = _
  rw [arcs _ _ ne']
  exact this.resolve_left fun q => ne' (Fin.ext q)

theorem arcs_le : arcCount H ≤ n * n := by
  have := card_le_univ (univ.filter fun p : Fin n × Fin n => H.arc p.1 p.2 = true)
  simpa [arcCount] using this

theorem away_size (u : Fin n) : (away H u).card + degree H u + 1 = n ∧
    degree H u = (out H u).card + (into H u).card := by
  have h := sum_parts (G := H) u fun _ => 1
  have d := degree_eq (G := H) u
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h
  change degree H u = (out H u).card + (into H u).card at d
  exact ⟨by omega, d⟩

theorem away_few {k : Nat} (few : Few H (k + 1)) (u : Fin n) {t : Finset (Fin n)}
    (ht : t ⊆ away H u) (h : Apart' H t) : t.card ≤ k := by
  have := few_set few (h.insert (v := u) fun x hx => (mem_away.mp (ht hx)).2)
  rw [card_insert_of_notMem fun e => (mem_away.mp (ht e)).1 rfl] at this
  omega

theorem rest_copy {rests : List (List Nat)} {m k most : Nat} (cov : Covers rests m k most)
    (ht : NoTransitive H) (few : Few H (k + 1)) (u : Fin n) (hm : (away H u).card = m)
    (arcs : beside H u ≤ most) : ∃ g ∈ rests, CopyOn g H (away H u) := by
  let e : Fin m ↪o Fin n := (away H u).orderEmbOfFin hm
  have he : ∀ i, e i ∈ away H u := (away H u).orderEmbOfFin_mem hm
  have im : univ.map e.toEmbedding = away H u := by
    apply coe_injective
    simp only [coe_map, coe_univ, Set.image_univ]
    exact (away H u).range_orderEmbOfFin hm
  have f : Few (pull H e) k := by
    intro s hn hs
    have := away_few few u (t := s.toFinset.map e.toEmbedding) (fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact he i) (by
        intro x hx y hy ne
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
        have ij : i ≠ j := fun h => ne (h ▸ rfl)
        exact adj_false.mpr ⟨hs i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) ij,
          hs j (List.mem_toFinset.mp hj) i (List.mem_toFinset.mp hi) ij.symm⟩)
    rwa [card_map, List.toFinset_card_of_nodup hn] at this
  have c : cut H (away H u) (away H u) = 2 * arcCount (pull H e) := by
    rw [← ends (pull H e)]
    conv_lhs => rw [← im]
    simp only [cut, sum_map]
    rfl
  rw [Sparse.cut_beside] at c
  obtain ⟨g, hg, lg, σ, bij, arcs⟩ := cov (pull H e) (pull_plain ht) f (by omega)
  subst lg
  refine ⟨g, hg, e ∘ σ, e.injective.comp bij.1, fun v => ?_, arcs⟩
  rw [← im]
  simp only [mem_map, mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨c, rfl⟩ := bij.2 i
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨σ c, rfl⟩

theorem family_step {rests : List (List Nat)} {d low k least most : Nat} {cap : Option Nat}
    {without : List Nat → Nat → Nat → List (List Nat)}
    (shut : ∀ J ∈ family rests d low k least most cap without, ¬ Open J)
    (ht : NoTransitive H) (few : Few H k) (hl : ∀ x, low ≤ degree H x) (h₁ : least ≤ arcCount H)
    (h₂ : arcCount H ≤ most) (hc : ∀ T, cap = some T → turns H ≤ 3 * T) (u : Fin n)
    (hu : degree H u = d) (rest : ∃ g ∈ rests, CopyOn g H (away H u)) :
    ∃ g ∈ rests, ∃ i j, n = g.length + 1 + i + j ∧ ∃ w ∈ without g i j, Is w H := by
  obtain ⟨g, hg, cg⟩ := rest
  have sizes := away_size (H := H) u
  have o := few_set few (out_apart ht u)
  have i := few_set few (into_apart ht u)
  have hj : d - (out H u).card = (into H u).card := by omega
  let J : Job := ⟨g, (out H u).card, d - (out H u).card, low, k, least, most, cap,
    without g (out H u).card (d - (out H u).card)⟩
  have mem : J ∈ family rests d low k least most cap without := by
    refine List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨(out H u).card, ?_, rfl⟩⟩
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨o, by omega⟩⟩
  obtain ⟨w, hw, e, bij, arcs⟩ := step J (shut J mem) ht few hl h₁ h₂ hc u cg rfl hj
  have same : size J = n := by simpa using Fintype.card_of_bijective bij
  refine ⟨g, hg, (out H u).card, d - (out H u).card, same.symm, w, hw, e ∘ Fin.cast same.symm,
    bij.comp (finCongr same.symm).bijective, fun x y ne => ?_⟩
  exact arcs _ _ fun q => ne (by simpa using q)

theorem minimal {k t : Nat} (none : NoGraph t k) (hn : 0 < n) (ht : NoTransitive H)
    (few : Few H (k + 1)) : ∃ u, (∀ x, degree H u ≤ degree H x) ∧ n ≤ t + degree H u ∧
      degree H u ≤ 2 * (k + 1) ∧ n * degree H u ≤ 2 * arcCount H := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, _, hu⟩ := exists_min_image univ (degree H) univ_nonempty
  refine ⟨u, fun x => hu x (mem_univ x), ?_, degree_le ht few u, ?_⟩
  · by_contra big
    have := (away_size (H := H) u).1
    obtain ⟨w, hw, cw⟩ := exists_subset_card_eq (show t ≤ (away H u).card by omega)
    obtain ⟨X, nt, f, _⟩ := restrict (G := H) (k := k) w cw
    exact none X (nt ht) (f fun s hs => away_few few u (hs.trans hw))
  · rw [← ends H]
    calc n * degree H u = ∑ _x : Fin n, degree H u := by simp
      _ ≤ ∑ x, degree H x := sum_le_sum fun x hx => hu x hx
      _ = _ := sum_congr rfl fun x _ => degree_sum x

end General

section First

theorem no_four : NoGraph 4 1 := by
  intro H ht few
  have := clique ht (K := univ) fun x _ y _ ne => by
    by_contra q
    have ap : Apart' H {x, y} := by
      have q : adj H x y = false := by simpa using q
      intro a ha b hb ab
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact (ab rfl).elim | assumption | (rw [adj_comm]; assumption)
    have := few_set few ap
    rw [card_pair ne] at this
    omega
  simp at this

theorem joined_all {n : Nat} {H : Oriented n} (few : Few H 1) {x y : Fin n} (ne : x ≠ y) :
    H.arc x y = true ∨ H.arc y x = true := by
  by_contra q
  rw [not_or] at q
  have := few [x, y] (by simp [ne]) (by
    intro a ha b hb ab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (ab rfl).elim
    · simpa using q.1
    · simpa using q.2
    · exact (ab rfl).elim)
  simp at this

theorem covers_one : Covers one 1 1 1 := fun H _ _ _ =>
  ⟨[0], by simp [one], rfl, id, Function.bijective_id, fun x y ne => (ne (Subsingleton.elim x y)).elim⟩

theorem covers_two : Covers two 2 1 4 := by
  intro H _ few _
  refine ⟨[2, 0], by simp [two], rfl, ?_⟩
  rcases joined_all few (show (0 : Fin 2) ≠ 1 by decide) with h | h
  · refine ⟨id, Function.bijective_id, fun x y ne => ?_⟩
    have := H.asymmetric _ _ h
    fin_cases x <;> fin_cases y <;> simp_all [look]; decide
  · refine ⟨Equiv.swap 0 1, (Equiv.swap 0 1).bijective, fun x y ne => ?_⟩
    have := H.asymmetric _ _ h
    fin_cases x <;> fin_cases y <;> simp_all [look]; decide

theorem covers_three : Covers three 3 1 9 := by
  intro H ht few _
  refine ⟨[2, 4, 1], by simp [three], rfl, ?_⟩
  have h₁ := joined_all few (show (0 : Fin 3) ≠ 1 by decide)
  have h₂ := joined_all few (show (1 : Fin 3) ≠ 2 by decide)
  have h₃ := joined_all few (show (0 : Fin 3) ≠ 2 by decide)
  have as := H.asymmetric
  rcases h₁ with h | h
  · have b : H.arc 1 2 = true := h₂.resolve_right fun q => by
      rcases h₃ with r | r
      · have := ht _ _ _ r q; rw [h] at this; exact Bool.noConfusion this
      · have := ht _ _ _ r h; rw [q] at this; exact Bool.noConfusion this
    have c : H.arc 2 0 = true := h₃.resolve_left fun q => by
      have := ht _ _ _ h b; rw [q] at this; exact Bool.noConfusion this
    have := as _ _ h; have := as _ _ b; have := as _ _ c
    refine ⟨id, Function.bijective_id, fun x y ne => ?_⟩
    fin_cases x <;> fin_cases y <;> simp_all [look] <;> decide
  · have b : H.arc 0 2 = true := h₃.resolve_right fun q => by
      rcases h₂ with r | r
      · have := ht _ _ _ r q; rw [h] at this; exact Bool.noConfusion this
      · have := ht _ _ _ r h; rw [q] at this; exact Bool.noConfusion this
    have c : H.arc 2 1 = true := h₂.resolve_left fun q => by
      have := ht _ _ _ h b; rw [q] at this; exact Bool.noConfusion this
    have := as _ _ h; have := as _ _ b; have := as _ _ c
    refine ⟨Equiv.swap 0 1, (Equiv.swap 0 1).bijective, fun x y ne => ?_⟩
    have s : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    fin_cases x <;> fin_cases y <;> simp_all [look] <;> decide

theorem no_nine : NoGraph 9 2 := by
  intro H ht few
  obtain ⟨u, _, h₁, h₂, _⟩ := minimal no_four (by omega) ht few
  omega

theorem no_fifteen : NoGraph 15 3 := by
  intro H ht few
  obtain ⟨s, hn, hs, hl⟩ := Small.four_in_fifteen H ht
  have := few s hn hs
  omega

end First

section Chain

variable {D : Data}

theorem twin_is (check : D.check = true) {g w : List Nat} {i j n : Nat} {H : Oriented n}
    (hn : n = g.length + 1 + i + j) (hw : w ∈ D.twins g i j) (is : Is w H) :
    ∃ s ∈ D.target n, s.length = n ∧ Is s H := by
  unfold Data.twins at hw
  cases f : D.excluded.find? fun e => e.rest == g && e.i == i && e.j == j with
  | none => simp [f] at hw
  | some e =>
    rw [f] at hw
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    have key := List.find?_some f
    simp only [Bool.and_eq_true, beq_iff_eq] at key
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := key
    unfold Data.check at check
    rw [List.all_eq_true] at check
    have one := List.all_eq_true.mp (check e (List.mem_of_find?_eq_some f)) t ht
    simp only [k₁, k₂, k₃, ← hn] at one
    cases c : (D.target n)[t.source]? with
    | none => simp [c] at one
    | some s =>
      rw [c] at one
      exact ⟨s, List.mem_of_getElem? c, copy_is one is⟩

theorem beside_le {n m : Nat} {H : Oriented n} (u : Fin n) (hm : n = m + 1 + degree H u) :
    beside H u ≤ m * m := by
  have c := Sparse.cut_beside (H := H) u
  have sizes := (away_size (H := H) u).1
  obtain ⟨X, _, _, q⟩ := restrict (G := H) (k := n) (m := m) (away H u) (by omega)
  have := arcs_le (H := X)
  omega

theorem level (check : D.check = true) {n m k d low least most mostRest : Nat} {cap : Option Nat}
    {rests : List (List Nat)} {H : Oriented n} (cov : Covers rests m k mostRest)
    (shut : ∀ J ∈ family rests d low (k + 1) least most cap D.twins, ¬ Open J)
    (ht : NoTransitive H) (few : Few H (k + 1)) (hl : ∀ x, low ≤ degree H x) (h₁ : least ≤ arcCount H)
    (h₂ : arcCount H ≤ most) (hc : ∀ T, cap = some T → turns H ≤ 3 * T) (u : Fin n)
    (hu : degree H u = d) (hm : n = m + 1 + d) (hb : beside H u ≤ mostRest ∨ mostRest = m * m) :
    ∃ s ∈ D.target n, s.length = n ∧ Is s H := by
  have sizes := (away_size (H := H) u).1
  obtain ⟨g, _, i, j, hn, w, hw, is⟩ := family_step shut ht few hl h₁ h₂ hc u hu
    (rest_copy cov ht few u (by omega) (hb.elim id fun q => q ▸ beside_le u (by omega)))
  exact twin_is check hn hw is

theorem empty {n m k d low least most mostRest : Nat} {cap : Option Nat}
    {rests : List (List Nat)} {H : Oriented n} (cov : Covers rests m k mostRest)
    (shut : ∀ J ∈ family rests d low (k + 1) least most cap nothing, ¬ Open J)
    (ht : NoTransitive H) (few : Few H (k + 1)) (hl : ∀ x, low ≤ degree H x) (h₁ : least ≤ arcCount H)
    (h₂ : arcCount H ≤ most) (hc : ∀ T, cap = some T → turns H ≤ 3 * T) (u : Fin n)
    (hu : degree H u = d) (hm : n = m + 1 + d) (hb : beside H u ≤ mostRest ∨ mostRest = m * m) : False := by
  have sizes := (away_size (H := H) u).1
  obtain ⟨g, _, i, j, hn, w, hw, is⟩ := family_step shut ht few hl h₁ h₂ hc u hu
    (rest_copy cov ht few u (by omega) (hb.elim id fun q => q ▸ beside_le u (by omega)))
  simp [nothing] at hw

theorem small_statement : SmallStatement := by
  intro D check shut
  have fam : ∀ F ∈ D.families, ∀ J ∈ F, ¬ Open J := fun F hF J hJ =>
    shut J (List.mem_flatten.mpr ⟨F, hF, hJ⟩)
  simp only [Data.families, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at fam
  obtain ⟨a₁, a₂, a₃, b₁, b₂, c₁, d₁, d₂, e₁, e₂, e₃, f₁, f₂, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈, h₁,
    i₁, i₂, j₁, j₂, k₁, k₂, l₁, l₂, l₃, l₄, m₁, m₂, m₃, m₄, x₁, x₂⟩ := fam
  have c6 : Covers D.six 6 2 36 := by
    intro H ht few most
    obtain ⟨u, low, r₁, r₂, _⟩ := minimal no_four (by omega) ht few
    rcases (show degree H u = 2 ∨ degree H u = 3 ∨ degree H u = 4 by omega) with h | h | h
    · exact level check covers_three a₁ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check covers_two a₂ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check covers_one a₃ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
  have c7 : Covers D.seven 7 2 49 := by
    intro H ht few most
    obtain ⟨u, low, r₁, r₂, _⟩ := minimal no_four (by omega) ht few
    rcases (show degree H u = 3 ∨ degree H u = 4 by omega) with h | h
    · exact level check covers_three b₁ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check covers_two b₂ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
  have c8 : Covers D.eight 8 2 64 := by
    intro H ht few most
    obtain ⟨u, low, r₁, r₂, _⟩ := minimal no_four (by omega) ht few
    have h : degree H u = 4 := by omega
    exact level check covers_three c₁ ht few (h ▸ low) (by omega) most (by simp) u h rfl
      (.inr rfl)
  have c12 : Covers D.twelve 12 3 27 := by
    intro H ht few most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    rcases (show degree H u = 3 ∨ degree H u = 4 by omega) with h | h
    · exact level check c8 d₁ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check c7 d₂ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
  have c13 : Covers D.thirteen 13 3 169 := by
    intro H ht few most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    rcases (show degree H u = 4 ∨ degree H u = 5 ∨ degree H u = 6 by omega) with h | h | h
    · exact level check c8 e₁ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check c7 e₂ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check c6 e₃ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
  have c14 : Covers D.fourteen 14 3 196 := by
    intro H ht few most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    rcases (show degree H u = 5 ∨ degree H u = 6 by omega) with h | h
    · exact level check c8 f₁ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check c7 f₂ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
  have c22 : Covers [D.core22] 22 4 484 := by
    intro H ht few most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_fifteen (by omega) ht few
    rcases (show degree H u = 7 ∨ degree H u = 8 by omega) with h | h
    · exact level check c14 i₁ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
    · exact level check c13 i₂ ht few (h ▸ low) (by omega) most (by simp) u h rfl
        (.inr rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H ht few
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_fifteen (by omega) ht few
    have h : degree H u = 8 := by omega
    exact empty c14 h₁ ht few (h ▸ low) (by omega) arcs_le (by simp) u h rfl (.inr rfl)
  · intro G hc v hv
    exact empty c22 x₁ hc.1 hc.2 (fun _ => Nat.zero_le _) (by omega) arcs_le (by simp) v hv rfl
      (.inr rfl)
  · intro H ht few
    by_contra most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_fifteen (by omega) ht few
    rcases (show degree H u = 6 ∨ degree H u = 7 by omega) with h | h
    · exact empty c14 j₁ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
    · exact empty c13 j₂ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
  · intro H ht few
    by_contra most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_fifteen (by omega) ht few
    rcases (show degree H u = 5 ∨ degree H u = 6 by omega) with h | h
    · exact empty c14 k₁ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
    · exact empty c13 k₂ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
  · intro H ht few
    by_contra most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    rcases (show degree H u = 1 ∨ degree H u = 2 by omega) with h | h
    · exact empty c8 g₁ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
    · exact empty c7 g₂ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
  · intro H ht few
    by_contra most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    rcases (show degree H u = 2 ∨ degree H u = 3 by omega) with h | h
    · exact empty c8 g₃ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
    · exact empty c7 g₄ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
  · intro H ht few
    by_contra most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    rcases (show degree H u = 3 ∨ degree H u = 4 by omega) with h | h
    · exact empty c8 g₅ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
    · exact empty c7 g₆ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
        (.inr rfl)
  · intro H ht few
    by_contra most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    have h : degree H u = 4 := by omega
    exact empty c8 g₇ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
      (.inr rfl)
  · intro H ht few
    by_contra most
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_nine (by omega) ht few
    have h : degree H u = 5 := by omega
    exact empty c8 g₈ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
      (.inr rfl)
  · intro H ht few ⟨v, hv⟩
    obtain ⟨u, low, r₁, r₂, r₃⟩ := minimal no_fifteen (by omega) ht few
    have s := low v
    have three := Sparse.turns_three ht
    constructor
    · by_contra most
      rcases (show degree H u = 4 ∨ degree H u = 5 by omega) with h | h
      · exact empty c14 l₁ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
          (.inr rfl)
      · exact empty c13 l₂ ht few (h ▸ low) (by omega) (by omega) (by simp) u h rfl
          (.inr rfl)
    · intro most
      by_contra t
      have cap : ∀ T, some 32 = some T → turns H ≤ 3 * T := fun T q => by
        obtain rfl := Option.some.inj q; omega
      rcases (show degree H u = 4 ∨ degree H u = 5 by omega) with h | h
      · exact empty c14 l₃ ht few (h ▸ low) (by omega) most cap u h rfl (.inr rfl)
      · exact empty c13 l₄ ht few (h ▸ low) (by omega) most cap u h rfl (.inr rfl)
  · intro H ht few low u h
    have three := Sparse.turns_three ht
    refine ⟨fun hb e => ?_, fun hb e => ?_, fun hb e => ?_⟩
    · by_contra t
      exact empty c12 m₂ ht few low (by omega) (by omega) (fun T q => by
        obtain rfl := Option.some.inj q; omega) u h rfl (.inl hb)
    · by_contra t
      exact empty c12 m₃ ht few low (by omega) (by omega) (fun T q => by
        obtain rfl := Option.some.inj q; omega) u h rfl (.inl hb)
    · by_contra t
      exact empty c12 m₄ ht few low (by omega) (by omega) (fun T q => by
        obtain rfl := Option.some.inj q; omega) u h rfl (.inl (by omega))
  · rintro G hc v hv e he arcs six ⟨u, hb⟩
    have few : Few (induced G e) 4 := by
      intro s hn hs
      have := away_few (k := 4) hc.2 v (t := s.toFinset.map e) (fun x hx => by
          obtain ⟨i, _, rfl⟩ := mem_map.mp hx
          exact mem_away.mpr (he i)) (by
          intro x hx y hy ne
          obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
          obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
          have ij : i ≠ j := fun h => ne (h ▸ rfl)
          exact adj_false.mpr ⟨hs i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) ij,
            hs j (List.mem_toFinset.mp hj) i (List.mem_toFinset.mp hi) ij.symm⟩)
      rwa [card_map, List.toFinset_card_of_nodup hn] at this
    obtain ⟨s, hs, ls, σ, bij, same⟩ := level check c12 m₁
      (fun x y z => hc.1 (e x) (e y) (e z)) few (fun x => (six x).ge) (by omega) (by omega) (by simp)
      u (six u) rfl (.inl hb)
    have hs : s = D.core57 := by simpa [Data.target] using hs
    subst hs
    have cover : univ.map e = away G v := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact mem_away.mpr (he i)
      · have := (away_size (H := G) v).1
        rw [card_map, card_univ, Fintype.card_fin]; omega
    have copy : CopyOn D.core57 G (away G v) := by
      refine ⟨fun c => e (σ (Fin.cast ls c)), fun a b q => ?_, fun w => ?_, fun x y ne => ?_⟩
      · simpa using bij.1 (e.injective q)
      · rw [← cover]
        simp only [mem_map, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          obtain ⟨c, rfl⟩ := bij.2 i
          exact ⟨Fin.cast ls.symm c, by simp⟩
        · rintro ⟨c, rfl⟩
          exact ⟨_, rfl⟩
      · exact same _ _ fun q => ne (by simpa using q)
    obtain ⟨_, _, _, _, _, w, hw, _⟩ := family_step x₂ hc.1 hc.2 (fun _ => Nat.zero_le _) (by omega)
      arcs_le (by simp) v hv ⟨_, by simp, copy⟩
    simp [nothing] at hw

#print axioms small_statement

end Chain

end Glue

end Ramsey112
