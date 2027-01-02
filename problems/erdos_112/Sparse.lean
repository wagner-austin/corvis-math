import problems.erdos_112.SparseStatement
import problems.erdos_112.Counting
import problems.erdos_112.FourInFifteen
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace Ramsey112

open Finset Ramsey112.High Ramsey112.Count

namespace Sparse

variable {n : Nat} {H : Oriented n}

theorem few_apart {k : Nat} (h : Few H k) {t : Finset (Fin n)} (ht : Apart' H t) : t.card ≤ k := by
  have := h t.toList t.nodup_toList fun x hx y hy ne =>
    (adj_false.mp (ht x (mem_toList.mp hx) y (mem_toList.mp hy) ne)).1
  rwa [length_toList] at this

theorem cut_beside (u : Fin n) : cut H (away H u) (away H u) = 2 * beside H u := by
  have h₁ : beside H u = ∑ x ∈ away H u, ∑ y ∈ away H u, if H.arc x y = true then 1 else 0 := by
    rw [beside, ← sum_product', ← card_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_away]
    tauto
  have h₂ : beside H u = ∑ x ∈ away H u, ∑ y ∈ away H u, if H.arc y x = true then 1 else 0 := by
    rw [h₁, sum_comm]
  simp only [cut, a_split, sum_add_distrib]
  omega

theorem turns_three (ht : NoTransitive H) : 3 ∣ turns H := by
  classical
  let P := {t : Fin n × Fin n × Fin n //
    H.arc t.1 t.2.1 = true ∧ H.arc t.2.1 t.2.2 = true ∧ H.arc t.2.2 t.1 = true}
  let f : Equiv.Perm P :=
    { toFun := fun t => ⟨(t.1.2.1, t.1.2.2, t.1.1), t.2.2.1, t.2.2.2, t.2.1⟩
      invFun := fun t => ⟨(t.1.2.2, t.1.1, t.1.2.1), t.2.2.2, t.2.1, t.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have cube : (⇑f)^[3 ^ 1] = id := funext fun _ => rfl
  have m := Equiv.Perm.card_fixedPoints_modEq (f := f) (p := 3) (n := 1) cube
  have none : IsEmpty (Function.fixedPoints f) := ⟨fun ⟨t, h⟩ => by
    have e : t.1.2.1 = t.1.1 := congrArg (fun s : P => s.1.1) h
    have loop := t.2.1
    rw [e] at loop
    have := H.asymmetric _ _ loop
    rw [loop] at this
    exact Bool.noConfusion this⟩
  have c : turns H = Fintype.card P := by rw [turns, Fintype.card_subtype]
  rw [c]
  rw [Fintype.card_eq_zero (α := Function.fixedPoints f)] at m
  exact (Nat.modEq_zero_iff_dvd).mp m

theorem beside_eq (u : Fin n) : 2 * beside H u + 2 * ∑ y, a H u y * degree H y =
    2 * arcCount H + ∑ y, a H u y * common H u y := by
  have h := inside_arcs (G := H) u
  have e := ends H
  simp only [← degree_sum] at e
  rw [← cut_beside, ← e]
  exact_mod_cast h

theorem sum_degree_square : ∑ u, ∑ y, a H u y * degree H y = ∑ y, degree H y * degree H y := by
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul]
  congr 1
  rw [degree_sum]
  exact sum_congr rfl fun u _ => a_comm _ _

theorem sum_common (ht : NoTransitive H) : ∑ u, ∑ y, a H u y * common H u y = 2 * turns H := by
  rw [← sum_turns ht]
  exact sum_congr rfl fun u _ => (tri_common u).symm

theorem sum_beside (ht : NoTransitive H) :
    ∑ u, beside H u + ∑ u, degree H u * degree H u = n * arcCount H + turns H := by
  have h := sum_congr (rfl : (univ : Finset (Fin n)) = univ) fun u _ => beside_eq (H := H) u
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_degree_square, sum_common ht,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
  have : n * (2 * arcCount H) = 2 * (n * arcCount H) := by ring
  omega

section Nineteen

variable {H : Oriented 19}

theorem parts_card (u : Fin 19) : (out H u).card + (into H u).card = degree H u ∧
    (away H u).card + degree H u = 18 := by
  have h := sum_parts (G := H) u fun _ => 1
  have d := degree_eq (G := H) u
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h
  change degree H u = (out H u).card + (into H u).card at d
  omega

theorem away_three (few : Few H 4) (u : Fin 19) {t : Finset (Fin 19)} (ht : t ⊆ away H u)
    (h : Apart' H t) : t.card ≤ 3 := by
  have := few_apart few (h.insert (v := u) fun x hx => (mem_away.mp (ht hx)).2)
  rw [card_insert_of_notMem fun e => (mem_away.mp (ht e)).1 rfl] at this
  omega

theorem least_beside {m e : Nat} (least : Least m 3 e) (ht : NoTransitive H) (few : Few H 4)
    (u : Fin 19) (h : (away H u).card = m) : e ≤ beside H u := by
  obtain ⟨X, nt, f, eq⟩ := restrict (G := H) (k := 3) (away H u) h
  have := least X (nt ht) (f fun t => away_three few u)
  rw [cut_beside] at eq
  omega

theorem degree_four (ht : NoTransitive H) (few : Few H 4) (u : Fin 19) : 4 ≤ degree H u := by
  by_contra h
  have c := (parts_card (H := H) u).2
  obtain ⟨w, hw, h15⟩ := exists_subset_card_eq (show 15 ≤ (away H u).card by omega)
  obtain ⟨X, nt, f, _⟩ := restrict (G := H) (k := 3) w h15
  obtain ⟨s, hn, hs, hl⟩ := Small.four_in_fifteen X (nt ht)
  have := f (fun t sub => away_three few u (sub.trans hw)) s hn hs
  omega

theorem common_three (ht : NoTransitive H) (few : Few H 4) {x y : Fin 19} (ne : x ≠ y)
    (h : adj H x y = false) (dx : degree H x = 6) (dy : degree H y = 6) : common H x y ≤ 3 := by
  set Z := univ.filter fun z => (z ≠ x ∧ z ≠ y) ∧ adj H x z = false ∧ adj H y z = false with hZ
  have mem : ∀ z, z ∈ Z ↔ (z ≠ x ∧ z ≠ y) ∧ adj H x z = false ∧ adj H y z = false := fun z => by
    simp [hZ]
  have two : ∀ t ⊆ Z, Apart' H t → t.card ≤ 2 := by
    intro t ht ap
    have q : Apart' H (insert x (insert y t)) :=
      (ap.insert fun z hz => ((mem z).mp (ht hz)).2.2).insert fun z hz =>
        (mem_insert.mp hz).elim (fun e => e ▸ h) fun hz => ((mem z).mp (ht hz)).2.1
    have := few_apart few q
    rw [card_insert_of_notMem (by
        rw [mem_insert]; rintro (e | e)
        · exact ne e
        · exact ((mem x).mp (ht e)).1.1 rfl),
      card_insert_of_notMem fun e => ((mem y).mp (ht e)).1.2 rfl] at this
    omega
  have small : Z.card ≤ 8 := by
    rcases Z.eq_empty_or_nonempty with e | ⟨w, hw⟩
    · rw [e]; simp
    have sub : Z ⊆ insert w ((out H w ∩ Z ∪ into H w ∩ Z) ∪ (away H w ∩ Z)) := by
      intro z hz
      by_cases e : z = w
      · exact e ▸ mem_insert_self _ _
      refine mem_insert_of_mem ?_
      cases q : adj H w z with
      | false => exact mem_union_right _ (mem_inter.mpr ⟨mem_away.mpr ⟨e, q⟩, hz⟩)
      | true =>
        refine mem_union_left _ ?_
        rw [adj, Bool.or_eq_true] at q
        rcases q with q | q
        · exact mem_union_left _ (mem_inter.mpr ⟨mem_out.mpr q, hz⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_into.mpr q, hz⟩)
    have o := two (out H w ∩ Z) inter_subset_right fun x hx y hy =>
      out_apart ht w x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    have i := two (into H w ∩ Z) inter_subset_right fun x hx y hy =>
      into_apart ht w x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
    have r : (away H w ∩ Z).card ≤ 3 := clique ht fun p hp q hq pq => by
      by_contra no
      have ap : Apart' H {w, p, q} := by
        have pw := (mem_away.mp (mem_inter.mp hp).1).2
        have qw := (mem_away.mp (mem_inter.mp hq).1).2
        have no : adj H p q = false := by simpa using no
        intro s hs t ht st
        simp only [mem_insert, mem_singleton] at hs ht
        rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
          first | exact (st rfl).elim | assumption | (rw [adj_comm]; assumption)
      have := two {w, p, q} (by
        intro s hs
        simp only [mem_insert, mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact hw
        · exact (mem_inter.mp hp).2
        · exact (mem_inter.mp hq).2) ap
      rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨(mem_away.mp (mem_inter.mp hp).1).1.symm, (mem_away.mp (mem_inter.mp hq).1).1.symm⟩),
        card_insert_of_notMem (by simpa using pq), card_singleton] at this
      omega
    have c₁ := card_le_card sub
    have c₂ := card_insert_le w ((out H w ∩ Z ∪ into H w ∩ Z) ∪ (away H w ∩ Z))
    have c₃ := card_union_le (out H w ∩ Z ∪ into H w ∩ Z) (away H w ∩ Z)
    have c₄ := card_union_le (out H w ∩ Z) (into H w ∩ Z)
    omega
  have count : ∑ z : Fin 19, (1 + a H x z * a H y z) =
      ∑ z, ((if z ∈ Z then 1 else 0) + (if z = x then 1 else 0) + (if z = y then 1 else 0) +
        a H x z + a H y z) := by
    refine sum_congr rfl fun z _ => ?_
    by_cases zx : z = x
    · subst zx
      have : a H y z = 0 := a_zero (by rw [adj_comm]; exact h)
      simp [hZ, a_self, this, ne]
    by_cases zy : z = y
    · subst zy
      have : a H x z = 0 := a_zero h
      simp [hZ, a_self, this, Ne.symm ne]
    simp only [hZ, mem_filter, mem_univ, true_and, zx, zy, ne_eq, not_false_eq_true, ite_false]
    unfold a
    cases adj H x z <;> cases adj H y z <;> simp
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← degree_sum] at count
  have cz : ∑ z : Fin 19, (if z ∈ Z then 1 else 0) = Z.card := by simp
  rw [cz] at count
  change 19 + common H x y = _ at count
  omega

theorem cross_side (ht : NoTransitive H) (few : Few H 4) (six : ∀ u, degree H u = 6) (u : Fin 19)
    {S T : Finset (Fin 19)} (hS : Apart' H S) (dis : Disjoint S T)
    (near : ∀ y ∈ S ∪ T, adj H u y = true) (card : S.card + T.card = 6) (le : S.card ≤ T.card)
    (four : T.card ≤ 4) : cut H S T ≤ 7 := by
  let c : Fin 19 → Nat := fun x => ∑ y ∈ T, a H x y
  have pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x + c y ≤ T.card + 2 := by
    intro x hx y hy ne
    have co := common_three ht few ne (hS x hx y hy ne) (six x) (six y)
    have nu : u ∉ T := fun h => by
      have := near u (mem_union_right _ h)
      rw [adj_self] at this; exact Bool.noConfusion this
    have sub : ∑ z ∈ insert u T, a H x z * a H y z ≤ common H x y :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_insert nu, a_comm x u, a_comm y u, a_one (near x (mem_union_left _ hx)),
      a_one (near y (mem_union_left _ hy))] at sub
    have each : ∑ z ∈ T, (a H x z + a H y z) ≤ ∑ z ∈ T, (1 + a H x z * a H y z) :=
      sum_le_sum fun z _ => by
        rcases a_cases (G := H) x z with h | h <;> rcases a_cases (G := H) y z with h' | h' <;>
          simp [h, h']
    rw [sum_add_distrib, sum_add_distrib, ← card_eq_sum_ones] at each
    change ∑ z ∈ T, a H x z + ∑ z ∈ T, a H y z ≤ _
    omega
  change ∑ x ∈ S, c x ≤ 7
  rcases (show S.card = 2 ∨ S.card = 3 by omega) with s | s
  · obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp s
    have := pair x (by simp) y (by simp) ne
    rw [sum_pair ne]; omega
  · obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp s
    have h₁ := pair x (by simp) y (by simp) xy
    have h₂ := pair x (by simp) z (by simp) xz
    have h₃ := pair y (by simp) z (by simp) yz
    rw [sum_insert (by simp [xy, xz]), sum_pair yz]; omega

theorem cross_seven (ht : NoTransitive H) (few : Few H 4) (six : ∀ u, degree H u = 6) (u : Fin 19) :
    ∑ y, a H u y * common H u y ≤ 14 := by
  have p := parts_card (H := H) u
  rw [six] at p
  have o := few_apart few (out_apart ht u)
  have i := few_apart few (into_apart ht u)
  have dis : Disjoint (out H u) (into H u) := disjoint_left.mpr fun y h h' => by
    have := H.asymmetric u y (mem_out.mp h)
    rw [mem_into.mp h'] at this
    exact Bool.noConfusion this
  have key : cut H (out H u) (into H u) ≤ 7 := by
    rcases le_total (out H u).card (into H u).card with h | h
    · exact cross_side ht few six u (out_apart ht u) dis (fun y hy =>
        (mem_union.mp hy).elim adj_out adj_into) p.1 h i
    · rw [cut_comm]
      exact cross_side ht few six u (into_apart ht u) dis.symm (fun y hy =>
        (mem_union.mp hy).elim adj_into adj_out) (by omega) h o
  have eq : ∑ y, a H u y * common H u y = 2 * cut H (out H u) (into H u) := by
    have row : ∀ y, common H u y = ∑ z ∈ out H u, a H y z + ∑ z ∈ into H u, a H y z := by
      intro y
      have h₁ : ∑ z ∈ out H u, a H u z * a H y z = ∑ z ∈ out H u, a H y z :=
        sum_congr rfl fun z hz => by rw [a_one (adj_out hz), one_mul]
      have h₂ : ∑ z ∈ into H u, a H u z * a H y z = ∑ z ∈ into H u, a H y z :=
        sum_congr rfl fun z hz => by rw [a_one (adj_into hz), one_mul]
      have h₃ : ∑ z ∈ away H u, a H u z * a H y z = 0 :=
        sum_eq_zero fun z hz => by rw [a_zero (mem_away.mp hz).2, zero_mul]
      rw [common, sum_parts (G := H) u, a_self, h₁, h₂, h₃]; omega
    have q₁ : ∑ y ∈ out H u, a H u y * common H u y =
        cut H (out H u) (out H u) + cut H (out H u) (into H u) := by
      rw [cut, cut, ← sum_add_distrib]
      exact sum_congr rfl fun y hy => by rw [a_one (adj_out hy), one_mul, row]
    have q₂ : ∑ y ∈ into H u, a H u y * common H u y =
        cut H (into H u) (out H u) + cut H (into H u) (into H u) := by
      rw [cut, cut, ← sum_add_distrib]
      exact sum_congr rfl fun y hy => by rw [a_one (adj_into hy), one_mul, row]
    have q₃ : ∑ y ∈ away H u, a H u y * common H u y = 0 :=
      sum_eq_zero fun y hy => by rw [a_zero (mem_away.mp hy).2, zero_mul]
    rw [sum_parts (G := H) u, a_self, q₁, q₂, q₃, cut_apart (out_apart ht u),
      cut_apart (into_apart ht u), cut_comm (into H u)]
    omega
  omega

end Nineteen

end Sparse

open Sparse

theorem sparse_statement : SparseStatement := by
  intro l10 l11 l12 l13 l14 sparse six core G hc v dv e he
  set H := induced G e with hH
  have ht : NoTransitive H := fun x y z => hc.1 (e x) (e y) (e z)
  have few : Few H 4 := by
    intro s hn hs
    have ap : Apart' G (s.toFinset.map e) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      have ij : i ≠ j := fun h => ne (h ▸ rfl)
      exact adj_false.mpr ⟨hs i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) ij,
        hs j (List.mem_toFinset.mp hj) i (List.mem_toFinset.mp hi) ij.symm⟩
    have := away_four hc v (fun x hx => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact mem_away.mpr (he i)) ap
    rwa [card_map, List.toFinset_card_of_nodup hn] at this
  have facts : ∀ u, (4 ≤ degree H u ∧ degree H u ≤ 8) ∧
      26 + 6 * degree H u ≤ degree H u * degree H u + beside H u := by
    intro u
    have p := parts_card (H := H) u
    have o := few_apart few (out_apart ht u)
    have i := few_apart few (into_apart ht u)
    have d := degree_four ht few u
    refine ⟨⟨d, by omega⟩, ?_⟩
    rcases (show degree H u = 4 ∨ degree H u = 5 ∨ degree H u = 6 ∨ degree H u = 7 ∨ degree H u = 8
      by omega) with h | h | h | h | h
    · have := least_beside l14 ht few u (by omega); rw [h]; omega
    · have := least_beside l13 ht few u (by omega); rw [h]; omega
    · have := least_beside l12 ht few u (by omega); rw [h]; omega
    · have := least_beside l11 ht few u (by omega); rw [h]; omega
    · have := least_beside l10 ht few u (by omega); rw [h]; omega
  have total := sum_beside ht
  have degrees : ∑ u, degree H u = 2 * arcCount H := by
    rw [← ends H]; exact sum_congr rfl fun u _ => degree_sum u
  have three := turns_three ht
  have weigh : ∀ f : Fin 19 → Nat,
      (∀ u, 26 + 6 * degree H u + f u ≤ degree H u * degree H u + beside H u) →
      494 + ∑ u, f u ≤ 7 * arcCount H + turns H := by
    intro f hf
    have := sum_le_sum fun u (_ : u ∈ univ) => hf u
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, degrees] at this
    omega
  have base := weigh (fun _ => 0) fun u => (facts u).2
  rw [sum_const_zero] at base
  by_cases low : ∃ u, degree H u ≤ 5
  · obtain ⟨h₁, h₂⟩ := sparse H ht few low
    refine ⟨by omega, ?_⟩
    unfold gain
    split_ifs <;> omega
  have least : ∀ u, 6 ≤ degree H u := fun u => by
    by_contra h; exact low ⟨u, by omega⟩
  have many : 114 ≤ 2 * arcCount H := by
    rw [← degrees]
    have := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin 19))) => least u
    simpa using this
  have sixes : 19 * 7 ≤ 2 * arcCount H + (univ.filter fun u => degree H u = 6).card := by
    have := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin 19))) =>
      (show 7 ≤ degree H u + if degree H u = 6 then 1 else 0 by
        have := least u; split_ifs <;> omega)
    rw [sum_add_distrib, degrees, ← card_filter] at this
    simpa using this
  have rich : ∀ k, (∀ u, degree H u = 6 → 26 + k ≤ beside H u) →
      494 + (univ.filter fun u => degree H u = 6).card * k ≤ 7 * arcCount H + turns H := by
    intro k hk
    have := weigh (fun u => if degree H u = 6 then k else 0) fun u => by
      have f := (facts u).2
      split_ifs with h
      · have := hk u h; rw [h]; omega
      · omega
    rwa [← sum_filter, sum_const, smul_eq_mul] at this
  have no57 : arcCount H ≠ 57 := by
    intro h57
    have all : ∀ u, degree H u = 6 := by
      intro u
      by_contra ne
      have gt := least u
      have : ∑ w : Fin 19, 6 < ∑ w, degree H w :=
        sum_lt_sum (fun w _ => least w) ⟨u, mem_univ u, by omega⟩
      rw [degrees, h57] at this
      simp at this
    by_cases s : ∃ u, beside H u ≤ 27
    · exact core G hc v dv e he h57 all s
    have eq : ∀ u, ∑ y, a H u y * common H u y = 14 := by
      intro u
      have h₁ := cross_seven ht few all u
      have h₂ := beside_eq (H := H) u
      have h₃ : ∑ y, a H u y * degree H y = 36 := by
        simp only [all]
        rw [← sum_mul, ← degree_sum, all]
        rfl
      have h₄ : ¬ beside H u ≤ 27 := fun q => s ⟨u, q⟩
      omega
    have t := sum_common ht
    simp only [eq] at t
    simp at t
    omega
  refine ⟨by omega, ?_⟩
  have pick : ∀ k, ¬ (∀ u, degree H u = 6 → 26 + k ≤ beside H u) →
      ∃ u, degree H u = 6 ∧ beside H u < 26 + k := by
    intro k h
    by_contra q
    exact h fun u hu => by
      by_contra r
      exact q ⟨u, hu, by omega⟩
  by_cases h58 : arcCount H = 58
  · rw [show gain (arcCount H) = 29 by rw [h58]; rfl]
    by_cases k : ∀ u, degree H u = 6 → 26 + 2 ≤ beside H u
    · have := rich 2 k; omega
    · obtain ⟨u, hu, hb⟩ := pick 2 k
      have := (six H ht few least u hu).1 (by omega) h58; omega
  by_cases h59 : arcCount H = 59
  · rw [show gain (arcCount H) = 15 by rw [h59]; rfl]
    by_cases k : ∀ u, degree H u = 6 → 26 + 2 ≤ beside H u
    · have := rich 2 k; omega
    · obtain ⟨u, hu, hb⟩ := pick 2 k
      have := (six H ht few least u hu).2.1 (by omega) h59; omega
  by_cases h60 : arcCount H = 60
  · rw [show gain (arcCount H) = 13 by rw [h60]; rfl]
    by_cases k : ∀ u, degree H u = 6 → 26 + 1 ≤ beside H u
    · have := rich 1 k; omega
    · obtain ⟨u, hu, hb⟩ := pick 1 k
      have := (six H ht few least u hu).2.2 (by omega) h60; omega
  unfold gain
  split_ifs <;> omega

#print axioms sparse_statement

end Ramsey112
