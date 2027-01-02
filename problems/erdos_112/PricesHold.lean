import problems.erdos_112.PriceCheck
import Mathlib.Data.List.GetD

namespace Ramsey112

open Finset

namespace Local

variable {p q : Nat}

def moved (C : Local p q) (σ : Equiv.Perm (Fin p)) : Local p q where
  cross i j := C.cross (σ i) j
  high := C.high ∘ Equiv.sumCongr σ (Equiv.refl _)
  eights := 0
  inner := 0

variable (C : Local p q) (σ : Equiv.Perm (Fin p))

local notation "e" => Equiv.sumCongr σ (Equiv.refl (Fin q))

theorem moved_touch (i j : Fin p ⊕ Fin q) : (C.moved σ).touch i j = C.touch (e i) (e j) := by
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem moved_high (i : Fin p ⊕ Fin q) : (C.moved σ).high i = C.high (e i) := rfl

theorem moved_left (i : Fin p ⊕ Fin q) : (e i).isLeft = i.isLeft := by
  rcases i with i | i <;> rfl

theorem count_move (P Q : Fin p ⊕ Fin q → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i ↔ Q (e i)) : (univ.filter P).card = (univ.filter Q).card := by
  rw [card_filter, card_filter]
  exact (sum_congr rfl fun i _ => by simp only [h]).trans
    (Equiv.sum_comp e fun i => if Q i then 1 else 0)

theorem moved_contacts (i : Fin p ⊕ Fin q) : (C.moved σ).contacts i = C.contacts (e i) :=
  count_move σ _ _ fun j => by rw [moved_touch]

theorem moved_marked (i : Fin p ⊕ Fin q) : (C.moved σ).marked i = C.marked (e i) :=
  count_move σ _ _ fun j => by rw [moved_touch, moved_high]

theorem moved_shared (i j : Fin p ⊕ Fin q) : (C.moved σ).shared i j = C.shared (e i) (e j) :=
  count_move σ _ _ fun k => by rw [moved_touch, moved_touch]

theorem moved_highs : (C.moved σ).highs = C.highs := count_move σ _ _ fun i => by rw [moved_high]

theorem moved_flagged (i : Fin p ⊕ Fin q) : (C.moved σ).flagged i ↔ C.flagged (e i) := Iff.rfl

theorem moved_crossings : (C.moved σ).crossings = C.crossings := by
  rw [crossings, crossings, card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Equiv.sum_comp σ fun i => ∑ j, if C.cross i j = true then 1 else 0

theorem moved_number (c : Nat) : (C.moved σ).number c = C.number c :=
  count_move σ _ _ fun i => by rw [moved_flagged, moved_contacts]

theorem moved_weight (c : Nat) : (C.moved σ).weight c = C.weight c := by
  rw [weight, weight]
  refine (sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp e fun i => if C.flagged i ∧ C.contacts i = c then C.marked i else 0)
  simp only [moved_flagged, moved_contacts, moved_marked]

theorem moved_product : (C.moved σ).product = C.product := by
  rw [product, product]
  exact (sum_congr rfl fun i _ => by rw [moved_contacts, moved_marked]).trans
    (Equiv.sum_comp e fun i => C.contacts i * C.marked i)

theorem moved_profile : (C.moved σ).profile = C.profile := by
  simp only [profile, moved_highs, moved_crossings, moved_product, moved_number, moved_weight]

variable {C} {h m a : Nat}

theorem Valid.rows (V : C.Valid h m a) : (C.moved σ).rowsFine = true := by
  rw [rowsFine, decide_eq_true_eq, moved_crossings]
  refine ⟨V.cap, fun s => ?_⟩
  set t := univ.filter fun j : Fin q => ∀ i ∈ s, (C.moved σ).cross i j = false with ht
  have := V.six ((s.map σ.toEmbedding).disjSum t) (by
    intro i hi j hj
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · obtain ⟨k, hk, rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hi)
      exact (mem_filter.mp (inr_mem_disjSum.mp hj)).2 k hk
    · obtain ⟨k, hk, rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hj)
      exact (mem_filter.mp (inr_mem_disjSum.mp hi)).2 k hk
    · rfl)
  rwa [card_disjSum, card_map] at this

theorem Valid.fine (V : C.Valid h m a) : (C.moved σ).fine = true := by
  rw [Local.fine, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
    decide_eq_true_eq]
  refine ⟨⟨fun i hi => ?_, fun b hb => ?_⟩, fun i j ne side => ?_⟩
  · rw [moved_contacts]; exact V.met _ hi
  · rw [moved_crossings, count_move σ (fun i => i.isLeft = !b ∧ (C.moved σ).contacts i = 1)
        (fun i => i.isLeft = !b ∧ C.contacts i = 1) (fun i => by rw [moved_contacts, moved_left]),
      count_move σ (fun i => i.isLeft = b ∧ (C.moved σ).high i = true)
        (fun i => i.isLeft = b ∧ C.high i = true) (fun i => by rw [moved_high, moved_left])]
    exact V.side b hb
  · rw [moved_shared]
    exact V.pair _ _ (fun h => ne ((e).injective h)) (by rw [moved_left, moved_left]; exact side)

end Local

theorem rows_same {p q : Nat} {C D : Local p q} (h : C.cross = D.cross) : C.rowsFine = D.rowsFine := by
  cases C; cases D
  cases h
  rfl

theorem mem_rowsFrom {top : Nat} : ∀ (n s : Nat) (l : List Nat), l.length = n →
    (s :: l).Pairwise (· ≤ ·) → (∀ x ∈ l, x < top) → l ∈ rowsFrom top n s
  | 0, s, l, hl, _, _ => by rw [List.length_eq_zero_iff.mp hl]; simp [rowsFrom]
  | n + 1, s, [], hl, _, _ => by simp at hl
  | n + 1, s, x :: l, hl, hs, ht => by
    rw [rowsFrom, List.mem_flatMap]
    have sx : s ≤ x := (List.pairwise_cons.mp hs).1 x (by simp)
    have xt : x < top := ht x (by simp)
    refine ⟨x, List.mem_range'_1.mpr ⟨sx, by omega⟩, List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
    exact mem_rowsFrom n x l (by simpa using hl) (List.pairwise_cons.mp hs).2 fun y hy =>
      ht y (by simp [hy])

theorem rows_of_shape {p q : Nat} {known : List Nat → Bool}
    (h : shapeCheck p q known = true) (l : List Nat) (hl : l.length = p) (hs : l.Pairwise (· ≤ ·))
    (ht : ∀ x ∈ l, x < 2 ^ q) : rowsCheck p q known l = true := by
  rw [shapeCheck, List.all_eq_true] at h
  exact h _ (List.mem_map.mpr ⟨l, mem_rowsFrom p 0 l hl
    (List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _, hs⟩) ht, rfl⟩)

theorem known_profile {p q : Nat} {known : List Nat → Bool}
    (check : shapeCheck p q known = true) {C : Local p q} {h m a : Nat} (V : C.Valid h m a) :
    known C.profile = true := by
  let mask : Fin p → Nat := fun i => Nat.ofBits (C.cross i)
  let σ := Tuple.sort mask
  let H := Nat.ofBits fun k => (C.moved σ).high (finSumFinEquiv.symm k)
  have hH : H < 2 ^ (p + q) := Nat.ofBits_lt_two_pow _
  have sorted : (List.ofFn (mask ∘ σ)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_ofFn]
    exact fun i j ij => Tuple.monotone_sort mask ij.le
  have same : ∀ X, (∀ i, (build p q (List.ofFn (mask ∘ σ)) X).cross i = (C.moved σ).cross i) := by
    intro X i
    funext j
    change ((List.ofFn (mask ∘ σ)).getD i 0).testBit j = _
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    exact Nat.testBit_ofBits_lt _ _ j.2
  have eq : build p q (List.ofFn (mask ∘ σ)) H = C.moved σ := by
    have c : (build p q (List.ofFn (mask ∘ σ)) H).cross = (C.moved σ).cross := funext (same H)
    have d : (build p q (List.ofFn (mask ∘ σ)) H).high = (C.moved σ).high := by
      funext i
      rcases i with i | j
      · change H.testBit i = _
        rw [Nat.testBit_ofBits_lt _ _ (show (i : Nat) < p + q by omega)]
        congr 1
        rw [Equiv.symm_apply_eq]; ext; simp
      · change H.testBit (p + j) = _
        rw [Nat.testBit_ofBits_lt _ _ (show p + (j : Nat) < p + q by omega)]
        congr 1
        rw [Equiv.symm_apply_eq]; ext; simp
    calc build p q (List.ofFn (mask ∘ σ)) H =
        ⟨(build p q (List.ofFn (mask ∘ σ)) H).cross, (build p q (List.ofFn (mask ∘ σ)) H).high, 0, 0⟩ := rfl
      _ = ⟨(C.moved σ).cross, (C.moved σ).high, 0, 0⟩ := by rw [c, d]
      _ = _ := rfl
  have r := rows_of_shape check (List.ofFn (mask ∘ σ)) (by simp) sorted (by
    intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    exact Nat.ofBits_lt_two_pow _)
  have row : (build p q (List.ofFn (mask ∘ σ)) 0).rowsFine = (C.moved σ).rowsFine := by
    have c : (build p q (List.ofFn (mask ∘ σ)) 0).cross = (C.moved σ).cross := funext (same 0)
    exact rows_same c
  rw [rowsCheck, row, V.rows σ, Bool.not_true, Bool.false_or, List.all_eq_true] at r
  have := r H (List.mem_range.mpr hH)
  rw [eq, V.fine σ, Bool.not_true, Bool.false_or, Local.moved_profile] at this
  exact this

theorem contacts_five {p q : Nat} (C : Local p q) (hp : p ≤ 5) (hq : q ≤ 5) (i : Fin p ⊕ Fin q) :
    C.contacts i ≤ 5 := by
  rw [Local.contacts, card_filter, Fintype.sum_sum_type]
  rcases i with i | i
  · have : ∑ j : Fin q, (if C.touch (.inl i) (.inr j) = true then 1 else 0) ≤ ∑ _j : Fin q, 1 :=
      sum_le_sum fun j _ => by split_ifs <;> omega
    have z : ∑ j : Fin p, (if C.touch (.inl i) (.inl j) = true then 1 else 0) = 0 :=
      sum_eq_zero fun j _ => by simp [Local.touch]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  · have : ∑ j : Fin p, (if C.touch (.inr i) (.inl j) = true then 1 else 0) ≤ ∑ _j : Fin p, 1 :=
      sum_le_sum fun j _ => by split_ifs <;> omega
    have z : ∑ j : Fin q, (if C.touch (.inr i) (.inr j) = true then 1 else 0) = 0 :=
      sum_eq_zero fun j _ => by simp [Local.touch]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega

theorem priced {p q : Nat} (C : Local p q) (hp : p ≤ 5) (hq : q ≤ 5) (r : Price) :
    ∑ i, (if (C.high i = true) ↔ p + q = 10 then 0
      else r.P (C.contacts i) + C.marked i * r.Q (C.contacts i)) =
    ∑ c ∈ range 6, ((C.number c : Int) * r.P c + C.weight c * r.Q c) := by
  have h : ∀ c, (C.number c : Int) * r.P c + C.weight c * r.Q c =
      ∑ i, if C.flagged i ∧ C.contacts i = c then r.P c + C.marked i * r.Q c else 0 := by
    intro c
    rw [Local.number, Local.weight, card_filter]
    push_cast
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have le := contacts_five C hp hq i
  by_cases f : C.flagged i
  · rw [if_neg f, sum_eq_single (C.contacts i)]
    · rw [if_pos ⟨f, rfl⟩]
    · exact fun c _ ne => if_neg fun q => ne q.2.symm
    · exact fun no => (no (mem_range.mpr (by omega))).elim
  · rw [if_pos (not_not.mp f)]
    exact (sum_eq_zero fun c _ => if_neg fun q => f q.1).symm

theorem worth_value {p q : Nat} (C : Local p q) (hp : p ≤ 5) (hq : q ≤ 5) (r : Price) (h : Nat) :
    worth r h C = amount r h C.profile C.eights C.inner := by
  have product : (∑ i, (C.contacts i : Int) * C.marked i) = (C.product : Nat) := by
    rw [Local.product]; push_cast; rfl
  have list : ∑ c ∈ range 6, ((C.number c : Int) * r.P c + C.weight c * r.Q c) =
      ((List.range 6).map fun c => ((C.profile.getD (4 + c) 0 : Nat) : Int) * r.P c +
        ((C.profile.getD (10 + c) 0 : Nat) : Int) * r.Q c).sum := by
    simp only [sum_range_succ, sum_range_zero, List.range, List.range.loop, List.map, List.sum_cons,
      List.sum_nil]
    simp only [Local.profile, List.getD_cons_succ, List.getD_cons_zero, Nat.reduceAdd]
    ring
  rw [worth, priced C hp hq, list, product]
  rfl

theorem prices_hold (table : List Row) (profiles : List (List Nat))
    (check : priceCheck table profiles = true) : Prices := by
  rw [priceCheck, Bool.and_eq_true, Bool.and_eq_true] at check
  obtain ⟨⟨rows, values⟩, shapes⟩ := check
  intro h m a eight total even
  rw [tableCheck, List.all_eq_true] at rows
  have at_h := rows h (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at at_h
  have at_a := at_h a (List.mem_range.mpr (by omega))
  have parity : (h + a) % 2 = 0 := by
    have := Nat.even_iff.mp even; omega
  rw [decide_eq_true (show 8 ≤ h ∧ h + a ≤ 30 ∧ (h + a) % 2 = 0 from ⟨eight, by omega, parity⟩),
    Bool.not_true, Bool.false_or, List.any_eq_true] at at_a
  obtain ⟨r, hr, good⟩ := at_a
  rw [Bool.and_eq_true, decide_eq_true_eq, rowCheck, decide_eq_true_eq] at good
  obtain ⟨⟨rfl, rfl⟩, neg⟩ := good
  have hm : 30 - r.h - r.a = m := by omega
  rw [hm] at neg
  refine ⟨r.price, r.bound, neg, fun p q C V => ?_⟩
  have small : p ≤ 5 ∧ q ≤ 5 ∧ 0 < p := by have := V.size; omega
  have shape : (p, q) ∈ [(5, 5), (5, 4), (5, 3), (4, 4)] := by
    rcases V.size with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have known := known_profile (List.all_eq_true.mp shapes _ shape) V
  have mem : C.profile ∈ profiles := by
    rw [Std.HashSet.contains_ofList] at known
    exact List.contains_iff_mem.mp known
  rw [List.all_eq_true] at values
  have all := values _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  change (List.all _ _) = true at all
  have one := List.all_eq_true.mp all _ mem
  rw [valueCheck, List.all_eq_true] at one
  have tens := V.tens; have low := V.low; have nines := V.nines; have within := V.within
  have arcs := V.arcs; have floor := V.floor
  have d : p + q ≤ 10 := by omega
  have big := one C.eights (List.mem_range.mpr (by omega))
  have inner : (270 + r.h + 2 * C.eights + 2 * C.crossings - (18 * (p + q) + 2 * C.highs + r.a)) / 2 =
      C.inner := by omega
  change (!decide (C.highs + (if p + q = 10 then 1 else 0) ≤ r.h ∧
      C.eights + (if p + q = 8 then 1 else 0) ≤ r.a ∧
      p + q + (if p + q = 9 then 1 else 0) ≤ C.highs + C.eights + (30 - r.h - r.a) ∧
      C.highs + C.eights ≤ p + q ∧ least (p + q) ≤
        (270 + r.h + 2 * C.eights + 2 * C.crossings - (18 * (p + q) + 2 * C.highs + r.a)) / 2) ||
    decide (amount r.price r.h C.profile C.eights
      ((270 + r.h + 2 * C.eights + 2 * C.crossings - (18 * (p + q) + 2 * C.highs + r.a)) / 2) ≤
        r.bound (p + q))) = true at big
  rw [inner, hm, decide_eq_true ⟨tens, low, nines, within, by
      unfold least
      have := V.size
      split_ifs with h₁ h₂
      · exact floor.1 h₁
      · exact floor.2.1 h₂
      · exact floor.2.2 (by omega)⟩, Bool.not_true, Bool.false_or, decide_eq_true_eq] at big
  rw [worth_value C small.1 small.2.1]
  exact big

#print axioms prices_hold

end Ramsey112
