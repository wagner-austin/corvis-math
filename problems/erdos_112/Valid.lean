import problems.erdos_112.View

namespace Ramsey112

open Finset Ramsey112.High Ramsey112.Count

namespace View

variable {G : Oriented 30} {v : Fin 30} {p q : Nat} {C : Local p q} {σ : Fin p ⊕ Fin q → Fin 30}

def number (G : Oriented 30) (d : Nat) : Nat := (univ.filter fun x => degree G x = d).card

theorem Sees.pair (V : Sees G v C σ) (hc : Candidate G) (up : ∀ x, degree G x ≤ 9 + ten G x)
    (i j : Fin p ⊕ Fin q) (ne : i ≠ j) (side : i.isLeft = j.isLeft) :
    C.shared i j ≤ 3 + Local.one (C.high i = true) + Local.one (C.high j = true) := by
  have h := outside_pair hc (fun e => ne (V.inj e)) (by rw [← V.touch]; exact same_side C side)
  have s := V.sum (R := Nat) fun y => a G (σ i) y * a G (σ j) y
  simp only [Nat.cast_id] at s
  have e : C.shared i j = ∑ y, a G v y * (a G (σ i) y * a G (σ j) y) := by
    rw [Local.shared, card_filter, ← s]
    refine sum_congr rfl fun k _ => ?_
    rw [V.touch, V.touch, a, a]
    split_ifs <;> simp_all
  have vi : a G (σ i) v = 1 := by rw [a_comm]; exact a_one ((V.cover _).mpr ⟨i, rfl⟩)
  have vj : a G (σ j) v = 1 := by rw [a_comm]; exact a_one ((V.cover _).mpr ⟨j, rfl⟩)
  have le : ∑ y, (a G v y * (a G (σ i) y * a G (σ j) y) + if y = v then 1 else 0) ≤
      common G (σ i) (σ j) := by
    refine sum_le_sum fun y _ => ?_
    by_cases yv : y = v
    · subst yv; simp [a_self, vi, vj]
    · rw [ite_eq_right yv, add_zero]
      calc _ ≤ 1 * (a G (σ i) y * a G (σ j) y) := Nat.mul_le_mul_right _ (a_le _ _)
        _ = _ := one_mul _
  rw [sum_add_distrib, sum_ite_eq' univ v, ite_eq_left (mem_univ v)] at le
  have hi := up (σ i)
  have hj := up (σ j)
  have oi : ten G (σ i) = Local.one (C.high i = true) := by rw [V.high]; simp [ten, Local.one]
  have oj : ten G (σ j) = Local.one (C.high j = true) := by rw [V.high]; simp [ten, Local.one]
  omega

theorem neighbours (v : Fin 30) (d : Nat) :
    ∑ y, a G v y * (if degree G y = d then 1 else 0) + (if degree G v = d then 1 else 0) ≤
      number G d := by
  have h : ∑ y, (a G v y * (if degree G y = d then 1 else 0) + if y = v then
      (if degree G v = d then 1 else 0) else 0) ≤ ∑ y, if degree G y = d then 1 else 0 := by
    refine sum_le_sum fun y _ => ?_
    by_cases e : y = v
    · subst e; simp [a_self]
    · rw [ite_eq_right e, add_zero]
      calc _ ≤ 1 * _ := Nat.mul_le_mul_right _ (a_le _ _)
        _ = _ := one_mul _
  rwa [sum_add_distrib, sum_ite_eq' univ v, ite_eq_left (mem_univ v), ← card_filter] at h

theorem kinds (low : ∀ x, 8 ≤ degree G x) (up : ∀ x, degree G x ≤ 10) (v : Fin 30) :
    tens G v + nines G v + eights G v = degree G v := by
  rw [tens, nines, eights, ← sum_add_distrib, ← sum_add_distrib, degree_sum]
  refine sum_congr rfl fun y _ => ?_
  have := low y; have := up y
  unfold ten nine eight
  rcases (show degree G y = 8 ∨ degree G y = 9 ∨ degree G y = 10 by omega) with h | h | h <;>
    simp [h]

theorem near_degrees (low : ∀ x, 8 ≤ degree G x) (up : ∀ x, degree G x ≤ 10) (v : Fin 30) :
    ∑ y, a G v y * degree G y + eights G v = 9 * degree G v + tens G v := by
  rw [tens, eights, degree_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  have := low y; have := up y
  unfold ten eight
  rcases (show degree G y = 8 ∨ degree G y = 9 ∨ degree G y = 10 by omega) with h | h | h <;>
    simp [h] <;> omega

theorem side_bound (hc : Candidate G) (up : ∀ x, degree G x ≤ 9 + ten G x) (v : Fin 30)
    {S T : Finset (Fin 30)} (hS : Apart' G S) (card : S.card = 5) (dis : Disjoint S T)
    (mem : ∀ y, adj G v y = true ↔ y ∈ S ∨ y ∈ T) :
    5 + cut G S T + 2 * (29 - degree G v) + (T.filter fun x => ∑ s ∈ S, a G x s = 1).card ≤
      55 + ∑ s ∈ S, ten G s := by
  have vS : ∀ s ∈ S, a G s v = 1 := fun s hs => by rw [a_comm]; exact a_one ((mem s).mpr (.inl hs))
  have near : ∀ y, y ∈ away G v → y ∉ S ∧ y ∉ T := fun y hy => by
    have := (mem_away.mp hy).2
    constructor <;> intro h
    · rw [(mem y).mpr (.inl h)] at this; exact Bool.noConfusion this
    · rw [(mem y).mpr (.inr h)] at this; exact Bool.noConfusion this
  have nv : v ∉ S ∪ (T ∪ away G v) := fun h => by
    have loop := adj_self (G := G) v
    rcases mem_union.mp h with h | h
    · rw [(mem v).mpr (.inl h)] at loop; exact Bool.noConfusion loop
    rcases mem_union.mp h with h | h
    · rw [(mem v).mpr (.inr h)] at loop; exact Bool.noConfusion loop
    · exact (mem_away.mp h).1 rfl
  have d₁ : Disjoint T (away G v) := disjoint_left.mpr fun y h h' => (near y h').2 h
  have d₂ : Disjoint S (T ∪ away G v) := disjoint_left.mpr fun y h h' =>
    (mem_union.mp h').elim (disjoint_left.mp dis h) fun h' => (near y h').1 h
  have all : (univ : Finset (Fin 30)) = insert v (S ∪ (T ∪ away G v)) := by
    ext y
    simp only [mem_univ, mem_insert, mem_union, true_iff]
    by_cases e : y = v
    · exact .inl e
    cases h : adj G v y with
    | false => exact .inr (.inr (.inr (mem_away.mpr ⟨e, h⟩)))
    | true => exact .inr (((mem y).mp h).imp_right .inl)
  have degs : ∑ s ∈ S, degree G s = S.card + (cut G S T + cut G S (away G v)) := by
    have z := cut_apart hS
    have ones : ∑ s ∈ S, a G s v = S.card := by rw [card_eq_sum_ones]; exact sum_congr rfl vS
    have h : ∑ s ∈ S, degree G s =
        ∑ s ∈ S, a G s v + (cut G S S + (cut G S T + cut G S (away G v))) := by
      simp only [degree_sum, cut, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [all, sum_insert nv, sum_union d₂, sum_union d₁]
    omega
  have top : ∑ s ∈ S, degree G s ≤ 45 + ∑ s ∈ S, ten G s := by
    have := sum_le_sum fun s (_ : s ∈ S) => up s
    rw [sum_add_distrib, sum_const, card] at this
    simpa using this
  obtain ⟨few, pos⟩ := sole_five hc (I := T ∪ away G v) hS card d₂.symm
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter d₁)] at few
  have low : ∑ _x ∈ away G v, 2 ≤ ∑ x ∈ away G v,
      (∑ s ∈ S, a G x s + if ∑ s ∈ S, a G x s = 1 then 1 else 0) := sum_le_sum fun x hx => by
    have := pos x (mem_union_right _ hx)
    split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at low
  have c := cut_comm (G := G) S (away G v)
  have ac := away_card (G := G) v
  change _ ≤ cut G (away G v) S + _ at low
  omega

theorem Sees.side (V : Sees G v C σ) (hc : Candidate G) (up : ∀ x, degree G x ≤ 9 + ten G x)
    (b : Bool) (five : (univ.filter fun i : Fin p ⊕ Fin q => i.isLeft = b).card = 5) :
    5 + C.crossings + 2 * (29 - (p + q)) +
      (univ.filter fun i => i.isLeft = !b ∧ C.contacts i = 1).card ≤
    55 + (univ.filter fun i => i.isLeft = b ∧ C.high i = true).card := by
  set s := univ.filter fun i : Fin p ⊕ Fin q => i.isLeft = b with hs
  set t := univ.filter fun i : Fin p ⊕ Fin q => i.isLeft = !b with ht
  have ms : ∀ i, i ∈ s ↔ i.isLeft = b := fun i => by simp [hs]
  have mt : ∀ i, i ∈ t ↔ i.isLeft = !b := fun i => by simp [ht]
  have hS : Apart' G (s.image σ) := V.apart s fun i hi j hj =>
    same_side C (((ms i).mp hi).trans ((ms j).mp hj).symm)
  have dis : Disjoint (s.image σ) (t.image σ) := by
    rw [disjoint_image V.inj]
    refine disjoint_left.mpr fun i hi hj => ?_
    have h₁ := (ms i).mp hi; have h₂ := (mt i).mp hj
    rw [h₁] at h₂; cases b <;> simp at h₂
  have mem : ∀ y, adj G v y = true ↔ y ∈ s.image σ ∨ y ∈ t.image σ := by
    intro y
    rw [V.cover, mem_image, mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i.isLeft = b
      · exact .inl ⟨i, (ms i).mpr h, rfl⟩
      · exact .inr ⟨i, (mt i).mpr (by cases b <;> simp_all), rfl⟩
    · rintro (⟨i, _, h⟩ | ⟨i, _, h⟩) <;> exact ⟨i, h⟩
  have row : ∀ i, i ∈ t → ∑ x ∈ s.image σ, a G (σ i) x = C.contacts i := by
    intro i hi
    rw [sum_image fun i _ j _ h => V.inj h, Local.contacts, card_filter, hs, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j.isLeft = b
    · rw [ite_eq_left h, V.touch, a]
    · have e : i.isLeft = j.isLeft := by
        rw [(mt i).mp hi]; cases b <;> simp_all
      rw [ite_eq_right h, same_side C e]; simp
  have cr : cut G (s.image σ) (t.image σ) = C.crossings := by
    rw [cut_comm, cut, sum_image fun i _ j _ h => V.inj h, sum_congr rfl row]
    exact (half C).2 (!b)
  have single : ((t.image σ).filter fun x => ∑ y ∈ s.image σ, a G x y = 1).card =
      (univ.filter fun i => i.isLeft = !b ∧ C.contacts i = 1).card := by
    rw [filter_image, card_image_of_injective _ V.inj, ht, filter_filter]
    refine congrArg card (filter_congr fun i _ => and_congr_right fun h => ?_)
    rw [row i ((mt i).mpr h)]
  have hi : ∑ x ∈ s.image σ, ten G x =
      (univ.filter fun i => i.isLeft = b ∧ C.high i = true).card := by
    rw [sum_image fun i _ j _ h => V.inj h, ← filter_filter, card_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [V.high, ten]; simp
  have := side_bound hc up v hS (by rw [card_image_of_injective _ V.inj]; exact five) dis mem
  rw [cr, single, hi, ← V.count] at this
  exact this

theorem totals (low : ∀ x, 8 ≤ degree G x) (up : ∀ x, degree G x ≤ 10) :
    number G 10 + number G 9 + number G 8 = 30 ∧
      ∑ x, degree G x + number G 8 = 270 + number G 10 := by
  constructor
  · have : ∑ x : Fin 30, ((if degree G x = 10 then 1 else 0) + (if degree G x = 9 then 1 else 0) +
        (if degree G x = 8 then 1 else 0)) = ∑ _x : Fin 30, 1 := sum_congr rfl fun x _ => by
      have := low x; have := up x
      split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter] at this
    simpa [number] using this
  · have : ∑ x, (degree G x + if degree G x = 8 then 1 else 0) =
        ∑ x, (9 + if degree G x = 10 then 1 else 0) := sum_congr rfl fun x _ => by
      have := low x; have := up x
      split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter] at this
    simpa [number] using this

theorem Sees.arcs (V : Sees G v C σ) (ht : NoTransitive G) (low : ∀ x, 8 ≤ degree G x)
    (up : ∀ x, degree G x ≤ 10) : 2 * C.inner + 18 * (p + q) + 2 * C.highs + number G 8 =
      270 + number G 10 + 2 * C.eights + 2 * C.crossings := by
  have h := inside_arcs (G := G) v
  have n := near_degrees low up v
  have t := (totals low up).2
  have c := through_eq ht v
  have x := V.crossings ht
  have i := V.inner
  have hi := V.highs
  have e := V.eights
  have d := V.count
  have h' : cut G (away G v) (away G v) + 2 * ∑ y, a G v y * degree G y =
      ∑ x, degree G x + ∑ y, a G v y * common G v y := by exact_mod_cast h
  omega

theorem Sees.valid (V : Sees G v C σ) (hc : Candidate G) (low : ∀ x, 8 ≤ degree G x)
    (up : ∀ x, degree G x ≤ 10) (l21 : Least 21 4 77) (l20 : Least 20 4 68)
    (cap : degree G v = 10 → through G v ≤ 10)
    (l19 : degree G v = 10 → 58 ≤ C.inner) : C.Valid (number G 10) (number G 9) (number G 8) := by
  have up' : ∀ x, degree G x ≤ 9 + ten G x := fun x => by
    have := up x; unfold ten; split_ifs <;> omega
  have d := V.count
  have ac := away_card (G := G) v
  have k := kinds low up v
  have n10 := neighbours (G := G) v 10
  have n9 := neighbours (G := G) v 9
  have n8 := neighbours (G := G) v 8
  change tens G v + _ ≤ _ at n10
  change nines G v + _ ≤ _ at n9
  change View.eights G v + _ ≤ _ at n8
  have hi := V.highs
  have e := V.eights
  have i := V.inner
  refine ⟨V.size, fun h => ?_, V.six hc, V.side hc up', V.met hc, V.pair hc up', ?_, ?_, ?_, ?_,
    V.arcs hc.1 low up, ?_, fun h => ?_, fun h => ?_⟩
  · rw [V.crossings hc.1]; exact cap (by omega)
  · rw [hi, d]; exact n10
  · rw [e, d]; exact n8
  · rw [hi, e, d]
    change _ + (if _ then 1 else 0) ≤ _
    omega
  · omega
  · exact fun h => l19 (by omega)
  · have := bound l20 hc v (by omega); omega
  · have := bound l21 hc v (by omega); omega

end View

end Ramsey112
