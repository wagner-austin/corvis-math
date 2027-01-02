import problems.erdos_112.Valid

namespace Ramsey112

open Finset Ramsey112.High Ramsey112.Count

namespace View

variable {G : Oriented 30} {v : Fin 30} {p q : Nat} {C : Local p q} {σ : Fin p ⊕ Fin q → Fin 30}

theorem swap (f g : Fin 30 → Int) :
    ∑ x, f x * ∑ y, (a G x y : Int) * g y = ∑ y, g y * ∑ x, (a G y x : Int) * f x := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [a_comm x y]; ring

def solid (G : Oriented 30) (v : Fin 30) : Int :=
  ∑ x, ∑ y, ∑ z, (tri G x y z : Int) * (off G v x * off G v y * off G v z)

def heavy (G : Oriented 30) (v : Fin 30) : Int :=
  ∑ y, (a G v y : Int) * (common G v y * both G v y)

theorem tens_int (x : Fin 30) : (tens G x : Int) = ∑ y, (a G x y : Int) * ten G y := by
  rw [tens]; push_cast; rfl

theorem eights_int (x : Fin 30) : (eights G x : Int) = ∑ y, (a G x y : Int) * eight G y := by
  rw [eights]; push_cast; rfl

theorem number_int : (number G 10 : Int) = ∑ x, (ten G x : Int) := by
  rw [number, card_filter]; push_cast
  exact sum_congr rfl fun x _ => by rw [ten]; push_cast; rfl

theorem through_int (ht : NoTransitive G) (x : Fin 30) :
    ∑ y, ∑ z, (tri G x y z : Int) = 2 * through G x := by
  have := tri_common (G := G) x
  rw [through_eq ht] at this
  exact_mod_cast this

theorem triangles (ht : NoTransitive G) :
    ∑ v, (2 * ((number G 10 : Int) - 3 * tens G v) * through G v + 3 * heavy G v -
      ten G v * solid G v) = 0 := by
  have s : ∀ v, solid G v = ∑ x, 2 * (through G x : Int) -
      3 * ∑ x, (a G v x : Int) * (2 * through G x) +
      3 * ∑ x, ∑ y, (a G v x : Int) * a G v y * (a G x y * common G x y) := fun v => by
    rw [solid, inside_turns ht]; simp only [through_int ht]
  have h₁ := swap (G := G) (fun v => (ten G v : Int)) fun x => 2 * (through G x : Int)
  simp only [← tens_int] at h₁
  have h₂ : ∑ v, (ten G v : Int) * ∑ x, ∑ y, (a G v x : Int) * a G v y * (a G x y * common G x y) =
      ∑ x, heavy G x := by
    simp only [heavy, both, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    push_cast
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun z _ => by rw [a_comm z x, a_comm z y]; ring
  have h₃ : ∑ v, (ten G v : Int) * solid G v = number G 10 * ∑ x, 2 * (through G x : Int) -
      3 * ∑ x, 2 * (through G x : Int) * tens G x + 3 * ∑ x, heavy G x := by
    rw [← h₂, ← h₁, number_int, sum_mul, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [s]; ring
  rw [sum_sub_distrib, h₃, sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_eq_zero fun x _ => by ring

def rate (r : Price) (G : Oriented 30) (x y : Fin 30) : Int :=
  r.P (common G x y) + both G x y * r.Q (common G x y)

theorem common_comm (x y : Fin 30) : common G x y = common G y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem both_comm (x y : Fin 30) : both G x y = both G y x :=
  sum_congr rfl fun _ _ => by ring

def edge (r : Price) (G : Oriented 30) (v : Fin 30) : Int :=
  ∑ y, (a G v y : Int) * (((ten G y : Int) - ten G v) * rate r G v y)

theorem edges (r : Price) : ∑ v, edge r G v = 0 := by
  have h : ∑ v, edge r G v = -∑ v, edge r G v := by
    conv_lhs => simp only [edge]; rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [edge, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [rate, rate, a_comm y x, common_comm y x, both_comm y x]; ring
  omega

theorem eights_tens : ∑ v, ((eight G v : Int) * tens G v - ten G v * eights G v) = 0 := by
  have h := swap (G := G) (fun v => (ten G v : Int)) fun x => (eight G x : Int)
  simp only [← tens_int, ← eights_int] at h
  rw [sum_sub_distrib, h, sub_self]

theorem eights_rest :
    ∑ v, ((eight G v : Int) * (8 - tens G v) - (1 - ten G v) * eights G v) = 0 := by
  have h := swap (G := G) (fun _ => 1) fun x => (eight G x : Int)
  have d : ∀ y, ∑ x, (a G y x : Int) * 1 = degree G y := fun y => by
    rw [degree_sum]; push_cast; simp
  have e : ∀ y, (eight G y : Int) * degree G y = eight G y * 8 := fun y => by
    unfold eight; split_ifs with q <;> simp [q]
  simp only [← eights_int, d, e, one_mul] at h
  have b := eights_tens (G := G)
  have s : ∀ v, (eight G v : Int) * (8 - tens G v) - (1 - ten G v) * eights G v =
      eight G v * 8 - eights G v - (eight G v * tens G v - ten G v * eights G v) := fun v => by ring
  simp only [s]
  rw [sum_sub_distrib, b, sum_sub_distrib, h, sub_self, sub_zero]

def share (r : Price) (G : Oriented 30) (v : Fin 30) : Int :=
  100000 * (2 * ((number G 10 : Int) - 3 * tens G v) * through G v + 3 * heavy G v -
    ten G v * solid G v) + edge r G v +
  r.R * ((eight G v : Int) * (8 - tens G v) - (1 - ten G v) * eights G v) +
  r.B * ((eight G v : Int) * tens G v - ten G v * eights G v)

theorem shares (ht : NoTransitive G) (r : Price) : ∑ v, share r G v = 0 := by
  simp only [share, sum_add_distrib, ← mul_sum]
  rw [triangles ht, edges, eights_rest, eights_tens]
  ring

theorem off_triple (v x y z : Fin 30) :
    (if x ∈ away G v then if y ∈ away G v then if z ∈ away G v then (tri G x y z : Int) else 0 else 0
      else 0) = tri G x y z * (off G v x * off G v y * off G v z) := by
  have square : ∀ z, (a G v z : Int) * (1 - a G v z) = 0 := fun z => by
    rcases a_cases (G := G) v z with h | h <;> simp [h]
  have nv : v ∉ away G v := fun h => (mem_away.mp h).1 rfl
  by_cases xv : x = v
  · subst xv
    simp only [nv, ite_false, tri, off]
    push_cast
    linear_combination (-((a G y z : Int) * a G x z * (1 - a G x x) * (1 - a G x z))) * square y
  by_cases yv : y = v
  · subst yv
    simp only [nv, ite_false, ite_self, tri, off]
    rw [a_comm x y]
    push_cast
    linear_combination (-((a G y z : Int) * a G x z * (1 - a G y y) * (1 - a G y z))) * square x
  by_cases zv : z = v
  · subst zv
    simp only [nv, ite_false, ite_self, tri, off]
    rw [a_comm x z, a_comm y z]
    push_cast
    linear_combination (-((a G x y : Int) * a G z y * (1 - a G z z) * (1 - a G z y))) * square x
  have m : ∀ w, w ≠ v → (w ∈ away G v ↔ a G v w = 0) := fun w hw => by
    rw [mem_away, a]; simp [hw]
  simp only [m x xv, m y yv, m z zv]
  unfold off
  rcases a_cases (G := G) v x with h | h <;> rcases a_cases (G := G) v y with h' | h' <;>
    rcases a_cases (G := G) v z with h'' | h'' <;> simp [h, h', h'']

theorem solid_away (v : Fin 30) :
    solid G v = ∑ x ∈ away G v, ∑ y ∈ away G v, ∑ z ∈ away G v, (tri G x y z : Int) := by
  have pull : ∀ f : Fin 30 → Int, ∑ x ∈ away G v, f x = ∑ x, if x ∈ away G v then f x else 0 :=
    fun f => by rw [sum_ite_mem, univ_inter]
  rw [solid, pull]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ away G v
  · simp only [hx, ite_true]
    rw [pull]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ away G v
    · simp only [hy, ite_true]
      rw [pull]
      exact sum_congr rfl fun z _ => by have := off_triple (G := G) v x y z; simpa [hx, hy] using this.symm
    · simp only [hy, ite_false]
      exact sum_eq_zero fun z _ => by have := off_triple (G := G) v x y z; simpa [hx, hy] using this.symm
  · simp only [hx, ite_false]
    exact sum_eq_zero fun y _ => sum_eq_zero fun z _ => by
      have := off_triple (G := G) v x y z; simpa [hx] using this.symm

theorem Sees.table (V : Sees G v C σ) (hc : Candidate G) (table : Table) (h : degree G v = 10) :
    58 ≤ C.inner ∧ 494 + gain C.inner - 7 * C.inner ≤ solid G v ∧
      2 * (494 + gain C.inner - 7 * C.inner) ≤ solid G v := by
  have ac := away_card (G := G) v
  let e : Fin 19 ↪o Fin 30 := (away G v).orderEmbOfFin (by omega)
  have he : ∀ i, e i ∈ away G v := (away G v).orderEmbOfFin_mem _
  have im : univ.map e.toEmbedding = away G v := by
    apply coe_injective
    simp only [coe_map, coe_univ, Set.image_univ]
    exact (away G v).range_orderEmbOfFin _
  obtain ⟨t₁, t₂⟩ := table G hc v h e.toEmbedding fun i => mem_away.mp (he i)
  have n₁ := ends (induced G e.toEmbedding)
  have c : cut G (away G v) (away G v) = 2 * arcCount (induced G e.toEmbedding) := by
    rw [← n₁]
    conv_lhs => rw [← im]
    simp only [cut, sum_map]
    rfl
  have i := V.inner
  have same : C.inner = arcCount (induced G e.toEmbedding) := by omega
  have n₂ := sum_turns (G := induced G e.toEmbedding) fun x y z => hc.1 (e x) (e y) (e z)
  have s : solid G v = 2 * turns (induced G e.toEmbedding) := by
    rw [solid_away]
    conv_lhs => rw [← im]
    simp only [sum_map]
    exact_mod_cast n₂
  rw [← same] at t₁ t₂
  refine ⟨t₁, ?_, ?_⟩ <;> omega

theorem signed (s t : Nat) (z : Int) : (if t = 10 then (-1 : Int) else 1) *
    (if (decide (s = 10) = true) ↔ t = 10 then 0 else z) =
      (((if s = 10 then 1 else 0 : Nat) : Int) - ((if t = 10 then 1 else 0 : Nat) : Int)) * z := by
  by_cases h₁ : s = 10 <;> by_cases h₂ : t = 10 <;> simp [h₁, h₂]

theorem Sees.edge_eq (V : Sees G v C σ) (r : Price) : (if p + q = 10 then (-1 : Int) else 1) *
    (∑ i, if (C.high i = true) ↔ p + q = 10 then 0
      else r.P (C.contacts i) + C.marked i * r.Q (C.contacts i)) = edge r G v := by
  have h := V.sum (R := Int) fun y => ((ten G y : Int) - ten G v) * rate r G v y
  rw [edge, ← h, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [V.contacts, V.marked, V.high, V.count]
  exact signed _ _ _

theorem last (d t h x hi e w s : Nat) (S g : Int) (r : Price) (E : Int) (_ : s = 0)
    (low : 8 ≤ d) (up : d ≤ 10) (table : d = 10 → 2 * (494 + g - 7 * t) ≤ S) :
    100000 * (2 * ((h : Int) - 3 * hi) * x + 3 * w -
      ((if d = 10 then 1 else 0 : Nat) : Int) * S) + E +
      r.R * (((if d = 8 then 1 else 0 : Nat) : Int) * (8 - hi) -
        (1 - ((if d = 10 then 1 else 0 : Nat) : Int)) * e) +
      r.B * (((if d = 8 then 1 else 0 : Nat) : Int) * hi - ((if d = 10 then 1 else 0 : Nat) : Int) * e) ≤
    100000 * (2 * ((h : Int) - 3 * hi) * x + 3 * w -
      (if d = 10 then 2 * (494 - 7 * (t : Int) + g) else 0)) + E +
      r.R * ((if d = 8 then 8 - (hi : Int) else 0) - (if d = 10 then 0 else (e : Int))) +
      r.B * ((if d = 8 then (hi : Int) else 0) - (if d = 10 then (e : Int) else 0)) := by
  rcases (show d = 8 ∨ d = 9 ∨ d = 10 by omega) with h | h | h <;> subst h
  · simp
  · simp
  · have := table rfl
    norm_num
    linarith

theorem Sees.share_le (V : Sees G v C σ) (hc : Candidate G) (table : Table) (low : 8 ≤ degree G v)
    (up : degree G v ≤ 10) (r : Price) : share r G v ≤ worth r (number G 10) C := by
  have x := V.crossings hc.1
  have hi := V.highs
  have e := V.eights
  have d := V.count
  have w : ∑ i, (C.contacts i : Int) * C.marked i = heavy G v := by
    have h := V.sum (R := Int) fun y => (common G v y : Int) * both G v y
    rw [heavy, ← h]
    exact sum_congr rfl fun i _ => by rw [V.contacts, V.marked]
  have pr := V.edge_eq r
  have pos : 0 ≤ heavy G v := sum_nonneg fun y _ => by positivity
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le pos
  unfold share worth
  rw [w, pr, x, hi, e, d, hn]
  exact last (degree G v) C.inner _ _ _ _ n 0 _ _ r _ rfl low up fun h => (V.table hc table h).2.2

end View

open View

theorem good_statement : GoodStatement := by
  intro none seven l21 l20 table prices G hc
  obtain ⟨low, eight⟩ := high_statement none seven l21 l20 G hc
  change 8 ≤ number G 10 at eight
  refine ⟨low, ?_⟩
  by_contra no
  have cap : ∀ v, degree G v = 10 → through G v ≤ 10 := fun v h => by
    by_contra q
    exact no ⟨v, h, by omega⟩
  have up : ∀ v, degree G v ≤ 10 := fun v => by
    obtain ⟨S, T, _, _, _, h₁, h₂, h₃⟩ := sides hc v
    omega
  obtain ⟨t₁, t₂⟩ := totals low up
  have even : Even (number G 9) := by
    have e := ends G
    simp only [← degree_sum] at e
    rw [Nat.even_iff]
    omega
  obtain ⟨r, M, neg, all⟩ := prices _ _ _ eight t₁ even
  have each : ∀ v, share r G v ≤ M (degree G v) := by
    intro v
    obtain ⟨p, q, C, σ, V⟩ := exists_sees hc (low v)
    refine (V.share_le hc table (low v) (up v) r).trans ?_
    rw [← V.count]
    exact all p q C (V.valid hc low up l21 l20 (cap v) fun h => (V.table hc table h).1)
  have sum : ∑ v, M (degree G v) =
      number G 10 * M 10 + number G 9 * M 9 + number G 8 * M 8 := by
    have : ∀ v, M (degree G v) = (if degree G v = 10 then 1 else 0) * M 10 +
        (if degree G v = 9 then 1 else 0) * M 9 + (if degree G v = 8 then 1 else 0) * M 8 := by
      intro v
      rcases (show degree G v = 8 ∨ degree G v = 9 ∨ degree G v = 10 by
        have := low v; have := up v; omega) with h | h | h <;> simp [h]
    simp only [this, sum_add_distrib, ← sum_mul, number, card_filter]
    push_cast
    rfl
  have := sum_le_sum fun v (_ : v ∈ univ) => each v
  rw [shares hc.1, sum] at this
  omega

#print axioms good_statement

end Ramsey112
