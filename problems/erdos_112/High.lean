import problems.erdos_112.HighStatement
import problems.erdos_112.Removed

namespace Ramsey112

open Finset

namespace High

section General

variable {n : Nat} (G : Oriented n)

def a (x y : Fin n) : Nat := if adj G x y = true then 1 else 0

def cut (s t : Finset (Fin n)) : Nat := ∑ x ∈ s, ∑ y ∈ t, a G x y

def out (v : Fin n) : Finset (Fin n) := univ.filter fun x => G.arc v x = true
def into (v : Fin n) : Finset (Fin n) := univ.filter fun x => G.arc x v = true
def away (v : Fin n) : Finset (Fin n) := univ.filter fun x => x ≠ v ∧ adj G v x = false

def Apart' (s : Finset (Fin n)) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj G x y = false

variable {G}

theorem a_comm (x y : Fin n) : a G x y = a G y x := by rw [a, a, adj_comm]
theorem a_self (x : Fin n) : a G x x = 0 := by simp [a, adj_self]
theorem a_one {x y : Fin n} (h : adj G x y = true) : a G x y = 1 := by simp [a, h]
theorem a_zero {x y : Fin n} (h : adj G x y = false) : a G x y = 0 := by simp [a, h]

theorem cut_comm (s t : Finset (Fin n)) : cut G s t = cut G t s := by
  rw [cut, sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => a_comm _ _

theorem a_split (x y : Fin n) :
    a G x y = (if G.arc x y = true then 1 else 0) + (if G.arc y x = true then 1 else 0) := by
  have h := G.asymmetric x y
  unfold a adj
  revert h
  cases G.arc x y <;> cases G.arc y x <;> simp

theorem degree_sum (v : Fin n) : degree G v = ∑ y, a G v y := by
  rw [degree_eq, card_filter, card_filter, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => (a_split v y).symm

theorem ends (H : Oriented n) : ∑ x, ∑ y, a H x y = 2 * arcCount H := by
  have h₁ : arcCount H = ∑ x, ∑ y, if H.arc x y = true then 1 else 0 := by
    rw [arcCount, card_filter, Fintype.sum_prod_type]
  have h₂ : arcCount H = ∑ x, ∑ y, if H.arc y x = true then 1 else 0 := by rw [h₁, sum_comm]
  simp only [a_split, sum_add_distrib]
  omega

theorem mem_out {v x : Fin n} : x ∈ out G v ↔ G.arc v x = true := by simp [out]
theorem mem_into {v x : Fin n} : x ∈ into G v ↔ G.arc x v = true := by simp [into]
theorem mem_away {v x : Fin n} : x ∈ away G v ↔ x ≠ v ∧ adj G v x = false := by simp [away]

theorem adj_out {v x : Fin n} (h : x ∈ out G v) : adj G v x = true := by
  simp [adj, mem_out.mp h]
theorem adj_into {v x : Fin n} (h : x ∈ into G v) : adj G v x = true := by
  simp [adj, mem_into.mp h]

theorem out_apart (ht : NoTransitive G) (v : Fin n) : Apart' G (out G v) := fun _ hx _ hy _ =>
  adj_false.mpr ⟨same_out ht (mem_out.mp hx) (mem_out.mp hy),
    same_out ht (mem_out.mp hy) (mem_out.mp hx)⟩

theorem into_apart (ht : NoTransitive G) (v : Fin n) : Apart' G (into G v) := fun _ hx _ hy _ =>
  adj_false.mpr ⟨same_in ht (mem_into.mp hx) (mem_into.mp hy),
    same_in ht (mem_into.mp hy) (mem_into.mp hx)⟩

theorem Apart'.insert {s : Finset (Fin n)} {v : Fin n} (h : Apart' G s)
    (hv : ∀ x ∈ s, adj G v x = false) : Apart' G (insert v s) := by
  intro x hx y hy ne
  rcases mem_insert.mp hx with e | mx <;> rcases mem_insert.mp hy with e' | my
  · exact (ne (e.trans e'.symm)).elim
  · exact e ▸ hv y my
  · rw [adj_comm]; exact e' ▸ hv x mx
  · exact h x mx y my ne

theorem clique (ht : NoTransitive G) {K : Finset (Fin n)}
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj G x y = true) : K.card ≤ 3 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simp
  have one : ∀ s : Finset (Fin n), Apart' G s → (s ∩ K).card ≤ 1 := by
    intro s hs
    rw [card_le_one]
    intro x hx y hy
    by_contra ne
    have p := hs x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 ne
    rw [hK x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 ne] at p
    exact Bool.noConfusion p
  have sub : K ⊆ insert w (out G w ∩ K ∪ into G w ∩ K) := by
    intro x hx
    by_cases e : x = w
    · exact e ▸ mem_insert_self _ _
    refine mem_insert_of_mem ?_
    have := hK w hw x hx (Ne.symm e)
    rw [adj, Bool.or_eq_true] at this
    rcases this with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_out.mpr h, hx⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_into.mpr h, hx⟩)
  have h₁ := card_le_card sub
  have h₂ := card_insert_le w (out G w ∩ K ∪ into G w ∩ K)
  have h₃ := card_union_le (out G w ∩ K) (into G w ∩ K)
  have h₄ := one _ (out_apart ht w)
  have h₅ := one _ (into_apart ht w)
  omega

theorem restrict {k m : Nat} (w : Finset (Fin n)) (hw : w.card = m) :
    ∃ H : Oriented m, (NoTransitive G → NoTransitive H) ∧
      ((∀ t ⊆ w, Apart' G t → t.card ≤ k) → Few H k) ∧ cut G w w = 2 * arcCount H := by
  let e : Fin m ↪o Fin n := w.orderEmbOfFin hw
  have he : ∀ i, e i ∈ w := w.orderEmbOfFin_mem hw
  have im : univ.map e.toEmbedding = w := by
    apply coe_injective
    simp only [coe_map, coe_univ, Set.image_univ]
    exact w.range_orderEmbOfFin hw
  let H : Oriented m := ⟨fun x y => G.arc (e x) (e y), fun x y => G.asymmetric (e x) (e y)⟩
  refine ⟨H, fun ht x y z => ht (e x) (e y) (e z), ?_, ?_⟩
  · intro few s hn hs
    have := few (s.toFinset.map e.toEmbedding) (fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_map.mp hx
        exact he i) (by
        intro x hx y hy ne
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
        obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
        have ij : i ≠ j := fun h => ne (h ▸ rfl)
        exact adj_false.mpr ⟨hs i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) ij,
          hs j (List.mem_toFinset.mp hj) i (List.mem_toFinset.mp hi) ij.symm⟩)
    rwa [card_map, List.toFinset_card_of_nodup hn] at this
  · rw [← ends H]
    conv_lhs => rw [← im]
    simp only [cut, sum_map]
    rfl

theorem parts (v : Fin n) : (univ : Finset (Fin n)) = insert v (out G v ∪ (into G v ∪ away G v)) := by
  ext x
  simp only [mem_univ, mem_insert, mem_union, mem_out, mem_into, mem_away, true_iff, adj_false]
  by_cases e : x = v
  · exact .inl e
  · refine .inr ?_
    cases h : G.arc v x <;> cases h' : G.arc x v <;> simp_all

theorem sum_parts (v : Fin n) (f : Fin n → Nat) :
    ∑ x, f x = f v + (∑ x ∈ out G v, f x + (∑ x ∈ into G v, f x + ∑ x ∈ away G v, f x)) := by
  have d₁ : Disjoint (into G v) (away G v) := disjoint_left.mpr fun x hx hy => by
    have := adj_into hx
    rw [(mem_away.mp hy).2] at this
    exact Bool.noConfusion this
  have d₂ : Disjoint (out G v) (into G v ∪ away G v) := disjoint_left.mpr fun x hx hy => by
    rcases mem_union.mp hy with h | h
    · have := G.asymmetric v x (mem_out.mp hx)
      rw [mem_into.mp h] at this
      exact Bool.noConfusion this
    · have := adj_out hx
      rw [(mem_away.mp h).2] at this
      exact Bool.noConfusion this
  have d₃ : v ∉ out G v ∪ (into G v ∪ away G v) := fun h => by
    have loop := adj_self (G := G) v
    rcases mem_union.mp h with h | h
    · rw [adj_out h] at loop; exact Bool.noConfusion loop
    rcases mem_union.mp h with h | h
    · rw [adj_into h] at loop; exact Bool.noConfusion loop
    · exact (mem_away.mp h).1 rfl
  rw [parts (G := G) v, sum_insert d₃, sum_union d₂, sum_union d₁]

theorem cut_apart {s : Finset (Fin n)} (h : Apart' G s) : cut G s s = 0 :=
  sum_eq_zero fun x hx => sum_eq_zero fun y hy => by
    by_cases e : x = y
    · exact e ▸ a_self x
    · exact a_zero (h x hx y hy e)

theorem sum_degree (v : Fin n) (s : Finset (Fin n)) :
    ∑ x ∈ s, degree G x = ∑ x ∈ s, a G x v + (cut G s (out G v) + (cut G s (into G v) +
      cut G s (away G v))) := by
  simp only [degree_sum, cut, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_parts v _

theorem balance (ht : NoTransitive G) (v : Fin n) {S T : Finset (Fin n)}
    (h : (S = out G v ∧ T = into G v) ∨ (S = into G v ∧ T = out G v)) :
    cut G (away G v) (away G v) + 2 * S.card + 2 * cut G (away G v) S + 2 * ∑ x ∈ T, degree G x =
      ∑ x, degree G x := by
  have total := sum_parts (G := G) v (degree G)
  have dv := degree_sum (G := G) v
  rw [sum_parts (G := G) v (a G v), a_self] at dv
  have so := sum_degree (G := G) v (out G v)
  have si := sum_degree (G := G) v (into G v)
  have sa := sum_degree (G := G) v (away G v)
  have o₁ : ∑ x ∈ out G v, a G x v = (out G v).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun x hx => by rw [a_comm]; exact a_one (adj_out hx)
  have i₁ : ∑ x ∈ into G v, a G x v = (into G v).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun x hx => by rw [a_comm]; exact a_one (adj_into hx)
  have w₁ : ∑ x ∈ away G v, a G x v = 0 :=
    sum_eq_zero fun x hx => by rw [a_comm]; exact a_zero (mem_away.mp hx).2
  have o₂ : ∑ x ∈ out G v, a G v x = (out G v).card := by
    rw [← o₁]; exact sum_congr rfl fun x _ => a_comm _ _
  have i₂ : ∑ x ∈ into G v, a G v x = (into G v).card := by
    rw [← i₁]; exact sum_congr rfl fun x _ => a_comm _ _
  have w₂ : ∑ x ∈ away G v, a G v x = 0 := by
    rw [← w₁]; exact sum_congr rfl fun x _ => a_comm _ _
  have z₁ := cut_apart (out_apart ht v)
  have z₂ := cut_apart (into_apart ht v)
  have c₁ := cut_comm (G := G) (out G v) (into G v)
  have c₂ := cut_comm (G := G) (out G v) (away G v)
  have c₃ := cut_comm (G := G) (into G v) (away G v)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end General

section Thirty

variable {G : Oriented 30}

theorem five (hc : Candidate G) {s : Finset (Fin 30)} (h : Apart' G s) : s.card ≤ 5 :=
  card_le_five hc.2 s fun x hx y hy ne => (adj_false.mp (h x hx y hy ne)).1

theorem away_four (hc : Candidate G) (v : Fin 30) {t : Finset (Fin 30)} (ht : t ⊆ away G v)
    (h : Apart' G t) : t.card ≤ 4 := by
  have := five hc (h.insert (v := v) fun x hx => (mem_away.mp (ht hx)).2)
  rw [card_insert_of_notMem fun e => (mem_away.mp (ht e)).1 rfl] at this
  omega

theorem away_card (v : Fin 30) : (away G v).card + degree G v = 29 := by
  have h := sum_parts (G := G) v fun _ => 1
  have d := degree_eq (G := G) v
  simp only [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at h
  change degree G v = (out G v).card + (into G v).card at d
  omega

theorem pair_apart {x y : Fin 30} (h : adj G x y = false) : Apart' G {x, y} := by
  intro p hp q hq ne
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact (ne rfl).elim
  · exact h
  · rw [adj_comm]; exact h
  · exact (ne rfl).elim

theorem join {S : Finset (Fin 30)} (hS : Apart' G S) {x y : Fin 30} (h : adj G x y = false)
    (hx : ∀ s ∈ S, adj G x s = false) (hy : ∀ s ∈ S, adj G y s = false) :
    Apart' G (insert x (insert y S)) :=
  (hS.insert hy).insert fun z hz => (mem_insert.mp hz).elim (fun e => e ▸ h) (hx z)

theorem card_join {S : Finset (Fin 30)} {x y : Fin 30} (hx : x ∉ S) (hy : y ∉ S) (ne : x ≠ y) :
    (insert x (insert y S)).card = S.card + 2 := by
  rw [card_insert_of_notMem (by simp [ne, hx]), card_insert_of_notMem hy]

theorem touch_five (hc : Candidate G) {S I : Finset (Fin 30)} (hS : Apart' G S) (card : S.card = 5)
    (dis : Disjoint I S) : 2 * I.card ≤ cut G I S + 10 := by
  classical
  let c : Fin 30 → Nat := fun x => ∑ s ∈ S, a G x s
  let P := I.filter fun x => c x = 1
  have pos : ∀ x ∈ I, 1 ≤ c x := by
    intro x hx
    by_contra h
    have z : ∑ s ∈ S, a G x s = 0 := by change ¬ 1 ≤ ∑ s ∈ S, a G x s at h; omega
    have := five hc (hS.insert (v := x) fun s hs => by
      have := (sum_eq_zero_iff.mp z) s hs
      by_contra t
      rw [a_one (by simpa using t)] at this
      omega)
    rw [card_insert_of_notMem (disjoint_left.mp dis hx)] at this
    omega
  have sole : ∀ s ∈ S, (P.filter fun x => adj G x s = true).card ≤ 2 := by
    intro s hs
    set K := P.filter fun x => adj G x s = true with hKdef
    have mem : ∀ x ∈ K, x ∈ I ∧ adj G x s = true ∧ ∀ t ∈ S.erase s, adj G x t = false := by
      intro x hx
      obtain ⟨hp, hxs⟩ := mem_filter.mp hx
      obtain ⟨hi, one⟩ := mem_filter.mp hp
      refine ⟨hi, hxs, fun t ht => ?_⟩
      change ∑ s ∈ S, a G x s = 1 at one
      rw [← add_sum_erase _ _ hs, a_one hxs] at one
      have := (sum_eq_zero_iff.mp (show ∑ s ∈ S.erase s, a G x s = 0 by omega)) t ht
      by_contra q
      rw [a_one (by simpa using q)] at this
      omega
    have hK : ∀ x ∈ insert s K, ∀ y ∈ insert s K, x ≠ y → adj G x y = true := by
      intro x hx y hy ne
      rcases mem_insert.mp hx with e | mx <;> rcases mem_insert.mp hy with e' | my
      · exact (ne (e.trans e'.symm)).elim
      · rw [e, adj_comm]; exact (mem y my).2.1
      · rw [e']; exact (mem x mx).2.1
      · by_contra q
        have q : adj G x y = false := by simpa using q
        have sub : Apart' G (S.erase s) := fun p hp r hr => hS p (mem_of_mem_erase hp) r
          (mem_of_mem_erase hr)
        have h := five hc (join sub q (mem x mx).2.2 (mem y my).2.2)
        rw [card_join (fun h => disjoint_left.mp dis (mem x mx).1 (mem_of_mem_erase h))
          (fun h => disjoint_left.mp dis (mem y my).1 (mem_of_mem_erase h)) ne,
          card_erase_of_mem hs] at h
        omega
    have h := clique hc.1 hK
    rw [card_insert_of_notMem fun h => disjoint_left.mp dis (mem s h).1 hs] at h
    omega
  have few : P.card ≤ 10 := by
    have cover : P ⊆ S.biUnion fun s => P.filter fun x => adj G x s = true := by
      intro x hx
      obtain ⟨hi, one⟩ := mem_filter.mp hx
      have ne : ∑ s ∈ S, a G x s ≠ 0 := by change ∑ s ∈ S, a G x s = 1 at one; omega
      obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero ne
      refine mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨hx, ?_⟩⟩
      by_contra q
      exact h (a_zero (by simpa using q))
    have h₁ := card_le_card cover
    have h₂ := card_biUnion_le_card_mul S (fun s => P.filter fun x => adj G x s = true) 2 sole
    omega
  have low : ∑ _x ∈ I, 2 ≤ ∑ x ∈ I, (c x + if c x = 1 then 1 else 0) := sum_le_sum fun x hx => by
    have := pos x hx
    split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at low
  change I.card * 2 ≤ cut G I S + P.card at low
  omega

theorem touch_four (hc : Candidate G) {S I : Finset (Fin 30)} (hS : Apart' G S) (card : S.card = 4)
    (dis : Disjoint I S) : I.card ≤ cut G I S + 3 := by
  classical
  let c : Fin 30 → Nat := fun x => ∑ s ∈ S, a G x s
  let P := I.filter fun x => c x = 0
  have mem : ∀ x ∈ P, x ∈ I ∧ ∀ s ∈ S, adj G x s = false := by
    intro x hx
    obtain ⟨hi, z⟩ := mem_filter.mp hx
    refine ⟨hi, fun s hs => ?_⟩
    have := (sum_eq_zero_iff.mp z) s hs
    by_contra q
    rw [a_one (by simpa using q)] at this
    omega
  have few : P.card ≤ 3 := clique hc.1 fun x hx y hy ne => by
    by_contra q
    have h := five hc (join hS (by simpa using q) (mem x hx).2 (mem y hy).2)
    rw [card_join (disjoint_left.mp dis (mem x hx).1) (disjoint_left.mp dis (mem y hy).1) ne] at h
    omega
  have low : ∑ _x ∈ I, 1 ≤ ∑ x ∈ I, (c x + if c x = 0 then 1 else 0) := sum_le_sum fun x _ => by
    split_ifs <;> omega
  rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at low
  change I.card * 1 ≤ cut G I S + P.card at low
  omega

theorem away_out (v : Fin 30) : Disjoint (away G v) (out G v) := disjoint_left.mpr fun x hx hy => by
  have := adj_out hy
  rw [(mem_away.mp hx).2] at this
  exact Bool.noConfusion this

theorem away_into (v : Fin 30) : Disjoint (away G v) (into G v) := disjoint_left.mpr fun x hx hy => by
  have := adj_into hy
  rw [(mem_away.mp hx).2] at this
  exact Bool.noConfusion this

theorem sides (hc : Candidate G) (v : Fin 30) : ∃ S T, ((S = out G v ∧ T = into G v) ∨
    (S = into G v ∧ T = out G v)) ∧ Apart' G S ∧ Disjoint (away G v) S ∧ T.card ≤ S.card ∧
      S.card ≤ 5 ∧ S.card + T.card = degree G v := by
  have d := degree_eq (G := G) v
  change degree G v = (out G v).card + (into G v).card at d
  have h₁ := five hc (out_apart hc.1 v)
  have h₂ := five hc (into_apart hc.1 v)
  rcases le_total (into G v).card (out G v).card with h | h
  · exact ⟨out G v, into G v, .inl ⟨rfl, rfl⟩, out_apart hc.1 v, away_out v, h, h₁, d.symm⟩
  · exact ⟨into G v, out G v, .inr ⟨rfl, rfl⟩, into_apart hc.1 v, away_into v, h, h₂, by omega⟩

theorem bound {n e : Nat} (least : Least n 4 e) (hc : Candidate G) (v : Fin 30)
    (h : (away G v).card = n) : 2 * e ≤ cut G (away G v) (away G v) := by
  obtain ⟨H, ht, few, eq⟩ := restrict (G := G) (k := 4) (away G v) h
  rw [eq]
  exact Nat.mul_le_mul_left 2 (least H (ht hc.1) (few fun t => away_four hc v))

end Thirty

end High

open High

theorem high_statement : HighStatement := by
  intro none seven l21 l20 G hc
  have up : ∀ v, degree G v ≤ 10 := fun v => by
    obtain ⟨S, T, _, _, _, h₁, h₂, h₃⟩ := sides hc v
    omega
  have low : ∀ v, 8 ≤ degree G v := by
    intro v
    by_contra h
    have ne := seven G hc v
    have card := away_card (G := G) v
    obtain ⟨w, hw, h23⟩ := exists_subset_card_eq (show 23 ≤ (away G v).card by omega)
    obtain ⟨H, ht, few, _⟩ := restrict (G := G) (k := 4) w h23
    exact none H (ht hc.1) (few fun t sub => away_four hc v (sub.trans hw))
  refine ⟨low, ?_⟩
  by_contra few
  set A := univ.filter fun v => degree G v = 8 with hA
  set M := univ.filter fun v => degree G v = 9 with hM
  set B := univ.filter fun v => degree G v = 10 with hB
  have count : A.card + M.card + B.card = 30 := by
    have : ∑ v : Fin 30, 1 = ∑ v, ((if degree G v = 8 then 1 else 0) +
        (if degree G v = 9 then 1 else 0) + (if degree G v = 10 then 1 else 0)) :=
      sum_congr rfl fun v _ => by
        have := low v; have := up v
        split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter, ← card_filter] at this
    simpa using this.symm
  have total : ∑ v, degree G v + A.card = 270 + B.card := by
    have : ∑ v, (degree G v + if degree G v = 8 then 1 else 0) =
        ∑ v, (9 + if degree G v = 10 then 1 else 0) := sum_congr rfl fun v _ => by
      have := low v; have := up v
      split_ifs <;> omega
    rw [sum_add_distrib, sum_add_distrib, ← card_filter, ← card_filter] at this
    simpa using this
  have eights : ∀ v ∈ M, 8 + A.card ≤ B.card + 2 * ∑ y ∈ A, a G v y ∧ ∑ y ∈ A, a G v y ≤ 9 ∧
      (A.card ≤ B.card) := by
    intro v hv
    have dv : degree G v = 9 := (mem_filter.mp hv).2
    obtain ⟨S, T, hST, ap, dis, h₁, h₂, h₃⟩ := sides hc v
    have card := away_card (G := G) v
    have b := bound l20 hc v (by omega)
    have t := touch_five hc ap (by omega) dis
    have bal := balance hc.1 v hST
    have tsum : 36 ≤ ∑ x ∈ T, degree G x + (T ∩ A).card := by
      have : ∑ _x ∈ T, 9 ≤ ∑ x ∈ T, (degree G x + if degree G x = 8 then 1 else 0) :=
        sum_le_sum fun x _ => by have := low x; split_ifs <;> omega
      rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at this
      have e : T.filter (fun x => degree G x = 8) = T ∩ A := by
        ext x; simp [hA]
      rw [e] at this
      omega
    have hT : ∀ x ∈ T, adj G v x = true := by
      rcases hST with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact fun x => adj_into
      · exact fun x => adj_out
    have r : (T ∩ A).card ≤ ∑ y ∈ A, a G v y := by
      calc (T ∩ A).card = ∑ y ∈ T ∩ A, a G v y := by
            rw [card_eq_sum_ones]
            exact sum_congr rfl fun y hy => (a_one (hT y (mem_inter.mp hy).1)).symm
        _ ≤ _ := sum_le_sum_of_subset inter_subset_right
    have r₂ : (T ∩ A).card ≤ T.card := card_le_card inter_subset_left
    have r₃ : ∑ y ∈ A, a G v y ≤ 9 := by
      rw [← dv, degree_sum]
      exact sum_le_sum_of_subset (subset_univ A)
    refine ⟨by omega, r₃, by omega⟩
  have double : ∑ v ∈ M, ∑ y ∈ A, a G v y ≤ 8 * A.card := by
    rw [sum_comm]
    calc ∑ y ∈ A, ∑ v ∈ M, a G v y ≤ ∑ y ∈ A, 8 := sum_le_sum fun y hy => by
          rw [← (mem_filter.mp hy).2, degree_sum]
          refine (sum_le_sum_of_subset (subset_univ M)).trans (le_of_eq ?_)
          exact sum_congr rfl fun v _ => a_comm _ _
      _ = 8 * A.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rcases M.eq_empty_or_nonempty with e | ⟨v, hv⟩
  · rw [e, card_empty] at count
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < A.card by omega)
    have dv : degree G v = 8 := (mem_filter.mp hv).2
    obtain ⟨S, T, hST, ap, dis, h₁, h₂, h₃⟩ := sides hc v
    have card := away_card (G := G) v
    have b := bound l21 hc v (by omega)
    have bal := balance hc.1 v hST
    have tsum : T.card * 8 ≤ ∑ x ∈ T, degree G x := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun x _ => low x
    rcases (show S.card = 5 ∨ S.card = 4 by omega) with s | s
    · have := touch_five hc ap s dis
      omega
    · have := touch_four hc ap s dis
      omega
  · have small := (eights v hv).2.2
    have each : M.card * (A.card + 1) ≤ ∑ v ∈ M, 2 * ∑ y ∈ A, a G v y := by
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun v hv => by have := (eights v hv).1; omega
    rw [← mul_sum] at each
    have big : 16 ≤ M.card := by omega
    have := Nat.mul_le_mul_right (A.card + 1) big
    omega

#print axioms high_statement

end Ramsey112
