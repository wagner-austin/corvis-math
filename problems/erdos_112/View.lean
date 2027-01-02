import problems.erdos_112.Counting
import problems.erdos_112.FourInFifteen

namespace Ramsey112

open Finset Ramsey112.High Ramsey112.Count

namespace View

def ten (G : Oriented 30) (x : Fin 30) : Nat := if degree G x = 10 then 1 else 0
def nine (G : Oriented 30) (x : Fin 30) : Nat := if degree G x = 9 then 1 else 0
def eight (G : Oriented 30) (x : Fin 30) : Nat := if degree G x = 8 then 1 else 0

def tens (G : Oriented 30) (v : Fin 30) : Nat := ∑ y, a G v y * ten G y
def eights (G : Oriented 30) (v : Fin 30) : Nat := ∑ y, a G v y * eight G y
def nines (G : Oriented 30) (v : Fin 30) : Nat := ∑ y, a G v y * nine G y
def both (G : Oriented 30) (v x : Fin 30) : Nat := ∑ y, a G v y * (a G x y * ten G y)

structure Sees (G : Oriented 30) (v : Fin 30) {p q : Nat} (C : Local p q)
    (σ : Fin p ⊕ Fin q → Fin 30) : Prop where
  inj : Function.Injective σ
  cover : ∀ y, adj G v y = true ↔ ∃ i, σ i = y
  touch : ∀ i j, C.touch i j = adj G (σ i) (σ j)
  high : ∀ i, C.high i = decide (degree G (σ i) = 10)
  count : p + q = degree G v
  size : (p = 5 ∧ (q = 5 ∨ q = 4 ∨ q = 3)) ∨ (p = 4 ∧ q = 4)
  eights : C.eights = View.eights G v
  inner : 2 * C.inner = cut G (away G v) (away G v)

variable {G : Oriented 30} {v : Fin 30} {p q : Nat} {C : Local p q} {σ : Fin p ⊕ Fin q → Fin 30}

theorem exists_sees (hc : Candidate G) (low : 8 ≤ degree G v) :
    ∃ (p q : Nat) (C : Local p q) (σ : Fin p ⊕ Fin q → Fin 30), Sees G v C σ := by
  obtain ⟨S, T, hST, hS, _, h₁, h₂, h₃⟩ := sides hc v
  have hT : Apart' G T := by
    rcases hST with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact into_apart hc.1 v
    · exact out_apart hc.1 v
  have mem : ∀ y, adj G v y = true ↔ y ∈ S ∨ y ∈ T := by
    intro y
    rw [adj, Bool.or_eq_true, ← mem_out, ← mem_into]
    rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact or_comm
  have dis : ∀ y, y ∈ S → y ∈ T → False := by
    have key : ∀ y, y ∈ out G v → y ∈ into G v → False := fun y h h' => by
      have := G.asymmetric v y (mem_out.mp h)
      rw [mem_into.mp h'] at this
      exact Bool.noConfusion this
    rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key
    · exact fun y h h' => key y h' h
  let f : Fin S.card → Fin 30 := fun i => (S.equivFin.symm i).1
  let g : Fin T.card → Fin 30 := fun i => (T.equivFin.symm i).1
  have hf : ∀ i, f i ∈ S := fun i => (S.equivFin.symm i).2
  have hg : ∀ i, g i ∈ T := fun i => (T.equivFin.symm i).2
  have injf : Function.Injective f := fun i j h => S.equivFin.symm.injective (Subtype.ext h)
  have injg : Function.Injective g := fun i j h => T.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨H, _, _, eq⟩ := restrict (G := G) (k := 4) (away G v) rfl
  refine ⟨S.card, T.card, ⟨fun i j => adj G (f i) (g j),
    fun i => decide (degree G (Sum.elim f g i) = 10), eights G v, arcCount H⟩, Sum.elim f g, ?_⟩
  refine ⟨?_, ?_, ?_, fun _ => rfl, h₃, by omega, rfl, eq.symm⟩
  · rintro (i | i) (j | j) h
    · exact congrArg _ (injf h)
    · exact (dis _ (hf i) ((show f i = g j from h) ▸ hg j)).elim
    · exact (dis _ (hf j) ((show g i = f j from h) ▸ hg i)).elim
    · exact congrArg _ (injg h)
  · intro y
    rw [mem]
    constructor
    · rintro (h | h)
      · exact ⟨.inl (S.equivFin ⟨y, h⟩), by simp [f]⟩
      · exact ⟨.inr (T.equivFin ⟨y, h⟩), by simp [g]⟩
    · rintro ⟨i | i, rfl⟩
      · exact .inl (hf i)
      · exact .inr (hg i)
  · have same : ∀ s : Finset (Fin 30), Apart' G s → ∀ x ∈ s, ∀ y ∈ s, adj G x y = false :=
      fun s hs x hx y hy => by
        by_cases e : x = y
        · rw [e, adj_self]
        · exact hs x hx y hy e
    rintro (i | i) (j | j)
    · exact (same S hS _ (hf i) _ (hf j)).symm
    · rfl
    · exact adj_comm _ _
    · exact (same T hT _ (hg i) _ (hg j)).symm

theorem Sees.sum (V : Sees G v C σ) {R : Type*} [CommSemiring R] (f : Fin 30 → R) :
    ∑ i, f (σ i) = ∑ y, (a G v y : R) * f y := by
  have h : ∀ y, (a G v y : R) * f y = if adj G v y = true then f y else 0 := fun y => by
    unfold a; split_ifs <;> simp
  simp only [h, ← sum_filter]
  have e : univ.filter (fun y => adj G v y = true) = univ.image σ := by
    ext y; simp [V.cover]
  rw [e, sum_image fun i _ j _ h => V.inj h]

theorem Sees.contacts (V : Sees G v C σ) (i : Fin p ⊕ Fin q) :
    C.contacts i = common G v (σ i) := by
  have h := V.sum (R := Nat) fun y => a G (σ i) y
  rw [Local.contacts, card_filter, common]
  simp only [Nat.cast_id] at h
  rw [← h]
  exact sum_congr rfl fun j _ => by rw [V.touch, a]

theorem Sees.marked (V : Sees G v C σ) (i : Fin p ⊕ Fin q) : C.marked i = both G v (σ i) := by
  have h := V.sum (R := Nat) fun y => a G (σ i) y * ten G y
  rw [Local.marked, card_filter, both]
  simp only [Nat.cast_id] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [V.touch, V.high, a, ten]
  split_ifs <;> simp_all

theorem Sees.highs (V : Sees G v C σ) : C.highs = tens G v := by
  have h := V.sum (R := Nat) (ten G)
  rw [Local.highs, card_filter, tens]
  simp only [Nat.cast_id] at h
  rw [← h]
  exact sum_congr rfl fun j _ => by rw [V.high, ten]; simp

theorem half (C : Local p q) : ∑ i, C.contacts i = 2 * C.crossings ∧
    ∀ b : Bool, ∑ i ∈ univ.filter (fun i : Fin p ⊕ Fin q => i.isLeft = b), C.contacts i =
      C.crossings := by
  have l : ∑ i : Fin p, C.contacts (.inl i) = C.crossings := by
    rw [Local.crossings, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Local.contacts, card_filter, Fintype.sum_sum_type]
    simp [Local.touch]
    exact (card_filter _ _).symm
  have r : ∑ i : Fin q, C.contacts (.inr i) = C.crossings := by
    rw [Local.crossings, card_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Local.contacts, card_filter, Fintype.sum_sum_type]
    simp [Local.touch]
    exact (card_filter _ _).symm
  refine ⟨by rw [Fintype.sum_sum_type]; omega, fun b => ?_⟩
  rw [sum_filter, Fintype.sum_sum_type]
  cases b <;> simp [l, r]

theorem through_eq (ht : NoTransitive G) (v : Fin 30) :
    ∑ y, a G v y * common G v y = 2 * through G v := by
  rw [← tri_common]
  have h : through G v = ∑ y, ∑ z,
      if G.arc v y = true ∧ G.arc y z = true ∧ G.arc z v = true then 1 else 0 := by
    rw [through, card_filter, Fintype.sum_prod_type]
  have h' : through G v = ∑ y, ∑ z,
      if G.arc v z = true ∧ G.arc z y = true ∧ G.arc y v = true then 1 else 0 := by
    rw [h, sum_comm]
  simp only [tri_turn ht, sum_add_distrib]
  omega

theorem Sees.crossings (V : Sees G v C σ) (ht : NoTransitive G) : C.crossings = through G v := by
  have h := V.sum (R := Nat) fun y => common G v y
  have h₂ := (half C).1
  have h₃ := through_eq ht v
  simp only [Nat.cast_id] at h
  simp only [V.contacts] at h₂
  omega

theorem sole_five (hc : Candidate G) {S I : Finset (Fin 30)} (hS : Apart' G S) (card : S.card = 5)
    (dis : Disjoint I S) : (I.filter fun x => ∑ s ∈ S, a G x s = 1).card ≤ 10 ∧
      ∀ x ∈ I, 1 ≤ ∑ s ∈ S, a G x s := by
  have pos : ∀ x ∈ I, 1 ≤ ∑ s ∈ S, a G x s := by
    intro x hx
    by_contra h
    have z : ∑ s ∈ S, a G x s = 0 := by omega
    have := five hc (hS.insert (v := x) fun s hs => by
      have := (sum_eq_zero_iff.mp z) s hs
      by_contra t
      rw [a_one (by simpa using t)] at this
      omega)
    rw [card_insert_of_notMem (disjoint_left.mp dis hx)] at this
    omega
  refine ⟨?_, pos⟩
  set P := I.filter fun x => ∑ s ∈ S, a G x s = 1 with hP
  have sole : ∀ s ∈ S, (P.filter fun x => adj G x s = true).card ≤ 2 := by
    intro s hs
    set K := P.filter fun x => adj G x s = true with hKdef
    have mem : ∀ x ∈ K, x ∈ I ∧ adj G x s = true ∧ ∀ t ∈ S.erase s, adj G x t = false := by
      intro x hx
      obtain ⟨hp, hxs⟩ := mem_filter.mp hx
      obtain ⟨hi, one⟩ := mem_filter.mp hp
      refine ⟨hi, hxs, fun t ht => ?_⟩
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
  have cover : P ⊆ S.biUnion fun s => P.filter fun x => adj G x s = true := by
    intro x hx
    obtain ⟨hi, one⟩ := mem_filter.mp hx
    obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ s ∈ S, a G x s ≠ 0 by omega)
    refine mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨hx, ?_⟩⟩
    by_contra q
    exact h (a_zero (by simpa using q))
  have h₁ := card_le_card cover
  have h₂ := card_biUnion_le_card_mul S (fun s => P.filter fun x => adj G x s = true) 2 sole
  omega

theorem Sees.apart (V : Sees G v C σ) (s : Finset (Fin p ⊕ Fin q))
    (h : ∀ i ∈ s, ∀ j ∈ s, C.touch i j = false) : Apart' G (s.image σ) := by
  intro x hx y hy _
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  rw [← V.touch]; exact h i hi j hj

theorem same_side (C : Local p q) {i j : Fin p ⊕ Fin q} (h : i.isLeft = j.isLeft) :
    C.touch i j = false := by
  rcases i with i | i <;> rcases j with j | j <;> simp_all [Local.touch]

theorem Sees.six (V : Sees G v C σ) (hc : Candidate G) (s : Finset (Fin p ⊕ Fin q))
    (h : ∀ i ∈ s, ∀ j ∈ s, C.touch i j = false) : s.card ≤ 5 := by
  rw [← card_image_of_injective s V.inj]
  exact five hc (V.apart s h)

theorem Sees.met (V : Sees G v C σ) (hc : Candidate G) (i : Fin p ⊕ Fin q)
    (h : C.high i = true) : 1 ≤ C.contacts i := by
  rw [V.contacts]
  by_contra none
  have z : common G v (σ i) = 0 := by omega
  rw [V.high, decide_eq_true_eq] at h
  have hv : adj G (σ i) v = true := by rw [adj_comm]; exact (V.cover _).mpr ⟨i, rfl⟩
  obtain ⟨S, T, hST, _, _, h₁, h₂, h₃⟩ := sides hc (σ i)
  have key : ∀ O : Finset (Fin 30), Apart' G O → O.card = 5 → v ∉ O →
      (∀ y ∈ O, adj G (σ i) y = true) → False := by
    intro O hO card nv near
    have := five hc (hO.insert (v := v) fun y hy => by
      have := (sum_eq_zero_iff.mp z) y (mem_univ y)
      rw [a_one (near y hy), mul_one] at this
      by_contra t
      rw [a_one (by simpa using t)] at this
      omega)
    rw [card_insert_of_notMem nv] at this
    omega
  have co : (out G (σ i)).card = 5 ∧ (into G (σ i)).card = 5 := by
    rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  by_cases m : v ∈ out G (σ i)
  · refine key _ (into_apart hc.1 _) co.2 (fun h => ?_) fun _ => adj_into
    have := G.asymmetric _ _ (mem_out.mp m)
    rw [mem_into.mp h] at this
    exact Bool.noConfusion this
  · exact key _ (out_apart hc.1 _) co.1 m fun _ => adj_out

theorem outside_pair (hc : Candidate G) {x y : Fin 30} (ne : x ≠ y) (h : adj G x y = false) :
    14 + common G x y ≤ degree G x + degree G y := by
  set Z := univ.filter fun z => (z ≠ x ∧ z ≠ y) ∧ adj G x z = false ∧ adj G y z = false with hZ
  have few : Z.card ≤ 14 := by
    by_contra big
    obtain ⟨u, hu, hu4, ind⟩ := fifteen Small.four_in_fifteen hc.1 Z (by omega)
    have ap : Apart' G u := fun p hp q hq pq =>
      adj_false.mpr ⟨ind p hp q hq pq, ind q hq p hp pq.symm⟩
    have mem := fun z (hz : z ∈ u) => (mem_filter.mp (hu hz)).2
    have := five hc (join ap h (fun s hs => (mem s hs).2.1) fun s hs => (mem s hs).2.2)
    rw [card_join (fun q => (mem x q).1.1 rfl) (fun q => (mem y q).1.2 rfl) ne] at this
    omega
  have count : ∑ z : Fin 30, (1 + a G x z * a G y z) =
      ∑ z, ((if z ∈ Z then 1 else 0) + (if z = x then 1 else 0) + (if z = y then 1 else 0) +
        a G x z + a G y z) := by
    refine sum_congr rfl fun z _ => ?_
    by_cases zx : z = x
    · subst zx
      have : a G y z = 0 := a_zero (by rw [adj_comm]; exact h)
      simp [hZ, a_self, this, ne]
    by_cases zy : z = y
    · subst zy
      have : a G x z = 0 := a_zero h
      simp [hZ, a_self, this, Ne.symm ne]
    simp only [hZ, mem_filter, mem_univ, true_and, zx, zy, ne_eq, not_false_eq_true, ite_false]
    unfold a
    cases adj G x z <;> cases adj G y z <;> simp
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← degree_sum] at count
  have cz : ∑ z : Fin 30, (if z ∈ Z then 1 else 0) = Z.card := by simp
  rw [cz] at count
  change 30 + common G x y = _ at count
  omega

end View

end Ramsey112
