import problems.erdos_112.Glue

namespace Ramsey112

open Finset

namespace Glue

open Ramsey112.High Ramsey112.Count

def Copy (g : List Nat) {n : Nat} (H : Oriented n) : Prop :=
  g.length = n ∧ ∃ e : Fin g.length → Fin n, Function.Bijective e ∧
    ∀ x y, x ≠ y → H.arc (e x) (e y) = look g x.val y.val

def CopyOn (g : List Nat) {n : Nat} (H : Oriented n) (w : Finset (Fin n)) : Prop :=
  ∃ e : Fin g.length → Fin n, Function.Injective e ∧ (∀ v, v ∈ w ↔ ∃ c, e c = v) ∧
    ∀ x y, x ≠ y → H.arc (e x) (e y) = look g x.val y.val

def pull {m n : Nat} (H : Oriented n) (e : Fin m → Fin n) : Oriented m where
  arc x y := H.arc (e x) (e y)
  asymmetric x y := H.asymmetric (e x) (e y)

section Pull

variable {m n : Nat} {H : Oriented n} {e : Fin m → Fin n}

theorem pull_plain (h : NoTransitive H) : NoTransitive (pull H e) := fun x y z => h (e x) (e y) (e z)

theorem pull_few (inj : Function.Injective e) {k : Nat} (h : Few H k) : Few (pull H e) k := by
  intro s hn hs
  have := h (s.map e) (hn.map inj) (by
    intro x hx y hy ne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact hs a ha b hb fun q => ne (q ▸ rfl))
  rwa [List.length_map] at this

variable (bij : Function.Bijective e)
include bij

theorem pull_sum (f : Fin n → Nat) : ∑ x, f (e x) = ∑ y, f y :=
  Equiv.sum_comp (Equiv.ofBijective e bij) f

theorem pull_degree (x : Fin m) : degree (pull H e) x = degree H (e x) := by
  rw [degree_sum, degree_sum, ← pull_sum bij]
  rfl

theorem pull_arcs : arcCount (pull H e) = arcCount H := by
  have h₁ := ends (pull H e)
  have h₂ := ends H
  have : ∑ x, ∑ y, a (pull H e) x y = ∑ x, ∑ y, a H x y := by
    rw [← pull_sum bij]
    exact sum_congr rfl fun x _ => pull_sum bij fun y => a H (e x) y
  omega

theorem pull_turns (h : NoTransitive H) : turns (pull H e) = turns H := by
  have h₁ := sum_turns (pull_plain (e := e) h)
  have h₂ := sum_turns h
  have : ∑ x, ∑ y, ∑ z, tri (pull H e) x y z = ∑ x, ∑ y, ∑ z, tri H x y z := by
    rw [← pull_sum bij]
    refine sum_congr rfl fun x _ => ?_
    rw [← pull_sum bij]
    exact sum_congr rfl fun y _ => pull_sum bij fun z => tri H (e x) (e y) z
  omega

end Pull

theorem sorted_side {n : Nat} (S : Finset (Fin n)) (key : Fin n → Nat) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ S) ∧ l.length = S.card ∧
      l.Pairwise fun x y => key y ≤ key x := by
  let le : Fin n → Fin n → Bool := fun x y => decide (key y ≤ key x)
  have p := List.mergeSort_perm S.toList le
  refine ⟨S.toList.mergeSort le, p.nodup_iff.mpr S.nodup_toList, fun x => ?_, ?_, ?_⟩
  · rw [p.mem_iff, mem_toList]
  · rw [p.length_eq, length_toList]
  · have := List.pairwise_mergeSort (le := le)
      (fun x y z h₁ h₂ => by simp only [le, decide_eq_true_eq] at *; omega)
      (fun x y => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) S.toList
    exact this.imp fun h => by simpa [le] using h

section Arranged

variable {n : Nat} {H : Oriented n}

theorem arranged (J : Job) (ht : NoTransitive H) (u : Fin n) (rest : CopyOn J.rest H (away H u))
    (hi : J.i = (out H u).card) (hj : J.j = (into H u).card) :
    ∃ e : Fin (size J) → Fin n, Function.Bijective e ∧
      (∀ x y b, known J x.val y.val = some b → (pull H e).arc x y = b) ∧
      ∀ x y, next J x.val y.val = true →
        value ((restOf J).map (adj (pull H e) y)) ≤ value ((restOf J).map (adj (pull H e) x)) := by
  obtain ⟨f, inj, mem, arcs⟩ := rest
  let key : Fin n → Nat := fun z => value ((restOf J).map fun c =>
    if h : c.val < J.rest.length then adj H z (f ⟨c.val, h⟩) else false)
  obtain ⟨A, nA, mA, lA, sA⟩ := sorted_side (out H u) key
  obtain ⟨B, nB, mB, lB, sB⟩ := sorted_side (into H u) key
  let L : List (Fin n) := ((List.ofFn f ++ [u]) ++ A) ++ B
  have len : L.length = size J := by
    simp [L, size, lA, lB, hi, hj]
    omega
  let e : Fin (size J) → Fin n := fun x => L[x.val]'(by rw [len]; exact x.2)
  have away_u : ∀ v ∈ List.ofFn f, v ∈ away H u := fun v hv => by
    obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).mp hv
    exact (mem _).mpr ⟨c, rfl⟩
  have nd : L.Nodup := by
    have d₁ : ∀ v ∈ List.ofFn f, v ≠ u ∧ v ∉ A ∧ v ∉ B := fun v hv => by
      have := mem_away.mp (away_u v hv)
      refine ⟨this.1, fun q => ?_, fun q => ?_⟩
      · rw [adj_out ((mA v).mp q)] at this; exact Bool.noConfusion this.2
      · rw [adj_into ((mB v).mp q)] at this; exact Bool.noConfusion this.2
    have uA : u ∉ A := fun q => by
      have := adj_out ((mA u).mp q); rw [adj_self] at this; exact Bool.noConfusion this
    have uB : u ∉ B := fun q => by
      have := adj_into ((mB u).mp q); rw [adj_self] at this; exact Bool.noConfusion this
    have AB : ∀ v ∈ A, v ∉ B := fun v hv q => by
      have := H.asymmetric _ _ (mem_out.mp ((mA v).mp hv))
      rw [mem_into.mp ((mB v).mp q)] at this
      exact Bool.noConfusion this
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨List.nodup_ofFn.mpr inj, List.nodup_singleton u, ?_⟩, nA, ?_⟩, nB, ?_⟩
    · intro v hv w hw q
      exact (d₁ v hv).1 (q.trans (List.mem_singleton.mp hw))
    · intro v hv w hw q
      rcases List.mem_append.mp hv with hv | hv
      · exact (d₁ v hv).2.1 (q ▸ hw)
      · exact uA (List.mem_singleton.mp hv ▸ q ▸ hw)
    · intro v hv w hw q
      rcases List.mem_append.mp hv with hv | hv
      · rcases List.mem_append.mp hv with hv | hv
        · exact (d₁ v hv).2.2 (q ▸ hw)
        · exact uB (List.mem_singleton.mp hv ▸ q ▸ hw)
      · exact AB v hv (q ▸ hw)
  have bij : Function.Bijective e := by
    constructor
    · intro x y q
      exact Fin.ext ((List.Nodup.getElem_inj_iff nd).mp q)
    · intro v
      have hv : v ∈ L := by
        simp only [L, List.mem_append, List.mem_singleton, mA, mB]
        by_cases q : v = u
        · exact .inl (.inl (.inr q))
        cases c : adj H u v with
        | false =>
          obtain ⟨c, hc⟩ := (mem v).mp (mem_away.mpr ⟨q, c⟩)
          exact .inl (.inl (.inl ((List.mem_ofFn' _ _).mpr ⟨c, hc⟩)))
        | true =>
          rw [adj, Bool.or_eq_true] at c
          rcases c with c | c
          · exact .inl (.inr (mem_out.mpr c))
          · exact .inr (mem_into.mpr c)
      obtain ⟨i, hi, q⟩ := List.getElem_of_mem hv
      exact ⟨⟨i, len ▸ hi⟩, q⟩
  have at_rest : ∀ (x : Fin (size J)) (h : x.val < J.rest.length), e x = f ⟨x.val, h⟩ := by
    intro x h
    simp only [e, L]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simpa using h), List.getElem_ofFn]
  have at_mid : ∀ x : Fin (size J), x.val = J.rest.length → e x = u := by
    intro x h
    simp only [e, L]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega)]
    simp
  have at_A : ∀ (x : Fin (size J)) (h : J.rest.length < x.val ∧ x.val ≤ J.rest.length + J.i),
      e x = A[x.val - J.rest.length - 1]'(by omega) := by
    intro x h
    simp only [e, L]
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_ofFn, List.length_singleton]
    congr 1
  have at_B : ∀ (x : Fin (size J)) (h : J.rest.length + J.i < x.val),
      e x = B[x.val - J.rest.length - 1 - J.i]'(by have := x.2; unfold size at this; omega) := by
    intro x h
    simp only [e, L]
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append, List.length_ofFn, List.length_singleton]
    congr 1
    omega
  have in_A : ∀ x : Fin (size J), J.rest.length < x.val → x.val ≤ J.rest.length + J.i →
      e x ∈ out H u := fun x h₁ h₂ => by
    rw [at_A x ⟨h₁, h₂⟩]; exact (mA _).mp (List.getElem_mem _)
  have in_B : ∀ x : Fin (size J), J.rest.length + J.i < x.val → e x ∈ into H u := fun x h => by
    rw [at_B x h]; exact (mB _).mp (List.getElem_mem _)
  refine ⟨e, bij, fun x y b h => ?_, fun x y h => ?_⟩
  · change H.arc (e x) (e y) = b
    have loop : ∀ v, H.arc v v = false := fun v => (adj_false.mp (adj_self (G := H) v)).1
    have hx := x.2
    have hy := y.2
    unfold known at h
    split_ifs at h with h₁ h₂ h₃ h₄ h₅
    · rw [Fin.ext h₁, loop]; exact Option.some.inj h
    · rw [at_rest x h₂.1, at_rest y h₂.2, ← Option.some.inj h]
      exact arcs _ _ fun q => h₁ (by simpa using q)
    · rw [at_mid x h₃, ← Option.some.inj h]
      by_cases s : J.rest.length < y.val ∧ y.val ≤ J.rest.length + J.i
      · rw [decide_eq_true s]; exact mem_out.mp (in_A y s.1 s.2)
      · rw [decide_eq_false s]
        by_cases low : y.val < J.rest.length
        · have := (mem _).mpr ⟨_, (at_rest y low).symm⟩
          exact (adj_false.mp (mem_away.mp this).2).1
        · exact H.asymmetric _ _ (mem_into.mp (in_B y (by omega)))
    · rw [at_mid y h₄, ← Option.some.inj h]
      by_cases s : J.rest.length + J.i < x.val
      · rw [decide_eq_true s]; exact mem_into.mp (in_B x s)
      · rw [decide_eq_false s]
        by_cases low : x.val < J.rest.length
        · have := (mem _).mpr ⟨_, (at_rest x low).symm⟩
          exact (adj_false.mp (mem_away.mp this).2).2
        · exact H.asymmetric _ _ (mem_out.mp (in_A x (by omega) (by omega)))
    · rw [← Option.some.inj h]
      have dist : e x ≠ e y := fun q => h₁ (congrArg Fin.val (bij.1 q))
      by_cases sx : x.val ≤ J.rest.length + J.i
      · have sy : y.val ≤ J.rest.length + J.i := by omega
        exact (adj_false.mp (out_apart ht u _ (in_A x h₅.1 sx) _ (in_A y h₅.2.1 sy) dist)).1
      · by_cases sy : y.val ≤ J.rest.length + J.i
        · have p := mem_into.mp (in_B x (by omega))
          have q := mem_out.mp (in_A y h₅.2.1 sy)
          by_contra no
          have := ht _ _ _ p q
          rw [show H.arc (e x) (e y) = true by simpa using no] at this
          exact Bool.noConfusion this
        · exact (adj_false.mp (into_apart ht u _ (in_B x (by omega)) _ (in_B y (by omega)) dist)).1
  · have keys : ∀ z, value ((restOf J).map (adj (pull H e) z)) = key (e z) := by
      intro z
      simp only [key]
      congr 1
      refine List.map_congr_left fun c hc => ?_
      have low : c.val < J.rest.length := by simpa [restOf] using hc
      rw [dite_eq_left low, ← at_rest c low]
      rfl
    rw [keys, keys]
    have hy := y.2
    unfold next at h
    simp only [Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    by_cases sy : y.val ≤ J.rest.length + J.i
    · rw [at_A x ⟨h₂, by omega⟩, at_A y ⟨by omega, sy⟩]
      exact List.pairwise_iff_getElem.mp sA _ _ _ _ (by omega)
    · have sx : J.rest.length + J.i < x.val := by omega
      rw [at_B x sx, at_B y (by omega)]
      exact List.pairwise_iff_getElem.mp sB _ _ _ _ (by omega)

theorem step (J : Job) (shut : ¬ Open J) (ht : NoTransitive H) (few : Few H J.k)
    (low : ∀ x, J.low ≤ degree H x) (least : J.least ≤ arcCount H) (most : arcCount H ≤ J.most)
    (cap : ∀ T, J.cap = some T → turns H ≤ 3 * T) (u : Fin n)
    (rest : CopyOn J.rest H (away H u)) (hi : J.i = (out H u).card) (hj : J.j = (into H u).card) :
    ∃ g ∈ J.without, ∃ e : Fin (size J) → Fin n, Function.Bijective e ∧
      ∀ x y, x ≠ y → H.arc (e x) (e y) = look g x.val y.val := by
  obtain ⟨e, bij, kn, order⟩ := arranged J ht u rest hi hj
  by_contra no
  refine shut (fits_statement J (pull H e) ⟨kn, pull_plain ht, pull_few bij.1 few, fun x => ?_, ?_,
    ?_, fun T hT => ?_, order, fun g hg => ?_⟩)
  · rw [pull_degree bij]; exact low _
  · rw [pull_arcs bij]; exact least
  · rw [pull_arcs bij]; exact most
  · rw [pull_turns bij ht]; exact cap T hT
  · by_contra same
    refine no ⟨g, hg, e, bij, fun x y ne => ?_⟩
    by_contra q
    exact same ⟨x, y, ne, q⟩

end Arranged

end Glue

end Ramsey112
