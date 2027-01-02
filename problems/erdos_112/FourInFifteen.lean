import problems.erdos_112.FifteenTree
import Mathlib.Data.Fin.VecNotation

namespace Ramsey112.Small

section Small

variable {n : Nat} (H : Oriented n)

def Gap (x y : Fin n) : Prop := H.arc x y = false ∧ H.arc y x = false

instance (x y : Fin n) : Decidable (Gap H x y) := inferInstanceAs (Decidable (_ ∧ _))

def outs (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun x => H.arc v x = true
def ins (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun x => H.arc x v = true
def rest (v : Fin n) : Finset (Fin n) := Finset.univ.filter fun x => x ≠ v ∧ Gap H v x

def Free (s : Finset (Fin n)) : Prop := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Gap H x y

variable {H}

theorem mem_outs {v x : Fin n} : x ∈ outs H v ↔ H.arc v x = true := by simp [outs]
theorem mem_ins {v x : Fin n} : x ∈ ins H v ↔ H.arc x v = true := by simp [ins]
theorem mem_rest {v x : Fin n} : x ∈ rest H v ↔ x ≠ v ∧ Gap H v x := by simp [rest]

theorem no_loop (v : Fin n) : H.arc v v = false := by
  by_contra h
  have h : H.arc v v = true := by simpa using h
  have := H.asymmetric v v h
  simp_all

theorem Gap.symm {x y : Fin n} (h : Gap H x y) : Gap H y x := ⟨h.2, h.1⟩

theorem outs_free (nt : NoTransitive H) (v : Fin n) : Free H (outs H v) := by
  have one : ∀ x ∈ outs H v, ∀ y ∈ outs H v, H.arc x y = false := by
    intro x hx y hy
    by_contra h
    have := nt v x y (mem_outs.mp hx) (by simpa using h)
    simp_all [mem_outs]
  exact fun x hx y hy _ => ⟨one x hx y hy, one y hy x hx⟩

theorem ins_free (nt : NoTransitive H) (v : Fin n) : Free H (ins H v) := by
  have one : ∀ x ∈ ins H v, ∀ y ∈ ins H v, H.arc x y = false := by
    intro x hx y hy
    by_contra h
    have := nt x y v (by simpa using h) (mem_ins.mp hy)
    simp_all [mem_ins]
  exact fun x hx y hy _ => ⟨one x hx y hy, one y hy x hx⟩

theorem Free.mono {s t : Finset (Fin n)} (h : Free H t) (st : s ⊆ t) : Free H s :=
  fun x hx y hy => h x (st hx) y (st hy)

theorem Free.insert {s : Finset (Fin n)} {v : Fin n} (h : Free H s) (hv : ∀ x ∈ s, Gap H v x) :
    Free H (insert v s) := by
  intro x hx y hy ne
  rcases Finset.mem_insert.mp hx with e | mx <;> rcases Finset.mem_insert.mp hy with e' | my
  · exact (ne (e.trans e'.symm)).elim
  · exact e ▸ hv y my
  · exact e' ▸ (hv x mx).symm
  · exact h x mx y my ne

theorem split_card (v : Fin n) (s : Finset (Fin n)) (hv : v ∉ s) :
    s.card = (s ∩ outs H v).card + (s ∩ ins H v).card + (s ∩ rest H v).card := by
  have d₁ : Disjoint (s ∩ outs H v) (s ∩ ins H v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have a := mem_outs.mp (Finset.mem_inter.mp hx).2
    have b := mem_ins.mp (Finset.mem_inter.mp hy).2
    have := H.asymmetric v x a
    simp_all
  have d₂ : Disjoint (s ∩ outs H v ∪ s ∩ ins H v) (s ∩ rest H v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have g := (mem_rest.mp (Finset.mem_inter.mp hy).2).2
    rcases Finset.mem_union.mp hx with h | h
    · have := mem_outs.mp (Finset.mem_inter.mp h).2
      simp_all [Gap]
    · have := mem_ins.mp (Finset.mem_inter.mp h).2
      simp_all [Gap]
  rw [← Finset.card_union_of_disjoint d₁, ← Finset.card_union_of_disjoint d₂]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, mem_outs, mem_ins, mem_rest, Gap]
  constructor
  · intro hx
    have ne : x ≠ v := fun e => hv (e ▸ hx)
    rcases a : H.arc v x <;> rcases b : H.arc x v <;> simp_all
  · tauto

end Small

section Extremal

variable {H : Oriented 15} (nt : NoTransitive H)
  (no : ∀ s : Finset (Fin 15), Free H s → s.card ≤ 3)

include nt no

theorem cell_card {v c : Fin 15} (hc : c ∈ rest H v) :
    (rest H v ∩ outs H c).card ≤ 2 ∧ (rest H v ∩ ins H c).card ≤ 2 ∧
      (rest H v ∩ rest H c).card ≤ 3 := by
  have side : ∀ s, Free H s → s ⊆ rest H v → s.card ≤ 2 := by
    intro s hs sub
    have hv : v ∉ s := fun h => (mem_rest.mp (sub h)).1 rfl
    have := no _ (hs.insert (v := v) fun x hx => (mem_rest.mp (sub hx)).2)
    rw [Finset.card_insert_of_notMem hv] at this
    omega
  have third : ∀ s, Free H s → s ⊆ rest H v ∩ rest H c → s.card ≤ 1 := by
    intro s hs sub
    have hv : c ∉ s := fun h => (mem_rest.mp (Finset.mem_inter.mp (sub h)).2).1 rfl
    have := side _ (hs.insert (v := c) fun x hx => (mem_rest.mp (Finset.mem_inter.mp (sub hx)).2).2)
      (Finset.insert_subset hc fun x hx => (Finset.mem_inter.mp (sub hx)).1)
    rw [Finset.card_insert_of_notMem hv] at this
    omega
  refine ⟨side _ ((outs_free nt c).mono Finset.inter_subset_right) Finset.inter_subset_left,
    side _ ((ins_free nt c).mono Finset.inter_subset_right) Finset.inter_subset_left, ?_⟩
  set W := rest H v ∩ rest H c with hW
  rcases W.eq_empty_or_nonempty with e | ⟨w, hw⟩
  · simp [e]
  have h := split_card (H := H) w (W.erase w) (Finset.notMem_erase w W)
  have a := third (W.erase w ∩ outs H w) ((outs_free nt w).mono Finset.inter_subset_right)
    (Finset.inter_subset_left.trans (Finset.erase_subset w W))
  have b := third (W.erase w ∩ ins H w) ((ins_free nt w).mono Finset.inter_subset_right)
    (Finset.inter_subset_left.trans (Finset.erase_subset w W))
  have z : W.erase w ∩ rest H w = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨ne, g⟩ := mem_rest.mp h₂
    have pair : Free H {w, x} := by
      intro p hp q hq pq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact (pq rfl).elim
      · exact g
      · exact g.symm
      · exact (pq rfl).elim
    have := third _ pair (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hw
      · exact Finset.mem_of_mem_erase h₁)
    rw [Finset.card_pair ne.symm] at this
    omega
  have := Finset.card_erase_of_mem hw
  rw [z, Finset.card_empty] at h
  omega

theorem rest_card (v : Fin 15) : (rest H v).card = 8 ∧ (outs H v).card = 3 ∧ (ins H v).card = 3 ∧
    ∀ c ∈ rest H v, (rest H v ∩ outs H c).card = 2 ∧ (rest H v ∩ ins H c).card = 2 ∧
      (rest H v ∩ rest H c).card = 3 := by
  have total := split_card (H := H) v (Finset.univ.erase v) (Finset.notMem_erase v _)
  have sub : ∀ s : Finset (Fin 15), v ∉ s → Finset.univ.erase v ∩ s = s := by
    intro s hs
    ext x
    simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ, and_true, and_iff_right_iff_imp]
    exact fun hx e => hs (e ▸ hx)
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
    sub (outs H v) (by simp [mem_outs, no_loop]), sub (ins H v) (by simp [mem_ins, no_loop]),
    sub (rest H v) (by simp [mem_rest])] at total
  have a := no _ (outs_free nt v)
  have b := no _ (ins_free nt v)
  have cell : ∀ c ∈ rest H v, (rest H v).card = 1 + (rest H v ∩ outs H c).card +
      (rest H v ∩ ins H c).card + (rest H v ∩ rest H c).card := by
    intro c hc
    have h := split_card (H := H) c ((rest H v).erase c) (Finset.notMem_erase c _)
    have e : ∀ s : Finset (Fin 15), c ∉ s → (rest H v).erase c ∩ s = rest H v ∩ s := by
      intro s hs
      rw [Finset.erase_inter, Finset.erase_eq_of_notMem]
      exact fun h => hs (Finset.mem_inter.mp h).2
    rw [e _ (by simp [mem_outs, no_loop]), e _ (by simp [mem_ins, no_loop]),
      e _ (by simp [mem_rest]), Finset.card_erase_of_mem hc] at h
    have := Finset.card_pos.mpr ⟨c, hc⟩
    omega
  have pos : 0 < (rest H v).card := by omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp pos
  have h₁ := cell c hc
  obtain ⟨u₁, u₂, u₃⟩ := cell_card nt no hc
  refine ⟨by omega, by omega, by omega, fun d hd => ?_⟩
  have h₂ := cell d hd
  obtain ⟨w₁, w₂, w₃⟩ := cell_card nt no hd
  omega

omit nt in
theorem touching {c : Fin 15} {s : Finset (Fin 15)} (hs : Free H s)
    (card : s.card = 3) (away : c ∉ s) : ∃ a ∈ s, ¬ Gap H c a := by
  by_contra h
  push Not at h
  have := no _ (hs.insert h)
  rw [Finset.card_insert_of_notMem away] at this
  omega

end Extremal

theorem erase_pair {s : Finset (Fin 15)} {a : Fin 15} (ha : a ∈ s) (h : s.card = 3) :
    ∃ b c, s = {a, b, c} := by
  have := Finset.card_erase_of_mem ha
  obtain ⟨b, c, _, e⟩ := Finset.card_eq_two.mp (show (s.erase a).card = 2 by omega)
  exact ⟨b, c, by rw [← Finset.insert_erase ha, e]⟩

theorem four_in_fifteen : FourInFifteen := by
  intro H nt
  by_contra none
  have no : ∀ s : Finset (Fin 15), Free H s → s.card ≤ 3 := by
    intro s hs
    by_contra big
    obtain ⟨t, ts, ht⟩ := Finset.exists_subset_card_eq (show 4 ≤ s.card by omega)
    exact none ⟨t.toList, t.nodup_toList, fun x hx y hy ne =>
      (hs x (ts (Finset.mem_toList.mp hx)) y (ts (Finset.mem_toList.mp hy)) ne).1, by simp [ht]⟩
  obtain ⟨hr, ho, hi, hcell⟩ := rest_card nt no 0
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < (rest H 0).card by omega)
  obtain ⟨cv, cg⟩ := mem_rest.mp hc
  obtain ⟨a₁, ha₁, ta⟩ := touching no (outs_free nt 0) ho
    (by rw [mem_outs, cg.1]; exact Bool.false_ne_true)
  obtain ⟨b₁, hb₁, tb⟩ := touching no (ins_free nt 0) hi
    (by rw [mem_ins, cg.2]; exact Bool.false_ne_true)
  obtain ⟨a₂, a₃, ea⟩ := erase_pair ha₁ ho
  obtain ⟨b₂, b₃, eb⟩ := erase_pair hb₁ hi
  obtain ⟨hp, hq, hw⟩ := hcell c hc
  obtain ⟨p₁, p₂, pne, ep⟩ := Finset.card_eq_two.mp hp
  obtain ⟨q₁, q₂, qne, eq⟩ := Finset.card_eq_two.mp hq
  have tour : ∀ x ∈ rest H 0 ∩ rest H c, ∀ y ∈ rest H 0 ∩ rest H c, x ≠ y → ¬ Gap H x y := by
    intro x hx y hy ne g
    obtain ⟨x₁, x₂⟩ := Finset.mem_inter.mp hx
    obtain ⟨y₁, y₂⟩ := Finset.mem_inter.mp hy
    rw [mem_rest] at x₁ x₂ y₁ y₂
    have f : Free H {y} := fun p hp q hq pq =>
      (pq ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)).elim
    have f := f.insert (v := x) (by simpa using g)
    have f := f.insert (v := c) (by simpa using ⟨x₂.2, y₂.2⟩)
    have f := f.insert (v := 0) (by simpa using ⟨cg, x₁.2, y₁.2⟩)
    have := no _ f
    rw [Finset.card_insert_of_notMem (by simp [cv.symm, x₁.1.symm, y₁.1.symm]),
      Finset.card_insert_of_notMem (by simp [x₂.1.symm, y₂.1.symm]),
      Finset.card_insert_of_notMem (by simpa using ne), Finset.card_singleton] at this
    omega
  obtain ⟨w₁, w₂, w₃, ew, cyc⟩ : ∃ w₁ w₂ w₃, rest H 0 ∩ rest H c = {w₁, w₂, w₃} ∧
      H.arc w₁ w₂ = true ∧ H.arc w₂ w₃ = true ∧ H.arc w₃ w₁ = true := by
    obtain ⟨x, y, z, xy, xz, yz, e⟩ := Finset.card_eq_three.mp hw
    have h₁ := tour x (by simp [e]) y (by simp [e]) xy
    have h₂ := tour x (by simp [e]) z (by simp [e]) xz
    have h₃ := tour y (by simp [e]) z (by simp [e]) yz
    have t := nt
    have s := H.asymmetric
    have cases : (H.arc x y = true ∧ H.arc y z = true ∧ H.arc z x = true) ∨
        (H.arc x z = true ∧ H.arc z y = true ∧ H.arc y x = true) := by
      have t₁ := t x y z; have t₂ := t x z y; have t₃ := t y x z
      have t₄ := t y z x; have t₅ := t z x y; have t₆ := t z y x
      unfold Gap at h₁ h₂ h₃
      revert h₁ h₂ h₃ t₁ t₂ t₃ t₄ t₅ t₆
      cases H.arc x y <;> cases H.arc y x <;> cases H.arc x z <;> cases H.arc z x <;>
        cases H.arc y z <;> cases H.arc z y <;> simp
    rcases cases with k | k
    · exact ⟨x, y, z, e, k⟩
    · exact ⟨x, z, y, by rw [e, Finset.pair_comm], k⟩
  let f : Fin 15 → Fin 15 := ![0, a₁, a₂, a₃, b₁, b₂, b₃, c, p₁, p₂, q₁, q₂, w₁, w₂, w₃]
  have onto : Function.Surjective f := by
    intro x
    have hit : x = 0 ∨ x ∈ outs H 0 ∨ x ∈ ins H 0 ∨ x = c ∨ x ∈ rest H 0 ∩ outs H c ∨
        x ∈ rest H 0 ∩ ins H c ∨ x ∈ rest H 0 ∩ rest H c := by
      simp only [Finset.mem_inter, mem_outs, mem_ins, mem_rest, Gap]
      by_cases x0 : x = 0
      · exact .inl x0
      by_cases xc : x = c
      · exact .inr (.inr (.inr (.inl xc)))
      rcases H.arc 0 x <;> rcases H.arc x 0 <;> rcases H.arc c x <;> rcases H.arc x c <;>
        simp_all
    rw [ea, eb, ep, eq, ew] at hit
    simp only [Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with h | (h | h | h) | (h | h | h) | h | (h | h) | (h | h) | (h | h | h)
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩, ⟨2, h.symm⟩, ⟨3, h.symm⟩, ⟨4, h.symm⟩, ⟨5, h.symm⟩,
      ⟨6, h.symm⟩, ⟨7, h.symm⟩, ⟨8, h.symm⟩, ⟨9, h.symm⟩, ⟨10, h.symm⟩, ⟨11, h.symm⟩,
      ⟨12, h.symm⟩, ⟨13, h.symm⟩, ⟨14, h.symm⟩]
  have inj : Function.Injective f := Finite.injective_iff_surjective.mpr onto
  let k : Nat → Fin 15 := fun x => f (Fin.ofNat 15 x)
  have kinj : ∀ x < 15, ∀ y < 15, k x = k y → x = y := by
    intro x hx y hy e
    have := congrArg Fin.val (inj e)
    simpa [Fin.ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
  have konto : ∀ v, ((List.range 15).map k).Nodup ∧ v ∈ (List.range 15).map k := by
    refine fun v => ⟨List.Nodup.map_on (fun x hx y hy => kinj x (List.mem_range.mp hx) y
      (List.mem_range.mp hy)) List.nodup_range, ?_⟩
    obtain ⟨x, hx⟩ := onto v
    exact List.mem_map.mpr ⟨x.val, List.mem_range.mpr x.isLt, by simp [k, hx]⟩
  have count : ∀ p : Fin 15 → Bool,
      (List.range 15).countP (fun y => p (k y)) = (Finset.univ.filter fun x => p x = true).card := by
    intro p
    have e : (List.range 15).countP (fun y => p (k y)) = ((List.range 15).map k).countP p := by
      rw [List.countP_map]; rfl
    rw [e, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((konto 0).1.filter p)]
    congr 1
    ext x
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_iff_right (konto x).2
  have ka : ∀ x ∈ ({a₁, a₂, a₃} : Finset (Fin 15)), H.arc 0 x = true := by
    rw [← ea]; exact fun x => mem_outs.mp
  have kb : ∀ x ∈ ({b₁, b₂, b₃} : Finset (Fin 15)), H.arc x 0 = true := by
    rw [← eb]; exact fun x => mem_ins.mp
  have kp : ∀ x ∈ ({p₁, p₂} : Finset (Fin 15)), Gap H 0 x ∧ H.arc c x = true := by
    rw [← ep]; exact fun x hx => ⟨(mem_rest.mp (Finset.mem_inter.mp hx).1).2,
      mem_outs.mp (Finset.mem_inter.mp hx).2⟩
  have kq : ∀ x ∈ ({q₁, q₂} : Finset (Fin 15)), Gap H 0 x ∧ H.arc x c = true := by
    rw [← eq]; exact fun x hx => ⟨(mem_rest.mp (Finset.mem_inter.mp hx).1).2,
      mem_ins.mp (Finset.mem_inter.mp hx).2⟩
  have kw : ∀ x ∈ ({w₁, w₂, w₃} : Finset (Fin 15)), Gap H 0 x ∧ Gap H c x := by
    rw [← ew]; exact fun x hx => ⟨(mem_rest.mp (Finset.mem_inter.mp hx).1).2,
      (mem_rest.mp (Finset.mem_inter.mp hx).2).2⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at ka kb kp kq kw
  have fo := outs_free nt 0
  have fi := ins_free nt 0
  rw [ea] at fo
  rw [eb] at fi
  have ne : ∀ i j : Fin 15, i ≠ j → f i ≠ f j := fun i j h e => h (inj e)
  have g₁ : Gap H a₁ a₂ := fo _ (by simp) _ (by simp) (ne 1 2 (by decide))
  have g₂ : Gap H a₁ a₃ := fo _ (by simp) _ (by simp) (ne 1 3 (by decide))
  have g₃ : Gap H a₂ a₃ := fo _ (by simp) _ (by simp) (ne 2 3 (by decide))
  have g₄ : Gap H b₁ b₂ := fi _ (by simp) _ (by simp) (ne 4 5 (by decide))
  have g₅ : Gap H b₁ b₃ := fi _ (by simp) _ (by simp) (ne 4 6 (by decide))
  have g₆ : Gap H b₂ b₃ := fi _ (by simp) _ (by simp) (ne 5 6 (by decide))
  have g₇ : Gap H p₁ p₂ := outs_free nt c _ (mem_outs.mpr kp.1.2) _ (mem_outs.mpr kp.2.2) pne
  have g₈ : Gap H q₁ q₂ := ins_free nt c _ (mem_ins.mpr kq.1.2) _ (mem_ins.mpr kq.2.2) qne
  have facts : Facts fun x y => H.arc (k x) (k y) := by
    refine ⟨fun x _ y _ z _ => nt (k x) (k y) (k z), ?_, ?_, ?_, ?_, ?_⟩
    · intro p q r s pq qr rs hs ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩
      have d : ∀ x y, x < y → y < 15 → k x ≠ k y := fun x y h hy e =>
        absurd (kinj x (by omega) y hy e) (by omega)
      have g : Free H {k s} := fun a ha b hb ab =>
        (ab ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
      have g := g.insert (v := k r) (by simpa [Gap] using e₆)
      have g := g.insert (v := k q) (by simpa [Gap] using ⟨e₄, e₅⟩)
      have g := g.insert (v := k p) (by simpa [Gap] using ⟨e₁, e₂, e₃⟩)
      have := no _ g
      rw [Finset.card_insert_of_notMem (by
          simp [d p q pq (by omega), d p r (by omega) (by omega), d p s (by omega) hs]),
        Finset.card_insert_of_notMem (by simp [d q r qr (by omega), d q s (by omega) hs]),
        Finset.card_insert_of_notMem (by simpa using d r s rs hs), Finset.card_singleton] at this
      omega
    · intro v hv
      have h := (rest_card nt no (k v)).1
      have e := count fun x => x != k v && !H.arc (k v) x && !H.arc x (k v)
      have same : (Finset.univ.filter fun x =>
          (x != k v && !H.arc (k v) x && !H.arc x (k v)) = true) = rest H (k v) := by
        ext x; simp [mem_rest, Gap, and_assoc]
      rw [same, h] at e
      refine le_trans (List.countP_mono_left fun y hy b => ?_) e.le
      have hy := List.mem_range.mp hy
      simp only [Bool.and_eq_true, bne_iff_ne] at b ⊢
      exact ⟨⟨fun e => b.1.1 (kinj y hy v hv e), b.1.2⟩, b.2⟩
    · intro v _
      obtain ⟨_, h₁, h₂, _⟩ := rest_card nt no (k v)
      have e := count fun x => H.arc (k v) x || H.arc x (k v)
      have same : (Finset.univ.filter fun x => (H.arc (k v) x || H.arc x (k v)) = true) =
          outs H (k v) ∪ ins H (k v) := by
        ext x; simp [mem_outs, mem_ins]
      rw [same] at e
      have := Finset.card_union_le (outs H (k v)) (ins H (k v))
      refine e.le.trans ?_
      omega
    · change H.arc a₁ c = true ∨ H.arc c a₁ = true
      unfold Gap at ta
      rcases h : H.arc a₁ c <;> rcases h' : H.arc c a₁ <;> simp_all
    · change H.arc b₁ c = true ∨ H.arc c b₁ = true
      unfold Gap at tb
      rcases h : H.arc b₁ c <;> rcases h' : H.arc c b₁ <;> simp_all
  refine no_graph facts ?_ ?_
  · simp only [knownArcs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨ka.1, ka.2.1, ka.2.2, kb.1, kb.2.1, kb.2.2, kp.1.2, kp.2.2, kq.1.2, kq.2.2,
      cyc.1, cyc.2.1, cyc.2.2⟩
  · simp only [knownGaps, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    exact ⟨cg, kp.1.1, kp.2.1, kq.1.1, kq.2.1, kw.1.1, kw.2.1.1, kw.2.2.1, g₁, g₂, g₃, g₄, g₅, g₆,
      kw.1.2, kw.2.1.2, kw.2.2.2, g₇, g₈⟩

#print axioms four_in_fifteen

end Ramsey112.Small
