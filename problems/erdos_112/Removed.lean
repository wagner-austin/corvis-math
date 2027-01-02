import problems.erdos_112.RemovedStatement
import problems.erdos_112.Naming
import Mathlib.Data.Finset.Sort

namespace Ramsey112

open Finset

variable {M : Matrix55} {G : Oriented 30}

theorem drop_root (p : Fin 30 → Bool) :
    (univ.filter fun y => y ≠ root ∧ p y = true).card + (if p root = true then 1 else 0) =
      (univ.filter fun y => p y = true).card := by
  by_cases h : p root = true
  · have : (univ.filter fun y => p y = true) =
        insert root (univ.filter fun y => y ≠ root ∧ p y = true) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hy
        by_cases hr : y = root
        · exact .inl hr
        · exact .inr ⟨hr, hy⟩
      · rintro (rfl | hy)
        · exact h
        · exact hy.2
    rw [this, card_insert_of_notMem (by simp), ite_eq_left h]
  · rw [ite_eq_right h, Nat.add_zero]
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hy => hy.2, fun hy => ⟨fun e => h (e ▸ hy), hy⟩⟩

theorem out_le (hc : Candidate G) (v : Fin 30) :
    (univ.filter fun x => G.arc v x = true).card ≤ 5 :=
  card_le_five hc.2 _ fun _ hx _ hy _ => same_out hc.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem in_le (hc : Candidate G) (v : Fin 30) :
    (univ.filter fun x => G.arc x v = true).card ≤ 5 :=
  card_le_five hc.2 _ fun _ hx _ hy _ => same_in hc.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2

theorem apart_insert_root (hr : Rooted M G) {t : Finset (Fin 30)} (ht : t ⊆ outer)
    (h : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.arc x y = false) :
    ∀ x ∈ insert root t, ∀ y ∈ insert root t, x ≠ y → G.arc x y = false := by
  intro x hx y hy hxy
  rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
  · exact (hxy rfl).elim
  · exact (outer_root hr (ht hy)).1
  · exact (outer_root hr (ht hx)).2
  · exact h x hx y hy hxy

theorem outer_four (hc : Candidate G) (hr : Rooted M G) {t : Finset (Fin 30)} (ht : t ⊆ outer)
    (h : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.arc x y = false) : t.card ≤ 4 := by
  have := card_le_five hc.2 _ (apart_insert_root hr ht h)
  rw [card_insert_of_notMem fun e => root_not_outer (ht e)] at this
  omega

theorem fifteen (small : FourInFifteen) (ht : NoTransitive G) (t : Finset (Fin 30))
    (hcard : 15 ≤ t.card) : ∃ u ⊆ t, u.card = 4 ∧
      ∀ x ∈ u, ∀ y ∈ u, x ≠ y → G.arc x y = false := by
  obtain ⟨w, hw, hw15⟩ := exists_subset_card_eq hcard
  let e : Fin 15 ↪o Fin 30 := w.orderEmbOfFin hw15
  obtain ⟨s, hn, hs, hl⟩ := small
    ⟨fun x y => G.arc (e x) (e y), fun x y => G.asymmetric (e x) (e y)⟩
    (fun x y z => ht (e x) (e y) (e z))
  refine ⟨s.toFinset.map e.toEmbedding, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hw (w.orderEmbOfFin_mem hw15 i)
  · rw [card_map, List.toFinset_card_of_nodup hn, hl]
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hs i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) fun h => hxy (h ▸ rfl)

theorem inside_le (hc : Candidate G) (hr : Rooted M G) (x : Fin 30) : inside G x ≤ 8 := by
  have h₁ := outer_four hc hr (t := outer.filter fun y => G.arc x y = true) (filter_subset _ _)
    fun a ha b hb _ => same_out hc.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h₂ := outer_four hc hr (t := outer.filter fun y => G.arc y x = true) (filter_subset _ _)
    fun a ha b hb _ => same_in hc.1 (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have : (outer.filter fun y => adj G x y = true) ⊆
      (outer.filter fun y => G.arc x y = true) ∪ outer.filter fun y => G.arc y x = true := by
    intro y hy
    obtain ⟨h₃, h₄⟩ := mem_filter.mp hy
    simp only [adj, Bool.or_eq_true] at h₄
    rcases h₄ with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h₃, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h₃, h⟩)
  have := (card_le_card this).trans (card_union_le _ _)
  unfold inside
  omega

theorem inside_ge (small : FourInFifteen) (hc : Candidate G) (hr : Rooted M G) {x : Fin 30}
    (hx : x ∈ outer) : 4 ≤ inside G x := by
  by_contra h
  have count := card_filter_add_card_filter_not (s := outer.erase x) (fun y => adj G x y = true)
  have same : ((outer.erase x).filter fun y => adj G x y = true).card = inside G x := by
    unfold inside
    congr 1
    ext y
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun e => by
      rw [e, adj_self] at h; exact Bool.false_ne_true h.2, h.1⟩, h.2⟩⟩
  rw [same, card_erase_of_mem hx, outer_card] at count
  obtain ⟨u, hu, hu4, hind⟩ := fifteen small hc.1
    ((outer.erase x).filter fun y => ¬ adj G x y = true) (by omega)
  have far : ∀ y ∈ u, y ≠ x ∧ y ∈ outer ∧ adj G x y = false := by
    intro y hy
    obtain ⟨h₁, h₂⟩ := mem_filter.mp (hu hy)
    exact ⟨(mem_erase.mp h₁).1, (mem_erase.mp h₁).2, by simpa using h₂⟩
  have hxu : x ∉ u := fun e => (far x e).1 rfl
  have := outer_four hc hr (t := insert x u) (by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    · exact (far y hy).2.1) (by
    intro a ha b hb hab
    rcases mem_insert.mp ha with ea | ha' <;> rcases mem_insert.mp hb with eb | hb'
    · exact (hab (ea.trans eb.symm)).elim
    · rw [ea]; exact (adj_false.mp (far b hb').2.2).1
    · rw [eb]; exact (adj_false.mp (far a ha').2.2).2
    · exact hind a ha' b hb' hab)
  rw [card_insert_of_notMem hxu] at this
  omega

theorem removed (small : FourInFifteen) (hc : Candidate G) (hd : ∀ v, 8 ≤ degree G v)
    (hr : Rooted M G) : Removed G := by
  have facts : ∀ v, (univ.filter fun x => G.arc v x = true).card ≤ 5 ∧
      (univ.filter fun x => G.arc x v = true).card ≤ 5 ∧
      8 ≤ (univ.filter fun x => G.arc v x = true).card +
        (univ.filter fun x => G.arc x v = true).card := fun v =>
    ⟨out_le hc v, in_le hc v, degree_eq (G := G) v ▸ hd v⟩
  have hl : ∀ v, leaves G v + (if G.arc v root = true then 1 else 0) =
      (univ.filter fun x => G.arc v x = true).card := fun v => drop_root (G.arc v)
  have he : ∀ v, enters G v + (if G.arc root v = true then 1 else 0) =
      (univ.filter fun x => G.arc x v = true).card := fun v => drop_root fun x => G.arc x v
  refine
    { transitive := fun x y z _ _ _ => hc.1 x y z
      successor := fun i => ?_
      predecessor := fun i => ?_
      outside := fun x hx => ?_
      insideDegree := fun x hx => ⟨inside_ge small hc hr hx, inside_le hc hr x⟩
      noFive := fun t ht h5 h => ?_
      noSixSplit := fun s hs t ht _ h6 hsa hta => ?_ }
  · have h₁ := (root_member hr i).1
    have h₂ := G.asymmetric _ _ h₁
    have a := facts (member .A i)
    have b := hl (member .A i)
    have c := he (member .A i)
    simp only [h₁, h₂, ite_true, Bool.false_eq_true, ite_false] at b c
    omega
  · have h₁ := (root_member hr i).2
    have h₂ := G.asymmetric _ _ h₁
    have a := facts (member .B i)
    have b := hl (member .B i)
    have c := he (member .B i)
    simp only [h₁, h₂, ite_true, Bool.false_eq_true, ite_false] at b c
    omega
  · obtain ⟨h₁, h₂⟩ := outer_root hr hx
    have a := facts x
    have b := hl x
    have c := he x
    simp only [h₁, h₂, Bool.false_eq_true, ite_false] at b c
    omega
  · have := outer_four hc hr ht fun x hx y hy hxy => (adj_false.mp (h x hx y hy hxy)).1
    omega
  · by_contra none
    push Not at none
    have cross : ∀ x ∈ s, ∀ y ∈ t, adj G x y = false := fun x hx y hy => by
      simpa using none x hx y hy
    have dis : Disjoint s t := by
      rw [disjoint_left]
      intro x h₁ h₂
      have h₃ := (mem_filter.mp (hs h₁)).2
      have h₄ := (mem_outer.mp (ht h₂)).1
      omega
    have := card_le_five hc.2 (s ∪ t) (by
      intro x hx y hy hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact (adj_false.mp (hsa x hx y hy hxy)).1
      · exact (adj_false.mp (cross x hx y hy)).1
      · exact (adj_false.mp (cross y hy x hx)).2
      · exact (adj_false.mp (hta x hx y hy hxy)).1)
    rw [card_union_of_disjoint dis] at this
    omega

theorem rooting (hc : Candidate G) (v : Fin 30) (hv : degree G v = 10) :
    ∃ (name : Equiv.Perm (Fin 30)) (M : Matrix55), name root = v ∧ Rooted M (rename G name) := by
  classical
  let O := univ.filter fun x => G.arc v x = true
  let I := univ.filter fun x => G.arc x v = true
  have h₁ : O.card ≤ 5 := out_le hc v
  have h₂ : I.card ≤ 5 := in_le hc v
  have h₃ : O.card + I.card = 10 := (degree_eq v).symm.trans hv
  let o : Fin 5 ↪o Fin 30 := O.orderEmbOfFin (by omega)
  let q : Fin 5 ↪o Fin 30 := I.orderEmbOfFin (by omega)
  have ho : ∀ i, G.arc v (o i) = true := fun i => (mem_filter.mp (O.orderEmbOfFin_mem _ i)).2
  have hq : ∀ i, G.arc (q i) v = true := fun i => (mem_filter.mp (I.orderEmbOfFin_mem _ i)).2
  have loop : G.arc v v = false := (adj_false.mp (adj_self v)).1
  have hoq : ∀ i j, o i ≠ q j := fun i j e => by
    have := G.asymmetric _ _ (ho i)
    rw [e, hq j] at this
    exact Bool.false_ne_true this.symm
  have hov : ∀ i, o i ≠ v := fun i e => by
    have := ho i
    rw [e, loop] at this
    exact Bool.false_ne_true this
  have hqv : ∀ i, q i ≠ v := fun i e => by
    have := hq i
    rw [e, loop] at this
    exact Bool.false_ne_true this
  let f : Fin 30 → Fin 30 := fun x =>
    if h : x.val < 5 then o ⟨x.val, h⟩
    else if h : x.val < 10 then q ⟨x.val - 5, by omega⟩ else v
  have fA : ∀ i, f (member .A i) = o i := fun i => by
    simp only [f, member, i.isLt, dite_true]
  have fB : ∀ i, f (member .B i) = q i := fun i => by
    have h₄ : ¬ 5 + i.val < 5 := by omega
    have h₅ : 5 + i.val < 10 := by omega
    simp only [f, member, h₄, h₅, dite_true, dite_false, Nat.add_sub_cancel_left]
  have fR : f root = v := by simp [f, root]
  have inj : Set.InjOn f (outerᶜ : Finset (Fin 30)) := by
    intro x hx y hy hxy
    have hx := mem_compl.mp (mem_coe.mp hx)
    have hy := mem_compl.mp (mem_coe.mp hy)
    rcases vertex_cases .A x with h | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hx h).elim
    all_goals rcases vertex_cases .A y with h' | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    all_goals first
      | exact (hy h').elim
      | rfl
      | (simp only [opposite, fA, fB, fR] at hxy
         first
          | exact (hov _ hxy).elim
          | exact (hov _ hxy.symm).elim
          | exact (hqv _ hxy).elim
          | exact (hqv _ hxy.symm).elim
          | exact (hoq _ _ hxy).elim
          | exact (hoq _ _ hxy.symm).elim
          | rw [o.injective hxy]
          | rw [q.injective hxy])
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin 30)))
    (by simp) (subset_univ ((outerᶜ : Finset (Fin 30)).image f)) inj
  let name : Equiv.Perm (Fin 30) := g.trans (Equiv.subtypeUnivEquiv fun x => mem_univ x)
  have hname : ∀ x, x ∉ outer → name x = f x := fun x hx => hg x (mem_compl.mpr hx)
  have nA : ∀ i, name (member .A i) = o i := fun i => (hname _ (member_not_outer _ i)).trans (fA i)
  have nB : ∀ i, name (member .B i) = q i := fun i => (hname _ (member_not_outer _ i)).trans (fB i)
  have nR : name root = v := (hname _ root_not_outer).trans fR
  have allO : ∀ y, G.arc v y = true → ∃ i, y = o i := fun y hy => by
    have : y ∈ Set.range o := by
      rw [show Set.range o = (O : Set (Fin 30)) from O.range_orderEmbOfFin _]
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy⟩)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩
  have allI : ∀ y, G.arc y v = true → ∃ i, y = q i := fun y hy => by
    have : y ∈ Set.range q := by
      rw [show Set.range q = (I : Set (Fin 30)) from I.range_orderEmbOfFin _]
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy⟩)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, hi.symm⟩
  refine ⟨name, fun i j => G.arc (name (member .A i)) (name (member .B j)), nR, ?_, ?_, ?_⟩
  · intro x
    show G.arc (name root) (name x) = _
    rw [nR, Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := allO _ h
      rw [← nA i] at hi
      rw [name.injective hi]
      exact i.isLt
    · intro h
      have : x = member .A ⟨x.val, h⟩ := rfl
      rw [this, nA]
      exact ho _
  · intro x
    show G.arc (name x) (name root) = _
    rw [nR, Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := allI _ h
      rw [← nB i] at hi
      rw [name.injective hi]
      show 5 ≤ 5 + i.val ∧ 5 + i.val < 10
      omega
    · intro h
      have : x = member .B ⟨x.val - 5, by omega⟩ :=
        Fin.ext (show x.val = 5 + (x.val - 5) by omega)
      rw [this, nB]
      exact hq _
  · intro i j
    rfl

theorem root_statement : RootStatement := by
  intro small G hc hd v hv
  obtain ⟨first, M, hfirst, hr⟩ := rooting hc v hv
  have hc₁ : Candidate (rename G first) := ⟨rename_noTransitive hc.1, rename_noSix hc.2⟩
  have hd₁ : ∀ x, 8 ≤ degree (rename G first) x := fun x => by rw [rename_degree]; exact hd _
  obtain ⟨second, hf, hr₂, hl⟩ := naming M _ hc₁ hd₁ hr
  have hc₂ : Candidate (rename (rename G first) second) :=
    ⟨rename_noTransitive hc₁.1, rename_noSix hc₁.2⟩
  have hd₂ : ∀ x, 8 ≤ degree (rename (rename G first) second) x := fun x => by
    rw [rename_degree]; exact hd₁ _
  refine ⟨second.trans first, M, ?_, hr₂, hl, removed small hc₂ hd₂ hr₂⟩
  rw [Equiv.trans_apply, hf _ root_not_outer, hfirst]

#print axioms root_statement

end Ramsey112
