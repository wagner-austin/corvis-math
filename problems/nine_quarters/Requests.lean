import problems.nine_quarters.Billing
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {v q u z : Fin n}

def Covered (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∀ v, ordinary G v → ∀ u, G.Adj v u → u ∉ payers G v → Nonpayer G u

def asking (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : Fin n) :=
  univ.filter fun v => 0 < three G q v

theorem ask_mem : v ∈ asking G q ↔ 0 < three G q v := by simp [asking]

theorem ask_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : Fin n) :
    (∑ v ∈ asking G q, three G q v) = ∑ v, three G q v :=
  sum_subset (subset_univ _) fun v _ no =>
    le_antisymm (le_of_not_gt (mt ask_mem.mpr no)) (three_nonneg G q v)

theorem payer_adj (p : u ∈ payers G v) : G.Adj v u :=
  (mem_neighborFinset ..).mp (mem_filter.mp p).1

theorem payer_degree (p : u ∈ payers G v) : 5 ≤ G.degree u := by
  rcases (mem_filter.mp p).2.2 with ⟨e,_⟩|⟨e,_⟩ <;> omega

theorem payer_move (p : u ∈ payers G v) (e : G.Adj z u) : u ∈ payers G z :=
  mem_filter.mpr ⟨(mem_neighborFinset ..).mpr e,(mem_filter.mp p).2⟩

theorem five_payer (dq : G.degree q = 5) (p : q ∈ payers G v) :
    outside G q ∧ ts G q = ∅ := by
  obtain ⟨o,k⟩ := (mem_filter.mp p).2
  exact ⟨o,(k.resolve_right (by rintro ⟨d,_⟩; omega)).2⟩

theorem ask_data (a : v ∈ asking G q) :
    ordinary G v ∧ q ∈ payers G v ∧ G.Adj q v := by
  obtain ⟨o,p⟩ := three_support (ask_mem.mp a)
  exact ⟨o,p,(payer_adj p).symm⟩

theorem ask_lows (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : Fin n) :
    asking G q ⊆ lows G q := by
  intro v a
  obtain ⟨o,_,e⟩ := ask_data a
  exact mem_filter.mpr ⟨(mem_neighborFinset ..).mpr e,o.1⟩

theorem pair_payer (dq : G.degree q = 5) (a : v ∈ asking G q)
    (two : (payers G v).card = 2) (none : eligible G q = ∅) :
    ∃ p, p ≠ q ∧ p ∈ payers G v ∧ payers G v = {p,q} ∧
      ((G.degree p = 5 ∧ ts G p = ∅) ∨ (G.degree p = 6 ∧ ¬ G.Adj q p)) := by
  obtain ⟨o,m,_⟩ := ask_data a
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < ((payers G v).erase q).card by
    rw [card_erase_of_mem m,two]; decide)
  obtain ⟨ne,mp⟩ := mem_erase.mp hp
  have eq : payers G v = {p,q} := by
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      rw [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption
    rw [two,card_eq_two.mpr ⟨_,_,ne,rfl⟩]
  refine ⟨p,ne,mp,eq,?_⟩
  have d := payer_degree mp
  by_cases l : G.degree p = 5
  · exact Or.inl ⟨l,(five_payer l mp).2⟩
  have less : G.degree p < 7 := by
    by_contra! ge
    have full : fullPayer G v p := Or.inr ⟨ge,q,dq,eq,none⟩
    have nf : ¬ fullPayer G v q := fun f => ne (full_unique full f)
    have pos := ask_mem.mp a
    simp [three,o,m,show ∃ p, fullPayer G v p from ⟨_,full⟩,nf] at pos
  refine Or.inr ⟨by omega,fun e => ?_⟩
  have : p ∈ eligible G q := mem_filter.mpr ⟨payer_move mp e,by omega⟩
  simp [none] at this

theorem top_ne (ne : (eligible G q).Nonempty) : (eligibleTop G q).Nonempty := by
  obtain ⟨x,hx,le⟩ := exists_max_image (eligible G q) (fun v => G.degree v) ne
  exact ⟨x,mem_filter.mpr ⟨hx,le⟩⟩

theorem five_final (dq : G.degree q = 5)
    (rescue : balance3 G q < 0 → outside G q ∧ (eligible G q).Nonempty) :
    0 ≤ finalCharge G q := by
  have no (v) : four G q v = 0 := by
    have ex : q ∉ eligibleTop G v := by
      intro e
      have := (mem_filter.mp (mem_filter.mp e).1).2
      omega
    simp [four,share,ex]
  unfold finalCharge after
  simp only [no,sum_const_zero,sub_zero]
  by_cases neg : balance3 G q < 0
  · obtain ⟨o,ne⟩ := rescue neg
    simp only [four,o,dq,neg,and_self,ite_true]
    rw [share_total (top_ne ne)]
    exact le_of_eq (add_neg_cancel _).symm
  · simpa [four,neg] using (le_of_not_gt neg)

end NineQuarters.Rule
