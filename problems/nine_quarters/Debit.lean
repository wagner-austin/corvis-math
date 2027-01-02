import problems.nine_quarters.Limits
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z t u a b d e f : Fin n}

def spareSet (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :=
  univ.filter (Free G v)

def debit (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) :=
  inBlock G v u + three G v u + four G v u

theorem spare_mem : u ∈ spareSet G v ↔ Free G v u := by simp [spareSet]

theorem spare_sub : spareSet G v ⊆ G.neighborFinset v :=
  fun _ m => (mem_neighborFinset ..).mpr (spare_mem.mp m).edge

theorem one_sixth (dv : G.degree v = 8) (g : gift G v = 5/6)
    (dx : G.degree x = 5) (m : a ∈ asking G x) (mv : v ∈ payers G a) :
    three G x a ≤ 1/6 := by
  have mx := (ask_data m).2.1
  have o := (ask_data m).1
  have pos := ask_mem.mp m
  have nf : ¬ ∃ z, fullPayer G a z := by
    intro f
    have k : ¬ fullPayer G a x := by
      rintro (e|⟨d,_⟩)
      · have : v = x := by simpa [e] using mv
        grind
      · omega
    simp [three,f,k] at pos
  let P := payers G a
  let Z := P.filter fun w => gift G w = 0
  let T := ∑ w ∈ P, gift G w
  have lo : gift G v ≤ T := single_le_sum (f := gift G) (fun w _ => (gift_bounds G w).1) mv
  have gx := (gift_bounds G x).2.2.1.mpr (by omega)
  rw [three,ite_eq_left ⟨o,mx⟩,ite_eq_right nf]
  change (if 1 ≤ T then gift G x / T else gift G x + share (if Z = ∅ then P else Z) (1-T) x) ≤ _
  split
  · simp [gx]
  · rw [gx,zero_add]
    exact (share_le (by linarith)).trans (by linarith)

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem room (dv : G.degree v = 8) (ne : (ts G v).Nonempty) :
    (ts G v).card + (spareSet G v).card ≤ 6 := by
  obtain ⟨t,m⟩ := ne
  obtain ⟨vt,dt⟩ := ts_edge m
  obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt vt.symm
  have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have ds : Disjoint (ts G v) (spareSet G v) := by
    refine disjoint_left.mpr fun a mt ma => ?_
    have := (ts_edge mt).2
    have := (spare_mem.mp ma).deg
    omega
  have sk (u) (tu : G.Adj t u) : u ∉ ts G v ∪ spareSet G v := by
    intro mu
    rcases mem_union.mp mu with k|k
    · exact ts_separate hn c h dt (ts_edge k).2 tu
    · exact (spare_mem.mp k).nt t tu.symm dt
  have sub : insert x (insert y (ts G v ∪ spareSet G v)) ⊆ G.neighborFinset v := by
    simp only [insert_subset_iff,union_subset_iff,mem_neighborFinset]
    exact ⟨tri hn h dt vt.symm tx vx,tri hn h dt vt.symm ty vy,filter_subset _ _,spare_sub⟩
  have := card_le_card sub
  rw [card_insert_of_notMem (by simp only [mem_insert]; exact not_or.mpr ⟨xy,sk x tx⟩),
    card_insert_of_notMem (sk y ty),card_union_of_disjoint ds,card_neighborFinset_eq_degree,dv] at this
  omega

theorem debit_le (cov : Covered G) (dv : G.degree v = 8) (vu : G.Adj v u) :
    debit G v u ≤ 1 := by
  have nn : 0 ≤ load G v u := sum_nonneg fun _ _ => part_nonneg
  unfold debit
  linarith [carry_le hn c h cov (show 6 ≤ G.degree v by omega) vu.ne']

theorem debit_cases (cov : Covered G) (dv : G.degree v = 8) (vu : G.Adj v u)
    (nz : debit G v u ≠ 0) :
    Free G v u ∧ (G.degree u = 4 ∨ Five G v u) ∧
    (debit G v u ≤ 1/2 ∨ (ordinary G u ∧ debit G v u = three G v u) ∨ 1/2 < four G v u) := by
  rcases first_cases hn c h (show 6 ≤ G.degree v by omega) vu.ne' with ⟨S,b,k,d,le⟩|e
  · obtain ⟨du,nt⟩ := block_no_t hn c h b k d
    have fr : Free G v u := ⟨vu,by omega,noT nt⟩
    have out : outside G u := by
      intro T o m
      have ne : S ≠ T := by
        rintro rfl
        obtain ⟨a,x,z,_,eq,_,_,dz,_⟩ := b.2.2
        have := o.2.2.2 z (by simp [eq])
        omega
      have := regions_disjoint hn c h (.inr b) (.inl o) ne k m
      omega
    have no : ¬ ordinary G u := fun w => by
      rcases mem_union.mp k with i|i
      · exact w.2.2.2 S b i
      · have := Region.high (.inr b) i
        have := w.1
        omega
    have f : four G v u = 0 := by
      rcases mem_union.mp k with i|i
      · have := b.2.1 u i
        exact four_in (by omega)
      · exact four_none hn c h cov (.inr ⟨S,.inr b,i⟩)
    refine ⟨fr,du.imp_right (fun l => ⟨fr,l,out⟩),.inl ?_⟩
    simpa [debit,three,no,f] using inBlock_half hn c h (v := v) d
  by_cases o : ordinary G u
  · have f := four_in (G := G) (u := v) o.1.le
    exact ⟨⟨vu,o.1.ge,noT o.2.2.1⟩,.inl o.1,.inr (.inl ⟨o,by simp [debit,e,f]⟩)⟩
  have eq : debit G v u = four G v u := by simp [debit,e,three,o]
  have k : outside G u ∧ G.degree u = 5 ∧ balance3 G u < 0 := by
    by_contra n
    exact nz (by simp [eq,four,n])
  have nt := (deficit hn c h cov k.2.1 k.2.2).2.1
  have fr : Free G v u := ⟨vu,by have := k.2.1; omega,noT nt⟩
  exact ⟨fr,.inr ⟨fr,k.2.1,k.1⟩,by rw [eq]; exact (le_or_gt _ _).imp_right Or.inr⟩

theorem light (cov : Covered G) (dv : G.degree v = 8)
    (fr : Free G v u) (small : gift G v ≤ 1/2) (nf : ¬ Paid G v u) (du : G.degree u = 4) :
    debit G v u ≤ 1/2 := by
  by_contra! big
  rcases (debit_cases hn c h cov dv fr.edge (by linarith)).2.2 with k|⟨o,e⟩|k
  · linarith
  · rw [e] at big
    exact big.not_ge ((three_le_gift (by omega) (fun f => nf ⟨o,f⟩)).trans small)
  · rw [four_in du.le] at k
    norm_num at k

theorem no_high (cov : Covered G) (dv : G.degree v = 8) (g : gift G v = 5/6)
    (bad : 1/2 < four G v x) : False := by
  obtain ⟨dx,size,all⟩ := heavy_four hn c h cov bad
  have neg : balance3 G x < 0 := by
    by_contra no
    norm_num [four,no] at bad
  have bill := (deficit hn c h cov dx neg).2.2.2.1
  have le := sum_le_card_nsmul (asking G x) (three G x) (1/6) (by
    intro a m
    have av := (all a m).1
    have positive := spent_high hn c h (by omega) (ask_data m).1 av.symm
    exact one_sixth dv g dx m (mem_filter.mpr ⟨(mem_neighborFinset ..).mpr av,
      outside_large (by omega),.inr ⟨by omega,positive⟩⟩))
  rw [size] at le
  norm_num at le
  linarith

end NineQuarters.Rule.Eight
