import problems.nine_quarters.Near
import problems.nine_quarters.Covered
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Seven
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v u f x y t a q : Fin n}

def act (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) : ℚ :=
  inBlock G v u + asks G v u
def live (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :=
  (G.neighborFinset v).filter fun u => act G v u ≠ 0
def fulls (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :=
  (G.neighborFinset v).filter fun u => ordinary G u ∧ fullPayer G u v

theorem inBlock_nonneg : 0 ≤ inBlock G v u :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem four_nonneg : 0 ≤ four G v u := by
  unfold four
  split
  · rename_i k
    exact share_nonneg (by linarith [k.2.2])
  · exact le_rfl

theorem asks_nonneg : 0 ≤ asks G v u := add_nonneg (three_nonneg G v u) four_nonneg

theorem count {L : List (Fin n)} (dv : G.degree v = 7) (nd : L.Nodup)
    (off : ∀ p ∈ L, G.Adj v p ∧ p ∉ live G v) : (live G v).card + L.length ≤ 7 := by
  have dis : Disjoint (live G v) L.toFinset := by
    rw [Finset.disjoint_left]
    exact fun p m k => (off p (List.mem_toFinset.mp k)).2 m
  have sub : live G v ∪ L.toFinset ⊆ G.neighborFinset v := by
    intro p m
    rcases mem_union.mp m with m|m
    · exact (mem_filter.mp m).1
    · exact (mem_neighborFinset ..).mpr (off p (List.mem_toFinset.mp m)).1
  have := card_le_card sub
  rwa [card_union_of_disjoint dis,List.toFinset_card_of_nodup nd,card_neighborFinset_eq_degree,
    dv] at this

theorem self_off : v ∉ live G v := fun m =>
  G.irrefl ((mem_neighborFinset ..).mp (mem_filter.mp m).1)

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem block_act {S : Finset (Fin n)} (b : Block G S) (k : u ∈ S ∪ boundary G S)
    (d : G.degree u ≤ 5) (cov : Covered G) : asks G v u = 0 := by
  have no : ¬ ordinary G u := fun o => by
    rcases mem_union.mp k with i|i
    · exact o.2.2.2 S b i
    · have := Region.high (.inr b) i
      have := o.1
      omega
  have f : four G v u = 0 := by
    rcases mem_union.mp k with i|i
    · have := b.2.1 u i
      exact four_in (by omega)
    · exact four_none hn c h cov (.inr ⟨S,.inr b,i⟩)
  simp [asks,three,no,f]

theorem act_cases (cov : Covered G) (dv : 6 ≤ G.degree v) (ne : u ≠ v) :
    (inBlock G v u ≤ 1/2 ∧ asks G v u = 0 ∧ (G.degree u = 4 ∨ G.degree u = 5) ∧ ts G u = ∅ ∧
      ∃ S, Block G S ∧ v ∈ boundary G S ∧ u ∈ S ∪ boundary G S) ∨ inBlock G v u = 0 := by
  by_cases ex : ∃ S, Block G S ∧ v ∈ boundary G S ∧ u ∈ S ∪ boundary G S
  · obtain ⟨S,b,m,k⟩ := ex
    have d := block_large b dv m k ne
    obtain ⟨d',nt⟩ := block_no_t hn c h b k d
    exact .inl ⟨inBlock_half hn c h d,block_act hn c h b k d cov,d',nt,S,b,m,k⟩
  · push Not at ex
    exact .inr (inBlock_none ex)

theorem act_le_one (cov : Covered G) (dv : 6 ≤ G.degree v) (ne : u ≠ v) : act G v u ≤ 1 := by
  have := carry_le hn c h cov dv ne
  have pos : 0 ≤ load G v u := sum_nonneg fun _ _ => part_nonneg
  unfold act asks
  linarith

theorem live_as (cov : Covered G) (dv : 6 ≤ G.degree v) (m : u ∈ live G v) : As G v u := by
  obtain ⟨vu,k⟩ := mem_filter.mp m
  rw [mem_neighborFinset] at vu
  rcases act_cases hn c h cov dv vu.ne' with ⟨_,_,d,nt,_⟩|e
  · exact ⟨vu,noT nt,d⟩
  · obtain ⟨nt,d⟩ := ask_kind hn c h cov (v := v) (u := u) (by simpa [act,e] using k)
    exact ⟨vu,nt,d.imp_right And.left⟩

theorem block_four (k : inBlock G v u ≠ 0) : 4 ≤ (live G v).card := by
  obtain ⟨S,b,m⟩ : ∃ S, Block G S ∧ v ∈ boundary G S := by
    by_contra! no
    exact k (inBlock_none fun S b m => absurd m (no S b))
  rw [← region_four hn c h (.inr b) (mem_union_right _ m)]
  refine card_le_card fun w hw => ?_
  obtain ⟨vw,i⟩ := mem_inter.mp hw
  refine mem_filter.mpr ⟨vw,ne_of_gt ?_⟩
  have := single_le_sum (f := fun S : Finset (Fin n) =>
    if Block G S ∧ v ∈ boundary G S ∧ w ∈ S ∪ boundary G S then (1/2 : ℚ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) (mem_univ S)
  rw [ite_eq_left ⟨b,m,i⟩] at this
  have pos := asks_nonneg (G := G) (v := v) (u := w)
  unfold act inBlock
  linarith

omit hn c h in
theorem full_live (m : f ∈ fulls G v) : f ∈ live G v := by
  obtain ⟨vf,o,k⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨vf,ne_of_gt ?_⟩
  have := full_three o k
  have := inBlock_nonneg (G := G) (v := v) (u := f)
  have := four_nonneg (G := G) (v := v) (u := f)
  unfold act asks
  linarith

theorem low_act (cov : Covered G) (dv : 6 ≤ G.degree v) (ne : u ≠ v) (r : ℚ) (rr : 1/2 ≤ r)
    (g : gift G v ≤ r) (l : four G v u ≤ r) (nf : u ∉ fulls G v) : act G v u ≤ r := by
  rcases act_cases hn c h cov dv ne with ⟨e,z,_⟩|e
  · unfold act
    linarith
  unfold act asks
  rw [e,zero_add]
  by_cases d : G.degree u = 5
  · rwa [five_in_three d,zero_add]
  · have z : four G v u = 0 := by simp [four,d]
    rw [z,add_zero]
    by_cases pos : 0 < three G v u
    · obtain ⟨o,m⟩ := three_support pos
      refine (three_le_gift dv fun k => nf ?_).trans g
      exact mem_filter.mpr ⟨(mem_neighborFinset ..).mpr (payer_adj m).symm,o,k⟩
    · linarith

theorem act_sum (cov : Covered G) (dv : 6 ≤ G.degree v) (g : gift G v = 1/2)
    (light : ∀ u, four G v u ≤ 1/2) :
    (∑ u ∈ G.neighborFinset v, act G v u) ≤ ((live G v).card + (fulls G v).card) * (1/2) := by
  have e : (∑ u ∈ G.neighborFinset v, act G v u) = ∑ u ∈ live G v, act G v u :=
    (sum_filter_ne_zero _).symm
  have one (u) (m : u ∈ live G v) :
      act G v u ≤ 1/2 + if u ∈ fulls G v then 1/2 else 0 := by
    have ne := ((mem_neighborFinset ..).mp (mem_filter.mp m).1).ne'
    split
    · linarith [act_le_one hn c h cov dv ne]
    · rename_i nf
      linarith [low_act hn c h cov dv ne (1/2) le_rfl g.le (light u) nf]
  rw [e]
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib,sum_const,sum_ite_mem,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have : ((live G v ∩ fulls G v).card : ℚ) ≤ (fulls G v).card := by
    exact_mod_cast card_le_card inter_subset_right
  linarith

omit hn c h in
theorem heavy_adj (bad : 1/2 < four G v q) : G.Adj v q := by
  have m : v ∈ eligibleTop G q := by
    by_contra no
    norm_num [four,share,no] at bad
  exact (payer_adj (mem_filter.mp (mem_filter.mp m).1).1).symm

theorem heavy_sum (cov : Covered G) (dv : G.degree v = 7) (g : gift G v = 1/2)
    (bad : 1/2 < four G v q) : (∑ u ∈ G.neighborFinset v, act G v u) ≤ 5 := by
  obtain ⟨dq,size,all⟩ := heavy_four hn c h cov bad
  have sub : asking G q ⊆ G.neighborFinset v := fun a m =>
    (mem_neighborFinset ..).mpr (all a m).1.symm
  rw [← sum_sdiff sub]
  have le1 := sum_le_card_nsmul (G.neighborFinset v \ asking G q) (act G v) 1 fun u m =>
    act_le_one hn c h cov (by omega) ((mem_neighborFinset ..).mp (mem_sdiff.mp m).1).ne'
  have le2 := sum_le_card_nsmul (asking G q) (act G v) (1/2) fun u m => by
    refine low_act hn c h cov (by omega) (all u m).1.ne _ le_rfl g.le ?_
      fun k => (all u m).2 (mem_filter.mp k).2.2
    rw [four_in (by rw [(ask_data m).1.1])]
    norm_num
  rw [card_sdiff_of_subset sub,card_neighborFinset_eq_degree,dv,size] at le1
  rw [size] at le2
  norm_num at le1 le2
  linarith

omit hn c h in
theorem one_third (dv : G.degree v = 7) (g : gift G v = 2/3)
    (dq : G.degree q = 5) (m : a ∈ asking G q) (mv : v ∈ payers G a) :
    three G q a ≤ 1/3 := by
  have mx := (ask_data m).2.1
  have o := (ask_data m).1
  have pos := ask_mem.mp m
  have nf : ¬ ∃ z, fullPayer G a z := by
    intro f
    have k : ¬ fullPayer G a q := by
      rintro (e|⟨d,_⟩)
      · have : v = q := by simpa [e] using mv
        grind
      · omega
    simp [three,f,k] at pos
  let P := payers G a
  let Z := P.filter fun w => gift G w = 0
  let T := ∑ w ∈ P, gift G w
  have lo : gift G v ≤ T := single_le_sum (f := gift G) (fun w _ => (gift_bounds G w).1) mv
  have gq := (gift_bounds G q).2.2.1.mpr (by omega)
  rw [three,ite_eq_left ⟨o,mx⟩,ite_eq_right nf]
  change (if 1 ≤ T then gift G q / T else gift G q + share (if Z = ∅ then P else Z) (1-T) q) ≤ _
  split
  · simp [gq]
  · rw [gq,zero_add]
    exact (share_le (by linarith)).trans (by linarith)

theorem no_heavy (cov : Covered G) (dv : G.degree v = 7) (g : gift G v = 2/3) :
    four G v q ≤ 1/2 := by
  by_contra! bad
  obtain ⟨dq,size,all⟩ := heavy_four hn c h cov bad
  have neg : balance3 G q < 0 := by
    by_contra no
    norm_num [four,no] at bad
  have bill := (deficit hn c h cov dq neg).2.2.2.1
  have le := sum_le_card_nsmul (asking G q) (three G q) (1/3) (by
    intro a m
    have av := (all a m).1
    have positive := spent_high hn c h (by omega) (ask_data m).1 av.symm
    exact one_third dv g dq m (mem_filter.mpr ⟨(mem_neighborFinset ..).mpr av,
      outside_large (by omega),.inr ⟨by omega,positive⟩⟩))
  rw [size] at le
  norm_num at le
  have b : four G v q ≤ -balance3 G q := by
    unfold four
    split
    · exact share_le (by linarith)
    · linarith
  linarith

theorem near_t (cov : Covered G) (dv : 6 ≤ G.degree v) (mt : t ∈ ts G v)
    (e : u = t ∨ (G.Adj t u ∧ v ≠ u)) : G.Adj v u ∧ u ∉ live G v := by
  obtain ⟨vu,z⟩ := near hn c h cov mt e
  refine ⟨vu,fun m => ?_⟩
  have k := live_as hn c h cov dv m
  obtain ⟨_,dt⟩ := mem_filter.mp mt
  rcases e with rfl|⟨tu,_⟩
  · have := k.deg
    omega
  · exact k.nt t tu.symm dt

theorem light_t (cov : Covered G) (dv : G.degree v = 7) (mt : t ∈ ts G v) :
    four G v q ≤ 1/2 := by
  by_contra! bad
  obtain ⟨dq,size,all⟩ := heavy_four hn c h cov bad
  have vq := heavy_adj bad
  obtain ⟨vt,dt⟩ := mem_filter.mp mt
  rw [mem_neighborFinset] at vt
  obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt vt.symm
  have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have no : four G v q ≠ 0 := by linarith
  have nq (e : G.Adj q t) : False := no (four_none hn c h cov (.inl (ne_empty_of_mem (in_ts e dt))))
  have sub : ({t,x,y,q} : Finset (Fin n)) ∪ asking G q ⊆ G.neighborFinset v := by
    intro u hu
    rw [mem_neighborFinset]
    rcases mem_union.mp hu with m|m
    · simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact vt
      · exact tri hn h dt vt.symm tx vx
      · exact tri hn h dt vt.symm ty vy
      · exact vq
    · exact (all u m).1.symm
  have dis : Disjoint ({t,x,y,q} : Finset (Fin n)) (asking G q) := by
    rw [Finset.disjoint_left]
    intro u m k
    obtain ⟨d,_,nt⟩ := ask_info k
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · omega
    · exact nt t tx.symm dt
    · exact nt t ty.symm dt
    · omega
  have le := card_le_card sub
  have tq : t ≠ q := by rintro rfl; omega
  have xq : x ≠ q := by rintro rfl; exact nq tx.symm
  have yq : y ≠ q := by rintro rfl; exact nq ty.symm
  have ct : ({t,x,y,q} : Finset (Fin n)).card = 4 := by
    simp [card_insert_of_notMem,tx.ne,ty.ne,tq,xy,xq,yq]
  rw [card_union_of_disjoint dis,card_neighborFinset_eq_degree,ct,size,dv] at le
  omega

theorem pick (cov : Covered G) (dv : 7 ≤ G.degree v) (k m : ℕ) (hk : k ≤ (fulls G v).card)
    (hm : k + m ≤ (live G v).card) {P : List (Fin n)} (nd : P.Nodup)
    (off : ∀ p ∈ P, p ∉ live G v) :
    ∃ F B C : List (Fin n), F.length = k ∧ B.length + C.length = m ∧
      (P ++ F ++ B ++ C).Nodup ∧ (∀ f ∈ F, Fu G v f) ∧
      (∀ b ∈ B, As G v b ∧ G.degree b = 4) ∧
      (∀ b ∈ C, As G v b ∧ G.degree b = 5) ∧ ∀ b ∈ C, b ∈ live G v := by
  obtain ⟨S,hS,cS⟩ := exists_subset_card_eq hk
  have SL : S ⊆ live G v := hS.trans fun _ => full_live
  obtain ⟨R,hR,cR⟩ := exists_subset_card_eq (s := live G v \ S) (n := m) (by
    rw [card_sdiff_of_subset SL]; omega)
  have RL (b) (i : b ∈ R) : b ∈ live G v ∧ b ∉ S := mem_sdiff.mp (hR i)
  refine ⟨S.toList,(R.filter fun b => G.degree b = 4).toList,
    (R.filter fun b => ¬ G.degree b = 4).toList,by simpa using cS,?_,?_,?_,?_,?_,?_⟩
  · simpa [cR] using card_filter_add_card_filter_not (s := R) (fun b => G.degree b = 4)
  · simp only [List.nodup_append,nodup_toList,nd,true_and,mem_toList,List.mem_append,mem_filter]
    refine ⟨⟨fun a i b j => ?_,?_⟩,?_⟩
    · rintro rfl; exact off a i (SL j)
    · rintro a (i|i) b ⟨j,_⟩ rfl
      · exact off a i (RL a j).1
      · exact (RL a j).2 i
    · rintro a ((i|i)|i) b ⟨j,d⟩ rfl
      · exact off a i (RL a j).1
      · exact (RL a j).2 i
      · exact d i.2
  · intro f m
    obtain ⟨_,o,k⟩ := mem_filter.mp (hS (mem_toList.mp m))
    exact full_fu hn c h cov dv o k
  · intro b m
    obtain ⟨i,d⟩ := mem_filter.mp (mem_toList.mp m)
    exact ⟨live_as hn c h cov (by omega) (RL b i).1,d⟩
  · intro b m
    obtain ⟨i,d⟩ := mem_filter.mp (mem_toList.mp m)
    have k := live_as hn c h cov (by omega) (RL b i).1
    exact ⟨k,k.deg.resolve_left d⟩
  · intro b m
    exact (RL b (mem_filter.mp (mem_toList.mp m)).1).1

end graph

theorem rest {L : List (Fin n)} (dv : L.length < G.degree v) (nd : (v :: L).Nodup) :
    ∃ x, G.Adj v x ∧ (v :: L ++ [x]).Nodup := by
  obtain ⟨x,vx,no⟩ := last dv
  refine ⟨x,vx,?_⟩
  rw [List.nodup_append]
  refine ⟨nd,by simp,?_⟩
  intro a i b j
  rw [List.mem_singleton] at j
  subst j
  rintro rfl
  rcases List.mem_cons.mp i with e|e
  · exact vx.ne e.symm
  · exact no e

theorem kinds {F : List (Fin n)} (k : ∀ f ∈ F, Fu G v f) (vx : G.Adj v x) :
    (∀ f ∈ F, ¬ G.Adj f x) ∨ G.degree x = 4 ∨
      (G.degree x = 5 ∧ ∃ s, G.Adj x s ∧ G.degree s = 3) ∨ (G.degree x = 6 ∧ SpentSix G x) := by
  by_cases no : ∀ f ∈ F, ¬ G.Adj f x
  · exact .inl no
  · push Not at no
    obtain ⟨f,m,fx⟩ := no
    exact .inr ((k f m).kind x fx vx)

end NineQuarters.Rule.Seven
