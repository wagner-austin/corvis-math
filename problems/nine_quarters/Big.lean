import problems.nine_quarters.Small
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {t u v w a : Fin n}

def sources (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) : Finset (Fin n) :=
  if G.degree u = 3 then {u} else if G.degree u ≤ 5 then ts G u
  else if G.degree u < 9 then common G u v else ∅

def part (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v t u : Fin n) : ℚ :=
  if t ∈ sources G v u then 1 / (sources G v u).card else 0

def load (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) : ℚ :=
  ∑ t ∈ ts G v, part G v t u

def inBlock (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) : ℚ :=
  ∑ S : Finset (Fin n), if Block G S ∧ v ∈ boundary G S ∧ u ∈ S ∪ boundary G S then 1/2 else 0

theorem part_nonneg : 0 ≤ part G v t u := by
  unfold part
  split_ifs <;> positivity

theorem load_le : load G v u ≤ 1 := by
  unfold load part
  rw [sum_ite_mem,sum_const,nsmul_eq_mul,mul_one_div]
  exact div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_right) (by positivity)

theorem load_none (no : sources G v u = ∅) : load G v u = 0 := by
  simp [load,part,no]

theorem sources_small (d : G.degree u = 4 ∨ G.degree u = 5) : sources G v u = ts G u := by
  unfold sources
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]

theorem share_le {S : Finset (Fin n)} {r : ℚ} (pos : 0 ≤ r) : share S r u ≤ r := by
  unfold share
  split
  · rename_i m
    have : (1:ℚ) ≤ S.card := by exact_mod_cast card_pos.mpr ⟨u,m⟩
    rw [div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right pos this
  · exact pos

theorem in_ts (e : G.Adj u t) (d : G.degree t = 3) : t ∈ ts G u :=
  mem_filter.mpr ⟨(mem_neighborFinset ..).mpr e,d⟩

theorem block_large {S : Finset (Fin n)} (b : Block G S) (dv : 6 ≤ G.degree v)
    (m : v ∈ boundary G S) (k : u ∈ S ∪ boundary G S) (ne : u ≠ v) : G.degree u ≤ 5 := by
  obtain ⟨_,low,x,y,z,_,eq,dx,dy,_⟩ := b
  rcases mem_union.mp k with i|i
  · have := low u i
    omega
  simp only [eq,mem_insert,mem_singleton] at i m
  have : v = z := by grind
  grind

theorem inBlock_none (no : ∀ S, Block G S → v ∈ boundary G S → u ∉ S ∪ boundary G S) :
    inBlock G v u = 0 := by
  refine sum_eq_zero fun S _ => ite_eq_right ?_
  rintro ⟨b,m,k⟩
  exact no S b m k

theorem outside_large (dv : 6 ≤ G.degree v) : outside G v := by
  intro S o m
  rcases mem_union.mp m with e|e
  · have := o.2.1 v e
    omega
  · have := o.2.2.2 v e
    omega

theorem large_in (dv : 6 ≤ G.degree v) :
    zero G u v = 0 ∧ one G u v = 0 ∧ three G u v = 0 ∧ four G u v = 0 := by
  refine ⟨zero_in fun S r m => ?_,?_,?_,?_⟩
  · have := r.lows.2 v m
    omega
  · unfold one
    split
    swap
    · rfl
    refine sum_eq_zero fun t ht => atT_else ?_ ?_
    · rintro rfl
      have := (mem_filter.mp ht).2
      omega
    · intro m
      have := (mem_filter.mp m).2
      omega
  · have no : ¬ ordinary G v := by rintro ⟨e,_⟩; omega
    simp [three,no]
  · have no : ¬ G.degree v = 5 := by omega
    simp [four,no]

theorem three_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (∑ w, three G v w) = ∑ w ∈ G.neighborFinset v, three G v w := by
  symm
  refine sum_subset (subset_univ _) fun w _ no => ?_
  have : v ∉ payers G w := fun p => no ((mem_neighborFinset ..).mpr (payer_adj p).symm)
  simp [three,this]

theorem four_sum (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (∑ w, four G v w) = ∑ w ∈ G.neighborFinset v, four G v w := by
  symm
  refine sum_subset (subset_univ _) fun w _ no => ?_
  have : v ∉ eligibleTop G w := fun p => no ((mem_neighborFinset ..).mpr
    (payer_adj (mem_filter.mp (mem_filter.mp p).1).1).symm)
  simp [four,share,this]

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem zero_pay (dv : 6 ≤ G.degree v) :
    (∑ w, zero G v w) ≤ ∑ u ∈ G.neighborFinset v, inBlock G v u := by
  unfold zero inBlock
  rw [sum_comm,sum_comm (s := G.neighborFinset v)]
  refine sum_le_sum fun S _ => ?_
  by_cases m : v ∈ boundary G S
  swap
  · simp [m]
  have no : ¬ Octa G S := fun o => by have := o.2.2.2 v m; omega
  by_cases b : Block G S
  swap
  · simp [no,b]
  have ne : S.Nonempty := card_pos.mp (by rw [b.1]; decide)
  have d5 : ¬ G.degree v = 5 := by omega
  simp only [m,no,b,d5,ite_true,ite_false,true_and]
  rw [share_total ne,← sum_filter,filter_mem_eq_inter,sum_const,
    region_four hn c h (.inr b) (mem_union_right _ m)]
  norm_num

theorem pay_at (dv : 9 ≤ G.degree v) (dt : G.degree t = 3) (tv : G.Adj t v) :
    (∑ w, if outside G w then atT G t v w else 0) ≤
      ∑ u ∈ G.neighborFinset v, part G v t u := by
  have tri {x y} (tx : G.Adj t x) (ty : G.Adj t y) (ne : x ≠ y) : G.Adj x y :=
    degree_three_triangle (by omega) h.one dt tx ty ne
  have self : part G v t t = 1 := by simp [part,sources,dt]
  have three {x y} (tx : G.Adj t x) (ty : G.Adj t y) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y) :
      1 + part G v t x + part G v t y ≤ ∑ u ∈ G.neighborFinset v, part G v t u := by
    have sub : ({t,x,y} : Finset (Fin n)) ⊆ G.neighborFinset v := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rw [mem_neighborFinset]
      rcases hu with rfl|rfl|rfl
      · exact tv.symm
      · exact tri tv tx vx
      · exact tri tv ty vy
    have le := sum_le_sum_of_subset_of_nonneg (f := fun u => part G v t u) sub
      (fun _ _ _ => part_nonneg)
    rw [sum_insert (by simp [tx.ne,ty.ne]),sum_pair xy,self] at le
    linarith
  by_cases no : lows G t = ∅
  · rw [single_neighbour dt no]
    obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt tv
    have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
    have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
    have high (x) (tx : G.Adj t x) : 5 ≤ G.degree x := by
      have n3 : G.degree x ≠ 3 := fun f => ts_separate hn c h dt f tx
      have n4 : G.degree x ≠ 4 := fun f => by
        have : x ∈ lows G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tx,f⟩
        simp [no] at this
      have := at_least_three (G := G) (by omega) h.one x
      omega
    have gap (x) (tx : G.Adj t x) : 0 ≤ 1 - base G x t ∧ 1 - base G x t ≤ part G v t x := by
      have := high x tx
      by_cases d6 : 6 ≤ G.degree x
      · simp [base,tx,d6,part_nonneg]
      have d5 : G.degree x = 5 := by omega
      by_cases two : (ts G x).card = 2
      · simp only [base,tx,d5,two,part,sources_small (v := v) (.inr d5),
          in_ts tx.symm dt,ite_true]
        norm_num
      · simp [base,tx,d5,two,part_nonneg]
    have bv : base G v t = 1 := by simp [base,tv,show 6 ≤ G.degree v by omega]
    have B : (∑ w, base G w t) = 1 + base G x t + base G y t := by
      rw [← sum_subset (subset_univ (G.neighborFinset t)) (by
        intro w _ hw
        rw [mem_neighborFinset] at hw
        simp [base,hw]),row,sum_insert (by simp [vx,vy]),sum_pair xy,bv]
      ring
    have gx := gap x tx
    have gy := gap y ty
    have rest : 0 ≤ 3 - ∑ w, base G w t := by rw [B]; linarith
    have le := share_le (S := top G t) (u := v) rest
    unfold single
    rw [bv]
    have := three tx ty vx vy xy
    rw [B] at le
    rw [B]
    linarith
  obtain ⟨a,y,z,low,ta,row,ay,az,yz,ord⟩ := t_row hn c h dt (ne_empty_iff_nonempty.mp no)
  have ma : a ∈ lows G t := by simp [low]
  have da := (mem_filter.mp ma).2
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have tz : G.Adj t z := by rw [← mem_neighborFinset,row]; simp
  have va : v ≠ a := by rintro rfl; omega
  have pa : part G v t a = 1 := by
    have m := in_ts ta.symm dt
    have le := low_t_count hn c h da
    have pos := card_pos.mpr ⟨t,m⟩
    have one : (ts G a).card = 1 := by omega
    simp [part,sources_small (v := v) (.inl da),m,one]
  simp_rw [pair_eq low row ay az ord]
  rw [joint_send ta.ne (three_out dt) (low_out dt da ta)]
  have mv := (mem_neighborFinset ..).mpr tv
  simp only [row,mem_insert,mem_singleton] at mv
  rcases mv.resolve_left va with rfl|rfl
  · have bill : lowerBill G v z = 2 := by
      unfold lowerBill
      rw [ite_eq_right (by omega),ite_eq_left (.inr dv)]
    have := three ta tz va yz az
    have := part_nonneg (G := G) (v := v) (t := t) (u := z)
    simp only [ite_true,bill]
    linarith
  · have big := three ta ty va yz.symm ay
    have pos := part_nonneg (G := G) (v := v) (t := t) (u := y)
    simp only [yz.symm,ite_true,ite_false]
    have n3 : G.degree y ≠ 3 := fun f => ts_separate hn c h dt f ty
    have n4 : G.degree y ≠ 4 := fun f => by
      have : y ∈ lows G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr ty,f⟩
      rw [low,mem_singleton] at this
      exact ay this.symm
    have := at_least_three (G := G) (by omega) h.one y
    unfold lowerBill
    by_cases d5 : G.degree y = 5
    · have one := five_at_pair hn c h d5 dt ty.symm ⟨a,ma⟩
      have py : part G v t y = 1 := by simp [part,sources_small (v := v) (.inr d5),one]
      rw [ite_eq_left d5]
      linarith
    rw [ite_eq_right d5]
    by_cases e : G.degree y = G.degree v ∨ 9 ≤ G.degree y
    · rw [ite_eq_left e]
      linarith
    rw [ite_eq_right e,ite_eq_left dv]
    have src : sources G v y = common G y v := by
      unfold sources
      rw [ite_eq_right n3,ite_eq_right (by omega),ite_eq_left (by omega)]
    have m : t ∈ common G y v :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨in_ts ty.symm dt,in_ts tv.symm dt⟩,⟨a,ma⟩⟩
    have py : part G v t y = 1 / (common G y v).card := by simp [part,src,m]
    linarith

theorem one_pay (dv : 9 ≤ G.degree v) :
    (∑ w, one G v w) ≤ ∑ u ∈ G.neighborFinset v, load G v u := by
  rw [send_one (outside_large (by omega))]
  unfold load
  rw [sum_comm (s := G.neighborFinset v)]
  have sub : ts G v ⊆ univ.filter (fun t => G.degree t = 3) :=
    fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  rw [← sum_subset sub (by
    intro t ht no
    have e : ¬ G.Adj t v := fun f => no (in_ts f.symm (mem_filter.mp ht).2)
    simp [no_neighbour_send e])]
  exact sum_le_sum fun t ht => pay_at hn c h dv (mem_filter.mp ht).2
    ((mem_neighborFinset ..).mp (mem_filter.mp ht).1).symm

theorem inBlock_half (d : G.degree u ≤ 5) : inBlock G v u ≤ 1/2 := by
  by_cases ex : ∃ S, Block G S ∧ v ∈ boundary G S ∧ u ∈ S ∪ boundary G S
  swap
  · push Not at ex
    rw [inBlock_none ex]
    norm_num
  obtain ⟨S,b,m,k⟩ := ex
  unfold inBlock
  rw [sum_eq_single S]
  · simp [b,m,show u ∈ S ∪ boundary G S from k]
  · intro T _ ne
    refine ite_eq_right ?_
    rintro ⟨q,_,l⟩
    have := regions_disjoint hn c h (.inr q) (.inr b) ne l k
    omega
  · simp

theorem block_no_t {S : Finset (Fin n)} (b : Block G S) (k : u ∈ S ∪ boundary G S)
    (d : G.degree u ≤ 5) : (G.degree u = 4 ∨ G.degree u = 5) ∧ ts G u = ∅ := by
  have r : Region G S := .inr b
  rcases mem_union.mp k with i|i
  · refine ⟨.inl (r.lows.2 u i),eq_empty_of_forall_notMem fun t m => ?_⟩
    obtain ⟨e,dt⟩ := mem_filter.mp m
    rw [mem_neighborFinset] at e
    by_cases s : t ∈ S
    · have := r.lows.2 t s
      omega
    · have := r.high (x := t) (mem_filter.mpr ⟨mem_univ _,s,u,i,e⟩)
      omega
  · have := r.high i
    have d5 : G.degree u = 5 := by omega
    exact ⟨.inr d5,(region_five hn c h r i d5).1⟩

theorem first_cases (dv : 6 ≤ G.degree v) (ne : u ≠ v) :
    (∃ S, Block G S ∧ u ∈ S ∪ boundary G S ∧ G.degree u ≤ 5 ∧
      inBlock G v u + load G v u ≤ 1/2) ∨ inBlock G v u = 0 := by
  by_cases ex : ∃ S, Block G S ∧ v ∈ boundary G S ∧ u ∈ S ∪ boundary G S
  · obtain ⟨S,b,m,k⟩ := ex
    have d := block_large b dv m k ne
    obtain ⟨d',nt⟩ := block_no_t hn c h b k d
    refine .inl ⟨S,b,k,d,?_⟩
    rw [load_none (by rw [sources_small d',nt]),add_zero]
    exact inBlock_half hn c h d
  · push Not at ex
    exact .inr (inBlock_none ex)

theorem first_le (dv : 6 ≤ G.degree v) (ne : u ≠ v) : inBlock G v u + load G v u ≤ 1 := by
  rcases first_cases hn c h dv ne with ⟨_,_,_,_,le⟩|e
  · linarith
  · rw [e,zero_add]
    exact load_le

omit hn c h in
theorem first_ordinary (o : ordinary G a) : inBlock G v a + load G v a = 0 := by
  rw [load_none (by rw [sources_small (.inl o.1),o.2.2.1]),add_zero]
  refine inBlock_none fun S b _ k => ?_
  rcases mem_union.mp k with i|i
  · exact o.2.2.2 S b i
  · have := Region.high (.inr b) i
    have := o.1
    omega

theorem big_balance (dv : 9 ≤ G.degree v) :
    initial G v - (∑ u ∈ G.neighborFinset v, (inBlock G v u + load G v u)) ≤ balance1 G v := by
  have i := fun u => large_in (G := G) (u := u) (v := v) (by omega)
  simp only [balance1,after,(i _).1,(i _).2.1,sum_const_zero,sum_add_distrib]
  linarith [zero_pay hn c h (v := v) (by omega),one_pay hn c h dv]

theorem big_left (dv : 9 ≤ G.degree v) :
    (∃ a, ordinary G a ∧ G.Adj v a) → 0 < balance1 G v := by
  rintro ⟨a,o,va⟩
  have m := (mem_neighborFinset ..).mpr va
  refine lt_of_lt_of_le ?_ (big_balance hn c h dv)
  rw [← add_sum_erase _ _ m,first_ordinary o,zero_add]
  have le := sum_le_card_nsmul ((G.neighborFinset v).erase a)
    (fun u => inBlock G v u + load G v u) 1 fun u hu =>
      first_le hn c h (by omega) ((mem_neighborFinset ..).mp (mem_erase.mp hu).2).ne'
  rw [card_erase_of_mem m,card_neighborFinset_eq_degree,nsmul_eq_mul,
    Nat.cast_sub (by omega)] at le
  have : (9:ℚ) ≤ G.degree v := by exact_mod_cast dv
  unfold initial
  push_cast at le
  linarith

theorem four_le (cov : Covered G) : four G v u ≤ 1 := by
  unfold four
  split
  · rename_i k
    have := five_excess hn c h cov k.2.1
    exact (share_le (by linarith [k.2.2])).trans (by linarith)
  · norm_num

theorem four_none (cov : Covered G)
    (k : ts G u ≠ ∅ ∨ ∃ S, Region G S ∧ u ∈ boundary G S) : four G v u = 0 := by
  unfold four
  refine ite_eq_right ?_
  rintro ⟨_,d,neg⟩
  obtain ⟨_,nt,away,_⟩ := deficit hn c h cov d neg
  rcases k with k|⟨S,r,m⟩
  · exact k nt
  · exact away S r m

theorem carry_le (cov : Covered G) (dv : 6 ≤ G.degree v) (ne : u ≠ v) :
    inBlock G v u + load G v u + three G v u + four G v u ≤ 1 := by
  have no3 (k : ¬ ordinary G u) : three G v u = 0 := by simp [three,k]
  rcases first_cases hn c h dv ne with ⟨S,b,k,d,le⟩|e
  · have t0 : three G v u = 0 := no3 fun o => by
      rcases mem_union.mp k with i|i
      · exact o.2.2.2 S b i
      · have := Region.high (.inr b) i
        have := o.1
        omega
    have f0 : four G v u = 0 := by
      rcases mem_union.mp k with i|i
      · have := b.2.1 u i
        exact four_in (by omega)
      · exact four_none hn c h cov (.inr ⟨S,.inr b,i⟩)
    linarith
  rw [e]
  have l := load_le (G := G) (v := v) (u := u)
  by_cases d4 : G.degree u = 4
  · rw [four_in (by omega)]
    by_cases nt : ts G u = ∅
    · rw [load_none (by rw [sources_small (.inl d4),nt])]
      linarith [three_le_one G v u]
    · rw [no3 fun o => nt o.2.2.1]
      linarith
  rw [no3 fun o => d4 o.1]
  by_cases d5 : G.degree u = 5
  · by_cases nt : ts G u = ∅
    · rw [load_none (by rw [sources_small (.inr d5),nt])]
      linarith [four_le hn c h cov (v := v) (u := u)]
    · rw [four_none hn c h cov (.inl nt)]
      linarith
  have f0 : four G v u = 0 := by simp [four,d5]
  linarith

theorem big_nonneg (cov : Covered G) (dv : 9 ≤ G.degree v) : 0 ≤ finalCharge G v := by
  have i := fun u => large_in (G := G) (u := u) (v := v) (by omega)
  have b := big_balance hn c h dv
  have le := sum_le_card_nsmul (G.neighborFinset v)
    (fun u => inBlock G v u + load G v u + three G v u + four G v u) 1 fun u hu =>
      carry_le hn c h cov (by omega) ((mem_neighborFinset ..).mp hu).ne'
  rw [card_neighborFinset_eq_degree,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,
    ← three_sum,← four_sum] at le
  have : (9:ℚ) ≤ G.degree v := by exact_mod_cast dv
  simp only [finalCharge,balance3,after,(i _).2.2.1,(i _).2.2.2,sum_const_zero]
  unfold initial at b
  linarith

end graph
end NineQuarters.Rule
