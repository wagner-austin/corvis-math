import problems.nine_quarters.Five
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {t s u v w a y z : Fin n}

theorem zero_send (d : G.degree v ≤ 4) : zero G v w = 0 := by
  refine sum_eq_zero fun S _ => ?_
  by_cases m : v ∈ boundary G S
  · have no : ¬ Region G S := fun r => by have := r.high m; omega
    simp [show ¬ Octa G S from fun o => no (.inl o), show ¬ Block G S from fun b => no (.inr b)]
  · simp [m]

theorem three_send (d : G.degree v ≤ 4) : three G v w = 0 := by
  have no : v ∉ payers G w := fun p => by have := payer_degree p; omega
  simp [three,no]

theorem four_send (d : G.degree v ≤ 4) : four G v w = 0 := by
  have no : v ∉ eligibleTop G w := fun e => by
    have := (mem_filter.mp (mem_filter.mp e).1).2
    omega
  simp [four,share,no]

theorem four_in (d : G.degree v ≤ 4) : four G u v = 0 := by
  have : ¬ G.degree v = 5 := by omega
  simp [four,this]

theorem three_in (d : G.degree v = 3) : three G u v = 0 := by
  have no : ¬ ordinary G v := by rintro ⟨e,_⟩; omega
  simp [three,no]

theorem zero_in (no : ∀ S, Region G S → v ∉ S) : zero G u v = 0 := by
  refine sum_eq_zero fun S _ => ?_
  by_cases o : Octa G S
  · simp [o,share,no S (.inl o)]
  by_cases b : Block G S
  · simp [o,b,share,no S (.inr b)]
  simp [o,b]

theorem atT_else (vt : v ≠ t) (no : v ∉ lows G t) : atT G t u v = 0 := by
  unfold atT
  split
  · simp
  · refine sum_eq_zero fun a ha => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    have va : v ≠ a := by rintro rfl; exact no ha
    simp [joint,vt,va]

theorem row_low (row : G.neighborFinset t = {a,y,z})
    (ay : a ≠ y) (az : a ≠ z) (yz : y ≠ z) :
    ∃ y z, G.neighborFinset t = {a,y,z} ∧ a ≠ y ∧ a ≠ z ∧ y ≠ z ∧ ordered G y z := by
  rcases ordered_cases (G := G) yz with o|o
  · exact ⟨y,z,row,ay,az,yz,o⟩
  · exact ⟨z,y,by rw [row,pair_comm y z],az,ay,yz.symm,o⟩

theorem joint_t (yz : y ≠ z) : (∑ u, joint G t a y z u t) = 3 := by
  rw [← sum_subset (subset_univ ({y,z} : Finset _)) (by
    intro u _ hu
    simp only [mem_insert,mem_singleton,not_or] at hu
    simp [joint,hu.1,hu.2]),sum_pair yz]
  simp [joint,yz.symm]

theorem joint_a (ta : t ≠ a) (yz : y ≠ z) : (∑ u, joint G t a y z u a) = 1 := by
  rw [← sum_subset (subset_univ ({y,z} : Finset _)) (by
    intro u _ hu
    simp only [mem_insert,mem_singleton,not_or] at hu
    simp [joint,hu.1,hu.2]),sum_pair yz]
  simp [joint,yz.symm,ta.symm]

theorem region_sum {S : Finset (Fin n)} (r : Region G S) (m : v ∈ S) :
    (∑ u, if u ∈ boundary G S then
      if Octa G S then share S 1 v
      else if Block G S then share S (if G.degree u = 5 then 1/2 else 2) v
      else 0 else 0) = 1 := by
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  by_cases o : Octa G S
  · simp only [o,ite_true,sum_const,o.2.2.1,share,m,o.1,nsmul_eq_mul]
    norm_num
  have b := r.resolve_left o
  obtain ⟨k,_,x,y,z,xy,eq,dx,dy,dz,_⟩ := b
  have b := r.resolve_left o
  have xz : x ≠ z := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  have z5 : ¬ G.degree z = 5 := by omega
  rw [eq,sum_insert (by simp [xy,xz]),sum_pair yz]
  simp only [o,b,ite_true,ite_false,share,m,k,dx,dy,z5]
  norm_num

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem beside_t (dt : G.degree t = 3) (tu : G.Adj t u) : outside G u := by
  intro S o hu
  rcases mem_union.mp hu with e|e
  · exact low_out dt (o.2.1 u e) tu S o hu
  · have k := (region_five hn c h (.inl o) e (o.2.2.2 u e)).1
    have : t ∈ ts G u := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tu.symm,dt⟩
    simp [k] at this

theorem atT_send (d : G.degree v ≤ 4) (dt : G.degree t = 3) : atT G t v w = 0 := by
  by_cases e : G.Adj t v
  swap
  · exact no_neighbour_send e
  unfold atT
  split
  · have k : v ∉ top G t := fun hv => by
      have := (mem_filter.mp (mem_filter.mp hv).1).2
      omega
    have l : ¬ 6 ≤ G.degree v := by omega
    have m : ¬ G.degree v = 5 := by omega
    simp [single,base,share,k,l,m]
  · refine sum_eq_zero fun a ha => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    split
    swap
    · rfl
    rename_i ok
    have three : G.degree v ≠ 3 := fun f => ts_separate hn c h dt f e
    have four : G.degree v = 4 := by
      have := at_least_three (G := G) (by omega) h.one v
      omega
    have mv : v ∈ lows G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr e,four⟩
    have va := card_le_one.mp (at_most_one_low hn c h dt) v mv a ha
    have vy : v ≠ y := by rw [va]; exact ok.1
    have vz : v ≠ z := by rw [va]; exact ok.2.1
    simp [joint,vy,vz]

theorem one_send (d : G.degree v ≤ 4) : one G v w = 0 := by
  unfold one
  split
  · exact sum_eq_zero fun t ht => atT_send hn c h d (mem_filter.mp ht).2
  · rfl

theorem one_eq (dt : G.degree t = 3) (o : outside G v)
    (only : ∀ s, G.degree s = 3 → s ≠ t → v ≠ s ∧ v ∉ lows G s) :
    one G u v = atT G t u v := by
  unfold one
  by_cases k : outside G u
  · rw [ite_eq_left ⟨k,o⟩,sum_eq_single t]
    · intro s hs ne
      have := only s (mem_filter.mp hs).2 ne
      exact atT_else this.1 this.2
    · simp [dt]
  · have no : ¬ G.Adj t u := fun e => k (beside_t hn c h dt e)
    simp [k,no_neighbour_send no]

theorem single_total (dt : G.degree t = 3) (no : lows G t = ∅) :
    (∑ u, single G u t) = 3 := by
  unfold single
  rw [sum_add_distrib]
  by_cases ne : (top G t).Nonempty
  · rw [share_total ne]
    ring
  have five (u) (tu : G.Adj t u) : G.degree u = 5 := by
    have mu := (mem_neighborFinset ..).mpr tu
    have n3 : G.degree u ≠ 3 := fun f => ts_separate hn c h dt f tu
    have n4 : G.degree u ≠ 4 := fun f => by
      have : u ∈ lows G t := mem_filter.mpr ⟨mu,f⟩
      simp [no] at this
    have n6 : ¬ 6 ≤ G.degree u := fun f => ne (by
      obtain ⟨x,hx,le⟩ := exists_max_image (large G t) (fun v => G.degree v)
        ⟨u,mem_filter.mpr ⟨mu,f⟩⟩
      exact ⟨x,mem_filter.mpr ⟨hx,le⟩⟩)
    have := at_least_three (G := G) (by omega) h.one u
    omega
  have unit (u) : base G u t = if G.Adj t u then 1 else 0 := by
    unfold base
    split
    swap
    · rfl
    rename_i tu
    have du := five u tu
    have nt : (ts G u).card ≠ 2 := by
      intro two
      have mt : t ∈ ts G u := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tu.symm,dt⟩
      obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ((ts G u).erase t).card by
        rw [card_erase_of_mem mt,two]; decide)
      obtain ⟨st,ms⟩ := mem_erase.mp hs
      obtain ⟨us,ds⟩ := mem_filter.mp ms
      obtain ⟨x,y,ux,uy,xy,row⟩ := other_two dt tu
      have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
      have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
      exact five_two_t hn c h du tu.symm ((mem_neighborFinset ..).mp us) dt ds st.symm
        tx ty ux.symm uy.symm xy (.inl ⟨five x tx,five y ty⟩)
    simp [du,nt]
  have B : (∑ u, base G u t) = 3 := by
    simp_rw [unit]
    rw [sum_boole,← neighborFinset_eq_filter,card_neighborFinset_eq_degree,dt]
    norm_num
  simp [not_nonempty_iff_eq_empty.mp ne,share,B]

theorem t_row (dt : G.degree t = 3) (ne : (lows G t).Nonempty) :
    ∃ a y z, lows G t = {a} ∧ G.Adj t a ∧ G.neighborFinset t = {a,y,z} ∧
      a ≠ y ∧ a ≠ z ∧ y ≠ z ∧ ordered G y z := by
  have size := at_most_one_low hn c h dt
  have pos := ne.card_pos
  obtain ⟨a,eq⟩ := card_eq_one.mp (show (lows G t).card = 1 by omega)
  have ma : a ∈ lows G t := by simp [eq]
  have ta := (mem_neighborFinset ..).mp (mem_filter.mp ma).1
  obtain ⟨x,y,ax,ay,xy,row⟩ := other_two dt ta
  obtain ⟨p,q,r⟩ := row_low row ax ay xy
  exact ⟨a,p,q,eq,ta,r⟩

theorem t_total (dt : G.degree t = 3) : (∑ u, one G u t) = 3 := by
  have only (s) (ds : G.degree s = 3) (ne : s ≠ t) : t ≠ s ∧ t ∉ lows G s :=
    ⟨ne.symm,fun m => by have := (mem_filter.mp m).2; omega⟩
  simp_rw [one_eq hn c h dt (three_out dt) only]
  by_cases no : lows G t = ∅
  · simpa [atT,no] using single_total hn c h dt no
  obtain ⟨a,y,z,eq,ta,row,ay,az,yz,ord⟩ := t_row hn c h dt (ne_empty_iff_nonempty.mp no)
  simp_rw [pair_eq eq row ay az ord]
  exact joint_t yz

theorem low_total (da : G.degree a = 4) (m : t ∈ ts G a) : (∑ u, one G u a) = 1 := by
  obtain ⟨at',dt⟩ := mem_filter.mp m
  have ta := ((mem_neighborFinset ..).mp at').symm
  have only (s) (ds : G.degree s = 3) (ne : s ≠ t) : a ≠ s ∧ a ∉ lows G s := by
    refine ⟨by rintro rfl; omega,fun k => ne ?_⟩
    have sa := (mem_neighborFinset ..).mp (mem_filter.mp k).1
    exact card_le_one.mp (low_t_count hn c h da) s
      (mem_filter.mpr ⟨(mem_neighborFinset ..).mpr sa.symm,ds⟩) t m
  simp_rw [one_eq hn c h dt (low_out dt da ta) only]
  have ma : a ∈ lows G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr ta,da⟩
  obtain ⟨b,y,z,eq,_,row,ay,az,yz,ord⟩ := t_row hn c h dt ⟨a,ma⟩
  obtain rfl : a = b := by simpa [eq] using ma
  simp_rw [pair_eq eq row ay az ord]
  exact joint_a ta.ne yz

theorem region_total {S : Finset (Fin n)} (r : Region G S) (m : v ∈ S) :
    (∑ u, zero G u v) = 1 := by
  have dv := r.lows.2 v m
  unfold zero
  rw [sum_comm,sum_eq_single S]
  · exact region_sum r m
  · intro T _ ne
    have out (q : Region G T) : v ∉ T := fun k => by
      have := regions_disjoint hn c h q r ne (mem_union_left _ k) (mem_union_left _ m)
      omega
    refine sum_eq_zero fun u _ => ?_
    by_cases o : Octa G T
    · simp [o,share,out (.inl o)]
    by_cases b : Block G T
    · simp [o,b,share,out (.inr b)]
    simp [o,b]
  · simp

theorem payer_exists (cov : Covered G) (o : ordinary G v) : (payers G v).Nonempty := by
  by_contra none
  have e := not_nonempty_iff_eq_empty.mp none
  have away : ∀ S, Octa G S → v ∉ S := fun S r mem => o.2.1 S r (mem_union_left _ mem)
  have nt (t) (vt : G.Adj v t) (dt : G.degree t = 3) : False := by
    have : t ∈ ts G v := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr vt,dt⟩
    simp [o.2.2.1] at this
  have non (x) (vx : G.Adj v x) : Nonpayer G x := cov v o x vx (by simp [e])
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [card_neighborFinset_eq_degree,o.1]; decide)
  have vp := (mem_neighborFinset ..).mp hp
  have big := Bprime hn c h o.1 away nt vp fun x vx _ => non x vx
  rcases non p vp with k|⟨k,_⟩|⟨k,_⟩|⟨k,_⟩|⟨k,_⟩|⟨S,r,k⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := r.2.2.2 p k
    omega

theorem small_final (d : G.degree v ≤ 4) :
    finalCharge G v = initial G v + (∑ u, zero G u v) + (∑ u, one G u v) +
      ∑ u, three G u v := by
  simp [finalCharge,balance3,balance1,after,zero_send d,one_send hn c h d,three_send d,
    four_send d,four_in d]

theorem small_nonneg (cov : Covered G) :
    ∀ v, G.degree v = 3 ∨ G.degree v = 4 → 0 ≤ finalCharge G v := by
  intro v d
  rw [small_final hn c h (by omega)]
  rcases d with d|d
  · have no (S) (r : Region G S) : v ∉ S := fun m => by
      have := r.lows.2 v m
      omega
    simp only [zero_in no,three_in d,t_total hn c h d,initial,d,sum_const_zero]
    norm_num
  have pos := sum_nonneg fun u (_ : u ∈ univ) => three_nonneg G u v
  by_cases ex : ∃ S, Region G S ∧ v ∈ S
  · obtain ⟨S,r,m⟩ := ex
    have quiet (u) : one G u v = 0 := by
      unfold one
      split
      swap
      · rfl
      refine sum_eq_zero fun t ht => atT_else ?_ ?_
      · rintro rfl
        have := (mem_filter.mp ht).2
        omega
      · intro k
        have dt := (mem_filter.mp ht).2
        have tv := (mem_neighborFinset ..).mp (mem_filter.mp k).1
        by_cases i : t ∈ S
        · have := r.lows.2 t i
          omega
        · have := r.high (x := t) (mem_filter.mpr ⟨mem_univ _,i,v,m,tv.symm⟩)
          omega
    rw [region_total hn c h r m]
    simp only [quiet,sum_const_zero,initial,d]
    norm_num
    exact pos
  push Not at ex
  simp only [zero_in ex,sum_const_zero,initial,d]
  by_cases k : (ts G v).Nonempty
  · obtain ⟨t,m⟩ := k
    rw [low_total hn c h d m]
    norm_num
    exact pos
  have out : outside G v := by
    intro S o m
    rcases mem_union.mp m with e|e
    · exact ex S (.inl o) e
    · have := o.2.2.2 v e
      omega
  have ord : ordinary G v :=
    ⟨d,out,not_nonempty_iff_eq_empty.mp k,fun S b => ex S (.inr b)⟩
  have quiet (u) : one G u v = 0 := by
    unfold one
    split
    swap
    · rfl
    refine sum_eq_zero fun t ht => atT_else ?_ ?_
    · rintro rfl
      have := (mem_filter.mp ht).2
      omega
    · intro m
      exact k ⟨t,mem_filter.mpr ⟨(mem_neighborFinset ..).mpr
        ((mem_neighborFinset ..).mp (mem_filter.mp m).1).symm,(mem_filter.mp ht).2⟩⟩
  rw [three_total ord (payer_exists hn c h cov ord)]
  simp only [quiet,sum_const_zero]
  norm_num

end graph
end NineQuarters.Rule
