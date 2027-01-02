import problems.nine_quarters.Requests
import problems.nine_quarters.RegionProof
import problems.nine_quarters.PayersProof

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {q v u t a y z : Fin n}

theorem three_out (dt : G.degree t = 3) : outside G t := by
  intro S o ht
  rcases mem_union.mp ht with e|e
  · have := o.2.1 _ e
    omega
  · have := o.2.2.2 _ e
    omega

theorem low_out (dt : G.degree t = 3) (da : G.degree a = 4)
    (ta : G.Adj t a) : outside G a := by
  intro S o ha
  rcases mem_union.mp ha with e|e
  · have nt := three_out dt S o
    apply nt
    apply mem_union_right
    exact mem_filter.mpr ⟨mem_univ _,fun h => nt (mem_union_left _ h),a,e,ta.symm⟩
  · have := o.2.2.2 _ e
    omega

theorem pair_eq (low : lows G t = {a}) (row : G.neighborFinset t = {a,y,z})
    (ay : a ≠ y) (az : a ≠ z) (yz : ordered G y z) :
    atT G t u v = joint G t a y z u v := by
  have ne : y ≠ z := by unfold ordered at yz; grind
  have rev : ¬ ordered G z y := by unfold ordered at *; omega
  have r (x) : ¬ ordered G x x := by simp [ordered]
  simp [atT,low,row,ay,az,ne,yz,rev,r]

theorem ordered_cases (ne : y ≠ z) : ordered G y z ∨ ordered G z y := by
  unfold ordered
  omega

theorem joint_send
    (ta : t ≠ a) (out : outside G t) (ao : outside G a) :
    (∑ v, if outside G v then joint G t a y z u v else 0) =
      if u = y then lowerBill G y z else if u = z then 4 - lowerBill G y z else 0 := by
  rw [← sum_subset (subset_univ ({t,a} : Finset _)) (by
    intro v _ hv
    simp only [mem_insert,mem_singleton,not_or] at hv
    simp [joint,hv.1,hv.2])]
  rw [sum_pair ta]
  simp only [out,ao,ite_true,joint,Ne.symm ta,ite_false]
  split_ifs <;> ring

theorem single_neighbour (dt : G.degree t = 3) (no : lows G t = ∅) :
    (∑ v, if outside G v then atT G t u v else 0) = single G u t := by
  rw [sum_eq_single t]
  · simp [atT,no,three_out dt]
  · intro v _ ne
    simp [atT,no,ne]
  · simp

theorem send_one (o : outside G u) :
    (∑ v, one G u v) = ∑ t ∈ univ.filter (fun t => G.degree t = 3),
      ∑ v, if outside G v then atT G t u v else 0 := by
  rw [sum_comm (s := univ.filter _)]
  refine sum_congr rfl fun v _ => ?_
  by_cases w : outside G v <;> simp [one,o,w]

theorem five_in_one (dq : G.degree q = 5) : one G u q = 0 := by
  unfold one
  split
  · refine sum_eq_zero fun t ht => ?_
    have dt := (mem_filter.mp ht).2
    have qt : q ≠ t := by grind
    unfold atT
    split
    · simp
    · refine sum_eq_zero fun a ha => ?_
      have da := (mem_filter.mp ha).2
      have qa : q ≠ a := by grind
      simp [joint,qt,qa]
  · rfl

theorem five_in_zero (dq : G.degree q = 5) : zero G u q = 0 := by
  refine sum_eq_zero fun S _ => ?_
  have no (r : Region G S) : q ∉ S := by
    intro h
    have := r.lows.2 q h
    omega
  by_cases o : Octa G S
  · simp [o,share,no (.inl o)]
  by_cases b : Block G S
  · simp [o,b,share,no (.inr b)]
  simp [o,b]

theorem five_in_three (dq : G.degree q = 5) : three G u q = 0 := by
  have no : ¬ ordinary G q := by rintro ⟨d,_⟩; omega
  simp [three,no]

theorem no_neighbour_send (no : ¬ G.Adj t u) : atT G t u v = 0 := by
  have k : u ∉ top G t := fun hu => no ((mem_neighborFinset ..).mp
    (mem_filter.mp (mem_filter.mp hu).1).1)
  unfold atT
  split
  · simp [single,base,no,share,k]
  · refine sum_eq_zero fun a _ => sum_eq_zero fun y hy => sum_eq_zero fun z hz => ?_
    have uy : u ≠ y := by rintro rfl; exact no ((mem_neighborFinset ..).mp hy)
    have uz : u ≠ z := by rintro rfl; exact no ((mem_neighborFinset ..).mp hz)
    simp [joint,uy,uz]

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem five_atT (dq : G.degree q = 5) (dt : G.degree t = 3) (qt : G.Adj q t) :
    (∑ v, if outside G v then atT G t q v else 0) =
      if (ts G q).card = 2 then 1/2 else 1 := by
  by_cases k : lows G t = ∅
  · have no : q ∉ top G t := by
      intro w
      have := (mem_filter.mp (mem_filter.mp w).1).2
      omega
    rw [single_neighbour dt k]
    simp [single,share,no,base,qt.symm,dq]
  have ne := ne_empty_iff_nonempty.mp k
  have unique := five_at_pair hn c h dq dt qt ne
  have size := at_most_one_low hn c h dt
  have pos := ne.card_pos
  obtain ⟨a,eq⟩ := card_eq_one.mp (show (lows G t).card = 1 by omega)
  have ma : a ∈ lows G t := by simp [eq]
  obtain ⟨ta,da⟩ := mem_filter.mp ma
  rw [mem_neighborFinset] at ta
  obtain ⟨x,y,ax,ay,xy,row⟩ := other_two dt ta
  have hx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have hy : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have aq : a ≠ q := by grind
  have aux (z) (tz : G.Adj t z) (az : a ≠ z) (qz : q ≠ z) :
      (∑ v, if outside G v then atT G t q v else 0) =
        if (ts G q).card = 2 then 1/2 else 1 := by
    have dz := t_low_five hn c h dt ta qt.symm tz da dq az.symm qz.symm
    have r := all_three dt.le ta qt.symm tz aq az qz
    have ord : ordered G q z := Or.inl (by omega)
    simp_rw [pair_eq eq r aq az ord]
    rw [joint_send ta.ne (three_out dt) (low_out dt da ta)]
    simp [lowerBill,dq,unique]
  have m := (mem_neighborFinset ..).mpr qt.symm
  simp only [row,mem_insert,mem_singleton] at m
  rcases m.resolve_left aq.symm with rfl|rfl
  · exact aux _ hy ay xy
  · exact aux _ hx ax xy.symm

theorem five_one (dq : G.degree q = 5) (o : outside G q) :
    (∑ v, one G q v) = if ts G q = ∅ then 0 else 1 := by
  rw [send_one o]
  have sub : ts G q ⊆ univ.filter (fun t => G.degree t = 3) :=
    fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  rw [← sum_subset sub (by
    intro t ht no
    have e : ¬ G.Adj t q := fun f => no (mem_filter.mpr
      ⟨(mem_neighborFinset ..).mpr f.symm,(mem_filter.mp ht).2⟩)
    simp [no_neighbour_send e])]
  have le : (ts G q).card ≤ 2 := five_t_count hn c h dq
  rw [sum_congr (rfl : ts G q = ts G q) (g := fun _ => if (ts G q).card = 2 then (1/2:ℚ) else 1)
    (fun t ht => five_atT hn c h dq (mem_filter.mp ht).2
      ((mem_neighborFinset ..).mp (mem_filter.mp ht).1)),sum_const,nsmul_eq_mul]
  by_cases e : ts G q = ∅
  · simp [e]
  have pos := (ne_empty_iff_nonempty.mp e).card_pos
  rcases (show (ts G q).card = 1 ∨ (ts G q).card = 2 by omega) with l|l <;> norm_num [l,e]

theorem five_zero (dq : G.degree q = 5) :
    ((∑ v, zero G q v) = 0 ∧ ∀ S, Region G S → q ∉ boundary G S) ∨
    (∃ S, Region G S ∧ q ∈ boundary G S ∧ (∑ v, zero G q v) =
      if Octa G S then 1 else 1/2) := by
  by_cases ex : ∃ S, Region G S ∧ q ∈ boundary G S
  · obtain ⟨S,r,m⟩ := ex
    refine Or.inr ⟨S,r,m,?_⟩
    unfold zero
    rw [sum_comm,sum_eq_single S]
    · have ne : S.Nonempty := card_pos.mp (by rw [r.lows.1]; decide)
      by_cases o : Octa G S
      · simp only [m,o,ite_true]
        exact share_total ne _
      · have b : Block G S := r.resolve_left o
        simp only [m,o,b,dq,ite_true,ite_false]
        exact share_total ne _
    · intro T _ e
      by_cases p : q ∈ boundary G T
      · have no : ¬ Region G T := by
          intro s
          have := regions_disjoint hn c h s r e (mem_union_right _ p) (mem_union_right _ m)
          omega
        simp [show ¬ Octa G T from fun a => no (.inl a),
          show ¬ Block G T from fun a => no (.inr a)]
      simp [p]
    · simp
  · push Not at ex
    refine Or.inl ⟨?_,ex⟩
    apply sum_eq_zero
    intro v _
    apply sum_eq_zero
    intro S _
    by_cases o : Octa G S
    · simp [ex S (.inl o)]
    by_cases b : Block G S
    · simp [ex S (.inr b)]
    simp [o,b]

theorem five_two (cov : Covered G) (dq : G.degree q = 5) (e : v ∈ asking G q) :
    2 ≤ (payers G v).card := by
  obtain ⟨o,m,adj⟩ := ask_data e
  by_contra! small
  have away : ∀ S, Octa G S → v ∉ S := fun S r mem => o.2.1 S r (mem_union_left _ mem)
  have nt (t) (vt : G.Adj v t) (dt : G.degree t = 3) : False := by
    have : t ∈ ts G v := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr vt,dt⟩
    simp [o.2.2.1] at this
  have k := Bprime hn c h o.1 away nt adj.symm fun x vx xq =>
    cov v o x vx fun mx => xq (card_le_one.mp (by omega : (payers G v).card ≤ 1) x mx q m)
  omega

theorem five_ask_bound (cov : Covered G) (dq : G.degree q = 5) (e : v ∈ asking G q) :
    three G q v ≤ 1/2 :=
  (five_half dq (ask_mem.mp e) (five_two hn c h cov dq e)).1

theorem five_load (cov : Covered G) (dq : G.degree q = 5) :
    (∑ v ∈ asking G q, three G q v) ≤ (asking G q).card * (1/2 : ℚ) := by
  simpa using sum_le_sum (s := asking G q) (fun _ e => five_ask_bound hn c h cov dq e)

theorem five_count (dq : G.degree q = 5) : (asking G q).card ≤ 4 :=
  (card_le_card (ask_lows G q)).trans (five_lows hn c h dq)

theorem deficit (cov : Covered G) (dq : G.degree q = 5) (neg : balance3 G q < 0) :
    outside G q ∧ ts G q = ∅ ∧ (∀ S, Region G S → q ∉ boundary G S) ∧
    balance3 G q = 1 - ∑ v ∈ asking G q, three G q v ∧ 3 ≤ (asking G q).card := by
  have bill : balance3 G q = 1 - (∑ v, zero G q v) - (∑ v, one G q v) -
      ∑ v ∈ asking G q, three G q v := by
    rw [ask_sum]
    simp [balance3,balance1,after,initial,dq,five_in_zero dq,five_in_one dq,five_in_three dq]
    ring
  have load := five_load hn c h cov dq
  have light (m : ℕ) (l : (asking G q).card ≤ m) :
      (∑ v ∈ asking G q, three G q v) ≤ (m : ℚ) * (1/2) :=
    load.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by norm_num))
  have none (k : ¬ (outside G q ∧ ts G q = ∅)) : asking G q = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v e
    exact k (five_payer dq (ask_data e).2.1)
  have o : outside G q := by
    by_contra no
    have zz : (∑ v, zero G q v) ≤ 1 := by
      rcases five_zero hn c h dq with ⟨e,_⟩|⟨_,_,_,e⟩
      · simp [e]
      · rw [e]; split <;> norm_num
    simp [none (fun r => no r.1),one,no] at bill
    linarith
  rw [five_one hn c h dq o] at bill
  rcases five_zero hn c h dq with ⟨e,away⟩|⟨S,r,m,e⟩
  · rw [e,sub_zero] at bill
    by_cases k : ts G q = ∅
    · rw [ite_eq_left k,sub_zero] at bill
      refine ⟨o,k,away,bill,?_⟩
      by_contra! sm
      have := light 2 (by omega)
      norm_num at this
      linarith
    · simp [none (fun r => k r.2),k] at bill
      linarith
  · have no : ¬ Octa G S := fun a => o S a (mem_union_right _ m)
    have b := r.resolve_left no
    obtain ⟨nt,le⟩ := region_five hn c h r m dq
    have sub : asking G q ⊆ lows G q \ S := fun v a =>
      mem_sdiff.mpr ⟨ask_lows G q a,(ask_data a).1.2.2.2 S b⟩
    have bound := light 1 ((card_le_card sub).trans le)
    simp [e,no,nt] at bill
    norm_num at bound
    linarith

theorem five_excess (cov : Covered G) (dq : G.degree q = 5) :
    -1 ≤ balance3 G q := by
  by_cases neg : balance3 G q < 0
  · have b := (deficit hn c h cov dq neg).2.2.2.1
    have le : ((asking G q).card : ℚ) ≤ 4 := by exact_mod_cast five_count hn c h dq
    linarith [five_load hn c h cov dq]
  · linarith

theorem five_four_requests (cov : Covered G) (dq : G.degree q = 5)
    (neg : balance3 G q < -(1/2)) :
    (asking G q).card = 4 := by
  have b := (deficit hn c h cov dq (by linarith)).2.2.2.1
  have lt : (3:ℚ) < (asking G q).card := by linarith [five_load hn c h cov dq]
  have : 3 < (asking G q).card := by exact_mod_cast lt
  have := five_count hn c h dq
  omega

end NineQuarters.Rule
