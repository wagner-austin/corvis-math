import problems.nine_quarters.Halves
import problems.nine_quarters.Big
import problems.nine_quarters.cases.CaseLowFive
import problems.nine_quarters.cases.CaseLowLow
import problems.nine_quarters.cases.CaseLowTT
import problems.nine_quarters.cases.CaseFiveFive
import problems.nine_quarters.cases.CaseFiveSixT
import problems.nine_quarters.cases.CaseTwinLL
import problems.nine_quarters.cases.CaseTwinF
import problems.nine_quarters.cases.CaseAskLLL
import problems.nine_quarters.cases.CaseAskLLF
import problems.nine_quarters.cases.CaseAskTwo
import problems.nine_quarters.cases.CaseAskOne
import problems.nine_quarters.cases.CaseAskZero
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {t s r u v w a b q p x y z : Fin n}

def cost (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v t : Fin n) : ℚ :=
  ∑ w, if outside G w then atT G t v w else 0

def asks (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) : ℚ :=
  three G v u + four G v u

def askers (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :=
  (G.neighborFinset v).filter fun u => asks G v u ≠ 0

theorem asks_spent (dv : 6 ≤ G.degree v) (e : balance1 G v ≤ 0) : asks G v u = 0 := by
  have no (w) : v ∉ payers G w := fun m => by
    rcases (mem_filter.mp m).2.2 with ⟨d,_⟩|⟨_,pos⟩
    · omega
    · linarith
  have no4 : v ∉ eligibleTop G u := fun m => no u (mem_filter.mp (mem_filter.mp m).1).1
  simp [asks,three,four,share,no,no4]

theorem share_nonneg {S : Finset (Fin n)} {r : ℚ} (pos : 0 ≤ r) : 0 ≤ share S r u := by
  unfold share
  split
  · positivity
  · exact le_rfl

theorem one_ts (dv : 6 ≤ G.degree v) : (∑ w, one G v w) = ∑ t ∈ ts G v, cost G v t := by
  rw [send_one (outside_large dv)]
  symm
  refine sum_subset (fun t ht => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩) ?_
  intro t ht no
  have e : ¬ G.Adj t v := fun f => no (in_ts f.symm (mem_filter.mp ht).2)
  simp [cost,no_neighbour_send e]

theorem row_other (row : G.neighborFinset t = {v,x,y}) (tw : G.Adj t w) (ne : w ≠ v) :
    w = x ∨ w = y := by
  have := (mem_neighborFinset ..).mpr tw
  rw [row] at this
  simp only [mem_insert,mem_singleton] at this
  exact this.resolve_left ne

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

omit c in
theorem tri (dt : G.degree t = 3) (tx : G.Adj t x) (ty : G.Adj t y) (ne : x ≠ y) :
    G.Adj x y := degree_three_triangle (by omega) h.one dt tx ty ne

theorem three_half (cov : Covered G) (dv : G.degree v = 6) : three G v u ≤ 1/2 := by
  by_cases pos : 0 < three G v u
  swap
  · linarith
  obtain ⟨o,m⟩ := three_support pos
  have g : gift G v = 1/2 := by simp [gift,dv]
  have single : payers G u ≠ {v} := by
    intro e
    have away : ∀ S, Octa G S → u ∉ S := fun S r k => o.2.1 S r (mem_union_left _ k)
    have nt (t) (ut : G.Adj u t) (dt : G.degree t = 3) : False := by
      have := in_ts ut dt
      simp [o.2.2.1] at this
    have := Bprime hn c h o.1 away nt (payer_adj m) fun x ux xv =>
      cov u o x ux (by simp [e,xv])
    omega
  have nf : ¬ fullPayer G u v := by
    rintro (e|⟨d,_⟩)
    · exact single e
    · omega
  by_cases f : ∃ p, fullPayer G u p
  · simp [three,f,nf] at pos
  let P := payers G u
  let T := ∑ w ∈ P, gift G w
  have le : gift G v ≤ T := single_le_sum (f := fun w => gift G w)
    (fun w _ => (gift_bounds G w).1) m
  rw [three,ite_eq_left ⟨o,m⟩,ite_eq_right f]
  change (if 1 ≤ T then gift G v / T else gift G v +
    share (if P.filter (fun w => gift G w = 0) = ∅ then P else P.filter (fun w => gift G w = 0))
      (1-T) v) ≤ _
  by_cases k : 1 ≤ T
  · rw [ite_eq_left k,g,div_le_iff₀ (by linarith)]
    linarith
  rw [ite_eq_right k,g]
  by_cases e : P.filter (fun w => gift G w = 0) = ∅
  · exfalso
    apply k
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (P.erase v).card by
      rw [card_pos]
      by_contra no
      apply single
      have em := not_nonempty_iff_eq_empty.mp no
      rcases (erase_eq_empty_iff P v).mp em with q|q
      · have : v ∈ P := m
        simp [q] at this
      · exact q)
    obtain ⟨wv,mw⟩ := mem_erase.mp hw
    have big : 1/2 ≤ gift G w := by
      apply (gift_bounds G w).2.2.2
      by_contra! sm
      have : w ∈ P.filter (fun w => gift G w = 0) :=
        mem_filter.mpr ⟨mw,(gift_bounds G w).2.2.1.mpr sm⟩
      simp [e] at this
    have sub : ({v,w} : Finset (Fin n)) ⊆ P := by
      intro x hx
      rw [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact m
      · exact mw
    have := sum_le_sum_of_subset_of_nonneg (f := fun w => gift G w) sub
      (fun w _ _ => (gift_bounds G w).1)
    rw [sum_pair wv.symm,g] at this
    change _ ≤ T at this
    linarith
  · have no : v ∉ P.filter (fun w => gift G w = 0) := by simp [g]
    simp only [e,ite_false,share,no]
    norm_num

theorem four_half (cov : Covered G) (dv : G.degree v = 6) : four G v u ≤ 1/2 := by
  unfold four
  split
  swap
  · norm_num
  rename_i k
  by_cases m : v ∈ eligibleTop G u
  swap
  · simp [share,m]
  refine (share_le (by linarith [k.2.2])).trans ?_
  by_contra! bad
  have := (C2 hn c h cov k.2.1 (mem_filter.mp m).1 (by linarith)).2.2.1
  omega

theorem asks_half (cov : Covered G) (dv : G.degree v = 6) : asks G v u ≤ 1/2 := by
  unfold asks
  by_cases d : G.degree u = 5
  · rw [five_in_three d,zero_add]
    exact four_half hn c h cov dv
  · have : four G v u = 0 := by simp [four,d]
    rw [this,add_zero]
    exact three_half hn c h cov dv

theorem asks_t (cov : Covered G) (m : t ∈ ts G u) : asks G v u = 0 := by
  have ne : ts G u ≠ ∅ := ne_empty_of_mem m
  have no : ¬ ordinary G u := fun o => ne o.2.2.1
  rw [asks,four_none hn c h cov (.inl ne)]
  simp [three,no]

omit hn c h in
theorem asks_three (d : G.degree t = 3) : asks G v t = 0 := by
  rw [asks,three_in d,four_in (by omega),add_zero]

theorem ask_kind (cov : Covered G) (k : asks G v u ≠ 0) :
    (∀ t, G.Adj u t → G.degree t ≠ 3) ∧
    (G.degree u = 4 ∨ (G.degree u = 5 ∧ 3 ≤ (asking G u).card)) := by
  have nt (t) (e : G.Adj u t) (d : G.degree t = 3) : False :=
    k (asks_t hn c h cov (in_ts e d))
  refine ⟨nt,?_⟩
  by_cases o : ordinary G u
  · exact .inl o.1
  have t0 : three G v u = 0 := by simp [three,o]
  by_cases f : outside G u ∧ G.degree u = 5 ∧ balance3 G u < 0
  · exact .inr ⟨f.2.1,(deficit hn c h cov f.2.1 f.2.2).2.2.2.2⟩
  · exact absurd (by simp [asks,t0,four,f]) k

omit hn c h in
theorem askers_le {U : Finset (Fin n)} (dv : G.degree v = 6) (sub : ∀ u ∈ U, G.Adj v u)
    (no : ∀ u ∈ U, asks G v u = 0) : (askers G v).card + U.card ≤ 6 := by
  have k : askers G v ⊆ G.neighborFinset v \ U := fun u m =>
    mem_sdiff.mpr ⟨(mem_filter.mp m).1,fun i => (mem_filter.mp m).2 (no u i)⟩
  have le := card_le_card k
  have s : U ⊆ G.neighborFinset v := fun u i => (mem_neighborFinset ..).mpr (sub u i)
  have := card_le_card s
  rw [card_sdiff_of_subset s,card_neighborFinset_eq_degree,dv] at le
  rw [card_neighborFinset_eq_degree,dv] at this
  omega

theorem asks_sum (cov : Covered G) (dv : G.degree v = 6) :
    (∑ u ∈ G.neighborFinset v, asks G v u) ≤ (askers G v).card * (1/2) := by
  have e : (∑ u ∈ G.neighborFinset v, asks G v u) = ∑ u ∈ askers G v, asks G v u :=
    (sum_filter_ne_zero _).symm
  rw [e]
  simpa using sum_le_sum (s := askers G v) fun u _ => asks_half hn c h cov (u := u) dv

theorem zero_t (dv : G.degree v = 6) (m : t ∈ ts G v) : zero G v w = 0 := by
  obtain ⟨e,dt⟩ := mem_filter.mp m
  rw [mem_neighborFinset] at e
  refine sum_eq_zero fun S _ => ?_
  by_cases k : v ∈ boundary G S
  swap
  · simp [k]
  have no : ¬ Octa G S := fun o => by have := o.2.2.2 v k; omega
  have nb : ¬ Block G S := by
    intro b
    obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt e.symm
    have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
    have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
    have sub : ({t,x,y} : Finset (Fin n)) ⊆ G.neighborFinset v \ (S ∪ boundary G S) := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rw [mem_sdiff,mem_neighborFinset]
      have uv : G.Adj v u := by
        rcases hu with rfl|rfl|rfl
        · exact e
        · exact tri hn h dt e.symm tx vx
        · exact tri hn h dt e.symm ty vy
      refine ⟨uv,fun i => ?_⟩
      obtain ⟨d,nt⟩ := block_no_t hn c h b i (block_large b dv.ge k i uv.ne')
      rcases hu with rfl|rfl|rfl
      · omega
      · have := in_ts tx.symm dt
        simp [nt] at this
      · have := in_ts ty.symm dt
        simp [nt] at this
    have le := card_le_card sub
    have four := region_four hn c h (.inr b) (mem_union_right _ k)
    have sum := card_sdiff_add_card_inter (G.neighborFinset v) (S ∪ boundary G S)
    rw [card_neighborFinset_eq_degree,dv] at sum
    have ct : ({t,x,y} : Finset (Fin n)).card = 3 := by
      simp [card_insert_of_notMem,tx.ne,ty.ne,xy]
    omega
  simp [no,nb]

theorem low_cost (dv : G.degree v = 6) (dt : G.degree t = 3) (tv : G.Adj t v)
    (ne : (lows G t).Nonempty) :
    ∃ a y, G.Adj t a ∧ G.Adj t y ∧ G.degree a = 4 ∧ a ≠ y ∧ v ≠ a ∧ v ≠ y ∧
      lows G t = {a} ∧ 5 ≤ G.degree y ∧
      (G.degree y = 5 → cost G v t = 3) ∧ (G.degree y = 6 → cost G v t = 2) ∧
      (G.degree y = 7 → cost G v t = if twin G y then 2 else 3/2) ∧
      (8 ≤ G.degree y → cost G v t = 1) := by
  obtain ⟨a,y,z,low,ta,row,ay,az,yz,ord⟩ := t_row hn c h dt ne
  have ma : a ∈ lows G t := by simp [low]
  have da := (mem_filter.mp ma).2
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have tz : G.Adj t z := by rw [← mem_neighborFinset,row]; simp
  have va : v ≠ a := by rintro rfl; omega
  have high (x) (tx : G.Adj t x) (ax : a ≠ x) : 5 ≤ G.degree x := by
    have n3 : G.degree x ≠ 3 := fun f => ts_separate hn c h dt f tx
    have n4 : G.degree x ≠ 4 := fun f => by
      have : x ∈ lows G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tx,f⟩
      rw [low,mem_singleton] at this
      exact ax this.symm
    have := at_least_three (G := G) (by omega) h.one x
    omega
  have bill : cost G v t = if v = y then lowerBill G y z else
      if v = z then 4 - lowerBill G y z else 0 := by
    unfold cost
    simp_rw [pair_eq low row ay az ord]
    exact joint_send ta.ne (three_out dt) (low_out dt da ta)
  have mv := (mem_neighborFinset ..).mpr tv
  simp only [row,mem_insert,mem_singleton] at mv
  rcases mv.resolve_left va with rfl|rfl
  · have dz := high z tz az
    have ge : 6 ≤ G.degree z := by unfold ordered at ord; omega
    rw [ite_eq_left rfl] at bill
    refine ⟨a,z,ta,tz,da,az,va,yz,low,dz,by omega,?_,?_,?_⟩
    · intro e
      rw [bill,lowerBill,ite_eq_right (by omega),ite_eq_left (.inl (by omega))]
    · intro e
      rw [bill]
      simp [lowerBill,dv,e]
    · intro e
      rw [bill]
      by_cases nine : 9 ≤ G.degree z
      · have m : t ∈ common G v z :=
          mem_filter.mpr ⟨mem_inter.mpr ⟨in_ts tv.symm dt,in_ts tz.symm dt⟩,ne⟩
        have le := six_shared hn c h dv dz yz
        have pos := card_pos.mpr ⟨t,m⟩
        have one : (common G v z).card = 1 := by omega
        rw [lowerBill,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left nine,one]
        norm_num
      · have e8 : G.degree z = 8 := by omega
        have nt : ¬ twin G z := by rintro ⟨d,_⟩; omega
        simp [lowerBill,dv,e8,nt]
  · have dy := high y ty ay
    have le : G.degree y ≤ 6 := by unfold ordered at ord; omega
    rw [ite_eq_right yz.symm,ite_eq_left rfl] at bill
    refine ⟨a,y,ta,ty,da,ay,va,yz.symm,low,dy,?_,?_,by omega,by omega⟩
    · intro e
      rw [bill,lowerBill,ite_eq_left e]
      norm_num
    · intro e
      rw [bill,lowerBill,ite_eq_right (by omega),ite_eq_left (.inl (by omega))]
      norm_num

theorem high_cost (dv : G.degree v = 6) (dt : G.degree t = 3) (tv : G.Adj t v)
    (no : lows G t = ∅) :
    cost G v t = 1 ∨ (cost G v t ≤ 5/4 ∧ ∃ q y r, G.Adj t q ∧ G.Adj t y ∧
      G.degree q = 5 ∧ G.degree y = 6 ∧ v ≠ y ∧ r ≠ t ∧ G.degree r = 3 ∧ G.Adj q r) := by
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
  have bv : base G v t = 1 := by simp [base,tv,dv]
  have B : (∑ w, base G w t) = 1 + base G x t + base G y t := by
    rw [← sum_subset (subset_univ (G.neighborFinset t)) (by
      intro w _ hw
      rw [mem_neighborFinset] at hw
      simp [base,hw]),row,sum_insert (by simp [vx,vy]),sum_pair xy,bv]
    ring
  have bill : cost G v t = 1 + share (top G t) (3 - (1 + base G x t + base G y t)) v := by
    unfold cost
    rw [single_neighbour dt no,single,bv,B]
  have unit (x) (tx : G.Adj t x) (k : ¬ (G.degree x = 5 ∧ (ts G x).card = 2)) :
      base G x t = 1 := by
    have := high x tx
    unfold base
    rw [ite_eq_left tx]
    split
    · rfl
    · have d : G.degree x = 5 := by omega
      simp [d,show ¬ (ts G x).card = 2 from fun e => k ⟨d,e⟩]
  have main (q y) (tq : G.Adj t q) (ty : G.Adj t y) (vq : v ≠ q) (vy : v ≠ y) (qy : q ≠ y)
      (dq : G.degree q = 5) (two : (ts G q).card = 2)
      (bill : cost G v t = 1 + share (top G t) (3 - (1 + base G q t + base G y t)) v) :
      cost G v t = 1 ∨ (cost G v t ≤ 5/4 ∧ ∃ q y r, G.Adj t q ∧ G.Adj t y ∧
        G.degree q = 5 ∧ G.degree y = 6 ∧ v ≠ y ∧ r ≠ t ∧ G.degree r = 3 ∧ G.Adj q r) := by
    have mt := in_ts tq.symm dt
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((ts G q).erase t).card by
      rw [card_erase_of_mem mt,two]; decide)
    obtain ⟨rt,mr⟩ := mem_erase.mp hr
    obtain ⟨qr,dr⟩ := mem_filter.mp mr
    rw [mem_neighborFinset] at qr
    have vq' := tri hn h dt tv tq vq
    have vy' := tri hn h dt tv ty vy
    have qy' := tri hn h dt tq ty qy
    have n5 : G.degree y ≠ 5 := fun dy => by
      apply excludeFiveFive hn c h (x0 := v) (x1 := t) (x2 := q) (x3 := y) (x4 := r) <;>
        first | assumption | (symm; assumption) | grind
    have h5 := high y ty
    have b1 : base G q t = 1/2 := by simp [base,tq,dq,two]
    have b2 := unit y ty fun k => n5 k.1
    rw [b1,b2] at bill
    have mv : v ∈ large G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tv,dv.ge⟩
    have my : y ∈ large G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr ty,by omega⟩
    by_cases d6 : G.degree y = 6
    · refine .inr ⟨?_,q,y,r,tq,ty,dq,d6,vy,rt,dr,qr⟩
      have all (w) (hw : w ∈ large G t) : G.degree w ≤ 6 := by
        obtain ⟨e,_⟩ := mem_filter.mp hw
        simp only [row,mem_insert,mem_singleton] at e
        have mq := (mem_neighborFinset ..).mpr tq
        have my := (mem_neighborFinset ..).mpr ty
        simp only [row,mem_insert,mem_singleton] at mq my
        grind
      have sub : ({v,y} : Finset (Fin n)) ⊆ top G t := by
        intro w hw
        rw [mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl
        · exact mem_filter.mpr ⟨mv,fun z hz => (all z hz).trans dv.ge⟩
        · exact mem_filter.mpr ⟨my,fun z hz => (all z hz).trans d6.ge⟩
      have ct := card_le_card sub
      rw [card_pair vy] at ct
      have ct' : (2:ℚ) ≤ (top G t).card := by exact_mod_cast ct
      have vt : v ∈ top G t := sub (by simp)
      rw [bill,share,ite_eq_left vt]
      have : (3 - (1 + 1/2 + 1) : ℚ) / (top G t).card ≤ 1/4 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    · left
      have nv : v ∉ top G t := fun k => by
        have := (mem_filter.mp k).2 y my
        omega
      simp [bill,share,nv]
  by_cases kx : G.degree x = 5 ∧ (ts G x).card = 2
  · exact main x y tx ty vx vy xy kx.1 kx.2 bill
  by_cases ky : G.degree y = 5 ∧ (ts G y).card = 2
  · exact main y x ty tx vy vx xy.symm ky.1 ky.2 (by rw [bill]; congr 2; ring)
  · left
    rw [bill,unit x tx kx,unit y ty ky]
    norm_num [share]

theorem low_low (dv : G.degree v = 6) (mt : t ∈ ts G v) (ms : s ∈ ts G v) (ne : t ≠ s)
    (lt : (lows G t).Nonempty) : lows G s = ∅ := by
  by_contra k
  obtain ⟨a,ha⟩ := lt
  obtain ⟨b,hb⟩ := ne_empty_iff_nonempty.mp k
  simp only [lows,ts,mem_filter,mem_neighborFinset] at ha hb mt ms
  have ab : a ≠ b := by
    rintro rfl
    exact ne (card_le_one.mp (low_t_count hn c h ha.2) t (in_ts ha.1.symm mt.2)
      s (in_ts hb.1.symm ms.2))
  have va := tri hn h mt.2 mt.1.symm ha.1 (by rintro rfl; omega)
  have vb := tri hn h ms.2 ms.1.symm hb.1 (by rintro rfl; omega)
  apply excludeLowLow hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := s) (x4 := b) <;> grind

theorem other_t (dv : G.degree v = 6) (dt : G.degree t = 3) (tv : G.Adj t v)
    (tq : G.Adj t q) (ty : G.Adj t y) (dq : G.degree q = 5) (dy : G.degree y = 6)
    (vy : v ≠ y) (rt : r ≠ t) (dr : G.degree r = 3) (qr : G.Adj q r)
    (ms : s ∈ ts G v) (st : s ≠ t) : s = r := by
  by_contra sr
  simp only [ts,mem_filter,mem_neighborFinset] at ms
  have vq := tri hn h dt tv tq (by rintro rfl; omega)
  have vy' := tri hn h dt tv ty vy
  have qy := tri hn h dt tq ty (by rintro rfl; omega)
  apply excludeFiveSixT hn c h (x0 := v) (x1 := t) (x2 := q) (x3 := y) (x4 := r) (x5 := s) <;>
    first | assumption | (symm; assumption) | grind

theorem low_two (dv : G.degree v = 6) (mt : t ∈ ts G v) (ms : s ∈ ts G v) (mr : r ∈ ts G v)
    (ne : t ≠ s) (nr : t ≠ r) (sr : s ≠ r) : lows G t = ∅ := by
  by_contra k
  obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp k
  simp only [lows,ts,mem_filter,mem_neighborFinset] at ha mt ms mr
  have va := tri hn h mt.2 mt.1.symm ha.1 (by rintro rfl; omega)
  apply excludeLowTT hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := s) (x4 := r) <;> grind

def Enough (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Prop :=
  (∑ t ∈ ts G v, cost G v t) = 3 ∨
    (∑ t ∈ ts G v, cost G v t) + (askers G v).card * (1/2) ≤ 3

theorem three_ts (dv : G.degree v = 6) (k : (ts G v).card = 3) : Enough G v := by
  left
  have all (t) (mt : t ∈ ts G v) : cost G v t = 1 := by
    obtain ⟨s,r,sr,eq⟩ := card_eq_two.mp (show ((ts G v).erase t).card = 2 by
      rw [card_erase_of_mem mt,k])
    have ms : s ∈ (ts G v).erase t := by simp [eq]
    have mr : r ∈ (ts G v).erase t := by simp [eq]
    rw [mem_erase] at ms mr
    have no := low_two hn c h dv mt ms.2 mr.2 ms.1.symm mr.1.symm sr
    have mt' := mt
    simp only [ts,mem_filter,mem_neighborFinset] at mt'
    rcases high_cost hn c h dv mt'.2 mt'.1.symm no with e|⟨_,q,y,w,tq,ty,dq,dy,vy,wt,dw,qw⟩
    · exact e
    · have f := fun {s} => other_t hn c h (s := s) dv mt'.2 mt'.1.symm tq ty dq dy vy wt dw qw
      exact absurd ((f ms.2 ms.1).trans (f mr.2 mr.1).symm) sr
  rw [sum_congr rfl all,sum_const,k]
  norm_num

theorem near (cov : Covered G) (mt : t ∈ ts G v) (e : u = t ∨ (G.Adj t u ∧ v ≠ u)) :
    G.Adj v u ∧ asks G v u = 0 := by
  simp only [ts,mem_filter,mem_neighborFinset] at mt
  rcases e with rfl|⟨tu,vu⟩
  · exact ⟨mt.1,asks_three mt.2⟩
  · exact ⟨tri hn h mt.2 mt.1.symm tu vu,asks_t hn c h cov (in_ts tu.symm mt.2)⟩

theorem two_low (cov : Covered G) (dv : G.degree v = 6) (eq : ts G v = {t,s}) (ne : t ≠ s)
    (lt : (lows G t).Nonempty) : Enough G v := by
  have mt : t ∈ ts G v := by simp [eq]
  have ms : s ∈ ts G v := by simp [eq]
  have no := low_low hn c h dv mt ms ne lt
  have mt' := mt
  have ms' := ms
  simp only [ts,mem_filter,mem_neighborFinset] at mt' ms'
  obtain ⟨vt,dt⟩ := mt'
  obtain ⟨vs,ds⟩ := ms'
  obtain ⟨a,y,ta,ty,da,ay,va,vy,low,hy,c5,c6,c7,c8⟩ := low_cost hn c h dv dt vt.symm lt
  have va' := tri hn h dt vt.symm ta va
  have vy' := tri hn h dt vt.symm ty vy
  have ay' := tri hn h dt ta ty ay
  have n5 : G.degree y ≠ 5 := fun d => by
    apply excludeLowFive hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := y) (x4 := s) <;> grind
  have row := all_three dt.le vt.symm ta ty va vy ay
  have one : cost G v s = 1 := by
    rcases high_cost hn c h dv ds vs.symm no with e|⟨_,q,z,w,sq,sz,dq,dz,vz,ws,dw,qw⟩
    · exact e
    · have tw := other_t hn c h dv ds vs.symm sq sz dq dz vz ws dw qw mt ne
      have := row_other row (tw ▸ qw.symm : G.Adj t q) (by rintro rfl; omega)
      grind
  have sum : (∑ t ∈ ts G v, cost G v t) = cost G v t + 1 := by rw [eq,sum_pair ne,one]
  have few : (askers G v).card ≤ 1 := by
    obtain ⟨x,z,vx,vz,xz,row'⟩ := other_two ds vs.symm
    have sx : G.Adj s x := by rw [← mem_neighborFinset,row']; simp
    have sz : G.Adj s z := by rw [← mem_neighborFinset,row']; simp
    have sa (e : G.Adj s a) : False := by
      have : a ∈ lows G s := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr e,da⟩
      simp [no] at this
    have sep := ts_separate hn c h dt ds
    have ax : a ≠ x := by rintro rfl; exact sa sx
    have az : a ≠ z := by rintro rfl; exact sa sz
    have tx : t ≠ x := by rintro rfl; exact sep sx.symm
    have tz : t ≠ z := by rintro rfl; exact sep sz.symm
    have as : a ≠ s := by rintro rfl; omega
    have all : ∀ u ∈ ({t,a,s,x,z} : Finset (Fin n)), G.Adj v u ∧ asks G v u = 0 := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with e|e|e|e|e
      · exact near hn c h cov mt (.inl e)
      · exact near hn c h cov mt (.inr ⟨e ▸ ta,e ▸ va⟩)
      · exact near hn c h cov ms (.inl e)
      · exact near hn c h cov ms (.inr ⟨e ▸ sx,e ▸ vx⟩)
      · exact near hn c h cov ms (.inr ⟨e ▸ sz,e ▸ vz⟩)
    have := askers_le dv (fun u m => (all u m).1) (fun u m => (all u m).2)
    have ct : ({t,a,s,x,z} : Finset (Fin n)).card = 5 := by
      simp [card_insert_of_notMem,ta.ne,ne,tx,tz,as,ax,az,sx.ne,sz.ne,xz]
    omega
  have few' : ((askers G v).card : ℚ) ≤ 1 := by exact_mod_cast few
  unfold Enough
  rw [sum]
  rcases (show G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega) with d|d|d
  · left
    rw [c6 d]
    norm_num
  · rw [c7 d]
    split
    · left
      norm_num
    · right
      linarith
  · right
    rw [c8 d]
    linarith

theorem twin_askers (cov : Covered G) (dv : G.degree v = 6) (mt : t ∈ ts G v)
    (ms : s ∈ ts G v) (ne : t ≠ s) (tq : G.Adj t q) (ty : G.Adj t y) (sq : G.Adj s q)
    (sy : G.Adj s y) (dq : G.degree q = 5) (dy : G.degree y = 6) (vy : v ≠ y) :
    (askers G v).card ≤ 1 := by
  by_contra! two
  obtain ⟨f,hf,g,hg,fg⟩ := one_lt_card.mp two
  obtain ⟨vf,kf⟩ := mem_filter.mp hf
  obtain ⟨vg,kg⟩ := mem_filter.mp hg
  rw [mem_neighborFinset] at vf vg
  obtain ⟨nf,ef⟩ := ask_kind hn c h cov kf
  obtain ⟨ng,eg⟩ := ask_kind hn c h cov kg
  simp only [ts,mem_filter,mem_neighborFinset] at mt ms
  have vq := tri hn h mt.2 mt.1.symm tq (by rintro rfl; omega)
  have vy' := tri hn h mt.2 mt.1.symm ty vy
  have five (f) (vf : G.Adj v f) (nf : ∀ t, G.Adj f t → G.degree t ≠ 3)
      (df : G.degree f = 5) (ct : 3 ≤ (asking G f).card) : False := by
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < (asking G f).card by omega)
    obtain ⟨di,fi,ni⟩ := ask_info hi
    obtain ⟨dj,fj,nj⟩ := ask_info hj
    obtain ⟨dk,fk,nk⟩ := ask_info hk
    have fq : f ≠ q := by rintro rfl; exact nf t tq.symm mt.2
    apply excludeTwinF hn c h (x0 := v) (x1 := t) (x2 := s) (x3 := q) (x4 := y) (x5 := f)
      (x6 := i) (x7 := j) (x8 := k) <;> first | assumption | (symm; assumption) | grind
  rcases ef with df|⟨df,cf⟩
  · rcases eg with dg|⟨dg,cg⟩
    · apply excludeTwinLL hn c h (x0 := v) (x1 := t) (x2 := s) (x3 := q) (x4 := y) (x5 := f)
        (x6 := g) <;> first | assumption | (symm; assumption) | grind
    · exact five g vg ng dg cg
  · exact five f vf nf df cf

theorem two_high (cov : Covered G) (dv : G.degree v = 6) (eq : ts G v = {t,s}) (ne : t ≠ s)
    (lt : lows G t = ∅) (ls : lows G s = ∅) : Enough G v := by
  have key {t s} (eq : ts G v = {t,s}) (ne : t ≠ s) (lt : lows G t = ∅) (big : cost G v t ≠ 1) :
      (askers G v).card ≤ 1 := by
    have mt : t ∈ ts G v := by simp [eq]
    have ms : s ∈ ts G v := by simp [eq]
    have mt' := mt
    have ms' := ms
    simp only [ts,mem_filter,mem_neighborFinset] at mt' ms'
    obtain ⟨vt,dt⟩ := mt'
    obtain ⟨vs,ds⟩ := ms'
    obtain ⟨_,q,y,r,tq,ty,dq,dy,vy,rt,dr,qr⟩ :=
      (high_cost hn c h dv dt vt.symm lt).resolve_left big
    have sr := other_t hn c h dv dt vt.symm tq ty dq dy vy rt dr qr ms ne.symm
    have sq : G.Adj s q := by rw [sr]; exact qr.symm
    by_cases sy : G.Adj s y
    · exact twin_askers hn c h cov dv mt ms ne tq ty sq sy dq dy vy
    have vq : v ≠ q := by rintro rfl; omega
    obtain ⟨x,z,vx,vz,xz,row⟩ := other_two ds vs.symm
    have sx : G.Adj s x := by rw [← mem_neighborFinset,row]; simp
    have sz : G.Adj s z := by rw [← mem_neighborFinset,row]; simp
    have sep := ts_separate hn c h dt ds
    have xy : y ≠ x := by rintro rfl; exact sy sx
    have zy : y ≠ z := by rintro rfl; exact sy sz
    have tx : t ≠ x := by rintro rfl; exact sep sx.symm
    have tz : t ≠ z := by rintro rfl; exact sep sz.symm
    have ys : y ≠ s := by rintro rfl; omega
    have all : ∀ u ∈ ({t,y,s,x,z} : Finset (Fin n)), G.Adj v u ∧ asks G v u = 0 := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with e|e|e|e|e
      · exact near hn c h cov mt (.inl e)
      · exact near hn c h cov mt (.inr ⟨e ▸ ty,e ▸ vy⟩)
      · exact near hn c h cov ms (.inl e)
      · exact near hn c h cov ms (.inr ⟨e ▸ sx,e ▸ vx⟩)
      · exact near hn c h cov ms (.inr ⟨e ▸ sz,e ▸ vz⟩)
    have := askers_le dv (fun u m => (all u m).1) (fun u m => (all u m).2)
    have ct : ({t,y,s,x,z} : Finset (Fin n)).card = 5 := by
      simp [card_insert_of_notMem,ty.ne,ne,tx,tz,ys,xy,zy,sx.ne,sz.ne,xz]
    omega
  have bound (t) (mt : t ∈ ts G v) (lt : lows G t = ∅) : cost G v t ≤ 5/4 := by
    simp only [ts,mem_filter,mem_neighborFinset] at mt
    rcases high_cost hn c h dv mt.2 mt.1.symm lt with e|e
    · rw [e]; norm_num
    · exact e.1
  have mt : t ∈ ts G v := by simp [eq]
  have ms : s ∈ ts G v := by simp [eq]
  right
  rw [eq,sum_pair ne]
  have bt := bound t mt lt
  have bs := bound s ms ls
  by_cases ct : cost G v t = 1
  · by_cases cs : cost G v s = 1
    · have few : (askers G v).card ≤ 2 := by
        have ms' := ms
        simp only [ts,mem_filter,mem_neighborFinset] at ms'
        obtain ⟨vs,ds⟩ := ms'
        obtain ⟨x,z,vx,vz,xz,row⟩ := other_two ds vs.symm
        have sx : G.Adj s x := by rw [← mem_neighborFinset,row]; simp
        have sz : G.Adj s z := by rw [← mem_neighborFinset,row]; simp
        have sep := ts_separate hn c h (mem_filter.mp mt).2 ds
        have tx : t ≠ x := by rintro rfl; exact sep sx.symm
        have tz : t ≠ z := by rintro rfl; exact sep sz.symm
        have all : ∀ u ∈ ({t,s,x,z} : Finset (Fin n)), G.Adj v u ∧ asks G v u = 0 := by
          intro u hu
          simp only [mem_insert,mem_singleton] at hu
          rcases hu with e|e|e|e
          · exact near hn c h cov mt (.inl e)
          · exact near hn c h cov ms (.inl e)
          · exact near hn c h cov ms (.inr ⟨e ▸ sx,e ▸ vx⟩)
          · exact near hn c h cov ms (.inr ⟨e ▸ sz,e ▸ vz⟩)
        have := askers_le dv (fun u m => (all u m).1) (fun u m => (all u m).2)
        have ct : ({t,s,x,z} : Finset (Fin n)).card = 4 := by
          simp [card_insert_of_notMem,ne,tx,tz,sx.ne,sz.ne,xz]
        omega
      have few' : ((askers G v).card : ℚ) ≤ 2 := by exact_mod_cast few
      rw [ct,cs]
      linarith
    · have few' : ((askers G v).card : ℚ) ≤ 1 := by
        exact_mod_cast key (eq.trans (pair_comm t s)) ne.symm ls cs
      linarith
  · have few' : ((askers G v).card : ℚ) ≤ 1 := by exact_mod_cast key eq ne lt ct
    linarith

theorem six_askers (cov : Covered G) (dv : G.degree v = 6) (mt : t ∈ ts G v)
    (ta : G.Adj t a) (ty : G.Adj t y) (da : G.degree a = 4) (dy : G.degree y = 6)
    (vy : v ≠ y) : (askers G v).card ≤ 2 := by
  by_contra! many
  simp only [ts,mem_filter,mem_neighborFinset] at mt
  obtain ⟨vt,dt⟩ := mt
  have va := tri hn h dt vt.symm ta (by rintro rfl; omega)
  have vy' := tri hn h dt vt.symm ty vy
  have ay := tri hn h dt ta ty (by rintro rfl; omega)
  have lows {i j k} (vi : G.Adj v i) (vj : G.Adj v j) (vk : G.Adj v k)
      (ni : ∀ t, G.Adj i t → G.degree t ≠ 3) (nj : ∀ t, G.Adj j t → G.degree t ≠ 3)
      (nk : ∀ t, G.Adj k t → G.degree t ≠ 3) (di : G.degree i = 4) (dj : G.degree j = 4)
      (dk : G.degree k = 4 ∨ G.degree k = 5) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
    have ai : a ≠ i := by rintro rfl; exact ni t ta.symm dt
    have aj : a ≠ j := by rintro rfl; exact nj t ta.symm dt
    have ak : a ≠ k := by rintro rfl; exact nk t ta.symm dt
    rcases dk with dk|dk
    · apply excludeAskLLL hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := y) (x4 := i) (x5 := j)
        (x6 := k) <;> first | assumption | (symm; assumption) | grind
    · apply excludeAskLLF hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := y) (x4 := i) (x5 := j)
        (x6 := k) <;> first | assumption | (symm; assumption) | grind
  have fives {f g} (vf : G.Adj v f) (vg : G.Adj v g)
      (nf : ∀ t, G.Adj f t → G.degree t ≠ 3) (ng : ∀ t, G.Adj g t → G.degree t ≠ 3)
      (df : G.degree f = 5) (dg : G.degree g = 5) (fg : f ≠ g)
      (cf : 3 ≤ (asking G f).card) (cg : 3 ≤ (asking G g).card) : False := by
    have al {f i} (hi : i ∈ asking G f) : a ≠ i := by
      rintro rfl; exact (ask_info hi).2.2 t ta.symm dt
    have s1 := card_sdiff_add_card_inter (asking G f) (asking G g)
    have s2 := card_sdiff_add_card_inter (asking G g) (asking G f)
    rw [inter_comm] at s2
    rcases (show 2 ≤ (asking G f ∩ asking G g).card ∨ (asking G f ∩ asking G g).card = 1 ∨
      (asking G f ∩ asking G g).card = 0 by omega) with k|k|k
    · obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < _ from k)
      rw [mem_inter] at hi hj
      obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (((asking G f).erase i).erase j).card by
        rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,hj.1⟩),card_erase_of_mem hi.1]; omega)
      simp only [mem_erase] at hl
      obtain ⟨di,fi,ni⟩ := ask_info hi.1
      obtain ⟨dj,fj,nj⟩ := ask_info hj.1
      obtain ⟨dl,fl,nl⟩ := ask_info hl.2.2
      have gi := (ask_info hi.2).2.1
      have gj := (ask_info hj.2).2.1
      have := al hi.1
      have := al hj.1
      have := al hl.2.2
      have := hl.1.symm
      have := hl.2.1.symm
      apply excludeAskTwo hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := y) (x4 := f) (x5 := g)
        (x6 := i) (x7 := j) (x8 := l) <;> first | assumption | (symm; assumption) | grind
    · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (asking G f ∩ asking G g).card by omega)
      obtain ⟨j,hj,l,hl,jl⟩ := one_lt_card.mp
        (show 1 < (asking G f \ asking G g).card by omega)
      obtain ⟨j',hj',l',hl',jl'⟩ := one_lt_card.mp
        (show 1 < (asking G g \ asking G f).card by omega)
      rw [mem_inter] at hi
      rw [mem_sdiff] at hj hl hj' hl'
      obtain ⟨di,fi,ni⟩ := ask_info hi.1
      obtain ⟨dj,fj,nj⟩ := ask_info hj.1
      obtain ⟨dl,fl,nl⟩ := ask_info hl.1
      obtain ⟨dj',gj,nj'⟩ := ask_info hj'.1
      obtain ⟨dl',gl,nl'⟩ := ask_info hl'.1
      have gi := (ask_info hi.2).2.1
      have := al hi.1
      have := al hj.1
      have := al hl.1
      have := al hj'.1
      have := al hl'.1
      have df' {x y : Fin n} {A : Finset (Fin n)} (hx : x ∈ A) (hy : y ∉ A) : x ≠ y := by
        rintro rfl; exact hy hx
      have := df' hi.2 hj.2
      have := df' hi.2 hl.2
      have := df' hi.1 hj'.2
      have := df' hi.1 hl'.2
      have := df' hj.1 hj'.2
      have := df' hj.1 hl'.2
      have := df' hl.1 hj'.2
      have := df' hl.1 hl'.2
      apply excludeAskOne hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := y) (x4 := f) (x5 := g)
        (x6 := i) (x7 := j) (x8 := l) (x9 := j') (x10 := l') <;>
        first | assumption | (symm; assumption) | grind
    · obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := two_lt_card.mp
        (show 2 < (asking G f \ asking G g).card by omega)
      obtain ⟨i',hi',j',hj',l',hl',ij',il',jl'⟩ := two_lt_card.mp
        (show 2 < (asking G g \ asking G f).card by omega)
      rw [mem_sdiff] at hi hj hl hi' hj' hl'
      obtain ⟨di,fi,ni⟩ := ask_info hi.1
      obtain ⟨dj,fj,nj⟩ := ask_info hj.1
      obtain ⟨dl,fl,nl⟩ := ask_info hl.1
      obtain ⟨di',gi,ni'⟩ := ask_info hi'.1
      obtain ⟨dj',gj,nj'⟩ := ask_info hj'.1
      obtain ⟨dl',gl,nl'⟩ := ask_info hl'.1
      have := al hi.1
      have := al hj.1
      have := al hl.1
      have := al hi'.1
      have := al hj'.1
      have := al hl'.1
      have df' {x y : Fin n} {A : Finset (Fin n)} (hx : x ∈ A) (hy : y ∉ A) : x ≠ y := by
        rintro rfl; exact hy hx
      have := df' hi.1 hi'.2
      have := df' hi.1 hj'.2
      have := df' hi.1 hl'.2
      have := df' hj.1 hi'.2
      have := df' hj.1 hj'.2
      have := df' hj.1 hl'.2
      have := df' hl.1 hi'.2
      have := df' hl.1 hj'.2
      have := df' hl.1 hl'.2
      apply excludeAskZero hn c h (x0 := v) (x1 := t) (x2 := a) (x3 := y) (x4 := f) (x5 := g)
        (x6 := i) (x7 := j) (x8 := l) (x9 := i') (x10 := j') (x11 := l') <;>
        first | assumption | (symm; assumption) | grind
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < (askers G v).card from many)
  simp only [askers,mem_filter,mem_neighborFinset] at hi hj hk
  obtain ⟨vi,ki⟩ := hi
  obtain ⟨vj,kj⟩ := hj
  obtain ⟨vk,kk⟩ := hk
  obtain ⟨ni,ei⟩ := ask_kind hn c h cov ki
  obtain ⟨nj,ej⟩ := ask_kind hn c h cov kj
  obtain ⟨nk,ek⟩ := ask_kind hn c h cov kk
  rcases ei with di|⟨di,ci⟩ <;> rcases ej with dj|⟨dj,cj⟩ <;> rcases ek with dk|⟨dk,ck⟩
  · exact lows vi vj vk ni nj nk di dj (.inl dk) ij ik jk
  · exact lows vi vj vk ni nj nk di dj (.inr dk) ij ik jk
  · exact lows vi vk vj ni nk nj di dk (.inr dj) ik ij jk.symm
  · exact fives vj vk nj nk dj dk jk cj ck
  · exact lows vj vk vi nj nk ni dj dk (.inr di) jk ij.symm ik.symm
  · exact fives vi vk ni nk di dk ik ci ck
  · exact fives vi vj ni nj di dj ij ci cj
  · exact fives vi vj ni nj di dj ij ci cj

theorem twin_low (dv : G.degree v = 6) (mt : t ∈ ts G v) (ta : G.Adj t a) (tz : G.Adj t z)
    (da : G.degree a = 4) (tw : twin G z) (low : lows G t = {a}) :
    ∃ b s, G.Adj v b ∧ b ≠ a ∧ s ≠ t ∧ G.degree b = 4 ∧ G.degree s = 3 ∧ G.Adj b s := by
  simp only [ts,mem_filter,mem_neighborFinset] at mt
  obtain ⟨vt,dt⟩ := mt
  obtain ⟨dz,t',s',a',b',y',x',ne,p,q,yx,xa,yb,only⟩ := tw
  have va : v ≠ a := by rintro rfl; omega
  have vz : v ≠ z := by rintro rfl; omega
  have az : a ≠ z := by rintro rfl; omega
  have row := all_three dt.le vt.symm ta tz va vz az
  have sep {b s t} (db : G.degree b = 4) (bs : G.Adj b s) (bt : G.Adj b t)
      (ds : G.degree s = 3) (dt : G.degree t = 3) (ne : s ≠ t) : False :=
    ne (card_le_one.mp (low_t_count hn c h db) s (in_ts bs ds) t (in_ts bt dt))
  obtain ⟨dt',da',dy',tz',ta',ty'⟩ := p
  obtain ⟨ds',db',dx',sz',sb',sx'⟩ := q
  rcases only t a v ⟨dt,da,dv,tz,ta,vt.symm⟩ with e|e
  · subst e
    have : y' = v := by
      by_contra k
      have := row_other row ty' k
      grind
    subst this
    refine ⟨b',s',yb,?_,ne.symm,db',ds',sb'.symm⟩
    rintro rfl
    exact sep db' sb'.symm ta.symm ds' dt ne.symm
  · subst e
    have : x' = v := by
      by_contra k
      have := row_other row sx' k
      grind
    subst this
    refine ⟨a',t',xa,?_,ne,da',dt',ta'.symm⟩
    rintro rfl
    exact sep da' ta'.symm ta.symm dt' dt ne

theorem one_t (cov : Covered G) (dv : G.degree v = 6) (eq : ts G v = {t}) : Enough G v := by
  have mt : t ∈ ts G v := by simp [eq]
  have mt' := mt
  simp only [ts,mem_filter,mem_neighborFinset] at mt'
  obtain ⟨vt,dt⟩ := mt'
  unfold Enough
  rw [eq,sum_singleton]
  have few : (askers G v).card ≤ 3 := by
    obtain ⟨x,z,vx,vz,xz,row⟩ := other_two dt vt.symm
    have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
    have tz : G.Adj t z := by rw [← mem_neighborFinset,row]; simp
    have all : ∀ u ∈ ({t,x,z} : Finset (Fin n)), G.Adj v u ∧ asks G v u = 0 := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with e|e|e
      · exact near hn c h cov mt (.inl e)
      · exact near hn c h cov mt (.inr ⟨e ▸ tx,e ▸ vx⟩)
      · exact near hn c h cov mt (.inr ⟨e ▸ tz,e ▸ vz⟩)
    have := askers_le dv (fun u m => (all u m).1) (fun u m => (all u m).2)
    have ct : ({t,x,z} : Finset (Fin n)).card = 3 := by
      simp [card_insert_of_notMem,tx.ne,tz.ne,xz]
    omega
  have few' : ((askers G v).card : ℚ) ≤ 3 := by exact_mod_cast few
  by_cases no : lows G t = ∅
  · right
    rcases high_cost hn c h dv dt vt.symm no with e|e
    · rw [e]; linarith
    · linarith [e.1]
  obtain ⟨a,y,ta,ty,da,ay,va,vy,low,hy,c5,c6,c7,c8⟩ :=
    low_cost hn c h dv dt vt.symm (ne_empty_iff_nonempty.mp no)
  rcases (show G.degree y = 5 ∨ G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega)
    with d|d|d|d
  · exact .inl (c5 d)
  · right
    have : ((askers G v).card : ℚ) ≤ 2 := by
      exact_mod_cast six_askers hn c h cov dv mt ta ty da d vy
    rw [c6 d]
    linarith
  · right
    rw [c7 d]
    split
    swap
    · linarith
    rename_i tw
    obtain ⟨b,s,vb,ba,st,db,ds,bs⟩ := twin_low hn c h dv mt ta ty da tw low
    have all : ∀ u ∈ ({t,a,y,b} : Finset (Fin n)), G.Adj v u ∧ asks G v u = 0 := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with e|e|e|e
      · exact near hn c h cov mt (.inl e)
      · exact near hn c h cov mt (.inr ⟨e ▸ ta,e ▸ va⟩)
      · exact near hn c h cov mt (.inr ⟨e ▸ ty,e ▸ vy⟩)
      · exact ⟨e ▸ vb,e ▸ asks_t hn c h cov (in_ts bs ds)⟩
    have := askers_le dv (fun u m => (all u m).1) (fun u m => (all u m).2)
    have tb : t ≠ b := by rintro rfl; omega
    have yb : y ≠ b := by rintro rfl; omega
    have ct : ({t,a,y,b} : Finset (Fin n)).card = 4 := by
      simp [card_insert_of_notMem,ta.ne,ty.ne,ay,tb,ba.symm,yb]
    have : ((askers G v).card : ℚ) ≤ 2 := by exact_mod_cast (show (askers G v).card ≤ 2 by omega)
    linarith
  · right
    rw [c8 d]
    linarith

theorem enough (cov : Covered G) (dv : G.degree v = 6) (ne : (ts G v).Nonempty) :
    Enough G v := by
  have le := six_t_count hn c h dv
  have pos := ne.card_pos
  rcases (show (ts G v).card = 1 ∨ (ts G v).card = 2 ∨ (ts G v).card = 3 by omega) with k|k|k
  · obtain ⟨t,eq⟩ := card_eq_one.mp k
    exact one_t hn c h cov dv eq
  · obtain ⟨t,s,ne,eq⟩ := card_eq_two.mp k
    by_cases lt : lows G t = ∅
    · by_cases ls : lows G s = ∅
      · exact two_high hn c h cov dv eq ne lt ls
      · exact two_low hn c h cov dv (eq.trans (pair_comm t s)) ne.symm
          (ne_empty_iff_nonempty.mp ls)
    · exact two_low hn c h cov dv eq ne (ne_empty_iff_nonempty.mp lt)
  · exact three_ts hn c h dv k

theorem plain_le (cov : Covered G) (dv : G.degree v = 6) (ne : u ≠ v) :
    inBlock G v u + asks G v u ≤ 1/2 := by
  rcases first_cases hn c h dv.ge ne with ⟨S,b,k,d,le⟩|e
  · have pos : 0 ≤ load G v u := sum_nonneg fun _ _ => part_nonneg
    have z : asks G v u = 0 := by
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
    linarith
  · rw [e,zero_add]
    exact asks_half hn c h cov dv

theorem six_nonneg (cov : Covered G) (dv : G.degree v = 6) : 0 ≤ finalCharge G v := by
  have i := fun u => large_in (G := G) (u := u) (v := v) dv.ge
  have out : (∑ u, three G v u) + (∑ u, four G v u) = ∑ u ∈ G.neighborFinset v, asks G v u := by
    rw [three_sum,four_sum,← sum_add_distrib]
    rfl
  have b : balance1 G v = 3 - (∑ u, zero G v u) - ∑ t ∈ ts G v, cost G v t := by
    simp only [balance1,after,(i _).1,(i _).2.1,sum_const_zero,one_ts dv.ge,initial,dv]
    norm_num
  have f : finalCharge G v = balance1 G v - ∑ u ∈ G.neighborFinset v, asks G v u := by
    rw [← out]
    simp only [finalCharge,balance3,after,(i _).2.2.1,(i _).2.2.2,sum_const_zero]
    ring
  rw [f]
  by_cases no : ts G v = ∅
  · have z := zero_pay hn c h (v := v) dv.ge
    have le := sum_le_card_nsmul (G.neighborFinset v)
      (fun u => inBlock G v u + asks G v u) (1/2) fun u hu =>
        plain_le hn c h cov dv ((mem_neighborFinset ..).mp hu).ne'
    rw [card_neighborFinset_eq_degree,dv,sum_add_distrib] at le
    rw [b,no,sum_empty]
    norm_num at le
    linarith
  obtain ⟨t,mt⟩ := ne_empty_iff_nonempty.mp no
  have z : (∑ u, zero G v u) = 0 := sum_eq_zero fun u _ => zero_t hn c h dv mt
  rw [z,sub_zero] at b
  rcases enough hn c h cov dv ⟨t,mt⟩ with e|e
  · have b0 : balance1 G v = 0 := by rw [b,e]; norm_num
    rw [b0,sum_eq_zero fun u _ => asks_spent dv.ge b0.le]
    norm_num
  · have := asks_sum hn c h cov dv
    rw [b]
    linarith

end graph
end NineQuarters.Rule
