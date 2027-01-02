import problems.nine_quarters.Act
import problems.nine_quarters.Lines
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Seven
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y t s r q p a b : Fin n}

structure LowT (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v t a y : Fin n) : Prop where
  vt : G.Adj v t
  dt : G.degree t = 3
  ta : G.Adj t a
  ty : G.Adj t y
  da : G.degree a = 4
  ay : a ≠ y
  va : v ≠ a
  vy : v ≠ y
  hy : 5 ≤ G.degree y
  c5 : G.degree y = 5 → cost G v t = 3
  c6 : G.degree y = 6 → cost G v t = if twin G v then 2 else 5/2
  c7 : G.degree y = 7 → cost G v t = 2
  c8 : 8 ≤ G.degree y → cost G v t ≤ 3/2

structure Mid (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v t q p r : Fin n) : Prop where
  vt : G.Adj v t
  dt : G.degree t = 3
  tq : G.Adj t q
  tp : G.Adj t p
  dq : G.degree q = 5
  vq : v ≠ q
  vp : v ≠ p
  qp : q ≠ p
  rt : r ≠ t
  dr : G.degree r = 3
  rq : G.Adj r q
  kind : (G.degree p = 5 ∧ (∃ s, s ≠ t ∧ G.degree s = 3 ∧ G.Adj s p) ∧ cost G v t = 2) ∨
    (G.degree p = 5 ∧ (∀ s, G.Adj s p → G.degree s = 3 → s = t) ∧ cost G v t = 3/2) ∨
    (G.degree p = 6 ∧ cost G v t = 3/2) ∨ (G.degree p = 7 ∧ cost G v t = 5/4)

theorem LowT.nonempty (k : LowT G v t a y) : (lows G t).Nonempty :=
  ⟨a,mem_filter.mpr ⟨(mem_neighborFinset ..).mpr k.ta,k.da⟩⟩

theorem LowT.row (k : LowT G v t a y) : G.neighborFinset t = {v,a,y} :=
  all_three k.dt.le k.vt.symm k.ta k.ty k.va k.vy k.ay

theorem Mid.row (k : Mid G v t q p r) : G.neighborFinset t = {v,q,p} :=
  all_three k.dt.le k.vt.symm k.tq k.tp k.vq k.vp k.qp

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem high_end (dt : G.degree t = 3) (tx : G.Adj t x) (no : x ∉ lows G t) : 5 ≤ G.degree x := by
  have n3 : G.degree x ≠ 3 := fun f => ts_separate hn c h dt f tx
  have n4 : G.degree x ≠ 4 := fun f => no (mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tx,f⟩)
  have := at_least_three (G := G) (by omega) h.one x
  omega

theorem low_low_t (dv : G.degree v = 7) (mt : t ∈ ts G v) (ms : s ∈ ts G v) (mr : r ∈ ts G v)
    (ts' : t ≠ s) (tr : t ≠ r) (sr : s ≠ r) (lt : (lows G t).Nonempty) : lows G s = ∅ := by
  by_contra k
  obtain ⟨a,ha⟩ := lt
  obtain ⟨b,hb⟩ := ne_empty_iff_nonempty.mp k
  simp only [lows,ts,mem_filter,mem_neighborFinset] at ha hb mt ms mr
  have ab : a ≠ b := by
    rintro rfl
    exact ts' (card_le_one.mp (low_t_count hn c h ha.2) t (in_ts ha.1.symm mt.2)
      s (in_ts hb.1.symm ms.2))
  refine lineSevLowLowT hn c h (v := v) (a := a) (b := b) (t0 := t) (t1 := s) (t2 := r) dv ?_
    ha.2 hb.2 mt.2 ms.2 mr.2 mt.1 ms.1 mr.1 ha.1 hb.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true]
  grind

theorem common_two (dv : G.degree v = 7) : (common G v y).card ≤ 2 := by
  by_contra! many
  obtain ⟨t,ht,s,hs,r,hr,ts',tr,sr⟩ := two_lt_card.mp many
  simp only [common,mem_filter,mem_inter] at ht hs hr
  exact ne_empty_iff_nonempty.mpr hs.2
    (low_low_t hn c h dv ht.1.1 hs.1.1 hr.1.1 ts' tr sr ht.2)

theorem low_form (dv : G.degree v = 7) (mt : t ∈ ts G v) (ne : (lows G t).Nonempty) :
    ∃ a y, LowT G v t a y := by
  obtain ⟨vt,dt⟩ := mem_filter.mp mt
  rw [mem_neighborFinset] at vt
  have tv := vt.symm
  obtain ⟨a,y,z,low,ta,row,ay,az,yz,ord⟩ := t_row hn c h dt ne
  have ma : a ∈ lows G t := by simp [low]
  have da := (mem_filter.mp ma).2
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have tz : G.Adj t z := by rw [← mem_neighborFinset,row]; simp
  have va : v ≠ a := by rintro rfl; omega
  have hy := high_end hn c h dt ty (by simp [low,ay.symm])
  have hz := high_end hn c h dt tz (by simp [low,az.symm])
  have bill : cost G v t = if v = y then lowerBill G y z else
      if v = z then 4 - lowerBill G y z else 0 := by
    unfold cost
    simp_rw [pair_eq low row ay az ord]
    exact joint_send ta.ne (three_out dt) (low_out dt da ta)
  have mv := (mem_neighborFinset ..).mpr tv
  simp only [row,mem_insert,mem_singleton] at mv
  rcases mv.resolve_left va with rfl|rfl
  · have ge : 7 ≤ G.degree z := by unfold ordered at ord; omega
    rw [ite_eq_left rfl] at bill
    refine ⟨a,z,vt,dt,ta,tz,da,az,va,yz,hz,by omega,by omega,?_,?_⟩
    · intro e
      rw [bill,lowerBill,ite_eq_right (by omega),ite_eq_left (.inl (by omega))]
    · intro e
      rw [bill]
      by_cases nine : 9 ≤ G.degree z
      · have le : ((common G v z).card : ℚ) ≤ 2 := by exact_mod_cast common_two hn c h dv
        have m : t ∈ common G v z :=
          mem_filter.mpr ⟨mem_inter.mpr ⟨in_ts vt dt,in_ts tz.symm dt⟩,ne⟩
        have pos : (0:ℚ) < (common G v z).card := by exact_mod_cast card_pos.mpr ⟨t,m⟩
        rw [lowerBill,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left nine]
        have : (1/2 : ℚ) ≤ 1 / (common G v z).card := by
          rw [le_div_iff₀ pos]
          linarith
        linarith
      · have e8 : G.degree z = 8 := by omega
        simp [lowerBill,dv,e8]
  · have le : G.degree y ≤ 7 := by unfold ordered at ord; omega
    rw [ite_eq_right yz.symm,ite_eq_left rfl] at bill
    refine ⟨a,y,vt,dt,ta,ty,da,ay,va,yz.symm,hy,?_,?_,?_,by omega⟩
    · intro e
      rw [bill,lowerBill,ite_eq_left e]
      norm_num
    · intro e
      rw [bill]
      by_cases tw : twin G v
      · simp [lowerBill,dv,e,tw]; norm_num
      · simp [lowerBill,dv,e,tw]; norm_num
    · intro e
      rw [bill,lowerBill,ite_eq_right (by omega),ite_eq_left (.inl (by omega))]
      norm_num

theorem high_form (dv : G.degree v = 7) (mt : t ∈ ts G v) (no : lows G t = ∅) :
    cost G v t = 1 ∨ ∃ q p r, Mid G v t q p r := by
  obtain ⟨vt,dt⟩ := mem_filter.mp mt
  rw [mem_neighborFinset] at vt
  have tv := vt.symm
  obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt tv
  have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have high (x) (tx : G.Adj t x) : 5 ≤ G.degree x := high_end hn c h dt tx (by simp [no])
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
  have second (q) (tq : G.Adj t q) (two : (ts G q).card = 2) :
      ∃ r, r ≠ t ∧ G.degree r = 3 ∧ G.Adj r q := by
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((ts G q).erase t).card by
      rw [card_erase_of_mem (in_ts tq.symm dt),two]; decide)
    obtain ⟨rt,mr⟩ := mem_erase.mp hr
    obtain ⟨qr,dr⟩ := mem_filter.mp mr
    exact ⟨r,rt,dr,((mem_neighborFinset ..).mp qr).symm⟩
  have main (q y) (tq : G.Adj t q) (ty : G.Adj t y) (vq : v ≠ q) (vy : v ≠ y) (qy : q ≠ y)
      (row : G.neighborFinset t = {v,q,y}) (dq : G.degree q = 5) (two : (ts G q).card = 2)
      (bill : cost G v t = 1 + share (top G t) (3 - (1 + base G q t + base G y t)) v) :
      cost G v t = 1 ∨ ∃ q p r, Mid G v t q p r := by
    obtain ⟨r,rt,dr,rq⟩ := second q tq two
    have h5 := high y ty
    have b1 : base G q t = 1/2 := by simp [base,tq,dq,two]
    have mv : v ∈ large G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tv,by omega⟩
    have only (small : G.degree y ≤ 6) : top G t = {v} := by
      ext w
      rw [mem_singleton]
      constructor
      · intro hw
        obtain ⟨e,f⟩ := mem_filter.mp hw
        obtain ⟨e,_⟩ := mem_filter.mp e
        have := f v mv
        rw [row,mem_insert,mem_insert,mem_singleton] at e
        rcases e with rfl|rfl|rfl
        · rfl
        · omega
        · omega
      · rintro rfl
        refine mem_filter.mpr ⟨mv,fun z hz => ?_⟩
        obtain ⟨e,_⟩ := mem_filter.mp hz
        rw [row,mem_insert,mem_insert,mem_singleton] at e
        rcases e with rfl|rfl|rfl <;> omega
    have pack (k) := Or.inr (a := cost G v t = 1)
      (⟨q,y,r,vt,dt,tq,ty,dq,vq,vy,qy,rt,dr,rq,k⟩ : ∃ q p r, Mid G v t q p r)
    rcases (show G.degree y = 5 ∨ G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega)
      with d|d|d|d
    · by_cases both : (ts G y).card = 2
      · refine pack (.inl ⟨d,second y ty both,?_⟩)
        have b2 : base G y t = 1/2 := by simp [base,ty,d,both]
        rw [bill,only (by omega),b1,b2]
        norm_num [share]
      · refine pack (.inr (.inl ⟨d,fun s sy ds => ?_,?_⟩))
        · by_contra st
          apply both
          have le : (ts G y).card ≤ 2 := five_t_count hn c h d
          have sub : ({s,t} : Finset (Fin n)) ⊆ ts G y := by
            intro w hw
            rw [mem_insert,mem_singleton] at hw
            rcases hw with rfl|rfl
            · exact in_ts sy.symm ds
            · exact in_ts ty.symm dt
          have := card_le_card sub
          rw [card_pair st] at this
          omega
        · rw [bill,only (by omega),b1,unit y ty fun k => both k.2]
          norm_num [share]
    · refine pack (.inr (.inr (.inl ⟨d,?_⟩)))
      rw [bill,only (by omega),b1,unit y ty fun k => by omega]
      norm_num [share]
    · refine pack (.inr (.inr (.inr ⟨d,?_⟩)))
      have tp : top G t = {v,y} := by
        ext w
        rw [mem_insert,mem_singleton]
        have my : y ∈ large G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr ty,by omega⟩
        have all (z) (hz : z ∈ large G t) : G.degree z ≤ 7 := by
          obtain ⟨e,_⟩ := mem_filter.mp hz
          rw [row,mem_insert,mem_insert,mem_singleton] at e
          rcases e with rfl|rfl|rfl <;> omega
        constructor
        · intro hw
          obtain ⟨e,_⟩ := mem_filter.mp hw
          obtain ⟨e,g⟩ := mem_filter.mp e
          rw [row,mem_insert,mem_insert,mem_singleton] at e
          rcases e with rfl|rfl|rfl
          · exact .inl rfl
          · omega
          · exact .inr rfl
        · rintro (rfl|rfl)
          · exact mem_filter.mpr ⟨mv,fun z hz => (all z hz).trans dv.ge⟩
          · exact mem_filter.mpr ⟨my,fun z hz => (all z hz).trans d.ge⟩
      rw [bill,tp,b1,unit y ty fun k => by omega,share,ite_eq_left (by simp),card_pair vy]
      norm_num
    · left
      have nv : v ∉ top G t := fun k => by
        have := (mem_filter.mp k).2 y
          (mem_filter.mpr ⟨(mem_neighborFinset ..).mpr ty,by omega⟩)
        omega
      simp [bill,share,nv]
  by_cases kx : G.degree x = 5 ∧ (ts G x).card = 2
  · exact main x y tx ty vx vy xy row kx.1 kx.2 bill
  by_cases ky : G.degree y = 5 ∧ (ts G y).card = 2
  · exact main y x ty tx vy vx xy.symm (by rw [row]; congr 1; exact pair_comm _ _) ky.1 ky.2
      (by rw [bill]; congr 2; ring)
  · left
    rw [bill,unit x tx kx,unit y ty ky]
    norm_num [share]

theorem LowT.one_five (k : LowT G v t a y) (dq : G.degree q = 5) (qt : G.Adj q t)
    (qs : G.Adj q s) (ds : G.degree s = 3) : s = t := by
  have := in_ts qs ds
  rwa [five_at_pair hn c h dq k.dt qt k.nonempty,mem_singleton] at this

end graph
end NineQuarters.Rule.Seven
