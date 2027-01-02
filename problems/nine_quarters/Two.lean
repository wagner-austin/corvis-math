import problems.nine_quarters.One
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Seven
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z w t s r u q p a b d : Fin n}

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem Ends.apart (e : Ends G v t x y) (f : Ends G v s z w) : t ≠ z ∧ t ≠ w :=
  ⟨by rintro rfl; exact ts_separate hn c h f.dt e.dt f.tx,
    by rintro rfl; exact ts_separate hn c h f.dt e.dt f.ty⟩

theorem two_count (e : Ends G v t x y) (f : Ends G v s z w) (ne : t ≠ s) (cov : Covered G)
    (dv : G.degree v = 7) : (live G v).card ≤ 3 ∧
      (z ≠ x → z ≠ y → (live G v).card ≤ 2 ∧ (w ≠ x → w ≠ y → (live G v).card ≤ 1)) := by
  obtain ⟨tz,tw⟩ := e.apart hn c h f
  obtain ⟨sx,sy⟩ := f.apart hn c h e
  have a := fun u => e.off hn c h (u := u) cov dv
  have b := fun u => f.off hn c h (u := u) cov dv
  refine ⟨?_,fun zx zy => ⟨?_,fun wx wy => ?_⟩⟩
  · have := count (L := [t,s,x,y]) dv (by simp [e.tx.ne,e.ty.ne,e.xy,ne,sx,sy]) (by
      intro p m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with m|m|m|m
      · exact a p (by tauto)
      · exact b p (by tauto)
      · exact a p (by tauto)
      · exact a p (by tauto))
    simp only [List.length_cons,List.length_nil] at this
    omega
  · have := count (L := [t,s,z,x,y]) dv
      (by simp [e.tx.ne,e.ty.ne,e.xy,ne,sx,sy,f.tx.ne,tz,zx,zy]) (by
      intro p m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with m|m|m|m|m
      · exact a p (by tauto)
      · exact b p (by tauto)
      · exact b p (by tauto)
      · exact a p (by tauto)
      · exact a p (by tauto))
    simp only [List.length_cons,List.length_nil] at this
    omega
  · have := count (L := [t,s,z,w,x,y]) dv
      (by simp [e.tx.ne,e.ty.ne,e.xy,ne,sx,sy,f.tx.ne,f.ty.ne,f.xy,tz,tw,zx,zy,wx,wy]) (by
      intro p m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with m|m|m|m|m|m
      · exact a p (by tauto)
      · exact b p (by tauto)
      · exact b p (by tauto)
      · exact b p (by tauto)
      · exact a p (by tauto)
      · exact a p (by tauto))
    simp only [List.length_cons,List.length_nil] at this
    omega

omit hn c h in
theorem fulls_le : (fulls G v).card ≤ (live G v).card := card_le_card fun _ => full_live

theorem lows_apart (k : LowT G v t a y) (l : LowT G v s b z) (ne : t ≠ s) :
    a ≠ b ∧ a ≠ z ∧ b ≠ y := by
  have da := k.da
  have db := l.da
  have hy := k.hy
  have hz := l.hy
  refine ⟨?_,by rintro rfl; omega,by rintro rfl; omega⟩
  rintro rfl
  exact ne (card_le_one.mp (low_t_count hn c h da) t (in_ts k.ta.symm k.dt)
    s (in_ts l.ta.symm l.dt))

theorem low_not_five (k : LowT G v t a y) (l : LowT G v s b z) (ne : t ≠ s)
    (dv : G.degree v = 7) : G.degree y ≠ 5 := by
  intro d
  obtain ⟨ab,az,bz⟩ := lows_apart hn c h k l ne
  obtain ⟨tb,-⟩ := k.ends.apart hn c h l.ends
  obtain ⟨sa,sy⟩ := l.ends.apart hn c h k.ends
  refine lineSevFiveLow hn c h (v := v) (a := a) (b := y) (c := b) (t0 := t) (t1 := s) dv ?_
    k.da d l.da k.dt l.dt k.vt l.vt k.ta k.ty l.ta
  have := k.vt.ne; have := l.vt.ne; have := k.ta.ne; have := l.ta.ne; have := k.ty.ne
  have := k.ay; have := k.va; have := k.vy; have := l.va
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true]
  grind

theorem six_seven (k : LowT G v t a y) (l : LowT G v s b z) (ne : t ≠ s) (cov : Covered G)
    (dv : G.degree v = 7) (dy : G.degree y = 6) (dz : G.degree z = 7) : fulls G v = ∅ := by
  by_contra some
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp some)
  obtain ⟨ab,az,bz⟩ := lows_apart hn c h k l ne
  obtain ⟨tb,tz⟩ := k.ends.apart hn c h l.ends
  obtain ⟨sa,sy⟩ := l.ends.apart hn c h k.ends
  have nd : [v,a,y,b,z,t,s].Nodup := by
    have := k.vt.ne; have := l.vt.ne; have := k.ta.ne; have := l.ta.ne; have := k.ty.ne
    have := l.ty.ne; have := l.ay; have := l.vy
    have := k.ay; have := k.va; have := k.vy; have := l.va
    have : y ≠ z := by rintro rfl; omega
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
      not_false_eq_true,and_true]
    grind
  obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ := pick (v := v) hn c h cov (by omega) 1 0 pos
    (by have := fulls_le (G := G) (v := v); omega) nd (by
    intro p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|m|m|m|m|m|m
    · exact self_off
    · exact (k.ends.off hn c h cov dv (by tauto)).2
    · exact (k.ends.off hn c h cov dv (by tauto)).2
    · exact (l.ends.off hn c h cov dv (by tauto)).2
    · exact (l.ends.off hn c h cov dv (by tauto)).2
    · exact (k.ends.off hn c h cov dv (by tauto)).2
    · exact (l.ends.off hn c h cov dv (by tauto)).2)
  obtain ⟨f,rfl⟩ := len1 hF
  obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
  obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
  exact lineSevSixSev hn c h dv nd k.da dy l.da dz k.dt l.dt (kF f (by simp)) k.vt l.vt
    k.ta k.ty l.ta l.ty

theorem shared_start (e : Ends G v t a y) (f : Ends G v s b y) (ne : t ≠ s) (ab : a ≠ b)
    (cov : Covered G) (dv : G.degree v = 7) :
    [v,a,y,b,t,s].Nodup ∧ (∀ p ∈ [v,a,y,b,t,s], p ∉ live G v) ∧
      ∀ p ∈ [a,y,b,t,s], G.Adj v p := by
  obtain ⟨tb,ty⟩ := e.apart hn c h f
  obtain ⟨sa,sy⟩ := f.apart hn c h e
  refine ⟨by simp [e.vx,e.vy,f.vx,e.vt.ne,f.vt.ne,e.xy,ab,e.tx.ne',sa.symm,f.xy.symm,e.ty.ne',
    f.ty.ne',tb.symm,f.tx.ne',ne],?_,?_⟩ <;>
  · intro p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    have a := e.off hn c h (u := p) cov dv
    have b := f.off hn c h (u := p) cov dv
    have := self_off (G := G) (v := v)
    grind

theorem low_low_two (k : LowT G v t a y) (l : LowT G v s b z) (ne : t ≠ s) (cov : Covered G)
    (dv : G.degree v = 7) (eq : ts G v = {t,s}) : Enough G v := by
  have sum : (∑ t ∈ ts G v, cost G v t) = cost G v t + cost G v s := by rw [eq,sum_pair ne]
  have y5 := low_not_five hn c h k l ne dv
  have z5 := low_not_five hn c h l k ne.symm dv
  have hy := k.hy
  have hz := l.hy
  obtain ⟨ab,az,bz⟩ := lows_apart hn c h k l ne
  have fl := fulls_le (G := G) (v := v)
  by_cases yz : y = z
  · subst yz
    have l2 : (live G v).card ≤ 2 :=
      ((two_count hn c h k.ends l.ends ne cov dv).2 ab.symm bz).1
    have y6 : G.degree y ≠ 6 := by
      intro d
      have both (t a) (k : LowT G v t a y) : t ∈ common G y v :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨in_ts k.ty.symm k.dt,in_ts k.vt k.dt⟩,k.nonempty⟩
      exact ne (card_le_one.mp (six_shared hn c h d (by omega) k.vy.symm) t (both t a k)
        s (both s b l))
    by_cases y7 : G.degree y = 7
    · have none : (fulls G v).card = 0 := by
        by_contra pos
        obtain ⟨nd,off,-⟩ := shared_start hn c h k.ends l.ends ne ab cov dv
        obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ :=
          pick (v := v) hn c h cov (by omega) 1 0 (by omega) (by omega) nd off
        obtain ⟨f,rfl⟩ := len1 hF
        obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
        obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
        obtain ⟨x,vx,nd⟩ := rest (G := G) (L := [a,y,b,t,s,f]) (by simp [dv]) nd
        exact lineSevSevSev hn c h dv nd k.da y7 l.da k.dt l.dt (kF f (by simp)) k.vt l.vt vx
          k.ta k.ty l.ta l.ty
      refine .of (r := 4) ?_ (show _ ≤ 2 by omega) (by norm_num)
      rw [sum,k.c7 y7,l.c7 y7]
      norm_num
    · refine .of (r := 3) ?_ (show _ ≤ 4 by omega) (by norm_num)
      linarith [k.c8 (by omega),l.c8 (by omega)]
  have l1 : (live G v).card ≤ 1 :=
    ((two_count hn c h k.ends l.ends ne cov dv).2 ab.symm bz).2 az.symm (Ne.symm yz)
  have le (t a y) (k : LowT G v t a y) (d : G.degree y ≠ 5) : cost G v t ≤ 5/2 ∧
      (G.degree y ≠ 6 → cost G v t ≤ 2) := by
    have := k.hy
    rcases (show G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega) with d|d|d
    · refine ⟨?_,fun n => absurd d n⟩
      rw [k.c6 d]
      split <;> norm_num
    · rw [k.c7 d]; norm_num
    · have := k.c8 d
      constructor
      · linarith
      · intro _; linarith
  have ct := le t a y k y5
  have cs := le s b z l z5
  have four (d : cost G v t + cost G v s ≤ 4) : Enough G v :=
    .of (sum.trans_le d) (show _ ≤ 2 by omega) (by norm_num)
  have half (d : cost G v t + cost G v s ≤ 9/2) (e : fulls G v = ∅) : Enough G v :=
    .of (sum.trans_le d) (show _ ≤ 1 by rw [e,card_empty]; omega) (by norm_num)
  by_cases y6 : G.degree y = 6
  · by_cases z6 : G.degree z = 6
    · by_cases tw : twin G v
      · apply four
        rw [k.c6 y6,l.c6 z6,ite_eq_left tw]
        norm_num
      · right
        rw [sum,k.c6 y6,l.c6 z6,ite_eq_right tw]
        exact ⟨by norm_num,by omega⟩
    · by_cases z7 : G.degree z = 7
      · exact half (by linarith [ct.1,cs.2 z6]) (six_seven hn c h k l ne cov dv y6 z7)
      · exact four (by linarith [ct.1,l.c8 (by omega)])
  · by_cases z6 : G.degree z = 6
    · by_cases y7 : G.degree y = 7
      · exact half (by linarith [cs.1,ct.2 y6]) (six_seven hn c h l k ne.symm cov dv z6 y7)
      · exact four (by linarith [cs.1,k.c8 (by omega)])
    · exact four (by linarith [ct.2 y6,cs.2 z6])

theorem mid_seven (k : LowT G v t a y) (l : Mid G v s q p r) (ne : t ≠ s) (na : ¬ G.Adj s a)
    (dv : G.degree v = 7) : r ≠ t ∧ G.degree p = 7 ∧ cost G v s = 5/4 := by
  have rt : r ≠ t := by
    rintro rfl
    exact ne.symm (k.one_five hn c h l.dq l.rq.symm l.tq.symm l.dt)
  obtain ⟨tq,tp⟩ := k.ends.apart hn c h l.ends
  obtain ⟨sa,sy⟩ := l.ends.apart hn c h k.ends
  have nd : [v,a,q,p,t,s].Nodup := by
    have := k.vt.ne; have := l.vt.ne; have := k.ta.ne; have := l.tq.ne; have := l.tp.ne
    have := k.va; have := l.vq; have := l.vp; have := l.qp
    have : a ≠ q := by rintro rfl; exact na l.tq
    have : a ≠ p := by rintro rfl; exact na l.tp
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
      not_false_eq_true,and_true]
    grind
  have five (d : G.degree p = 5) : False :=
    lineSevLowFiveFive hn c h dv nd k.da l.dq d k.dt l.dt l.dr k.vt l.vt k.ta l.tq l.tp l.rq rt
      l.rt
  rcases l.kind with ⟨d,-⟩|⟨d,-⟩|⟨d,-⟩|⟨d,e⟩
  · exact (five d).elim
  · exact (five d).elim
  · exact (lineSevLowFiveSix hn c h dv nd k.da l.dq d k.dt l.dt l.dr k.vt l.vt k.ta l.tq l.tp
      l.rq rt l.rt).elim
  · exact ⟨rt,d,e⟩

omit hn c h in
theorem no_low (no : lows G s = ∅) (da : G.degree a = 4) : ¬ G.Adj s a := fun e => by
  have : a ∈ lows G s := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr e,da⟩
  simp [no] at this

theorem low_high (k : LowT G v t a y) (ms : s ∈ ts G v) (no : lows G s = ∅) (ne : t ≠ s)
    (cov : Covered G) (dv : G.degree v = 7) (eq : ts G v = {t,s}) : Enough G v := by
  have sum : (∑ t ∈ ts G v, cost G v t) = cost G v t + cost G v s := by rw [eq,sum_pair ne]
  have na := no_low no k.da
  have fl := fulls_le (G := G) (v := v)
  have hy := k.hy
  have two {z w} (e : Ends G v s z w) : (live G v).card ≤ 2 ∧
      (¬ G.Adj s y → (live G v).card ≤ 1) := by
    have za : z ≠ a := by rintro rfl; exact na e.tx
    have wa : w ≠ a := by rintro rfl; exact na e.ty
    have K := two_count hn c h k.ends e ne cov dv
    have K' := two_count hn c h k.ends e.swap ne cov dv
    constructor
    · by_cases zy : z = y
      · exact (K'.2 wa (by rw [← zy]; exact e.xy.symm)).1
      · exact (K.2 za zy).1
    · intro sy
      exact (K.2 za (by rintro rfl; exact sy e.tx)).2 wa (by rintro rfl; exact sy e.ty)
  have y5 (d : G.degree y = 5) : ¬ G.Adj s y := fun e =>
    ne.symm (k.one_five hn c h d k.ty.symm e.symm (mem_filter.mp ms).2)
  rcases high_form hn c h dv ms no with one|⟨q,p,r,l⟩
  · rw [one] at sum
    obtain ⟨z,w,e⟩ := t_ends ms
    obtain ⟨l2,l1⟩ := two e
    rcases (show G.degree y = 5 ∨ G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega)
      with d|d|d|d
    · have := l1 (y5 d)
      exact .of (r := 4) (by rw [sum,k.c5 d]; norm_num) (show _ ≤ 2 by omega) (by norm_num)
    · have ct : cost G v t ≤ 5/2 := by rw [k.c6 d]; split <;> norm_num
      have le : (live G v).card + (fulls G v).card ≤ 3 := by
        by_contra! many
        have sy : G.Adj s y := by
          by_contra sy
          have := l1 sy
          omega
        have key (z) (f : Ends G v s z y) : False := by
          have az : a ≠ z := by rintro rfl; exact na f.tx
          obtain ⟨nd,off,adj⟩ := shared_start hn c h k.ends f ne az cov dv
          obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ :=
            pick (v := v) hn c h cov (by omega) 2 0 (by omega) (by omega) nd off
          obtain ⟨g,i,rfl⟩ := len2 hF
          obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
          obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
          have kg := kF g (by simp)
          have ki := kF i (by simp)
          have dz := high_end hn c h f.dt f.tx (by simp [no])
          rcases (show G.degree z = 5 ∨ G.degree z = 6 ∨ 7 ≤ G.degree z by omega) with e|e|e
          · exact lineSevSixFive hn c h dv nd k.da d e k.dt f.dt kg ki k.vt f.vt k.ta k.ty f.tx
              f.ty
          · exact lineSevSixSix hn c h dv nd k.da d e k.dt f.dt kg ki k.vt f.vt k.ta k.ty f.tx
              f.ty
          · have vz := adj z (by simp)
            exact lineSevSixBig hn c h dv nd k.da d k.dt f.dt kg ki k.vt f.vt k.ta k.ty f.tx
              f.ty (kg.big vz e) (ki.big vz e)
        rcases e.other sy k.vy with rfl|rfl
        · exact key w e.swap
        · exact key z e
      exact .of (r := 7/2) (by rw [sum]; linarith) le (by norm_num)
    · exact .of (r := 3) (by rw [sum,k.c7 d]; norm_num) (show _ ≤ 4 by omega) (by norm_num)
    · exact .of (r := 5/2) (by rw [sum]; linarith [k.c8 d]) (show _ ≤ 4 by omega) (by norm_num)
  · obtain ⟨rt,dp,cs⟩ := mid_seven hn c h k l ne na dv
    rw [cs] at sum
    obtain ⟨l2,l1⟩ := two l.ends
    have aq : a ≠ q := by rintro rfl; exact na l.tq
    have ap : a ≠ p := by rintro rfl; exact na l.tp
    obtain ⟨tq,tp⟩ := k.ends.apart hn c h l.ends
    obtain ⟨sa,sy⟩ := l.ends.apart hn c h k.ends
    rcases (show G.degree y = 5 ∨ G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega)
      with d|d|d|d
    · have := l1 (y5 d)
      have none : (fulls G v).card = 0 := by
        by_contra pos
        have yq : y ≠ q := by rintro rfl; exact y5 d l.tq
        have yp : y ≠ p := by rintro rfl; omega
        have nd : [v,a,y,q,p,t,s].Nodup := by
          have := k.vt.ne; have := l.vt.ne; have := k.ta.ne; have := l.tq.ne; have := l.tp.ne
          have := k.va; have := l.vq; have := l.vp; have := l.qp; have := k.vy; have := k.ay
          have := k.ty.ne
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,
            or_false,not_false_eq_true,and_true]
          grind
        obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ := pick (v := v) hn c h cov (by omega) 1 0 (by omega) (by omega)
          nd (by
            intro p m
            simp only [List.mem_cons,List.not_mem_nil,or_false] at m
            rcases m with rfl|m|m|m|m|m|m
            · exact self_off
            · exact (k.ends.off hn c h cov dv (by tauto)).2
            · exact (k.ends.off hn c h cov dv (by tauto)).2
            · exact (l.ends.off hn c h cov dv (by tauto)).2
            · exact (l.ends.off hn c h cov dv (by tauto)).2
            · exact (k.ends.off hn c h cov dv (by tauto)).2
            · exact (l.ends.off hn c h cov dv (by tauto)).2)
        obtain ⟨f,rfl⟩ := len1 hF
        obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
        obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
        exact lineSevFiveSev hn c h dv nd k.da d l.dq dp k.dt l.dt l.dr (kF f (by simp)) k.vt
          l.vt k.ta k.ty l.tq l.tp l.rq rt l.rt
      exact .of (r := 17/4) (by rw [sum,k.c5 d]; norm_num) (show _ ≤ 1 by omega) (by norm_num)
    · have := l1 fun e => by
        have := l.dq
        rcases l.ends.other e k.vy with rfl|rfl <;> omega
      have ct : cost G v t ≤ 5/2 := by rw [k.c6 d]; split <;> norm_num
      exact .of (r := 15/4) (by rw [sum]; linarith) (show _ ≤ 2 by omega) (by norm_num)
    · have le : (live G v).card + (fulls G v).card ≤ 3 := by
        by_contra! many
        have sy' : G.Adj s y := by
          by_contra sy
          have := l1 sy
          omega
        have dq := l.dq
        obtain rfl : y = p := (l.ends.other sy' k.vy).resolve_left (by rintro rfl; omega)
        obtain ⟨nd,off,adj⟩ := shared_start hn c h k.ends l.ends ne aq cov dv
        obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ :=
          pick (v := v) hn c h cov (by omega) 2 0 (by omega) (by omega) nd off
        obtain ⟨g,i,rfl⟩ := len2 hF
        obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
        obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
        exact lineSevSevFive hn c h dv nd k.da d dq k.dt l.dt l.dr (kF g (by simp))
          (kF i (by simp)) k.vt l.vt k.ta k.ty l.tq l.tp l.rq rt l.rt
      exact .of (r := 13/4) (by rw [sum,k.c7 d]; norm_num) le (by norm_num)
    · exact .of (r := 11/4) (by rw [sum]; linarith [k.c8 d]) (show _ ≤ 4 by omega)
        (by norm_num)

end graph
end NineQuarters.Rule.Seven
