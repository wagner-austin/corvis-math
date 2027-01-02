import problems.nine_quarters.Two
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Seven
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z w t s r u q p a b d : Fin n}

theorem snoc {L : List (Fin n)} (nd : L.Nodup) (no : x ∉ L) : (L ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨nd,by simp,?_⟩
  rintro a i b j rfl
  exact no (List.mem_singleton.mp j ▸ i)

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem room (cov : Covered G) (dv : G.degree v = 7) {T Z : List (Fin n)} (nt : T.Nodup)
    (nz : Z.Nodup) (ht : ∀ t ∈ T, t ∈ ts G v)
    (hz : ∀ z ∈ Z, ∃ w ∈ ts G v, G.Adj w z ∧ v ≠ z) :
    (live G v).card + (T.length + Z.length) ≤ 7 := by
  rw [← List.length_append]
  refine count dv ?_ ?_
  · rw [List.nodup_append]
    refine ⟨nt,nz,?_⟩
    rintro t i z j rfl
    obtain ⟨w,mw,wz,-⟩ := hz t j
    exact ts_separate hn c h (mem_filter.mp mw).2 (mem_filter.mp (ht t i)).2 wz
  · intro p m
    rcases List.mem_append.mp m with i|i
    · exact near_t hn c h cov (by omega) (ht p i) (.inl rfl)
    · obtain ⟨w,mw,e⟩ := hz p i
      exact near_t hn c h cov (by omega) mw (.inr e)

theorem Mid.forced (k : Mid G v t q p r) (dv : G.degree v = 7) (dp : G.degree p = 5)
    (far : ∃ s, s ≠ t ∧ G.degree s = 3 ∧ G.Adj s p) (mu : u ∈ ts G v) (ut : u ≠ t) :
    u = r ∧ G.Adj u q ∧ G.Adj u p := by
  obtain ⟨s,st,ds,sp⟩ := far
  obtain rfl := k.shared hn c h dv dp st ds sp
  have e : u = s := by
    by_contra us
    obtain ⟨z,w,f⟩ := t_ends mu
    obtain ⟨uq,up⟩ := f.apart hn c h k.ends
    refine lineSevFiveComT hn c h (v := v) (a := q) (b := p) (t0 := t) (t1 := u) (r0 := s) dv ?_
      k.dq dp k.dt f.dt ds k.vt f.vt k.tq k.tp k.rq sp st (Ne.symm us)
    simp [k.vq,k.vp,k.vt.ne,f.vt.ne,k.qp,k.tq.ne',k.tp.ne',uq.symm,up.symm,ut.symm]
  subst e
  exact ⟨rfl,k.rq,sp⟩

theorem high_le (dv : G.degree v = 7) (ms : s ∈ ts G v) (no : lows G s = ∅) :
    cost G v s ≤ 2 := by
  rcases high_form hn c h dv ms no with e|⟨q,p,r,k⟩
  · rw [e]; norm_num
  · rcases k.kind with ⟨-,-,e⟩|⟨-,-,e⟩|⟨-,e⟩|⟨-,e⟩ <;> rw [e] <;> norm_num

theorem same_cost (dv : G.degree v = 7) (e : Ends G v s q p) (no : lows G s = ∅)
    (dq : G.degree q = 5) (dp : 6 ≤ G.degree p) :
    cost G v s ≤ 3/2 ∧ (G.degree p = 7 → cost G v s ≤ 5/4) := by
  rcases high_form hn c h dv e.mt no with e|⟨q',p',r,k⟩
  · rw [e]; norm_num
  · have dq' := k.dq
    obtain rfl : q' = q := (e.other k.tq k.vq).resolve_right (by rintro rfl; omega)
    obtain rfl : p' = p := (e.other k.tp k.vp).resolve_left k.qp.symm
    rcases k.kind with ⟨d,-⟩|⟨d,-⟩|⟨d,e⟩|⟨d,e⟩
    · omega
    · omega
    · rw [e]; norm_num; omega
    · rw [e]; norm_num

theorem twin_start (e : Ends G v t q p) (f : Ends G v s q p) (ne : t ≠ s) (cov : Covered G)
    (dv : G.degree v = 7) : [v,q,p,t,s].Nodup ∧ ∀ u ∈ [v,q,p,t,s], u ∉ live G v := by
  refine ⟨by simp [e.vx,e.vy,e.vt.ne,f.vt.ne,e.xy,e.tx.ne',e.ty.ne',f.tx.ne',f.ty.ne',ne],?_⟩
  intro u m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|m|m|m|m
  · exact self_off
  · exact (e.off hn c h cov dv (by tauto)).2
  · exact (e.off hn c h cov dv (by tauto)).2
  · exact (e.off hn c h cov dv (by tauto)).2
  · exact (f.off hn c h cov dv (by tauto)).2

theorem twin_live (e : Ends G v t q p) (f : Ends G v s q p) (ne : t ≠ s) (cov : Covered G)
    (dv : G.degree v = 7) (dq : G.degree q = 5) (dp : G.degree p = 5) :
    (live G v).card ≤ 1 := by
  by_contra! two
  have l3 := (two_count hn c h e f ne cov dv).1
  obtain ⟨nd,off⟩ := twin_start hn c h e f ne cov dv
  have no5 (u) (m : u ∈ live G v) (d : G.degree u = 5) : False := by
    obtain ⟨vu,k⟩ := mem_filter.mp m
    rw [mem_neighborFinset] at vu
    have b0 : inBlock G v u = 0 := by
      by_contra b
      have := block_four hn c h b
      omega
    obtain ⟨nt,d'⟩ := ask_kind hn c h cov (v := v) (u := u) (by simpa [act,b0] using k)
    obtain ⟨i,hi,j,hj,l,hl,ij,il,jl⟩ := two_lt_card.mp
      (show 2 < (asking G u).card by have := d'.resolve_left (by omega); omega)
    obtain ⟨di,ui,ni⟩ := ask_info hi
    obtain ⟨dj,uj,nj⟩ := ask_info hj
    obtain ⟨dl,ul,nl⟩ := ask_info hl
    exact lineSevTwinV hn c h dv (snoc nd fun i => off u i m) dq dp e.dt f.dt d di dj dl e.vt
      f.vt vu e.tx e.ty f.tx f.ty ui.symm uj.symm ul.symm ij il jl nt ni nj nl
  obtain ⟨F,B,C,hF,hm,nd,-,kB,kC,mC⟩ :=
    pick (v := v) hn c h cov (by omega) 0 2 (by omega) (by omega) nd off
  obtain rfl := List.length_eq_zero_iff.mp hF
  rcases C with _|⟨g,C⟩
  · obtain ⟨x,y,rfl⟩ := len2 (l := B) (by simpa using hm)
    have kx := kB x (by simp)
    have ky := kB y (by simp)
    exact lineSevTwin44 hn c h dv nd dq dp e.dt f.dt kx.2 ky.2 kx.1 ky.1 e.vt f.vt e.tx e.ty
      f.tx f.ty
  · exact no5 g (mC g (by simp)) (kC g (by simp)).2

theorem mid_two (k : Mid G v t q p r) (ms : s ∈ ts G v) (no : lows G s = ∅) (ne : t ≠ s)
    (cov : Covered G) (dv : G.degree v = 7) :
    cost G v t + cost G v s + ((live G v).card + (fulls G v).card : ℚ) * (1/2) ≤ 5 := by
  have fl := fulls_le (G := G) (v := v)
  have fin (m : ℕ) (R : ℚ) (l : (live G v).card + (fulls G v).card ≤ m)
      (e : cost G v t + cost G v s ≤ R) (b : R + m * (1/2) ≤ 5) :
      cost G v t + cost G v s + ((live G v).card + (fulls G v).card : ℚ) * (1/2) ≤ 5 := by
    have : ((live G v).card : ℚ) + (fulls G v).card ≤ m := by exact_mod_cast l
    linarith
  obtain ⟨z,w,e⟩ := t_ends ms
  by_cases both : G.Adj s q ∧ G.Adj s p
  · have f : Ends G v s q p := ⟨ms,e.vt,e.dt,both.1,both.2,k.vq,k.vp,k.qp⟩
    have l3 := (two_count hn c h k.ends f ne cov dv).1
    obtain ⟨nd,off⟩ := twin_start hn c h k.ends f ne cov dv
    rcases k.kind with ⟨d,-,e⟩|⟨d,only,-⟩|⟨d,e⟩|⟨d,e⟩
    · have := twin_live hn c h k.ends f ne cov dv k.dq d
      exact fin 2 4 (by omega) (by linarith [high_le hn c h dv ms no]) (by norm_num)
    · exact absurd (only s f.ty f.dt) ne.symm
    · refine fin 4 3 ?_ (by linarith [(same_cost hn c h dv f no k.dq d.ge).1]) (by norm_num)
      by_contra! many
      obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
        pick (v := v) hn c h cov (by omega) 2 1 (by omega) (by omega) nd off
      obtain ⟨g,i,rfl⟩ := len2 hF
      have kg := kF g (by simp)
      have ki := kF i (by simp)
      rcases (show B.length = 0 ∨ B.length = 1 by omega) with j|j
      · obtain rfl := List.length_eq_zero_iff.mp j
        obtain ⟨x,rfl⟩ := len1 (l := C) (by simpa using hm)
        have kx := kC x (by simp)
        exact lineSevTwinSix5 hn c h dv nd k.dq d k.dt f.dt kx.2 kg ki kx.1 k.vt f.vt k.tq k.tp
          f.tx f.ty
      · obtain ⟨x,rfl⟩ := len1 j
        obtain rfl := List.length_eq_zero_iff.mp
          (show C.length = 0 by simp only [List.length_cons,List.length_nil] at hm; omega)
        have kx := kB x (by simp)
        exact lineSevTwinSix4 hn c h dv nd k.dq d k.dt f.dt kx.2 kg ki kx.1 k.vt f.vt k.tq k.tp
          f.tx f.ty
    · refine fin 5 (5/2) ?_
        (by linarith [(same_cost hn c h dv f no k.dq (by omega)).2 d]) (by norm_num)
      by_contra! many
      obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
        pick (v := v) hn c h cov (by omega) 3 0 (by omega) (by omega) nd off
      obtain ⟨g,i,j,rfl⟩ := len3 hF
      obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
      obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
      exact lineSevTwinSev hn c h dv nd k.dq d k.dt f.dt (kF g (by simp)) (kF i (by simp))
        (kF j (by simp)) k.vt f.vt k.tq k.tp f.tx f.ty
  have ct : cost G v t ≤ 3/2 := by
    rcases k.kind with ⟨d,far,-⟩|⟨-,-,e⟩|⟨-,e⟩|⟨-,e⟩
    · exact absurd (k.forced hn c h dv d far ms ne.symm).2 both
    all_goals linarith
  have cs : cost G v s ≤ 3/2 := by
    rcases high_form hn c h dv ms no with e|⟨q',p',r',l⟩
    · rw [e]; norm_num
    rcases l.kind with ⟨d,far,-⟩|⟨-,-,e⟩|⟨-,e⟩|⟨-,e⟩
    · exfalso
      obtain ⟨-,tq,tp⟩ := l.forced hn c h dv d far k.ends.mt ne
      have := k.ends.other tq l.vq
      have := k.ends.other tp l.vp
      have := l.qp
      have := l.tq
      have := l.tp
      grind
    all_goals linarith
  have l2 : (live G v).card ≤ 2 := by
    by_cases zo : z = q ∨ z = p
    · by_cases wo : w = q ∨ w = p
      · exfalso
        have := e.tx
        have := e.ty
        have := e.xy
        grind
      · push Not at wo
        exact ((two_count hn c h k.ends e.swap ne cov dv).2 wo.1 wo.2).1
    · push Not at zo
      exact ((two_count hn c h k.ends e ne cov dv).2 zo.1 zo.2).1
  exact fin 4 3 (by omega) (by linarith) (by norm_num)

theorem high_high (mt : t ∈ ts G v) (ms : s ∈ ts G v) (nt : lows G t = ∅) (no : lows G s = ∅)
    (ne : t ≠ s) (cov : Covered G) (dv : G.degree v = 7) (eq : ts G v = {t,s}) :
    Enough G v := by
  have sum : (∑ t ∈ ts G v, cost G v t) = cost G v t + cost G v s := by rw [eq,sum_pair ne]
  rcases high_form hn c h dv mt nt with et|⟨q,p,r,k⟩
  · rcases high_form hn c h dv ms no with es|⟨q,p,r,k⟩
    · obtain ⟨x,y,e⟩ := t_ends mt
      obtain ⟨z,w,f⟩ := t_ends ms
      have := (two_count hn c h e f ne cov dv).1
      have := fulls_le (G := G) (v := v)
      exact .of (r := 2) (by rw [sum,et,es]; norm_num) (show _ ≤ 6 by omega) (by norm_num)
    · left
      rw [sum,add_comm (cost G v t)]
      exact mid_two hn c h k mt nt ne.symm cov dv
  · left
    rw [sum]
    exact mid_two hn c h k ms no ne cov dv

theorem three_low (k : LowT G v t a y) (ms : s ∈ ts G v) (mu : u ∈ ts G v) (ne : t ≠ s)
    (tu : t ≠ u) (su : s ≠ u) (cov : Covered G) (dv : G.degree v = 7)
    (eq : ts G v = {t,s,u}) : Enough G v := by
  have mt := k.ends.mt
  have sum : (∑ t ∈ ts G v, cost G v t) = cost G v t + (cost G v s + cost G v u) := by
    rw [eq,sum_insert (by simp [ne,tu]),sum_pair su]
  have fl := fulls_le (G := G) (v := v)
  have hy := k.hy
  have ns := low_low_t hn c h dv mt ms mu ne tu su k.nonempty
  have nu := low_low_t hn c h dv mt mu ms tu ne su.symm k.nonempty
  have as := no_low ns k.da
  have au := no_low nu k.da
  obtain ⟨z,w,e⟩ := t_ends ms
  obtain ⟨z',w',f⟩ := t_ends mu
  obtain ⟨sa,sy⟩ := e.apart hn c h k.ends
  obtain ⟨ua,uy⟩ := f.apart hn c h k.ends
  have y5 : G.degree y ≠ 5 := fun d => by
    refine lineSevFiveTT hn c h (v := v) (a := a) (b := y) (t0 := t) (t1 := s) (t2 := u) dv ?_
      k.da d k.dt e.dt f.dt k.vt e.vt f.vt k.ta k.ty
    simp [k.va,k.vy,k.vt.ne,e.vt.ne,f.vt.ne,k.ay,k.ta.ne',sa.symm,ua.symm,k.ty.ne',sy.symm,
      uy.symm,ne,tu,su]
  have tl : [t,s,u].Nodup := by simp [ne,tu,su]
  have mem (Z : List (Fin n)) (nz : Z.Nodup)
      (hz : ∀ z ∈ Z, v ≠ z ∧ (G.Adj t z ∨ G.Adj s z ∨ G.Adj u z)) :
      (live G v).card + Z.length ≤ 4 := by
    have := room hn c h cov dv tl nz (by
      intro p m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> assumption) (by
      intro p m
      obtain ⟨vp,i|i|i⟩ := hz p m
      · exact ⟨t,mt,i,vp⟩
      · exact ⟨s,ms,i,vp⟩
      · exact ⟨u,mu,i,vp⟩)
    simp only [List.length_cons,List.length_nil] at this
    omega
  have quarter {s} (ms : s ∈ ts G v) (ne : t ≠ s) (ns : lows G s = ∅) : cost G v s = 1 ∨
      (cost G v s = 5/4 ∧ ∃ q p, G.degree q = 5 ∧ G.degree p = 7 ∧ G.Adj s q ∧ G.Adj s p ∧
        v ≠ q ∧ v ≠ p ∧ q ≠ p) := by
    rcases high_form hn c h dv ms ns with e|⟨q,p,r,l⟩
    · exact .inl e
    · obtain ⟨-,d,e⟩ := mid_seven hn c h k l ne (no_low ns k.da) dv
      exact .inr ⟨e,q,p,l.dq,d,l.tq,l.tp,l.vq,l.vp,l.qp⟩
  have cs : cost G v s ≤ 5/4 := by
    rcases quarter ms ne ns with e|⟨e,-⟩ <;> rw [e]; norm_num
  have cu : cost G v u ≤ 5/4 := by
    rcases quarter mu tu nu with e|⟨e,-⟩ <;> rw [e]; norm_num
  have ct : cost G v t ≤ 5/2 := by
    rcases (show G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega) with d|d|d
    · rw [k.c6 d]; split <;> norm_num
    · rw [k.c7 d]; norm_num
    · linarith [k.c8 d]
  by_cases l0 : (live G v).card = 0
  · exact .of (r := 5) (by rw [sum]; linarith) (show _ ≤ 0 by omega) (by norm_num)
  have only {p} (vp : v ≠ p) (i : G.Adj s p ∨ G.Adj u p) {g} (vg : v ≠ g)
      (j : G.Adj s g ∨ G.Adj u g) (py : p ≠ y) (gy : g ≠ y) : p = g := by
    by_contra pg
    have pa : p ≠ a := by rintro rfl; tauto
    have ga : g ≠ a := by rintro rfl; tauto
    have := mem [a,y,p,g] (by simp [k.ay,pa.symm,ga.symm,py.symm,gy.symm,pg]) (by
      intro b m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact ⟨k.va,.inl k.ta⟩
      · exact ⟨k.vy,.inl k.ty⟩
      · exact ⟨vp,.inr i⟩
      · exact ⟨vg,.inr j⟩)
    simp only [List.length_cons,List.length_nil] at this
    omega
  obtain ⟨d,vd,dy,sd,sy',ud,uy'⟩ : ∃ d, v ≠ d ∧ d ≠ y ∧ G.Adj s d ∧ G.Adj s y ∧ G.Adj u d ∧
      G.Adj u y := by
    have P := fun {g} => only e.vx (.inl e.tx) (g := g)
    have Q := fun {g} => only e.vy (.inl e.ty) (g := g)
    have := e.tx; have := e.ty; have := f.tx; have := f.ty; have := e.xy; have := f.xy
    have := e.vx; have := e.vy; have := f.vx; have := f.vy
    by_cases zy : z = y
    · subst zy
      have wy : w ≠ z := by grind
      have A := Q f.vx (.inr f.tx) wy
      have B := Q f.vy (.inr f.ty) wy
      refine ⟨w,?_⟩
      grind
    · have A := P e.vy (.inl e.ty) zy
      have B := P f.vx (.inr f.tx) zy
      have C := P f.vy (.inr f.ty) zy
      refine ⟨z,?_⟩
      grind
  have da : a ≠ d := by rintro rfl; exact as sd
  have l1 := mem [a,y,d] (by simp [k.ay,da,dy.symm]) (by
    intro b m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨k.va,.inl k.ta⟩
    · exact ⟨k.vy,.inl k.ty⟩
    · exact ⟨vd,.inr (.inl sd)⟩)
  simp only [List.length_cons,List.length_nil] at l1
  have es : Ends G v s d y := ⟨ms,e.vt,e.dt,sd,sy',vd,k.vy,dy⟩
  have eu : Ends G v u d y := ⟨mu,f.vt,f.dt,ud,uy',vd,k.vy,dy⟩
  have unit {s} (e : Ends G v s d y) (ne : t ≠ s) (ns : lows G s = ∅)
      (k : G.degree y = 6 ∨ (G.degree y = 7 ∧ G.degree d ≠ 5)) : cost G v s = 1 := by
    rcases quarter e.mt ne ns with e|⟨-,q,p,dq,dp,sq,sp,vq,vp,-⟩
    · exact e
    · exfalso
      have := e.other sq vq
      have := e.other sp vp
      grind
  have start : [v,a,y,d,t,s,u].Nodup ∧ ∀ b ∈ [v,a,y,d,t,s,u], b ∉ live G v := by
    constructor
    · obtain ⟨td,-⟩ := k.ends.apart hn c h es
      simp [k.va,k.vy,vd,k.vt.ne,e.vt.ne,f.vt.ne,k.ay,da,k.ta.ne',sa.symm,ua.symm,dy.symm,
        k.ty.ne',sy.symm,uy.symm,td.symm,sd.ne',ud.ne',ne,tu,su]
    · intro b m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|m|m|m|m|m|m
      · exact self_off
      · exact (k.ends.off hn c h cov dv (by tauto)).2
      · exact (k.ends.off hn c h cov dv (by tauto)).2
      · exact (es.off hn c h cov dv (by tauto)).2
      · exact (k.ends.off hn c h cov dv (by tauto)).2
      · exact (es.off hn c h cov dv (by tauto)).2
      · exact (eu.off hn c h cov dv (by tauto)).2
  have name (pos : (fulls G v).card ≠ 0) : ∃ g, [v,a,y,d,t,s,u,g].Nodup ∧ Fu G v g := by
    obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ :=
      pick (v := v) hn c h cov (by omega) 1 0 (by omega) (by omega) start.1 start.2
    obtain ⟨g,rfl⟩ := len1 hF
    obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
    obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
    exact ⟨g,nd,kF g (by simp)⟩
  rcases (show G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by omega) with d6|d7|d8
  · have none : (fulls G v).card = 0 := by
      by_contra pos
      obtain ⟨g,nd,kg⟩ := name pos
      exact lineSevSixTT hn c h dv nd k.da d6 k.dt e.dt f.dt kg k.vt e.vt f.vt k.ta k.ty sd sy'
        ud uy'
    exact .of (r := 9/2) (by rw [sum,unit es ne ns (.inl d6),unit eu tu nu (.inl d6)]; linarith)
      (show _ ≤ 1 by omega) (by norm_num)
  · by_cases d5 : G.degree d = 5
    · have none : (fulls G v).card = 0 := by
        by_contra pos
        obtain ⟨g,nd,kg⟩ := name pos
        exact lineSevSevTT hn c h dv nd k.da d7 d5 k.dt e.dt f.dt kg k.vt e.vt f.vt k.ta k.ty sd
          sy' ud uy'
      exact .of (r := 9/2) (by rw [sum,k.c7 d7]; linarith) (show _ ≤ 1 by omega) (by norm_num)
    · exact .of (r := 4)
        (by rw [sum,k.c7 d7,unit es ne ns (.inr ⟨d7,d5⟩),unit eu tu nu (.inr ⟨d7,d5⟩)]; norm_num)
        (show _ ≤ 2 by omega) (by norm_num)
  · exact .of (r := 4) (by rw [sum]; linarith [k.c8 d8]) (show _ ≤ 2 by omega) (by norm_num)

theorem Mid.spare (k : Mid G v t q p r) (ms : s ∈ ts G v) (mu : u ∈ ts G v) (ne : t ≠ s)
    (tu : t ≠ u) (su : s ≠ u) :
    ∃ w ∈ ts G v, ∃ z, G.Adj w z ∧ v ≠ z ∧ z ≠ q ∧ z ≠ p := by
  have one {w} (mw : w ∈ ts G v) (no : ¬ G.Adj w q) :
      ∃ w ∈ ts G v, ∃ z, G.Adj w z ∧ v ≠ z ∧ z ≠ q ∧ z ≠ p := by
    obtain ⟨z,z',e⟩ := t_ends mw
    have zq : z ≠ q := by rintro rfl; exact no e.tx
    have zq' : z' ≠ q := by rintro rfl; exact no e.ty
    by_cases zp : z = p
    · exact ⟨w,mw,z',e.ty,e.vy,zq',by rw [← zp]; exact e.xy.symm⟩
    · exact ⟨w,mw,z,e.tx,e.vx,zq,zp⟩
  by_cases sq : G.Adj s q
  · by_cases uq : G.Adj u q
    · exfalso
      have le : (ts G q).card ≤ 2 := five_t_count hn c h k.dq
      have sub : ({t,s,u} : Finset (Fin n)) ⊆ ts G q := by
        intro w m
        simp only [mem_insert,mem_singleton] at m
        rcases m with rfl|rfl|rfl
        · exact in_ts k.tq.symm k.dt
        · exact in_ts sq.symm (mem_filter.mp ms).2
        · exact in_ts uq.symm (mem_filter.mp mu).2
      have := card_le_card sub
      rw [card_eq_three.mpr ⟨t,s,u,ne,tu,su,rfl⟩] at this
      omega
    · exact one mu uq
  · exact one ms sq

theorem Mid.at_v (k : Mid G v t q p r) (dv : G.degree v = 7) (ms : s ∈ ts G v)
    (mu : u ∈ ts G v) (ne : t ≠ s) (tu : t ≠ u) (su : s ≠ u) (small : G.degree p ≤ 6) :
    r = s ∨ r = u := by
  by_contra! no
  obtain ⟨x,y,e⟩ := t_ends ms
  obtain ⟨z,w,f⟩ := t_ends mu
  obtain ⟨sq,sp⟩ := e.apart hn c h k.ends
  obtain ⟨uq,up⟩ := f.apart hn c h k.ends
  have nd : [v,q,p,t,s,u].Nodup := by
    simp [k.vq,k.vp,k.vt.ne,e.vt.ne,f.vt.ne,k.qp,k.tq.ne',sq.symm,uq.symm,k.tp.ne',sp.symm,
      up.symm,ne,tu,su]
  have five (d : G.degree p = 5) : False :=
    lineSevFiveFiveTT hn c h dv nd k.dq d k.dt e.dt f.dt k.dr k.vt e.vt f.vt k.tq k.tp k.rq k.rt
      no.1 no.2
  rcases k.kind with ⟨d,-⟩|⟨d,-⟩|⟨d,-⟩|⟨d,-⟩
  · exact five d
  · exact five d
  · exact lineSevFiveSixTT hn c h dv nd k.dq d k.dt e.dt f.dt k.dr k.vt e.vt f.vt k.tq k.tp k.rq
      k.rt no.1 no.2
  · omega

theorem mid_six (k : Mid G v t q p r) (mu : u ∈ ts G v) (mr : r ∈ ts G v)
    (tu : t ≠ u) (ru : r ≠ u) (nu : lows G u = ∅) (small : G.degree p ≤ 6) (cov : Covered G)
    (dv : G.degree v = 7) (pos : (live G v).card ≠ 0) : cost G v u = 1 := by
  rcases high_form hn c h dv mu nu with e|⟨q',p',r',l⟩
  · exact e
  exfalso
  have mt := k.ends.mt
  have uq : ¬ G.Adj u q := by
    intro uq
    have le : (ts G q).card ≤ 2 := five_t_count hn c h k.dq
    have sub : ({t,r,u} : Finset (Fin n)) ⊆ ts G q := by
      intro w m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact in_ts k.tq.symm k.dt
      · exact in_ts k.rq.symm k.dr
      · exact in_ts uq.symm l.dt
    have := card_le_card sub
    rw [card_eq_three.mpr ⟨t,r,u,k.rt.symm,tu,ru,rfl⟩] at this
    omega
  have qq : q' ≠ q := by rintro rfl; exact uq l.tq
  have pq : p' ≠ q := by rintro rfl; exact uq l.tp
  have near : q' = p ∨ p' = p := by
    by_contra! no
    have := room hn c h cov dv (T := [t,r,u]) (Z := [q,p,q',p'])
      (by simp [k.rt.symm,tu,ru])
      (by simp [k.qp,qq.symm,pq.symm,no.1.symm,no.2.symm,l.qp]) (by
      intro p m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> assumption) (by
      intro b m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact ⟨t,mt,k.tq,k.vq⟩
      · exact ⟨t,mt,k.tp,k.vp⟩
      · exact ⟨u,mu,l.tq,l.vq⟩
      · exact ⟨u,mu,l.tp,l.vp⟩)
    simp only [List.length_cons,List.length_nil] at this
    omega
  have up : G.Adj u p := by
    rcases near with rfl|rfl
    · exact l.tq
    · exact l.tp
  have d6 : G.degree p = 6 := by
    rcases k.kind with ⟨d,far,-⟩|⟨-,only,-⟩|⟨d,-⟩|⟨d,-⟩
    · exact absurd (k.forced hn c h dv d far mu tu.symm).1 ru.symm
    · exact absurd (only u up l.dt) tu.symm
    · exact d
    · omega
  have dq := l.dq
  obtain rfl : p' = p := near.resolve_left (by rintro rfl; omega)
  rcases l.at_v hn c h dv mt mr tu.symm ru.symm k.rt.symm small with e|e
  · have := k.ends.other (by rw [← e]; exact l.rq) l.vq
    have := l.qp
    grind
  · obtain ⟨x,y,f⟩ := t_ends mr
    have rq' : G.Adj r q' := by rw [← e]; exact l.rq
    refine lineSevFiveFive hn c h (v := v) (a := q) (b := q') (t0 := r) (r0 := t) (r1 := u) dv ?_
      k.dq l.dq k.dr k.dt l.dt f.vt k.rq rq' k.tq l.tq k.rt.symm tu ru.symm
    simp [k.vq,l.vq,f.vt.ne,qq.symm,k.rq.ne',rq'.ne']

theorem three_high (mt : t ∈ ts G v) (ms : s ∈ ts G v) (mu : u ∈ ts G v)
    (no : ∀ t ∈ ts G v, lows G t = ∅) (ne : t ≠ s) (tu : t ≠ u) (su : s ≠ u)
    (cov : Covered G) (dv : G.degree v = 7) (eq : ts G v = {t,s,u}) : Enough G v := by
  have sum : (∑ t ∈ ts G v, cost G v t) = cost G v t + (cost G v s + cost G v u) := by
    rw [eq,sum_insert (by simp [ne,tu]),sum_pair su]
  have fl := fulls_le (G := G) (v := v)
  have tl : [t,s,u].Nodup := by simp [ne,tu,su]
  have all : ∀ b ∈ [t,s,u], b ∈ ts G v := by
    intro p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> assumption
  have l2 : (live G v).card ≤ 2 := by
    obtain ⟨x,y,e⟩ := t_ends mt
    have := room hn c h cov dv (Z := [x,y]) tl (by simp [e.xy]) all (by
      intro b m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ⟨t,mt,e.tx,e.vx⟩
      · exact ⟨t,mt,e.ty,e.vy⟩)
    simp only [List.length_cons,List.length_nil] at this
    omega
  have key {t s u} (mt : t ∈ ts G v) (ms : s ∈ ts G v) (mu : u ∈ ts G v) (ne : t ≠ s)
      (tu : t ≠ u) (su : s ≠ u) : cost G v t = 1 ∨ ((live G v).card ≤ 1 ∧ cost G v t ≤ 3/2 ∧
        (cost G v t ≤ 5/4 ∨ (live G v).card = 0 ∨ cost G v s = 1 ∨ cost G v u = 1)) := by
    rcases high_form hn c h dv mt (no t mt) with e|⟨q,p,r,k⟩
    · exact .inl e
    right
    refine ⟨?_,?_,?_⟩
    · obtain ⟨w,mw,z,wz,vz,zq,zp⟩ := k.spare hn c h ms mu ne tu su
      have := room hn c h cov dv (T := [t,s,u]) (Z := [q,p,z]) (by simp [ne,tu,su])
        (by simp [k.qp,zq.symm,zp.symm]) (by
        intro p m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl <;> assumption) (by
        intro b m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact ⟨t,mt,k.tq,k.vq⟩
        · exact ⟨t,mt,k.tp,k.vp⟩
        · exact ⟨w,mw,wz,vz⟩)
      simp only [List.length_cons,List.length_nil] at this
      omega
    · rcases k.kind with ⟨d,far,-⟩|⟨-,-,e⟩|⟨-,e⟩|⟨-,e⟩
      · exact absurd ((k.forced hn c h dv d far ms ne.symm).1.trans
          (k.forced hn c h dv d far mu tu.symm).1.symm) su
      all_goals linarith
    · by_cases small : G.degree p ≤ 6
      · by_cases l0 : (live G v).card = 0
        · exact .inr (.inl l0)
        rcases k.at_v hn c h dv ms mu ne tu su small with rfl|rfl
        · exact .inr (.inr (.inr (mid_six hn c h k mu ms tu su (no u mu) small cov dv l0)))
        · exact .inr (.inr (.inl (mid_six hn c h k ms mu ne su.symm (no s ms) small cov dv l0)))
      · left
        rcases k.kind with ⟨d,-⟩|⟨d,-⟩|⟨d,-⟩|⟨-,e⟩
        · omega
        · omega
        · omega
        · rw [e]
  have A := key mt ms mu ne tu su
  have B := key ms mt mu ne.symm su tu
  have C := key mu mt ms tu.symm su.symm ne
  have bound {t : Fin n} {P Q : Prop} (k : cost G v t = 1 ∨ (P ∧ cost G v t ≤ 3/2 ∧ Q)) :
      cost G v t ≤ 3/2 := by
    rcases k with e|e
    · rw [e]; norm_num
    · exact e.2.1
  have a := bound A
  have b := bound B
  have d := bound C
  by_cases l0 : (live G v).card = 0
  · exact .of (r := 9/2) (by rw [sum]; linarith) (show _ ≤ 0 by omega) (by norm_num)
  by_cases l1 : (live G v).card ≤ 1
  · refine .of (r := 4) ?_ (show _ ≤ 2 by omega) (by norm_num)
    rw [sum]
    rcases A with A|⟨-,-,A|A|A|A⟩
    · linarith
    · rcases B with B|⟨-,-,B|B|B|B⟩
      · linarith
      · rcases C with C|⟨-,-,C|C|C|C⟩
        · linarith
        · linarith
        · exact absurd C l0
        · linarith
        · linarith
      · exact absurd B l0
      · linarith
      · linarith
    · exact absurd A l0
    · linarith
    · linarith
  · refine .of (r := 3) ?_ (show _ ≤ 4 by omega) (by norm_num)
    rw [sum,A.resolve_right (fun k => l1 k.1),B.resolve_right (fun k => l1 k.1),
      C.resolve_right (fun k => l1 k.1)]
    norm_num

theorem four_ts (cov : Covered G) (dv : G.degree v = 7) (ct : (ts G v).card = 4) :
    Enough G v := by
  have fl := fulls_le (G := G) (v := v)
  have key (t) (mt : t ∈ ts G v) : cost G v t = 1 ∨
      (cost G v t ≤ 5/4 ∧ (live G v).card = 0) := by
    obtain ⟨s,u,w,su,sw,uw,eq⟩ := card_eq_three.mp (show ((ts G v).erase t).card = 3 by
      rw [card_erase_of_mem mt,ct])
    have ms : s ∈ (ts G v).erase t := by simp [eq]
    have mu : u ∈ (ts G v).erase t := by simp [eq]
    have mw : w ∈ (ts G v).erase t := by simp [eq]
    rw [mem_erase] at ms mu mw
    have no : lows G t = ∅ := by
      by_contra k
      obtain ⟨a,y,k⟩ := low_form hn c h dv mt (ne_empty_iff_nonempty.mp k)
      obtain ⟨_,_,e⟩ := t_ends ms.2
      obtain ⟨_,_,f⟩ := t_ends mu.2
      obtain ⟨_,_,g⟩ := t_ends mw.2
      have sa := (e.apart hn c h k.ends).1.symm
      have ua := (f.apart hn c h k.ends).1.symm
      have wa := (g.apart hn c h k.ends).1.symm
      refine lineSevLowTTT hn c h (v := v) (a := a) (t0 := t) (t1 := s) (t2 := u) (t3 := w) dv ?_
        k.da k.dt e.dt f.dt g.dt k.vt e.vt f.vt g.vt k.ta
      simp [k.va,k.vt.ne,e.vt.ne,f.vt.ne,g.vt.ne,k.ta.ne',ms.1.symm,mu.1.symm,mw.1.symm,su,sw,uw,
        sa,ua,wa]
    rcases high_form hn c h dv mt no with e|⟨q,p,r,k⟩
    · exact .inl e
    right
    constructor
    · by_cases small : G.degree p ≤ 6
      · exfalso
        have A := k.at_v hn c h dv ms.2 mu.2 ms.1.symm mu.1.symm su small
        have B := k.at_v hn c h dv ms.2 mw.2 ms.1.symm mw.1.symm sw small
        have C := k.at_v hn c h dv mu.2 mw.2 mu.1.symm mw.1.symm uw small
        grind
      · rcases k.kind with ⟨d,-⟩|⟨d,-⟩|⟨d,-⟩|⟨-,e⟩
        · omega
        · omega
        · omega
        · rw [e]
    · obtain ⟨b,mb,z,bz,vz,zq,zp⟩ := k.spare hn c h ms.2 mu.2 ms.1.symm mu.1.symm su
      have := room hn c h cov dv (T := [t,s,u,w]) (Z := [q,p,z])
        (by simp [ms.1.symm,mu.1.symm,mw.1.symm,su,sw,uw])
        (by simp [k.qp,zq.symm,zp.symm]) (by
        intro p m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl|rfl
        · exact mt
        · exact ms.2
        · exact mu.2
        · exact mw.2) (by
        intro b' m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact ⟨t,mt,k.tq,k.vq⟩
        · exact ⟨t,mt,k.tp,k.vp⟩
        · exact ⟨b,mb,bz,vz⟩)
      simp only [List.length_cons,List.length_nil] at this
      omega
  by_cases l0 : (live G v).card = 0
  · have le := sum_le_card_nsmul (ts G v) (cost G v) (5/4) fun t mt => by
      rcases key t mt with e|e
      · rw [e]; norm_num
      · exact e.1
    rw [ct] at le
    exact .of (r := 5) (le.trans (by norm_num)) (show _ ≤ 0 by omega) (by norm_num)
  · have one : (∑ t ∈ ts G v, cost G v t) = 4 := by
      rw [sum_congr rfl fun t mt => (key t mt).resolve_right fun k => l0 k.2,sum_const,ct]
      norm_num
    obtain ⟨t,mt⟩ := card_pos.mp (show 0 < (ts G v).card by omega)
    obtain ⟨x,y,e⟩ := t_ends mt
    have := room hn c h cov dv (T := (ts G v).toList) (Z := [x,y]) (nodup_toList _)
      (by simp [e.xy]) (by simp) (by
      intro b m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact ⟨t,mt,e.tx,e.vx⟩
      · exact ⟨t,mt,e.ty,e.vy⟩)
    simp only [length_toList,ct,List.length_cons,List.length_nil] at this
    exact .of one.le (show _ ≤ 2 by omega) (by norm_num)

theorem ts_four (dv : G.degree v = 7) : (ts G v).card ≤ 4 := by
  by_contra! many
  obtain ⟨S,sub,ct⟩ := exists_subset_card_eq (show 5 ≤ (ts G v).card from many)
  obtain ⟨a,b,d,e,f,eq⟩ := len5 (l := S.toList) (by simpa using ct)
  have nd : [v,a,b,d,e,f].Nodup := by
    rw [List.nodup_cons,← eq]
    refine ⟨fun m => ?_,nodup_toList _⟩
    have := (mem_filter.mp (sub (mem_toList.mp m))).1
    exact G.irrefl ((mem_neighborFinset ..).mp this)
  have all (x) (m : x ∈ [a,b,d,e,f]) : G.Adj v x ∧ G.degree x = 3 := by
    rw [← eq,mem_toList] at m
    obtain ⟨e,d⟩ := mem_filter.mp (sub m)
    exact ⟨(mem_neighborFinset ..).mp e,d⟩
  exact lineSevFiveT hn c h dv nd (all a (by simp)).2 (all b (by simp)).2 (all d (by simp)).2
    (all e (by simp)).2 (all f (by simp)).2 (all a (by simp)).1 (all b (by simp)).1
    (all d (by simp)).1 (all e (by simp)).1 (all f (by simp)).1

theorem enough (cov : Covered G) (dv : G.degree v = 7) (ne : (ts G v).Nonempty) :
    Enough G v := by
  have le := ts_four hn c h dv
  have pos := ne.card_pos
  rcases (show (ts G v).card = 1 ∨ (ts G v).card = 2 ∨ (ts G v).card = 3 ∨ (ts G v).card = 4 by
    omega) with k|k|k|k
  · obtain ⟨t,eq⟩ := card_eq_one.mp k
    exact one_t hn c h cov dv eq
  · obtain ⟨t,s,ne,eq⟩ := card_eq_two.mp k
    have mt : t ∈ ts G v := by simp [eq]
    have ms : s ∈ ts G v := by simp [eq]
    by_cases lt : lows G t = ∅
    · by_cases ls : lows G s = ∅
      · exact high_high hn c h mt ms lt ls ne cov dv eq
      · obtain ⟨a,y,k⟩ := low_form hn c h dv ms (ne_empty_iff_nonempty.mp ls)
        exact low_high hn c h k mt lt ne.symm cov dv (eq.trans (pair_comm t s))
    · obtain ⟨a,y,k⟩ := low_form hn c h dv mt (ne_empty_iff_nonempty.mp lt)
      by_cases ls : lows G s = ∅
      · exact low_high hn c h k ms ls ne cov dv eq
      · obtain ⟨b,z,l⟩ := low_form hn c h dv ms (ne_empty_iff_nonempty.mp ls)
        exact low_low_two hn c h k l ne cov dv eq
  · obtain ⟨t,s,u,ts',tu,su,eq⟩ := card_eq_three.mp k
    have mt : t ∈ ts G v := by simp [eq]
    have ms : s ∈ ts G v := by simp [eq]
    have mu : u ∈ ts G v := by simp [eq]
    by_cases no : ∀ t ∈ ts G v, lows G t = ∅
    · exact three_high hn c h mt ms mu no ts' tu su cov dv eq
    push Not at no
    obtain ⟨w,mw,lw⟩ := no
    obtain ⟨a,y,k⟩ := low_form hn c h dv mw lw
    have mw' := mw
    rw [eq] at mw'
    simp only [mem_insert,mem_singleton] at mw'
    rcases mw' with rfl|rfl|rfl
    · exact three_low hn c h k ms mu ts' tu su cov dv eq
    · exact three_low hn c h k mt mu ts'.symm su tu cov dv (by rw [eq]; ext; simp; tauto)
    · exact three_low hn c h k mt ms tu.symm su.symm ts' cov dv (by rw [eq]; ext; simp; tauto)
  · exact four_ts hn c h cov dv k

end graph
end NineQuarters.Rule.Seven
