import problems.nine_quarters.Costs
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Seven
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z w t s r u q p a b : Fin n}

theorem len1 {l : List (Fin n)} (k : l.length = 1) : ∃ a, l = [a] := List.length_eq_one_iff.mp k
theorem len2 {l : List (Fin n)} (k : l.length = 2) : ∃ a b, l = [a,b] := List.length_eq_two.mp k
theorem len3 {l : List (Fin n)} (k : l.length = 3) : ∃ a b d, l = [a,b,d] :=
  List.length_eq_three.mp k
theorem len4 {l : List (Fin n)} (k : l.length = 4) : ∃ a b d e, l = [a,b,d,e] := by
  match l,k with
  | [a,b,d,e],_ => exact ⟨a,b,d,e,rfl⟩
theorem len5 {l : List (Fin n)} (k : l.length = 5) : ∃ a b d e f, l = [a,b,d,e,f] := by
  match l,k with
  | [a,b,d,e,f],_ => exact ⟨a,b,d,e,f,rfl⟩

macro "lists" F:ident B:ident C:ident : tactic => `(tactic| first
  | assumption
  | (symm; assumption)
  | (refine $F _ ?_; simp; done)
  | (refine ($B _ ?_).1; simp; done)
  | (refine ($B _ ?_).2; simp; done)
  | (refine ($C _ ?_).1; simp; done)
  | (refine ($C _ ?_).2; simp; done))

structure Ends (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v t x y : Fin n) : Prop where
  mt : t ∈ ts G v
  vt : G.Adj v t
  dt : G.degree t = 3
  tx : G.Adj t x
  ty : G.Adj t y
  vx : v ≠ x
  vy : v ≠ y
  xy : x ≠ y

theorem Ends.swap (e : Ends G v t x y) : Ends G v t y x :=
  ⟨e.mt,e.vt,e.dt,e.ty,e.tx,e.vy,e.vx,e.xy.symm⟩

theorem Ends.other (e : Ends G v t x y) (tu : G.Adj t u) (vu : v ≠ u) : u = x ∨ u = y :=
  row_other (all_three e.dt.le e.vt.symm e.tx e.ty e.vx e.vy e.xy) tu vu.symm

theorem LowT.ends (k : LowT G v t a y) : Ends G v t a y :=
  ⟨in_ts k.vt k.dt,k.vt,k.dt,k.ta,k.ty,k.va,k.vy,k.ay⟩

theorem Mid.ends (k : Mid G v t q p r) : Ends G v t q p :=
  ⟨in_ts k.vt k.dt,k.vt,k.dt,k.tq,k.tp,k.vq,k.vp,k.qp⟩

theorem t_ends (m : t ∈ ts G v) : ∃ x y, Ends G v t x y := by
  obtain ⟨vt,dt⟩ := mem_filter.mp m
  rw [mem_neighborFinset] at vt
  obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt vt.symm
  have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  exact ⟨x,y,m,vt,dt,tx,ty,vx,vy,xy⟩

section graph
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem Ends.off (e : Ends G v t x y) (cov : Covered G) (dv : G.degree v = 7)
    (k : u = t ∨ u = x ∨ u = y) : G.Adj v u ∧ u ∉ live G v := by
  refine near_t hn c h cov (by omega) e.mt ?_
  rcases k with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ⟨e.tx,e.vx⟩
  · exact .inr ⟨e.ty,e.vy⟩

theorem one_few (e : Ends G v t x y) (cov : Covered G) (dv : G.degree v = 7) :
    (live G v).card ≤ 4 ∧ (fulls G v).card ≤ (live G v).card := by
  refine ⟨?_,card_le_card fun _ => full_live⟩
  have := count (L := [t,x,y]) dv (by simp [e.tx.ne,e.ty.ne,e.xy]) (by
    intro p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    exact e.off hn c h cov dv m)
  simp only [List.length_cons,List.length_nil] at this
  omega

theorem Ends.start (e : Ends G v t x y) (cov : Covered G) (dv : G.degree v = 7) :
    [v,x,y,t].Nodup ∧ ∀ p ∈ [v,x,y,t], p ∉ live G v := by
  refine ⟨by simp [e.vx,e.vy,e.vt.ne,e.xy,e.tx.ne',e.ty.ne'],?_⟩
  intro p m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|m
  · exact self_off
  · exact (e.off hn c h cov dv (by tauto)).2

theorem five_one (k : LowT G v t a y) (d : G.degree y = 5) (cov : Covered G)
    (dv : G.degree v = 7) : (live G v).card + (fulls G v).card ≤ 4 := by
  obtain ⟨l4,fl⟩ := one_few hn c h k.ends cov dv
  obtain ⟨nd,off⟩ := k.ends.start hn c h cov dv
  have sep := fun {u} => k.ends.other (u := u)
  obtain ⟨vt,dt,ta,ty,da,-,-,-,-,-,-,-,-⟩ := k
  by_contra! many
  by_cases all : (live G v).card = 4
  · obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
      pick (v := v) hn c h cov (by omega) 1 3 (by omega) (by omega) nd off
    obtain ⟨f,rfl⟩ := len1 hF
    rcases (show B.length = 0 ∨ B.length = 1 ∨ B.length = 2 ∨ B.length = 3 by omega) with i|i|i|i
    · obtain rfl := List.length_eq_zero_iff.mp i
      obtain ⟨x,y,z,rfl⟩ := len3 (l := C) (by simpa using hm)
      apply lineSevFive3 hn c h dv nd <;> lists kF kB kC
    · obtain ⟨x,rfl⟩ := len1 i
      obtain ⟨y,z,rfl⟩ := len2 (l := C) (by simp only [List.length_cons,List.length_nil] at hm; omega)
      apply lineSevFive2 hn c h dv nd <;> lists kF kB kC
    · obtain ⟨x,y,rfl⟩ := len2 i
      obtain ⟨z,rfl⟩ := len1 (l := C) (by simp only [List.length_cons,List.length_nil] at hm; omega)
      apply lineSevFive1 hn c h dv nd <;> lists kF kB kC
    · obtain ⟨x,y,z,rfl⟩ := len3 i
      obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simp only [List.length_cons,List.length_nil] at hm; omega)
      apply lineSevFive0 hn c h dv nd <;> lists kF kB kC
  · obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
      pick (v := v) hn c h cov (by omega) 2 1 (by omega) (by omega) nd off
    obtain ⟨f,g,rfl⟩ := len2 hF
    have va := tri hn h dt vt.symm ta (by rintro rfl; omega)
    have vy := tri hn h dt vt.symm ty (by rintro rfl; omega)
    rcases (show B.length = 0 ∨ B.length = 1 by omega) with i|i
    · obtain rfl := List.length_eq_zero_iff.mp i
      obtain ⟨z,rfl⟩ := len1 (l := C) (by simpa using hm)
      obtain ⟨x,vx,nd⟩ := rest (G := G) (L := [a,y,t,f,g,z]) (by simp [dv]) nd
      rcases kinds kF vx with no|dx|⟨dx,s,xs,ds⟩|⟨dx,s,xs,ds,-⟩
      · apply lineSevFiveX5n hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)
      · apply lineSevFiveX5l hn c h dv nd <;> lists kF kB kC
      · have st : s ≠ t := by rintro rfl; rcases sep xs.symm vx.ne with rfl|rfl <;> simp at nd
        apply lineSevFiveX5f hn c h dv nd (s8 := s) <;> lists kF kB kC
      · have st : s ≠ t := by rintro rfl; rcases sep xs.symm vx.ne with rfl|rfl <;> simp at nd
        apply lineSevFiveX5s hn c h dv nd (s8 := s) <;> lists kF kB kC
    · obtain ⟨z,rfl⟩ := len1 i
      obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simp only [List.length_cons,List.length_nil] at hm; omega)
      obtain ⟨x,vx,nd⟩ := rest (G := G) (L := [a,y,t,f,g,z]) (by simp [dv]) nd
      rcases kinds kF vx with no|dx|⟨dx,s,xs,ds⟩|⟨dx,s,xs,ds,-⟩
      · apply lineSevFiveX4n hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)
      · apply lineSevFiveX4l hn c h dv nd <;> lists kF kB kC
      · have st : s ≠ t := by rintro rfl; rcases sep xs.symm vx.ne with rfl|rfl <;> simp at nd
        apply lineSevFiveX4f hn c h dv nd (s8 := s) <;> lists kF kB kC
      · have st : s ≠ t := by rintro rfl; rcases sep xs.symm vx.ne with rfl|rfl <;> simp at nd
        apply lineSevFiveX4s hn c h dv nd (s8 := s) <;> lists kF kB kC

omit hn c h in
theorem spent_far (k : LowT G v t a y) (dv : G.degree v = 7) (d : G.degree y = 6)
    (sp : SpentSix G y) : ∃ r, r ≠ t ∧ G.degree r = 3 ∧ G.Adj r y := by
  obtain ⟨s,ys,ds,⟨u,su,yu,du⟩|⟨l,m,sl,sm,dl,dm⟩⟩ := sp
  · by_cases e : s = t
    · exact ⟨u,by rw [← e]; exact su.symm,du,yu.symm⟩
    · exact ⟨s,e,ds,ys.symm⟩
  · refine ⟨s,?_,ds,ys.symm⟩
    rintro rfl
    have da := k.da
    rcases k.ends.other sm (by rintro rfl; omega) with rfl|rfl <;> omega

theorem six_one (k : LowT G v t a y) (d : G.degree y = 6) (cov : Covered G)
    (dv : G.degree v = 7) : (live G v).card + (fulls G v).card ≤ 5 := by
  obtain ⟨l4,fl⟩ := one_few hn c h k.ends cov dv
  obtain ⟨nd,off⟩ := k.ends.start hn c h cov dv
  have far := spent_far k dv d
  have sep := fun {u} => k.ends.other (u := u)
  obtain ⟨vt,dt,ta,ty,da,-,-,-,-,-,-,-,-⟩ := k
  have va := tri hn h dt vt.symm ta (by rintro rfl; omega)
  have vy := tri hn h dt vt.symm ty (by rintro rfl; omega)
  by_contra! many
  by_cases all : (live G v).card = 4
  · obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
      pick (v := v) hn c h cov (by omega) 2 2 (by omega) (by omega) nd off
    obtain ⟨f,g,rfl⟩ := len2 hF
    have ky : (∀ f' ∈ [f,g], ¬ G.Adj f' y) ∨ ∃ r, r ≠ t ∧ G.degree r = 3 ∧ G.Adj r y := by
      rcases kinds kF vy with no|e|⟨e,-⟩|⟨-,sp⟩
      · exact .inl no
      · omega
      · omega
      · exact .inr (far sp)
    rcases (show B.length = 0 ∨ B.length = 1 ∨ B.length = 2 by omega) with i|i|i
    · obtain rfl := List.length_eq_zero_iff.mp i
      obtain ⟨z,w,rfl⟩ := len2 (l := C) (by simpa using hm)
      rcases ky with no|⟨r,rt,dr,ry⟩
      · apply lineSevSix2n hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)
      · apply lineSevSix2p hn c h dv nd (r0 := r) <;> lists kF kB kC
    · obtain ⟨z,rfl⟩ := len1 i
      obtain ⟨w,rfl⟩ := len1 (l := C) (by simp only [List.length_cons,List.length_nil] at hm; omega)
      rcases ky with no|⟨r,rt,dr,ry⟩
      · apply lineSevSix1n hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)
      · apply lineSevSix1p hn c h dv nd (r0 := r) <;> lists kF kB kC
    · obtain ⟨z,w,rfl⟩ := len2 i
      obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simp only [List.length_cons,List.length_nil] at hm; omega)
      rcases ky with no|⟨r,rt,dr,ry⟩
      · apply lineSevSix0n hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)
      · apply lineSevSix0p hn c h dv nd (r0 := r) <;> lists kF kB kC
  · obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
      pick (v := v) hn c h cov (by omega) 3 0 (by omega) (by omega) nd off
    obtain ⟨f,g,i,rfl⟩ := len3 hF
    obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
    obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
    obtain ⟨x,vx,nd⟩ := rest (G := G) (L := [a,y,t,f,g,i]) (by simp [dv]) nd
    rcases kinds kF vx with no|dx|⟨dx,s,xs,ds⟩|⟨dx,s,xs,ds,-⟩
    · apply lineSevSixXn hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)
    · apply lineSevSixXl hn c h dv nd <;> lists kF kB kC
    · have st : s ≠ t := by rintro rfl; rcases sep xs.symm vx.ne with rfl|rfl <;> simp at nd
      apply lineSevSixXf hn c h dv nd (s8 := s) <;> lists kF kB kC
    · have st : s ≠ t := by rintro rfl; rcases sep xs.symm vx.ne with rfl|rfl <;> simp at nd
      apply lineSevSixXs hn c h dv nd (s8 := s) <;> lists kF kB kC

theorem high_one (k : LowT G v t a y) (d : 7 ≤ G.degree y) (cov : Covered G)
    (dv : G.degree v = 7) : (live G v).card + (fulls G v).card ≤ 6 := by
  obtain ⟨l4,fl⟩ := one_few hn c h k.ends cov dv
  obtain ⟨nd,off⟩ := k.ends.start hn c h cov dv
  obtain ⟨vt,dt,ta,ty,da,-,-,-,-,-,-,-,-⟩ := k
  have vy := tri hn h dt vt.symm ty (by rintro rfl; simp_all)
  by_contra! many
  obtain ⟨F,B,C,hF,hm,nd,kF,kB,kC,-⟩ :=
    pick (v := v) hn c h cov (by omega) 3 1 (by omega) (by omega) nd off
  have no (f) (m : f ∈ F) : ¬ G.Adj f y := (kF f m).big vy d
  obtain ⟨f,g,i,rfl⟩ := len3 hF
  rcases (show B.length = 0 ∨ B.length = 1 by omega) with j|j
  · obtain rfl := List.length_eq_zero_iff.mp j
    obtain ⟨z,rfl⟩ := len1 (l := C) (by simpa using hm)
    apply lineSevHigh5 hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)
  · obtain ⟨z,rfl⟩ := len1 j
    obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simp only [List.length_cons,List.length_nil] at hm; omega)
    apply lineSevHigh4 hn c h dv nd <;> first | lists kF kB kC | (refine no _ ?_; simp)

theorem Mid.shared (k : Mid G v t q p r) (dv : G.degree v = 7) (dp : G.degree p = 5)
    (st : s ≠ t) (ds : G.degree s = 3) (sp : G.Adj s p) : s = r := by
  by_contra sr
  have nd : [v,q,p,t].Nodup := by
    simp [k.vq,k.vp,k.vt.ne,k.qp,k.tq.ne',k.tp.ne']
  obtain ⟨vt,dt,tq,tp,dq,-,-,-,rt,dr,rq,-⟩ := k
  apply lineSevFiveFive hn c h dv nd (r0 := r) (r1 := s) <;>
    first | assumption | (symm; assumption)

theorem mid_one (k : Mid G v t q p r) (only : ts G v = {t}) (cov : Covered G)
    (dv : G.degree v = 7) :
    cost G v t + ((live G v).card + (fulls G v).card : ℚ) * (1/2) ≤ 5 := by
  obtain ⟨l4,fl⟩ := one_few hn c h k.ends cov dv
  obtain ⟨nd,off⟩ := k.ends.start hn c h cov dv
  have sh := fun {s} => k.shared hn c h (s := s) dv
  obtain ⟨vt,dt,tq,tp,dq,vq,vp,qp,rt,dr,rq,kind⟩ := k
  have vp' := tri hn h dt vt.symm tp vp
  have four (A : 4 ≤ (fulls G v).card → False) :
      ((live G v).card : ℚ) + (fulls G v).card ≤ 7 := by
    have : (live G v).card + (fulls G v).card ≤ 7 := by
      by_contra! m
      exact A (by omega)
    exact_mod_cast this
  have get (m : 4 ≤ (fulls G v).card) : ∃ f g i j, [v,q,p,t,f,g,i,j].Nodup ∧
      ∀ x ∈ [f,g,i,j], Fu G v x := by
    obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ := pick (v := v) hn c h cov (by omega) 4 0 m (by omega) nd off
    obtain ⟨f,g,i,j,rfl⟩ := len4 hF
    obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
    obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
    exact ⟨f,g,i,j,nd,kF⟩
  rcases kind with ⟨dp,⟨s,st,ds,sp⟩,e⟩|⟨dp,-,e⟩|⟨dp,e⟩|⟨dp,e⟩
  · obtain rfl := sh dp st ds sp
    have : (live G v).card + (fulls G v).card ≤ 6 := by
      by_contra! m
      obtain ⟨F,B,C,hF,hm,nd,kF,-⟩ := pick (v := v) hn c h cov (by omega) 3 0 (by omega) (by omega) nd off
      obtain ⟨f,g,i,rfl⟩ := len3 hF
      obtain rfl := List.length_eq_zero_iff.mp (show B.length = 0 by omega)
      obtain rfl := List.length_eq_zero_iff.mp (show C.length = 0 by simpa using hm)
      obtain ⟨x,vx,nd⟩ := rest (G := G) (L := [q,p,t,f,g,i]) (by simp [dv]) nd
      have xs : x ≠ s := by
        rintro rfl
        have := in_ts vx ds
        rw [only,mem_singleton] at this
        exact st this
      apply lineSevCom hn c h dv nd (r0 := s) <;> lists kF kF kF
    have : ((live G v).card : ℚ) + (fulls G v).card ≤ 6 := by exact_mod_cast this
    rw [e]
    linarith
  · have := four fun m => by
      obtain ⟨f,g,i,j,nd,kF⟩ := get m
      apply lineSevHalf5 hn c h dv nd <;> lists kF kF kF
    rw [e]
    linarith
  · have := four fun m => by
      obtain ⟨f,g,i,j,nd,kF⟩ := get m
      apply lineSevHalf6 hn c h dv nd (r0 := r) <;> lists kF kF kF
    rw [e]
    linarith
  · have := four fun m => by
      obtain ⟨f,g,i,j,nd,kF⟩ := get m
      have no (f') (m : f' ∈ [f,g,i,j]) : ¬ G.Adj f' p := (kF f' m).big vp' dp.ge
      have pr : p ≠ r := by rintro rfl; omega
      apply lineSevHalf7 hn c h dv nd (r0 := r) <;>
        first | lists kF kF kF | (refine no _ ?_; simp)
    rw [e]
    linarith

def Enough (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : Prop :=
  (∑ t ∈ ts G v, cost G v t) + ((live G v).card + (fulls G v).card : ℚ) * (1/2) ≤ 5 ∨
    ((∑ t ∈ ts G v, cost G v t) = 5 ∧ (live G v).card ≤ 3)

omit hn c h in
theorem Enough.of {r : ℚ} {m : ℕ} (s : (∑ t ∈ ts G v, cost G v t) ≤ r)
    (l : (live G v).card + (fulls G v).card ≤ m) (k : r + m * (1/2) ≤ 5) : Enough G v := by
  left
  have : ((live G v).card : ℚ) + (fulls G v).card ≤ m := by exact_mod_cast l
  linarith

theorem one_t (cov : Covered G) (dv : G.degree v = 7) (eq : ts G v = {t}) : Enough G v := by
  have mt : t ∈ ts G v := by simp [eq]
  have sum : (∑ t ∈ ts G v, cost G v t) = cost G v t := by rw [eq,sum_singleton]
  by_cases no : lows G t = ∅
  · rcases high_form hn c h dv mt no with e|⟨q,p,r,k⟩
    · obtain ⟨x,y,e'⟩ := t_ends mt
      obtain ⟨l4,fl⟩ := one_few hn c h e' cov dv
      exact .of (sum.trans e).le (show _ ≤ 8 by omega) (by norm_num)
    · left
      rw [sum]
      exact mid_one hn c h k eq cov dv
  obtain ⟨a,y,k⟩ := low_form hn c h dv mt (ne_empty_iff_nonempty.mp no)
  rcases (show G.degree y = 5 ∨ G.degree y = 6 ∨ G.degree y = 7 ∨ 8 ≤ G.degree y by
    have := k.hy; omega) with d|d|d|d
  · exact .of (sum.trans (k.c5 d)).le (five_one hn c h k d cov dv) (by norm_num)
  · refine .of (r := 5/2) ?_ (six_one hn c h k d cov dv) (by norm_num)
    rw [sum,k.c6 d]
    split <;> norm_num
  · exact .of (sum.trans (k.c7 d)).le (high_one hn c h k d.ge cov dv) (by norm_num)
  · exact .of (sum.le.trans (k.c8 d)) (high_one hn c h k (by omega) cov dv) (by norm_num)

end graph
end NineQuarters.Rule.Seven
