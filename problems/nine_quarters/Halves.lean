import problems.nine_quarters.Links
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {q a b r d z v p x y : Fin n}

theorem two_more (ct : 3 ≤ (asking G q).card) (ea : a ∈ asking G q) :
    ∃ u w, u ∈ asking G q ∧ w ∈ asking G q ∧ a ≠ u ∧ a ≠ w ∧ u ≠ w := by
  obtain ⟨u,hu,w,hw,uw⟩ := one_lt_card.mp
    (show 1 < ((asking G q).erase a).card by rw [card_erase_of_mem ea]; omega)
  rw [mem_erase] at hu hw
  exact ⟨u,w,hu.2,hw.2,hu.1.symm,hw.1.symm,uw⟩

theorem ask_info (e : a ∈ asking G q) :
    G.degree a = 4 ∧ G.Adj q a ∧ ∀ t, G.Adj a t → G.degree t ≠ 3 :=
  ⟨(ask_data e).1.1,(ask_data e).2.2,ask_noT e⟩

theorem no_region (ea : a ∈ asking G q) (db : G.degree b = 4) (dr : G.degree r = 4)
    (ab : a ≠ b) (ar : a ≠ r) (br : b ≠ r) (dq : G.degree q = 5) (dx : G.degree x = 5)
    (qx : q ≠ x) (ntx : ts G x = ∅) (dp : 5 ≤ G.degree p)
    (eq : boundary G {a,b,r} = {q,x,p}) (qp : q ≠ p) (xp : x ≠ p) : False := by
  obtain ⟨o,m,_⟩ := ask_data ea
  have da := o.1
  have n := (five_payer dq m).2
  have ct : ({a,b,r} : Finset _).card = 3 := card_eq_three.mpr ⟨_,_,_,ab,ar,br,rfl⟩
  have low (u) (k : u ∈ ({a,b,r} : Finset _)) : G.degree u = 4 := by
    simp only [mem_insert,mem_singleton] at k
    grind
  by_cases l : G.degree p = 5
  · have oct : Octa G {a,b,r} := by
      refine ⟨ct,low,by rw [eq]; exact card_eq_three.mpr ⟨_,_,_,qx,qp,xp,rfl⟩,?_⟩
      intro u hu
      simp only [eq,mem_insert,mem_singleton] at hu
      grind
    exact o.2.1 _ oct (mem_union_left _ (by simp))
  · exact o.2.2.2 _ ⟨ct,low,q,x,p,qx,eq,dq,dx,by omega,n,ntx⟩ (by simp)

theorem outer (e : Star4 G a q p b r) (da : G.degree a = 4)
    (m : x ∈ boundary G {a,b,r}) (qx : q ≠ x) (px : p ≠ x) :
    a ≠ x ∧ b ≠ x ∧ r ≠ x ∧ (G.Adj b x ∨ G.Adj r x) := by
  obtain ⟨no,u,hu,ux⟩ := (mem_filter.mp m).2
  simp only [mem_insert,mem_singleton] at no hu
  have k := (e.row da).adj x
  simp only [List.mem_cons,List.not_mem_nil] at k
  grind

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem low_pair_five (s : FitsPair5 G a q p b r) (ea : a ∈ asking G q)
    (db : G.degree b = 4) (dr : G.degree r = 4) : False := by
  obtain ⟨da,dq,dp,qp,qb,qr,pb,pr,br,aq,ap,ab,ar,nta,ntq,ntp⟩ := s
  have e : Star4 G a q p b r := ⟨aq,ap,ab,ar,qp,qb,qr,pb,pr,br⟩
  let S : Finset _ := {a,b,r}
  have ct : S.card = 3 := card_eq_three.mpr ⟨_,_,_,ab.ne,ar.ne,br,rfl⟩
  have lb : 3 ≤ (boundary G S).card := by
    by_contra! lt
    have reach := propagate c (D := boundary G S) (by omega) (P := fun t => t ∈ S)
      (v := a) (fun hx => (mem_filter.mp hx).2.1 (by simp [S])) (by simp [S]) (by
        intro u w _ hw hu uw
        by_contra out
        exact hw (mem_filter.mpr ⟨mem_univ _,out,u,hu,uw⟩))
    have := cover_size reach
    omega
  have qS : q ∈ boundary G S := mem_filter.mpr ⟨mem_univ _,
    by simp only [S,mem_insert,mem_singleton]; grind,a,by simp [S],aq⟩
  have pS : p ∈ boundary G S := mem_filter.mpr ⟨mem_univ _,
    by simp only [S,mem_insert,mem_singleton]; grind,a,by simp [S],ap⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (((boundary G S).erase q).erase p).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨qp.symm,pS⟩),card_erase_of_mem qS]; omega)
  simp only [mem_erase] at hx
  obtain ⟨px,qx,m⟩ := hx
  obtain ⟨ax,bx,rx,either⟩ := outer e da m qx.symm px.symm
  have dx : 5 ≤ G.degree x := by
    have := at_least_three (by omega) h.one x
    by_contra! lt
    rcases (show G.degree x = 3 ∨ G.degree x = 4 by omega) with dx|dx
    · rcases either with f|f
      · exact rejectOut3 hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b) (x4 := r)
          (x5 := x) (by unfold FitsOut3; grind)
      · exact rejectOut3 hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := r) (x4 := b)
          (x5 := x) (by unfold FitsOut3; grind)
    · rcases either with f|f
      · exact rejectOut4 hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b) (x4 := r)
          (x5 := x) (by unfold FitsOut4; grind)
      · exact rejectOut4 hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := r) (x4 := b)
          (x5 := x) (by unfold FitsOut4; grind)
  have eq : boundary G S = {q,p,x} := by
    apply eq_of_subset_of_card_le
    · intro y hy
      simp only [mem_insert,mem_singleton]
      by_contra! no
      obtain ⟨ay,by',ry,other⟩ := outer e da hy no.1.symm no.2.1.symm
      rcases either with f|f <;> rcases other with g|g
      · exact rejectBothOut hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b)
          (x4 := r) (x5 := x) (x6 := y) (by unfold FitsBothOut; grind)
      · exact rejectTwoOut hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b)
          (x4 := r) (x5 := x) (x6 := y) (by unfold FitsTwoOut; grind)
      · exact rejectTwoOut hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := r)
          (x4 := b) (x5 := x) (x6 := y) (by unfold FitsTwoOut; grind)
      · exact rejectBothOut hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := r)
          (x4 := b) (x5 := x) (x6 := y) (by unfold FitsBothOut; grind)
    · rw [card_eq_three.mpr ⟨_,_,_,qp,qx.symm,px.symm,rfl⟩]
      exact lb
  have nt : ts G p = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    exact ntp t ((mem_neighborFinset ..).mp (mem_filter.mp ht).1) (mem_filter.mp ht).2
  exact no_region ea db dr ab.ne ar.ne br dq dp qp nt dx eq qx.symm px.symm

variable (cov : Covered G)
include cov

theorem low_five_six (s : FitsPair6 G a q p b r) (ea : a ∈ asking G q)
    (db : G.degree b = 4) (f : Marked G a r .F) (ct : 3 ≤ (asking G q).card)
    (none : eligible G q = ∅) : False := by
  obtain ⟨dr,t,rt,dt⟩ := f
  obtain ⟨da,dq,dp,qb,qr,pb,pr,br,aq,ap,ab,ar,no,nta,ntq⟩ := s
  obtain ⟨u,w,eu,ew,au,aw,uw⟩ := two_more ct ea
  have := ask_info eu
  have := ask_info ew
  have eb : b ∈ asking G q := by
    by_contra miss
    apply rejectLFaway hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b)
      (x4 := r) (x5 := t) (x6 := u) (x7 := w)
    unfold FitsLFaway
    grind
  have := ask_info eb
  obtain ⟨d,ed,ad,bd⟩ : ∃ d, d ∈ asking G q ∧ a ≠ d ∧ b ≠ d := by
    by_cases k : b = u
    · exact ⟨w,ew,aw,by grind⟩
    · exact ⟨u,eu,au,k⟩
  have := ask_info ed
  have k : FitsLFedge G a q p b r t d := by unfold FitsLFedge; grind
  obtain ⟨_,off,miss⟩ := forceLFedge hn c h k
  obtain ⟨x,bx,ax,qx,px⟩ := extra db a q p
  have tx : t ≠ x := fun e => ask_noT eb _ bx (e ▸ dt)
  have qx' : G.Adj q x := by
    by_contra nox
    apply rejectLFmore hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b)
      (x4 := r) (x5 := t) (x6 := d) (x7 := x)
    unfold FitsLFmore
    grind
  have nx : G.degree x ≠ 5 := by
    intro l
    apply rejectLF5 hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b)
      (x4 := r) (x5 := t) (x6 := d) (x7 := x)
    unfold FitsLF5
    grind
  have nox : x ∉ payers G b := by
    intro m
    have dx := payer_degree m
    have : x ∈ eligible G q := mem_filter.mpr ⟨payer_move m qx',by omega⟩
    simp [none] at this
  obtain ⟨i,l⟩ := mark_missing hn c h cov eb bx nox
  apply dispatchLFat hn c h (x0 := a) (x1 := q) (x2 := p)
    (x4 := r) (x5 := t) (x6 := d) _ l nx
  unfold FitsLFat
  grind

omit cov in
theorem twist_extra (s : FitsTwist G a q p b r) :
    ∃ x, G.Adj b x ∧ G.Adj q x ∧ 5 ≤ G.degree x ∧ q ≠ x ∧ p ≠ x ∧
      (∀ v, G.Adj b v → v = q ∨ v = p ∨ v = a ∨ v = x) := by
  obtain ⟨qb,qr,pb,pr,br⟩ := forceTwist hn c h s
  obtain ⟨da,dq,dp,db,dr,ne,aq,ap,ab,ar,off,nta,ntq⟩ := s
  obtain ⟨x,bx,ax,qx,px⟩ := extra db a q p
  have qx' : G.Adj q x := by
    by_contra no
    apply rejectNear hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b) (x4 := r) (x5 := x)
    unfold FitsNear
    grind
  have dx : 5 ≤ G.degree x := by
    have := at_least_three (by omega) h.one x
    have k := ntq _ qx'
    by_contra! lt
    apply rejectOuter4 hn c h (x0 := a) (x1 := q) (x2 := p) (x3 := b) (x4 := r) (x5 := x)
    unfold FitsOuter4
    grind
  refine ⟨x,bx,qx',dx,qx,px,?_⟩
  have star : Star4 G b q p a x :=
    ⟨qb.symm,pb.symm,ab.symm,bx,by grind,aq.ne',qx,ap.ne',px,ax⟩
  intro v bv
  simpa using ((star.row db).adj v).mp bv

theorem twist_pays (s : FitsTwist G a q p b r) (eb : b ∈ asking G q)
    (bx : G.Adj b x) (dx : 5 ≤ G.degree x) (qx : q ≠ x) (px : p ≠ x) :
    x ∈ payers G b := by
  by_contra no
  obtain ⟨i,m⟩ := mark_missing hn c h cov eb bx no
  have := forceTwist hn c h s
  have := ask_info eb
  apply dispatchTw hn c h (x0 := a) (x1 := q) (x2 := p) (x4 := r) _ m
  unfold FitsTwist at s
  unfold FitsTw
  grind

theorem low_pair_six (s : FitsTwist G a q p b r) (ea : a ∈ asking G q)
    (mp : p ∈ payers G a) (none : eligible G q = ∅) (bad : balance3 G q < 0) : False := by
  have rev : FitsTwist G a q p r b := by unfold FitsTwist at *; grind
  obtain ⟨x,bx,qx,dx,nqx,npx,rowb⟩ := twist_extra hn c h s
  obtain ⟨y,ry,qy,dy,nqy,npy,rowr⟩ := twist_extra hn c h rev
  obtain ⟨qb,qr,pb,pr,br⟩ := forceTwist hn c h s
  have ⟨da,dq,dp,db,dr,ne,aq,ap,ab,ar,off,nta,ntq⟩ := s
  obtain ⟨_,_,_,bill,ct⟩ := deficit hn c h cov dq bad
  have xy : x ≠ y := by
    rintro rfl
    have mx : x ∈ payers G b ∨ x ∈ payers G r := by
      by_cases eb : b ∈ asking G q
      · exact .inl (twist_pays hn c h cov s eb bx dx nqx npx)
      by_cases er : r ∈ asking G q
      · exact .inr (twist_pays hn c h cov rev er ry dy nqy npy)
      obtain ⟨u,w,eu,ew,au,aw,uw⟩ := two_more ct ea
      have := ask_info eu
      have := ask_info ew
      have many : 5 < (G.neighborFinset q).card := by
        have sub : [a,b,r,x,u,w].toFinset ⊆ G.neighborFinset q := by
          intro v hv
          simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil] at hv
          rw [mem_neighborFinset]
          have := aq.symm
          grind
        have nd : [a,b,r,x,u,w].Nodup := by
          simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
          have := ab.ne
          have := ar.ne
          grind
        have := card_le_card sub
        rw [List.toFinset_card_of_nodup nd] at this
        exact this
      rw [card_neighborFinset_eq_degree,dq] at many
      omega
    have m : x ∈ payers G q := mx.elim (fun k => payer_move k qx) (fun k => payer_move k qx)
    have d5 : G.degree x = 5 := by
      by_contra k
      have : x ∈ eligible G q := mem_filter.mpr ⟨m,by omega⟩
      simp [none] at this
    have qp : q ≠ p := by grind
    have star : Star4 G a q p b r :=
      ⟨aq,ap,ab,ar,qp,by grind,by grind,by grind,by grind,ne⟩
    have eq : boundary G {a,b,r} = {q,x,p} := by
      ext v
      have ka := (star.row da).adj v
      have kb := rowb v
      have kr := rowr v
      simp only [List.mem_cons,List.not_mem_nil] at ka
      simp only [boundary,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
        or_and_right,exists_or,exists_eq_left]
      grind
    exact no_region ea db dr ab.ne ar.ne ne dq d5 nqx (five_payer d5 m).2 (by omega)
      eq qp npx.symm
  have sub : asking G q ⊆ {a,b,r} := by
    have row : [a,b,r,x,y].toFinset = G.neighborFinset q := by
      have nd : [a,b,r,x,y].Nodup := by
        simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
        have := ab.ne
        have := ar.ne
        grind
      apply eq_of_subset_of_card_le
      · intro v hv
        simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil] at hv
        rw [mem_neighborFinset]
        have := aq.symm
        grind
      rw [card_neighborFinset_eq_degree,dq,List.toFinset_card_of_nodup nd]
      exact le_rfl
    intro v e
    obtain ⟨dv,qv,_⟩ := ask_info e
    rw [← mem_neighborFinset,← row] at qv
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil] at qv
    simp only [mem_insert,mem_singleton]
    grind
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_eq_three.mpr ⟨_,_,_,ab.ne,ar.ne,ne,rfl⟩]; exact ct)
  have eb : b ∈ asking G q := by simp [eq]
  have er : r ∈ asking G q := by simp [eq]
  have lb := three_payers dq eb (payer_move mp pb.symm) dp.ge
    (twist_pays hn c h cov s eb bx dx nqx npx) nqx npx
  have lr := three_payers dq er (payer_move mp pr.symm) dp.ge
    (twist_pays hn c h cov rev er ry dy nqy npy) nqy npy
  rw [eq,sum_insert (by simp [ab.ne,ar.ne]),sum_pair ne] at bill
  linarith [five_ask_bound hn c h cov dq ea]

theorem C1 (dq : G.degree q = 5) (none : eligible G q = ∅) :
    0 ≤ balance3 G q := by
  by_contra! bad
  obtain ⟨_,nt,_,_,ct⟩ := deficit hn c h cov dq bad
  obtain ⟨a,ea,two⟩ := pair_required hn c h cov dq none bad
  obtain ⟨p,pq,mp,eq,alt⟩ := pair_payer dq ea two none
  have ap := payer_adj mp
  obtain ⟨da,qa,nta⟩ := ask_info ea
  have aq := qa.symm
  have ntq := noT nt
  obtain ⟨b,ab,qb,pb,_⟩ := extra da q p q
  obtain ⟨r,ar,qr,pr,br⟩ := extra da q p b
  obtain ⟨i,mb⟩ := mark_missing hn c h cov ea ab (by simp [eq,pb.symm,qb.symm])
  obtain ⟨j,mr⟩ := mark_missing hn c h cov ea ar (by simp [eq,pr.symm,qr.symm])
  rcases alt with ⟨dp,ntp⟩|⟨dp,off⟩
  · have s : FitsPair5 G a q p b r :=
      ⟨da,dq,dp,pq.symm,qb,qr,pb,pr,br,aq,ap,ab,ar,nta,ntq,noT ntp⟩
    rcases dispatchPair5 hn c h s mb mr with ⟨db,dr⟩|⟨fb,fr⟩
    · exact low_pair_five hn c h s ea db dr
    · obtain ⟨u,w,eu,ew,au,aw,uw⟩ := two_more ct ea
      have := ask_info eu
      have := ask_info ew
      have := fb.1
      have := fr.1
      apply rejectPair5FF hn c h (x1 := q) (x2 := p) (x5 := u) (x6 := w) _ fb fr
      unfold FitsPair5FF
      unfold FitsPair5 at s
      grind
  · have s : FitsPair6 G a q p b r :=
      ⟨da,dq,dp,qb,qr,pb,pr,br,aq,ap,ab,ar,off,nta,ntq⟩
    rcases dispatchPair6 hn c h s mb mr with ⟨db,dr⟩|⟨db,fr⟩|⟨fb,dr⟩
    · have k : FitsTwist G a q p b r := by unfold FitsTwist; grind
      exact low_pair_six hn c h cov k ea mp none bad
    · exact low_five_six hn c h cov s ea db fr ct none
    · have rev : FitsPair6 G a q p r b := by unfold FitsPair6; grind
      exact low_five_six hn c h cov rev ea dr fb ct none

theorem five_nonneg (q : Fin n) (dq : G.degree q = 5) : 0 ≤ finalCharge G q := by
  apply five_final dq
  intro k
  exact ⟨(deficit hn c h cov dq k).1,ne_empty_iff_nonempty.mp
    (fun no => k.not_ge (C1 hn c h cov dq no))⟩

end NineQuarters.Rule
