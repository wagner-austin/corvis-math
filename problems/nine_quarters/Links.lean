import problems.nine_quarters.Five
import problems.nine_quarters.LocalExclusions
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {q a b r d z v x y : Fin n}

theorem noT (k : ts G v = ∅) (t) (e : G.Adj v t) (dt : G.degree t = 3) : False := by
  have : t ∈ ts G v := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr e,dt⟩
  simp [k] at this

theorem extra (dv : G.degree v = 4) (a b r : Fin n) :
    ∃ x, G.Adj v x ∧ a ≠ x ∧ b ≠ x ∧ r ≠ x := by
  by_contra! no
  have sub : G.neighborFinset v ⊆ {a,b,r} := by
    intro x hx
    have := no x ((mem_neighborFinset ..).mp hx)
    simp only [mem_insert,mem_singleton]
    grind
  have := card_le_card sub
  rw [card_neighborFinset_eq_degree,dv] at this
  have := card_insert_le a ({b,r} : Finset _)
  have := card_insert_le b ({r} : Finset _)
  rw [card_singleton] at this
  omega

theorem three_payers (dq : G.degree q = 5) (e : v ∈ asking G q)
    (sz : z ∈ payers G v) (dz : 6 ≤ G.degree z) (sx : x ∈ payers G v)
    (qx : q ≠ x) (zx : z ≠ x) : three G q v ≤ 1/4 := by
  have qz : q ≠ z := by grind
  have count : 2 < (payers G v).card := two_lt_card.mpr
    ⟨q,(ask_data e).2.1,z,sz,x,sx,qz,qx,zx⟩
  by_contra! k
  obtain ⟨le,no⟩ := (five_half dq (ask_mem.mp e) (by omega)).2.2 k
  have m : z ∈ eligible G v := mem_filter.mpr ⟨sz,dz⟩
  simp [no (by omega)] at m

theorem low_ne (da : G.degree a = 4) : a ∉ payers G v := fun m => by
  have := payer_degree m
  omega

theorem at_most_two (dv : G.degree v = 4) (va : G.Adj v a) (vb : G.Adj v b)
    (ne : a ≠ b) (na : a ∉ payers G v) (nb : b ∉ payers G v) :
    (payers G v).card ≤ 2 := by
  have sub : payers G v ⊆ ((G.neighborFinset v).erase a).erase b := by
    intro u hu
    exact mem_erase.mpr ⟨fun e => nb (e ▸ hu),mem_erase.mpr
      ⟨fun e => na (e ▸ hu),(mem_neighborFinset ..).mpr (payer_adj hu)⟩⟩
  have := card_le_card sub
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,(mem_neighborFinset ..).mpr vb⟩),
    card_erase_of_mem ((mem_neighborFinset ..).mpr va),card_neighborFinset_eq_degree,dv] at this
  exact this

theorem ask_noT (e : v ∈ asking G q) : ∀ t, G.Adj v t → G.degree t ≠ 3 :=
  noT (ask_data e).1.2.2.1

theorem four_distinct {s : Finset (Fin n)} (ct : s.card = 4) (eq : s = {a,b,r,d}) :
    a ≠ b ∧ a ≠ r ∧ a ≠ d ∧ b ≠ r ∧ b ≠ d ∧ r ≠ d := by
  have l : [a,b,r,d].Nodup := by
    apply (Multiset.toFinset_card_eq_card_iff_nodup (m := (↑[a,b,r,d] : Multiset (Fin n)))).mp
    change [a,b,r,d].toFinset.card = 4
    simpa [eq] using ct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at l
  tauto

theorem arrange (dq : G.degree q = 5) (ct : (asking G q).card = 4)
    (eq : asking G q = {a,b,r,d}) (qz : G.Adj q z) (dz : 5 ≤ G.degree z) :
    FitsLinks G q a b r d z := by
  have data (v) (e : v ∈ asking G q) :
      G.degree v = 4 ∧ v ≠ z ∧ G.Adj q v ∧ ∀ t, G.Adj v t → G.degree t ≠ 3 := by
    obtain ⟨o,_,f⟩ := ask_data e
    have dv := o.1
    exact ⟨dv,by grind,f,ask_noT e⟩
  have A : a ∈ asking G q := by simp [eq]
  have nq := noT (five_payer dq (ask_data A).2.1).2
  have := data a A
  have := data b (by simp [eq])
  have := data r (by simp [eq])
  have := data d (by simp [eq])
  have := four_distinct ct eq
  unfold FitsLinks
  grind

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G) (cov : Covered G)
include hn c h cov

theorem mark_missing (e : v ∈ asking G q) (vx : G.Adj v x) (no : x ∉ payers G v) :
    ∃ i, Marked G v x i := by
  have o := (ask_data e).1
  exact mark_of_nonpayer hn c h o.1 (fun S r f => o.2.1 S r (mem_union_left _ f))
    vx (cov v o x vx no)

theorem costly (dq : G.degree q = 5) (e : v ∈ asking G q)
    (k : 1/4 < three G q v) (large : z ∈ eligible G q) (vz : G.Adj v z)
    (vx : G.Adj v x) (qx : q ≠ x) (zx : z ≠ x) : ∃ i, Marked G v x i := by
  obtain ⟨p,dz⟩ := mem_filter.mp large
  exact mark_missing hn c h cov e vx fun m =>
    k.not_ge (three_payers dq e (payer_move p vz) dz m qx zx)

set_option maxHeartbeats 1000000 in
theorem first_quarter (s : FitsLinks G q a b r d z) (link : LinkOne G a b r d z)
    (e : b ∈ asking G q) (large : z ∈ eligible G q) : three G q b ≤ 1/4 := by
  by_contra! k
  obtain ⟨x,bx,qx,zx,ax⟩ := extra (ask_data e).1.1 q z a
  obtain ⟨i,m⟩ := costly hn c h cov s.1 e k large link.2.2.1 bx qx zx
  apply dispatchFirst hn c h (x0 := q) (x1 := a) (x3 := r) (x4 := d) (x5 := z) _ m
  unfold FitsFirst
  unfold FitsLinks at s
  unfold LinkOne at link
  grind

set_option maxHeartbeats 1000000 in
theorem second_quarters (s : FitsLinks G q a b r d z) (link : LinkTwo G a b r d z)
    (ea : a ∈ asking G q) (eb : b ∈ asking G q) (er : r ∈ asking G q)
    (large : z ∈ eligible G q) :
    (three G q a ≤ 1/4 ∨ three G q b ≤ 1/4) ∧ three G q r ≤ 1/4 := by
  obtain ⟨ab,az,bz,rz,rest⟩ := link
  constructor
  · by_contra! k
    obtain ⟨x,ax,qx,zx,bx⟩ := extra (ask_data ea).1.1 q z b
    obtain ⟨y,by',qy,zy,ay⟩ := extra (ask_data eb).1.1 q z a
    obtain ⟨i,m⟩ := costly hn c h cov s.1 ea k.1 large az ax qx zx
    obtain ⟨j,w⟩ := costly hn c h cov s.1 eb k.2 large bz by' qy zy
    apply dispatchBoth hn c h (x0 := q) (x3 := r) (x4 := d) (x5 := z) _ m w
    unfold FitsBoth
    unfold FitsLinks at s
    grind
  · by_contra! k
    obtain ⟨x,rx,qx,zx,_⟩ := extra (ask_data er).1.1 q z q
    obtain ⟨y,ry,qy,zy,xy⟩ := extra (ask_data er).1.1 q z x
    obtain ⟨i,m⟩ := costly hn c h cov s.1 er k large rz rx qx zx
    obtain ⟨j,w⟩ := costly hn c h cov s.1 er k large rz ry qy zy
    apply dispatchThird hn c h (x0 := q) (x1 := a) (x2 := b) (x4 := d) (x5 := z) _ m w
    unfold FitsThird
    unfold FitsLinks at s
    have := rx.symm
    have := ry.symm
    grind

omit cov in
theorem four_links (dq : G.degree q = 5) (ct : (asking G q).card = 4)
    (qz : G.Adj q z) (dz : 5 ≤ G.degree z) :
    (∃ a b r d, asking G q = {a,b,r,d} ∧
      (LinkOne G a b r d z ∨ (6 ≤ G.degree z ∧ LinkTwo G a b r d z))) ∨
    (7 ≤ G.degree z ∧ ∀ x ∈ asking G q, G.Adj x z) := by
  obtain ⟨a,ea,b,eb,r,er,d,ed,ab,ar,ad,br,bd,rd⟩ := three_lt_card.mp ct.ge
  have eq : asking G q = {a,b,r,d} := by
    symm
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      grind
    · rw [ct,card_insert_of_notMem (by simp [ab,ar,ad]),card_eq_three.mpr ⟨_,_,_,br,bd,rd,rfl⟩]
  have s := arrange dq ct eq qz dz
  rcases forceLinks hn c h s with ⟨A,B,R,D,l,L⟩|k
  · have E := eq.trans l.symm
    refine .inl ⟨A,B,R,D,E,L.imp_right fun t => ⟨?_,t⟩⟩
    by_contra! bad
    have S := arrange dq ct E qz dz
    apply rejectFiveL2 hn c h (x0 := q) (x1 := A) (x2 := B) (x3 := R) (x4 := D) (x5 := z)
    unfold FitsFiveL2
    unfold FitsLinks at S
    unfold LinkTwo at t
    grind
  · right
    have := qz.ne
    constructor
    · by_contra! lt
      unfold FitsLinks at s
      by_cases small : G.degree z = 5
      · apply rejectFiveAll hn c h (x0 := q) (x1 := a) (x2 := b) (x3 := r) (x4 := d) (x5 := z)
        unfold FitsFiveAll
        grind
      · apply rejectSixAll hn c h (x0 := q) (x1 := a) (x2 := b) (x3 := r) (x4 := d) (x5 := z)
        unfold FitsSixAll
        grind
    · intro x hx
      simp only [eq,mem_insert,mem_singleton] at hx
      grind

theorem C2 (dq : G.degree q = 5) (large : z ∈ eligible G q)
    (bad : balance3 G q < -(1/2)) :
    -1 ≤ balance3 G q ∧ (asking G q).card = 4 ∧ 7 ≤ G.degree z ∧
      ∀ v ∈ asking G q, G.Adj v z := by
  have ct := five_four_requests hn c h cov dq bad
  refine ⟨five_excess hn c h cov dq,ct,?_⟩
  obtain ⟨p,dz⟩ := mem_filter.mp large
  have qz := payer_adj p
  rcases four_links hn c h dq ct qz (by omega) with ⟨a,b,r,d,eq,L⟩|k
  · exfalso
    have s := arrange dq ct eq qz (by omega)
    obtain ⟨ab,ar,ad,br,bd,rd⟩ := four_distinct ct eq
    have A : a ∈ asking G q := by simp [eq]
    have B : b ∈ asking G q := by simp [eq]
    have R : r ∈ asking G q := by simp [eq]
    have D : d ∈ asking G q := by simp [eq]
    have sum := (deficit hn c h cov dq (by linarith)).2.2.2.1
    rw [eq,sum_insert (by simp [ab,ar,ad]),sum_insert (by simp [br,bd]),sum_pair rd] at sum
    have u := five_ask_bound hn c h cov dq A
    have w := five_ask_bound hn c h cov dq B
    have y := five_ask_bound hn c h cov dq D
    rcases L with l|⟨_,l⟩
    · have bq := first_quarter hn c h cov s l B large
      have sr : FitsLinks G q a r b d z := by unfold FitsLinks at *; grind
      have lr : LinkOne G a r b d z := by
        unfold LinkOne at *
        have : ¬ G.Adj r b := fun f => l.2.2.2.2.2.2.1 f.symm
        grind
      have rq := first_quarter hn c h cov sr lr R large
      linarith
    · obtain ⟨either,rq⟩ := second_quarters hn c h cov s l A B R large
      rcases either with aq|bq <;> linarith
  · exact k

theorem big_at_low (e : a ∈ asking G q) (az : G.Adj a z) (dz : 7 ≤ G.degree z) :
    z ∈ payers G a := by
  by_contra no
  obtain ⟨i,m⟩ := mark_missing hn c h cov e az no
  cases i <;> simp only [Marked] at m <;> grind

theorem pair_required (dq : G.degree q = 5) (none : eligible G q = ∅)
    (bad : balance3 G q < 0) :
    ∃ a ∈ asking G q, (payers G a).card = 2 := by
  obtain ⟨_,nt,_,bill,ct⟩ := deficit hn c h cov dq bad
  by_contra! no
  have gt (a) (e : a ∈ asking G q) : 2 < (payers G a).card := by
    have := five_two hn c h cov dq e
    exact lt_of_le_of_ne this (Ne.symm (no _ e))
  have four : (asking G q).card = 4 := by
    have third (a) (e : a ∈ asking G q) : three G q a ≤ 1/3 := by
      by_contra! k
      exact no a e ((five_half dq (ask_mem.mp e) (gt a e).le).2.1 k)
    have le := sum_le_sum third
    rw [sum_const,nsmul_eq_mul] at le
    have hi : 3 < ((asking G q).card : ℚ) := by linarith
    have : 3 < (asking G q).card := by exact_mod_cast hi
    have := five_count hn c h dq
    omega
  have sub : asking G q ⊆ G.neighborFinset q := fun a e =>
    (mem_neighborFinset ..).mpr (ask_data e).2.2
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.neighborFinset q \ asking G q).card by
    rw [card_sdiff_of_subset sub,card_neighborFinset_eq_degree,dq,four]; decide)
  obtain ⟨m,k⟩ := mem_sdiff.mp hz
  have qz := (mem_neighborFinset ..).mp m
  have dz : 5 ≤ G.degree z := by
    have := at_least_three (by omega) h.one z
    have e : G.degree z ≠ 3 := noT nt z qz
    by_contra! lt
    have eq := eq_of_subset_of_card_le (ask_lows G q)
      ((five_lows hn c h dq).trans four.ge)
    exact k (eq.symm ▸ (show z ∈ lows G q from mem_filter.mpr ⟨m,show G.degree z = 4 by omega⟩))
  have missing (a) (_az : G.Adj a z) (big : 6 ≤ G.degree z) : z ∉ payers G a := by
    intro p
    have : z ∈ eligible G q := mem_filter.mpr ⟨payer_move p qz,big⟩
    simp [none] at this
  rcases four_links hn c h dq four qz dz with ⟨a,b,r,d,eq,L⟩|⟨big,all⟩
  · have ea : a ∈ asking G q := by simp [eq]
    have s := arrange dq four eq qz dz
    have := gt a ea
    apply this.not_ge
    have dv := (ask_data ea).1.1
    rcases L with l|⟨big,l⟩
    · exact at_most_two dv l.1 l.2.1 (by unfold FitsLinks at s; grind)
        (low_ne (ask_data (show b ∈ asking G q by simp [eq])).1.1)
        (low_ne (ask_data (show r ∈ asking G q by simp [eq])).1.1)
    · exact at_most_two dv l.1 l.2.1 (by unfold FitsLinks at s; grind)
        (low_ne (ask_data (show b ∈ asking G q by simp [eq])).1.1) (missing a l.2.1 big)
  · obtain ⟨a,e⟩ := card_pos.mp (show 0 < (asking G q).card by omega)
    exact missing a (all a e) (by omega) (big_at_low hn c h cov e (all a e) big)

end NineQuarters.Rule
