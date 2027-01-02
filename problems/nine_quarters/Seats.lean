import problems.nine_quarters.Full
import problems.nine_quarters.Covered
import problems.nine_quarters.Six
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z t u a b d e f : Fin n}

structure Free (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a : Fin n) : Prop where
  edge : G.Adj v a
  deg : 4 ≤ G.degree a
  nt : ∀ t, G.Adj a t → G.degree t ≠ 3

structure Paid (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a : Fin n) : Prop where
  ord : ordinary G a
  full : fullPayer G a v

structure Five (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a : Fin n) : Prop extends Free G v a where
  degree : G.degree a = 5
  away : outside G a

theorem Paid.free (p : Paid G v a) : Free G v a :=
  ⟨(payer_adj (full_mem p.full)).symm,p.ord.1.ge,noT p.ord.2.2.1⟩

theorem Paid.noV (p : Paid G v a) (q : Five G v x) : ¬ G.Adj a x := by
  intro ax
  have nt : ts G x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t mt
    exact q.nt t (ts_edge mt).1 (ts_edge mt).2
  exact full_no_five p.full ax q.edge q.degree q.away nt

theorem lowDegree (p : Nonpayer G x) : G.degree x ≤ 6 := by
  rcases p with l|⟨d,_⟩|⟨d,_⟩|⟨d,_⟩|⟨d,_⟩|⟨S,o,m⟩
  all_goals first | omega | have := o.2.2.2 x m; omega

def More (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t y : Fin n) : Prop :=
  ∃ s, t ≠ s ∧ G.Adj y s ∧ G.degree s = 3

def Double (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) : Prop :=
  ∃ x y, G.Adj t x ∧ G.degree x = 4 ∧ G.Adj t y ∧ G.degree y = 6 ∧ More G t y

def Lone (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) : Prop :=
  ∃ x y, G.Adj t x ∧ G.degree x = 4 ∧ G.Adj t y ∧ G.degree y = 6 ∧ ¬ More G t y

theorem dichotomy (p : D G t 6) : Double G t ∨ Lone G t := by
  obtain ⟨x,y,r,s,u,f⟩ := p
  by_cases m : More G t y
  · exact .inl ⟨x,y,r,s,u,f,m⟩
  · exact .inr ⟨x,y,r,s,u,f,m⟩

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem Paid.two (dv : G.degree v = 8) (p : Paid G v a) :
    ∀ y z, y ≠ z → y ≠ v → z ≠ v → G.Adj a y → G.Adj a z → G.Adj v y ∨ G.Adj v z := by
  intro y z yz yv zv ay az
  by_contra! bad
  let s := G.neighborFinset a ∩ G.neighborFinset v
  have sz : 2 ≤ s.card := (full_link hn c h (covered hn c h) (by omega) p.ord p.full).1
  have sub : s ⊆ G.neighborFinset a \ {y,z,v} := by
    intro w m
    obtain ⟨ma,mv⟩ := mem_inter.mp m
    rw [mem_neighborFinset] at mv
    exact mem_sdiff.mpr ⟨ma,by simp only [mem_insert,mem_singleton]; grind⟩
  have k : ({y,z,v} : Finset _) ⊆ G.neighborFinset a := by
    simp [insert_subset_iff,ay,az,p.free.edge.symm]
  have := card_le_card sub
  have len : ({y,z,v} : Finset _).card = 3 := card_eq_three.mpr ⟨_,_,_,yz,yv,zv,rfl⟩
  rw [card_sdiff_of_subset k,card_neighborFinset_eq_degree,p.ord.1,len] at this
  omega

theorem Paid.no7 (p : Paid G v a) (dt : G.degree t = 3) (vt : G.Adj v t)
    (tx : G.Adj t x) (dv : G.degree v = 8) (dx : G.degree x = 7) : ¬ G.Adj a x := by
  intro ax
  have vx := tri hn h dt vt.symm tx (by grind)
  have := lowDegree (covered hn c h a p.ord x ax (full_miss p.full ax vx))
  omega

theorem Paid.no6 (p : Paid G v a) (dt : G.degree t = 3) (vt : G.Adj v t)
    (tx : G.Adj t x) (dv : G.degree v = 8) (dx : G.degree x = 6) (k : ¬ More G t x) :
    ¬ G.Adj a x := by
  intro ax
  have vx := tri hn h dt vt.symm tx (by grind)
  have np := covered hn c h a p.ord x ax (full_miss p.full ax vx)
  have only (s) (xs : G.Adj x s) (ds : G.degree s = 3) : t = s :=
    Classical.byContradiction fun ne => k ⟨s,ne,xs,ds⟩
  rcases np with l|⟨d,_⟩|⟨_,s,r,w,sr,_,_,xs,xr,_,ds,dr,_⟩|
    ⟨_,s,b,y,xs,ds,sb,db,sy,dy⟩|⟨_,s,b,r,xs,ds,_,_,xr,dr,sr⟩|⟨S,o,m⟩
  · omega
  · omega
  · exact sr ((only s xs ds).symm.trans (only r xr dr))
  · have eq := only s xs ds
    subst s
    have sub : ({v,x,b,y} : Finset _) ⊆ G.neighborFinset t := by simp [insert_subset_iff,vt.symm,tx,sb,sy]
    have len : ({v,x,b,y} : Finset _).card = 4 := by
      simp [show v ≠ x by grind,show v ≠ b by grind,show v ≠ y by grind,
        show x ≠ b by grind,show x ≠ y by grind,show b ≠ y by grind]
    have := card_le_card sub
    rw [len,card_neighborFinset_eq_degree,dt] at this
    omega
  · exact sr ((only s xs ds).symm.trans (only r xr dr))
  · have := o.2.2.2 x m
    omega

theorem Paid.cap (pa : Paid G v a) (pb : Paid G v b) (pd : Paid G v d)
    (pe : Paid G v e) (pf : Paid G v f) (nd : [a,b,d,e,f].Nodup) :
    ∀ y, v ≠ y → G.Adj a y → G.Adj b y → G.Adj d y → G.Adj e y → G.Adj f y → False := by
  intro y vy ay byy dy ey fy
  let s : Finset _ := {a,b,d,e,f}
  have size : s.card = 5 := by simpa [s] using List.toFinset_card_of_nodup nd
  have mem (u) (m : u ∈ s) : Paid G v u ∧ G.Adj y u := by
    simp only [s,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨by assumption,by apply Adj.symm; assumption⟩
  have sub : s ⊆ lows G y := fun u m => mem_filter.mpr
    ⟨(mem_neighborFinset ..).mpr (mem u m).2,(mem u m).1.ord.1⟩
  have low := card_le_card sub
  rw [size] at low
  have large : 6 ≤ G.degree y := by
    by_cases k : G.degree y = 5
    · have l : (lows G y).card ≤ 4 := five_lows hn c h k
      omega
    have le := card_le_card (show lows G y ⊆ G.neighborFinset y from filter_subset _ _)
    rw [card_neighborFinset_eq_degree] at le
    omega
  have np : Nonpayer G y := by
    apply covered hn c h a pa.ord y ay
    rcases pa.full with eq|⟨_,q,dq,eq,_⟩
    · simp [eq,vy.symm]
    · simp [eq,vy.symm,show y ≠ q by grind]
  have ex : ∃ t, G.Adj y t ∧ G.degree t = 3 := by
    rcases np with k|⟨k,_⟩|⟨_,t,u,w,_,_,_,r,_,_,dt,_⟩|
      ⟨_,t,u,w,r,dt,_⟩|⟨_,t,u,w,r,dt,_⟩|⟨S,o,m⟩
    all_goals first | omega | exact ⟨_,r,dt⟩ | have := o.2.2.2 y m; omega
  obtain ⟨t,yt,dt⟩ := ex
  obtain ⟨x,z,yx,_,_,row⟩ := other_two dt yt.symm
  have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have nt : t ∉ s := fun m => by have := (mem t m).1.ord.1; omega
  have nx : x ∉ s := fun m => (mem x m).1.free.nt t tx.symm dt
  have upper := lowDegree np
  have inc : insert t (insert x s) ⊆ G.neighborFinset y := by
    simp only [insert_subset_iff,mem_neighborFinset]
    exact ⟨yt,tri hn h dt yt.symm tx yx,fun u m => (mem_neighborFinset ..).mpr (mem u m).2⟩
  have := card_le_card inc
  rw [card_insert_of_notMem (by simp [tx.ne,nt]),card_insert_of_notMem nx,size,
    card_neighborFinset_eq_degree] at this
  omega

end NineQuarters.Rule.Eight
