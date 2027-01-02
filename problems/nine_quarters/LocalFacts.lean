import problems.nine_quarters.Ports

open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z p : Fin n}

structure Star4 (G : SimpleGraph (Fin n)) (v x y z p : Fin n) : Prop where
  vx : G.Adj v x
  vy : G.Adj v y
  vz : G.Adj v z
  vp : G.Adj v p
  xy : x ≠ y
  xz : x ≠ z
  xp : x ≠ p
  yz : y ≠ z
  yp : y ≠ p
  zp : z ≠ p

omit [DecidableRel G.Adj] in
theorem Star4.rot (e : Star4 G v x y z p) : Star4 G v y z x p :=
  ⟨e.vy,e.vz,e.vx,e.vp,e.yz,e.xy.symm,e.yp,e.xz.symm,e.zp,e.xp⟩

omit [DecidableRel G.Adj] in
theorem Star4.swap (e : Star4 G v x y z p) : Star4 G v y x z p :=
  ⟨e.vy,e.vx,e.vz,e.vp,e.xy.symm,e.yz,e.yp,e.xz,e.xp,e.zp⟩

theorem star_exists (dv : G.degree v = 4) (vp : G.Adj v p) :
    ∃ x y z, Star4 G v x y z p := by
  have size : ((G.neighborFinset v).erase p).card = 3 := by
    rw [card_erase_of_mem ((mem_neighborFinset ..).mpr vp),card_neighborFinset_eq_degree,dv]
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp (show 2 < _ from size.ge)
  simp only [mem_erase,mem_neighborFinset] at hx hy hz
  exact ⟨x,y,z,hx.2,hy.2,hz.2,vp,xy,xz,hx.1,yz,hy.1,hz.1⟩

theorem Star4.row (e : Star4 G v x y z p) (dv : G.degree v = 4) : Row G v [x,y,z,p] := by
  have ne : ([x,y,z,p] : List _).Nodup := by simp [e.xy,e.xz,e.xp,e.yz,e.yp,e.zp]
  have sub : [x,y,z,p].toFinset ⊆ G.neighborFinset v := by
    intro t ht
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at ht
    rw [mem_neighborFinset]
    rcases ht with rfl|rfl|rfl|rfl
    · exact e.vx
    · exact e.vy
    · exact e.vz
    · exact e.vp
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,dv,List.toFinset_card_of_nodup ne]; exact le_rfl)
  refine ⟨ne, fun t => ?_⟩
  rw [← mem_neighborFinset,← eq,List.mem_toFinset]

def IsolatedAt (G : SimpleGraph (Fin n)) (v x : Fin n) :=
  ∀ u, G.Adj v u → ¬ G.Adj x u

theorem Star4.opposite (e : Star4 G v x y z p) (hn : 10 ≤ n)
    (h : TwoCyclic G) (dv : G.degree v = 4) (iso : IsolatedAt G v x) :
    G.Adj p y ∧ G.Adj p z := by
  obtain ⟨P,r⟩ := (e.row dv).ring hn h (by omega)
  have nx : ¬ P x := by
    intro f
    obtain ⟨t,ht,_,a,_⟩ := r.step _ f x
    exact iso t (((e.row dv).adj t).mpr ht) a
  have step (u) (hu : P u) (w) :
      ∃ t, (t = y ∨ t = z ∨ t = p) ∧ P t ∧ G.Adj u t ∧ t ≠ u ∧ t ≠ w := by
    obtain ⟨t,ht,pt,ut,tw⟩ := r.step _ hu w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    exact ⟨t,ht.resolve_left (fun f => nx (f ▸ pt)),pt,ut,ut.ne',tw⟩
  have pp : P p := by
    obtain ⟨u,hu,pu⟩ := r.start
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl
    · contradiction
    · obtain ⟨t,ht,pt,_,nt,nz⟩ := step _ pu z
      grind
    · obtain ⟨t,ht,pt,_,nt,ny⟩ := step _ pu y
      grind
    · exact pu
  obtain ⟨a,ha,_,pa,na,az⟩ := step _ pp z
  obtain ⟨b,hb,_,pb,nb,by'⟩ := step _ pp y
  grind

inductive NKind where
  | L | F | A | B | C | O

def Marked (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v x : Fin n) : NKind → Prop
  | .L => G.degree x = 4
  | .F => G.degree x = 5 ∧ ∃ t, G.Adj x t ∧ G.degree t = 3
  | .A => G.degree x = 6 ∧ ∃ t u w, t ≠ u ∧ t ≠ w ∧ u ≠ w ∧
      G.Adj x t ∧ G.Adj x u ∧ G.Adj x w ∧
      G.degree t = 3 ∧ G.degree u = 3 ∧ G.degree w = 3
  | .B => G.degree x = 6 ∧ ∃ t a b, G.Adj x t ∧ G.degree t = 3 ∧
      G.Adj t a ∧ G.degree a = 4 ∧ G.Adj t b ∧ G.degree b = 5
  | .C => G.degree x = 6 ∧ ∃ t a u, G.Adj x t ∧ G.degree t = 3 ∧
      G.Adj t a ∧ G.degree a = 4 ∧ G.Adj x u ∧ G.degree u = 3 ∧ t ≠ u
  | .O => G.degree x = 5 ∧ IsolatedAt G v x ∧ ∀ t, G.Adj x t → G.degree t ≠ 3

theorem mark_of_nonpayer (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (dv : G.degree v = 4) (away : ∀ S, Octa G S → v ∉ S)
    (vx : G.Adj v x) (u : Nonpayer G x) : ∃ i, Marked G v x i := by
  rcases u with l|f|a|b|d|⟨S,o,hx⟩
  · exact ⟨.L,l⟩
  · exact ⟨.F,f⟩
  · exact ⟨.A,a⟩
  · exact ⟨.B,b⟩
  · exact ⟨.C,d⟩
  · have out : v ∉ S ∪ boundary G S := by
      intro hv
      have := o.2.2.2 v ((mem_union.mp hv).resolve_left (away S o))
      omega
    refine ⟨.O,o.2.2.2 _ hx,(fun u vu => port_isolation hn c h o out hx vx vu),?_⟩
    intro t xt dt
    by_cases ht : t ∈ S ∪ boundary G S
    · rcases mem_union.mp ht with a|b
      · have := o.2.1 _ a
        omega
      · have := o.2.2.2 _ b
        omega
    · have := port_unique hn c h o hx out ht vx.symm xt
      subst t
      omega

theorem unequal_degrees {i j : ℕ} (a : G.degree x = i) (b : G.degree y = j)
    (d : i ≠ j) : x ≠ y := by
  rintro rfl
  exact d (a.symm.trans b)

theorem payer_ne {i : ℕ} (a : G.degree x = i) (b : 7 ≤ G.degree p)
    (d : i < 7) : x ≠ p := by
  rintro rfl
  omega

theorem outside_low (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (tx : G.Adj y x) (dy : G.degree y = 3) : v ≠ x := by
  rintro rfl
  exact nt _ tx.symm dy

theorem outside_five (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (xt : G.Adj x y) (dy : G.degree y = 3) : v ≠ x := by
  rintro rfl
  exact nt _ xt dy

end NineQuarters
