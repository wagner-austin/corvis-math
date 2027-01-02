import problems.nine_quarters.Local
open SimpleGraph Finset

namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

theorem TwoCyclic.one (h : TwoCyclic G) : OneCyclic G :=
  fun v => h {v} (singleton_nonempty _) (by simp)

theorem boundary_single (v : Fin n) :
    boundary G {v} = G.neighborFinset v := by
  ext w
  simp [boundary]
  exact fun a => a.ne'

theorem cover_size {S B : Finset (Fin n)} (h : ∀ v, v ∉ S → v ∈ B) :
    n ≤ S.card + B.card := by
  have sub : (univ : Finset (Fin n)) ⊆ S ∪ B := by
    intro v _
    exact mem_union.mpr (or_iff_not_imp_left.mpr (h v))
  simpa using (card_le_card sub).trans (card_union_le S B)

omit [DecidableRel G.Adj] in
theorem cycle_size {B : Finset (Fin n)}
    (h : ¬ (G.induce (↑B : Set (Fin n))).IsAcyclic) : 3 ≤ B.card := by
  obtain ⟨_,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  simpa [Nat.card_eq_fintype_card] using hp.three_le_length.trans hp.length_le_natCard

omit [DecidableRel G.Adj] in
theorem cycle_three {B : Finset (Fin n)}
    (h : ¬ (G.induce (↑B : Set (Fin n))).IsAcyclic) (size : B.card ≤ 3)
    {x y : Fin n} (a : x ∈ B) (b : y ∈ B) (ne : x ≠ y) : G.Adj x y := by
  obtain ⟨v,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  have len : p.length = 3 := by
    have up := hp.length_le_natCard
    simp [Nat.card_eq_fintype_card] at up
    exact le_antisymm (up.trans size) hp.three_le_length
  have e := p.adj_getVert_succ (i := 0) (by omega)
  have f := p.adj_getVert_succ (i := 1) (by omega)
  have g := p.adj_getVert_succ (i := 2) (by omega)
  have endp : p.getVert 3 = v := len ▸ p.getVert_length
  let u := (p.getVert 1).val
  let w := (p.getVert 2).val
  have vu : G.Adj v.val u := by simpa [u] using e
  have uw : G.Adj u w := f
  have wv : G.Adj w v.val := by rw [show 2+1 = 3 from rfl, endp] at g; exact g
  have eq : B = {v.val,u,w} := by
    symm
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact v.property
      · exact (p.getVert 1).property
      · exact (p.getVert 2).property
    · rw [card_eq_three.mpr ⟨_,_,_,vu.ne,wv.ne',uw.ne,rfl⟩]
      exact size
  rw [eq] at a b
  simp only [mem_insert,mem_singleton] at a b
  have := vu.symm
  have := uw.symm
  have := wv.symm
  grind

theorem at_least_three (hn : 5 ≤ n) (h : OneCyclic G) (v : Fin n) :
    3 ≤ G.degree v := by
  have hv := h v
  rw [boundary_single] at hv
  rcases hv with dom | cyc
  · have := cover_size dom
    rw [card_singleton, card_neighborFinset_eq_degree] at this
    omega
  · simpa using cycle_size cyc

theorem degree_three_triangle (hn : 5 ≤ n) (h : OneCyclic G)
    {v x y : Fin n} (d : G.degree v = 3) (a : G.Adj v x) (b : G.Adj v y)
    (ne : x ≠ y) : G.Adj x y := by
  have hv := h v
  rw [boundary_single] at hv
  rcases hv with dom | cyc
  · have := cover_size dom
    rw [card_singleton, card_neighborFinset_eq_degree] at this
    omega
  · exact cycle_three cyc (by simp [d]) (by simpa using a) (by simpa using b) ne

omit [DecidableRel G.Adj] in
theorem propagate (c : ThreeConnected G) {D : Finset (Fin n)} (hd : D.card ≤ 2)
    {P : Fin n → Prop} {v : Fin n} (hv : v ∉ D) (base : P v)
    (step : ∀ a b, a ∉ D → b ∉ D → P a → G.Adj a b → P b) :
    ∀ w, w ∉ D → P w := by
  intro w hw
  let H := G.induce {x | x ∉ D}
  have reach : H.Reachable ⟨v,hv⟩ ⟨w,hw⟩ := (c D hd).preconnected _ _
  suffices ∀ x : {x | x ∉ D}, Relation.ReflTransGen H.Adj ⟨v,hv⟩ x → P x.val from
    this _ ((H.reachable_iff_reflTransGen ..).mp reach)
  intro x path
  induction path with
  | refl => exact base
  | @tail y z _ hyz ih => exact step _ _ y.property z.property ih hyz

theorem other_two {v x : Fin n} (d : G.degree v = 3) (a : G.Adj v x) :
    ∃ y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.neighborFinset v = {x,y,z} := by
  have hx := (G.mem_neighborFinset v x).mpr a
  have hc : ((G.neighborFinset v).erase x).card = 2 := by
    rw [card_erase_of_mem hx, card_neighborFinset_eq_degree, d]
  obtain ⟨y,z,hyz,eq⟩ := card_eq_two.mp hc
  have hnot := notMem_erase x (G.neighborFinset v)
  rw [eq] at hnot
  simp only [mem_insert, mem_singleton, not_or] at hnot
  exact ⟨y,z,hnot.1,hnot.2,hyz,by rw [← eq,insert_erase hx]⟩

theorem all_three {v x y z : Fin n} (d : G.degree v ≤ 3)
    (a : G.Adj v x) (b : G.Adj v y) (f : G.Adj v z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    G.neighborFinset v = {x,y,z} := by
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rw [mem_neighborFinset]
    rcases hu with rfl | rfl | rfl <;> assumption
  · rw [card_neighborFinset_eq_degree, card_eq_three.mpr ⟨_,_,_,xy,xz,yz,rfl⟩]
    exact d

theorem no_adjacent_three (hn : 5 ≤ n) (c : ThreeConnected G) (h : OneCyclic G)
    {v x : Fin n} (d : G.degree v = 3) (a : G.Adj v x) : 4 ≤ G.degree x := by
  by_contra! low
  obtain ⟨y,z,xy,xz,yz,N⟩ := other_two d a
  have b : G.Adj v y := by rw [← mem_neighborFinset,N]; simp
  have f : G.Adj v z := by rw [← mem_neighborFinset,N]; simp
  have X := all_three (by omega : G.degree x ≤ 3) a.symm
    (degree_three_triangle hn h d a b xy) (degree_three_triangle hn h d a f xz)
    b.ne f.ne yz
  have reach := propagate c (D := {y,z}) (P := fun t => t ∈ ({v,x} : Finset (Fin n)))
    (by simp [yz]) (v := v) (by simp [b.ne,f.ne]) (by simp) (by
      intro u t _ ht hu adj
      rw [← mem_neighborFinset] at adj
      simp only [mem_insert, mem_singleton] at hu ht ⊢
      rcases hu with rfl|rfl
      · rw [N] at adj
        simp only [mem_insert, mem_singleton] at adj
        tauto
      · rw [X] at adj
        simp only [mem_insert, mem_singleton] at adj
        tauto)
  have small := cover_size (B := {v,x}) reach
  rw [card_pair yz,card_pair a.ne] at small
  omega

theorem three_high_or_join (hn : 5 ≤ n) (c : ThreeConnected G) (h : OneCyclic G) :
    (∀ v, 3 ≤ ((G.neighborFinset v).filter (fun w => 4 ≤ G.degree w)).card) ∨
      TriangleJoin G := by
  classical
  by_cases good : ∀ v, 3 ≤ ((G.neighborFinset v).filter (fun w => 4 ≤ G.degree w)).card
  · exact .inl good
  right
  push Not at good
  obtain ⟨v,small⟩ := good
  let D := (G.neighborFinset v).filter (fun w => 4 ≤ G.degree w)
  let T := insert v D
  have sd : D.card ≤ 2 := by unfold D; omega
  have st : T.card ≤ 3 := (card_insert_le _ _).trans (by omega)
  have vd : v ∉ D := by simp [D]
  have common (x : Fin n) (a : G.Adj v x) (xd : x ∉ D) : G.neighborFinset x = T := by
    have dx : G.degree x = 3 := by
      have ge := at_least_three hn h x
      have lt : ¬ 4 ≤ G.degree x := fun hx => xd (mem_filter.mpr ⟨by simpa using a,hx⟩)
      omega
    apply eq_of_subset_of_card_le _ (by rw [card_neighborFinset_eq_degree,dx]; exact st)
    intro y hy
    rw [mem_neighborFinset] at hy
    by_cases vy : v = y
    · exact mem_insert.mpr (.inl vy.symm)
    have e := degree_three_triangle hn h dx a.symm hy vy
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨by simpa using e,
      no_adjacent_three hn c h dx hy⟩))
  obtain ⟨x,hx,xd⟩ : ∃ x ∈ G.neighborFinset v, x ∉ D := by
    by_contra! bad
    have le := card_le_card (show G.neighborFinset v ⊆ D from fun w hw => bad w hw)
    rw [card_neighborFinset_eq_degree] at le
    have := at_least_three hn h v
    omega
  rw [mem_neighborFinset] at hx
  have N := common x hx xd
  have dx : G.degree x = T.card := by rw [← card_neighborFinset_eq_degree,N]
  have size : T.card = 3 := by have := at_least_three hn h x; omega
  have clique (a b : Fin n) (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) : G.Adj a b := by
    rw [← N,mem_neighborFinset] at ha hb
    exact degree_three_triangle hn h (dx.trans size) ha hb ne
  have reach := propagate c sd vd (P := fun y => y = v ∨ G.Adj v y) (.inl rfl) (by
    intro a b ad bd ha ab
    rcases ha with rfl | va
    · exact .inr ab
    rw [← mem_neighborFinset, common a va ad] at ab
    exact .inl ((mem_insert.mp ab).resolve_right bd))
  have outside (y : Fin n) (hy : y ∉ T) (z : Fin n) : G.Adj y z ↔ z ∈ T := by
    simp only [T, mem_insert,not_or] at hy
    have vy := (reach y hy.2).resolve_left hy.1
    rw [← mem_neighborFinset,common y vy hy.2]
  refine ⟨T,size,fun a b => ⟨fun ab => ⟨ab.ne, ?_⟩, ?_⟩⟩
  · exact or_iff_not_imp_left.mpr fun ha => (outside a ha b).mp ab
  · rintro ⟨ne,atleast⟩
    by_cases ha : a ∈ T
    · by_cases hb : b ∈ T
      · exact clique a b ha hb ne
      · exact ((outside b hb a).mpr ha).symm
    · exact (outside a ha b).mpr (atleast.resolve_left ha)

theorem pair_triangle (hn : 6 ≤ n) (h : TwoCyclic G)
    {a b : Fin n} (ab : G.Adj a b) (db : G.degree b = 4)
    (sub : ∀ t, G.Adj a t → t ≠ b → G.Adj b t)
    {x y : Fin n} (bx : G.Adj b x) (by' : G.Adj b y)
    (xa : x ≠ a) (ya : y ≠ a) (xy : x ≠ y) : G.Adj x y := by
  have eq : boundary G {a,b} = (G.neighborFinset b).erase a := by
    ext t
    simp only [boundary,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
      mem_erase,mem_neighborFinset,not_or,exists_eq_or_imp,exists_eq_left]
    refine ⟨fun ⟨⟨x,y⟩,e⟩ => ⟨x,e.elim (fun z => sub t z y) id⟩, ?_⟩
    exact fun ⟨x,z⟩ => ⟨⟨x,z.ne'⟩,.inr z⟩
  have size : ((G.neighborFinset b).erase a).card = 3 := by
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr ab.symm),
      card_neighborFinset_eq_degree,db]
  have hb := h {a,b} (by simp) (by rw [card_pair ab.ne])
  rw [eq] at hb
  rcases hb with dom | cyc
  · have := cover_size dom
    rw [size, card_pair ab.ne] at this
    omega
  · exact cycle_three cyc size.le (by simp [xa,bx]) (by simp [ya,by']) xy

theorem no_two_four (hn : 6 ≤ n) (h : TwoCyclic G)
    {v x y : Fin n} (dv : G.degree v = 3) (vx : G.Adj v x) (vy : G.Adj v y)
    (ne : x ≠ y) (dx : G.degree x = 4) (dy : G.degree y = 4) : False := by
  have clique := fun {s t} => @degree_three_triangle n G _ (by omega) h.one v s t dv
  have xy := clique vx vy ne
  have first := @pair_triangle n G _ hn h v x vx dx
    (fun _ e tb => clique vx e tb.symm)
  have sub (t) (xt : G.Adj x t) (ty : t ≠ y) : G.Adj y t := by
    by_cases tv : t = v
    · exact tv.symm ▸ vy.symm
    · exact first xy xt vy.ne' tv ty.symm
  have incl : G.neighborFinset y ⊆ insert v ((G.neighborFinset v).erase y) := by
    intro t ht
    rw [mem_neighborFinset] at ht
    by_cases tv : t = v
    · exact mem_insert.mpr (.inl tv)
    refine mem_insert.mpr (.inr (mem_erase.mpr ⟨ht.ne', (G.mem_neighborFinset v t).mpr ?_⟩))
    by_cases tx : t = x
    · exact tx.symm ▸ vx
    · exact pair_triangle hn h xy dy sub vy.symm ht vx.ne tx (Ne.symm tv)
  have le := (card_le_card incl).trans (card_insert_le _ _)
  rw [card_neighborFinset_eq_degree,dy,card_erase_of_mem ((G.mem_neighborFinset v y).mpr vy),
    card_neighborFinset_eq_degree,dv] at le
  omega

theorem two_five (hn : 6 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    {v : Fin n} (d : G.degree v = 3) :
    2 ≤ ((G.neighborFinset v).filter (fun w => 5 ≤ G.degree w)).card := by
  by_contra! bad
  have sum := card_filter_add_card_filter_not (s := G.neighborFinset v) (fun w => 5 ≤ G.degree w)
  rw [card_neighborFinset_eq_degree,d] at sum
  have two : 1 < ((G.neighborFinset v).filter (fun w => ¬ 5 ≤ G.degree w)).card := by omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp two
  simp only [mem_filter,mem_neighborFinset] at hx hy
  have hi := no_adjacent_three (by omega) c h.one d hx.1
  have hj := no_adjacent_three (by omega) c h.one d hy.1
  exact no_two_four hn h d hx.1 hy.1 ne (by omega) (by omega)

end NineQuarters
