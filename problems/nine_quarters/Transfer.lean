import problems.nine_quarters.Base
open Finset SimpleGraph
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v : Fin n} {S L : List (Fin n)}

structure Row (G : SimpleGraph (Fin n)) (v : Fin n) (L : List (Fin n)) : Prop where
  nd : L.Nodup
  adj : ∀ w, G.Adj v w ↔ w ∈ L

theorem completeRow (v : Fin n) (L : List (Fin n)) (k : ℕ)
    (d : G.degree v = L.length + k) (nd : L.Nodup) (a : ∀ w ∈ L, G.Adj v w) :
    ∃ R : List (Fin n), R.length = k ∧ Row G v (L ++ R) := by
  have sub : L.toFinset ⊆ G.neighborFinset v := by
    intro w hw
    exact (mem_neighborFinset ..).mpr (a w (List.mem_toFinset.mp hw))
  let D := G.neighborFinset v \ L.toFinset
  refine ⟨D.toList, ?_, ?_, ?_⟩
  · simp [D, card_sdiff_of_subset sub, List.toFinset_card_of_nodup nd, d]
  · refine List.nodup_append.mpr ⟨nd, nodup_toList _, ?_⟩
    rintro x hx y hy rfl
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)
  · intro w
    have : w ∈ L → G.Adj v w := a w
    simp only [D, List.mem_append,mem_toList,mem_sdiff,mem_neighborFinset,List.mem_toFinset]
    tauto

omit [DecidableRel G.Adj] in
theorem Row.edge (r : Row G v L) (i : ℕ) (hi : i < L.length) : G.Adj v (L.get ⟨i,hi⟩) :=
  (r.adj _).mpr (L.get_mem _)

omit [DecidableRel G.Adj] in
theorem Row.ne (r : Row G v L) (i j : ℕ) (hi : i < L.length) (hj : j < L.length)
    (ne : i ≠ j) : L.get ⟨i,hi⟩ ≠ L.get ⟨j,hj⟩ :=
  fun eq => ne (congrArg Fin.val (r.nd.get_inj_iff.mp eq))

def Span (G : SimpleGraph (Fin n)) (S L : List (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ L

omit [DecidableRel G.Adj] in
theorem Row.span (r : Row G v L) : Span G [v] L := by
  intro x hx y a
  obtain rfl : x = v := by simpa using hx
  exact (r.adj y).mp a

omit [DecidableRel G.Adj] in
theorem Row.add {R : List (Fin n)} (r : Row G v R) (s : Span G S L) :
    Span G (v :: S) (R ++ L) := by
  intro x hx y a
  rw [List.mem_append]
  rcases List.mem_cons.mp hx with rfl | h
  · exact .inl ((r.adj _).mp a)
  · exact .inr (s _ h _ a)

theorem Span.sub (s : Span G S L) : boundary G S.toFinset ⊆ L.toFinset := by
  intro z hz
  obtain ⟨_,_,u,hu,az⟩ := mem_filter.mp hz
  exact List.mem_toFinset.mpr (s u (List.mem_toFinset.mp hu) _ az)

theorem Span.exit (s : Span G S L) (c : ThreeConnected G)
    (ne : S ≠ []) (sz : S.length + 2 < n) (p q : Fin n) :
    ∃ z ∈ L, z ∉ S ∧ z ≠ p ∧ z ≠ q := by
  by_contra! none
  let D := boundary G S.toFinset
  have bound : D ⊆ {p,q} := by
    intro z hz
    have out := (mem_filter.mp hz).2.1
    have a := none z (List.mem_toFinset.mp (s.sub hz)) (by simpa using out)
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr a
  have sd := (card_le_card bound).trans card_le_two
  obtain ⟨x,hx⟩ := S.exists_mem_of_ne_nil ne
  have xin := List.mem_toFinset.mpr hx
  have xd : x ∉ D := fun hx => (mem_filter.mp hx).2.1 xin
  have reach := propagate c sd xd (P := fun t => t ∈ S.toFinset) xin (by
    intro a b _ hb ha e
    by_contra no
    exact hb (mem_filter.mpr ⟨mem_univ _,no,a,ha,e⟩))
  have := (cover_size reach).trans (Nat.add_le_add sd S.toFinset_card_le)
  omega

structure RingSet (G : SimpleGraph (Fin n)) (S L : List (Fin n)) (P : Fin n → Prop) : Prop where
  start : ∃ x ∈ L, P x
  outside : ∀ x, P x → x ∉ S
  step : ∀ x, P x → ∀ k, ∃ y ∈ L, P y ∧ G.Adj x y ∧ y ≠ k

theorem Span.ofCycle (s : Span G S L)
    (cyc : ¬ (G.induce (↑(boundary G S.toFinset) : Set (Fin n))).IsAcyclic) :
    ∃ P, RingSet G S L P := by
  let B := boundary G S.toFinset
  obtain ⟨u,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp cyc
  let P := fun v : Fin n => ∃ a : (↑B : Set (Fin n)), a ∈ p.support ∧ a.val = v
  refine ⟨P, ⟨u.val,List.mem_toFinset.mp (s.sub u.property),u,p.start_mem_support,rfl⟩, ?_, ?_⟩
  · rintro _ ⟨a,_,rfl⟩ ha
    exact (mem_filter.mp a.property).2.1 (List.mem_toFinset.mpr ha)
  · rintro _ ⟨a,ha,rfl⟩ k
    have showNext (b) (e : p.toSubgraph.Adj a b) (dif : b.val ≠ k) :
        ∃ y ∈ L, P y ∧ G.Adj a.val y ∧ y ≠ k :=
      ⟨b.val,List.mem_toFinset.mp (s.sub b.property),
        ⟨b,p.mem_verts_toSubgraph.mp e.snd_mem,rfl⟩,e.adj_sub,dif⟩
    obtain ⟨b,d,bd,eq⟩ := Set.ncard_eq_two.mp (hp.ncard_neighborSet_toSubgraph_eq_two ha)
    by_cases e : b.val = k
    · exact showNext d (show d ∈ p.toSubgraph.neighborSet a by simp [eq])
        (fun f => bd (Subtype.ext (e.trans f.symm)))
    · exact showNext b (show b ∈ p.toSubgraph.neighborSet a by simp [eq]) e

theorem allC {α : Type} {P : α → Prop} {x : α} {l : List α}
    (a : P x) (b : ∀ t ∈ l, P t) : ∀ t ∈ x :: l, P t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact a
  · exact b t h

theorem allZ {α : Type} {P : α → Prop} : ∀ t ∈ ([] : List α), P t := by simp

theorem deny {α : Type} {P : α → Prop} {l : List α} (e : ∃ x ∈ l, P x)
    (h : ∀ x ∈ l, ¬P x) : False := by
  obtain ⟨x,hx,p⟩ := e
  exact h x hx p

theorem combine {p q : Prop} (a : ¬p) (b : ¬q) : ¬(p ∨ q) := Or.rec a b

theorem leaf_info (hn : 10 ≤ n) (h : TwoCyclic G) (a b : Fin n)
    (v : {x : Fin n | x ∉ ({a,b} : Finset (Fin n))})
    (d : (G.induce {x | x ∉ ({a,b} : Finset (Fin n))}).degree v = 1) :
    G.degree v.val = 3 ∧ G.Adj a b ∧ G.Adj a v.val ∧ G.Adj b v.val ∧
    ∃ z, G.Adj v.val z ∧ G.Adj a z ∧ G.Adj b z := by
  obtain ⟨w,vw,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp d
  have sub : G.neighborFinset v.val ⊆ {a,b,w.val} := by
    intro y hy
    simp only [mem_insert, mem_singleton]
    by_cases ya : y = a
    · exact .inl ya
    by_cases yb : y = b
    · exact .inr (.inl yb)
    exact .inr (.inr (congrArg Subtype.val (uniq ⟨y,by simp [ya,yb]⟩
      ((G.mem_neighborFinset v.val y).mp hy))))
  have ge := at_least_three (by omega) h.one v.val
  have le : #({a,b,w.val} : Finset (Fin n)) ≤ 3 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_le_two 1)
  have eq := eq_of_subset_of_card_le sub (by simpa using le.trans ge)
  have dv : G.degree v.val = 3 := le_antisymm (by simpa using (card_le_card sub).trans le) ge
  have ab : a ≠ b := by
    intro e
    have t : ({a,b,w.val} : Finset (Fin n)) ⊆ {b,w.val} := by simp [e]
    have small := (card_le_card (sub.trans t)).trans card_le_two
    rw [card_neighborFinset_eq_degree] at small
    omega
  have va : G.Adj v.val a := by rw [← mem_neighborFinset,eq]; simp
  have vb : G.Adj v.val b := by rw [← mem_neighborFinset,eq]; simp
  have wa : w.val ≠ a ∧ w.val ≠ b := by simpa using w.property
  have tri := fun {x y} => @degree_three_triangle n G _ (by omega) h.one v.val x y dv
  exact ⟨dv,tri va vb ab,va.symm,vb.symm,w.val,vw,
    tri va vw wa.1.symm,tri vb vw wa.2.symm⟩

theorem pair_cycle (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (a b : Fin n) (bound : G.degree a + G.degree b ≤ n + 2) :
    ¬ (G.induce (↑(boundary G {a,b}) : Set (Fin n))).IsAcyclic := by
  rcases h {a,b} (by simp) card_le_two with dom | cyc
  · intro forest
    let D : Finset (Fin n) := {a,b}
    let V := {x | x ∉ D}
    have eq : (↑(boundary G {a,b}) : Set (Fin n)) = V :=
      Set.ext fun x => ⟨fun hx => (mem_filter.mp hx).2.1, dom x⟩
    rw [eq] at forest
    have tree : (G.induce V).IsTree := ⟨c D card_le_two,forest⟩
    have small : D.card ≤ 2 := card_le_two
    have : Nontrivial V := by
      apply Fintype.one_lt_card_iff_nontrivial.mp
      change 1 < Fintype.card {x : Fin n // ¬ x ∈ D}
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      omega
    obtain ⟨u,v,uv,du,dv⟩ := tree.exists_ne_and_degree_eq_one
    obtain ⟨tu,ab,au,bu,w,uw,aw,bw⟩ := leaf_info hn h a b u du
    obtain ⟨tv,_,av,bv,_⟩ := leaf_info hn h a b v dv
    have vw : v.val ≠ w := by
      have := no_adjacent_three (by omega) c h.one tu uw
      intro e
      rw [e] at tv
      omega
    have big : 3 ≤ #(G.neighborFinset a ∩ G.neighborFinset b) := by
      have size : #({u.val,v.val,w} : Finset (Fin n)) = 3 := card_eq_three.mpr
        ⟨u.val,v.val,w,fun e => uv (Subtype.ext e),uw.ne,vw,rfl⟩
      rw [← size]
      exact card_le_card (by simp [insert_subset_iff,au,bu,av,bv,aw,bw])
    have all : (univ : Finset (Fin n)) ⊆ G.neighborFinset a ∪ G.neighborFinset b := by
      intro x _
      simp only [mem_union,mem_neighborFinset]
      by_cases xa : x = a
      · exact .inr (xa.symm ▸ ab.symm)
      by_cases xb : x = b
      · exact .inl (xb.symm ▸ ab)
      obtain ⟨_,_,y,hy,e⟩ := mem_filter.mp (dom x (by simp [xa,xb]))
      rcases mem_insert.mp hy with rfl | hy
      · exact .inl e
      · rw [mem_singleton.mp hy] at e
        exact .inr e
    have total := card_le_card all
    rw [card_univ,Fintype.card_fin] at total
    have sum := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at sum
    omega
  · exact cyc

theorem Row.ring (r : Row G v L) (hn : 10 ≤ n) (h : TwoCyclic G)
    (d : G.degree v ≤ 6) : ∃ P, RingSet G [v] L P := by
  apply r.span.ofCycle
  rw [show [v].toFinset = ({v} : Finset (Fin n)) by ext; simp]
  exact pair_cycle_aux
  where
    pair_cycle_aux : ¬ (G.induce (↑(boundary G {v}) : Set (Fin n))).IsAcyclic := by
      rcases h {v} (by simp) (by simp) with dom | cyc
      · have := cover_size dom
        rw [boundary_single,card_singleton,card_neighborFinset_eq_degree] at this
        omega
      · exact cyc

theorem Row.ringPair {w : Fin n} {R : List (Fin n)} (r : Row G v L) (q : Row G w R)
    (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (d : G.degree v + G.degree w ≤ 12) : ∃ P, RingSet G [v,w] (L ++ R) P := by
  apply (r.add q.span).ofCycle
  rw [show [v,w].toFinset = ({v,w} : Finset (Fin n)) by ext; simp]
  exact pair_cycle hn c h v w (by omega)

theorem noMem {α : Type} {x : α} {l : List α} (h : x ∈ l)
    (f : ∀ y ∈ l, x ≠ y) : False := f _ h rfl

omit [DecidableRel G.Adj] in
theorem swapEdge {a b d : Fin n} (e : G.Adj a b) (h : b = d) : G.Adj a d := h ▸ e

theorem len0 {α : Type} {l : List α} (h : l.length = 0) : l = [] := List.length_eq_zero_iff.mp h

theorem lenS {α : Type} {k : ℕ} {l : List α} (h : l.length = k + 1) :
    ∃ a r, l = a :: r ∧ r.length = k := by
  obtain ⟨a,r,e,d⟩ := List.length_eq_succ_iff.mp h
  exact ⟨a,r,e.symm,d⟩

omit [DecidableRel G.Adj] in
theorem RingSet.block {P : Fin n → Prop} {R : List (Fin n)}
    (r : RingSet G S (L ++ R) P) (x : Fin n) (hx : P x) (k : Fin n)
    (l : ∀ y ∈ L, y ≠ k → ¬ (P y ∧ G.Adj x y))
    (u : ∀ y ∈ R, y ≠ k → ¬ (P y ∧ G.Adj x y ∧ y ∉ L)) : False := by
  obtain ⟨y,hy,py,a,d⟩ := r.step x hx k
  by_cases m : y ∈ L
  · exact l _ m d ⟨py,a⟩
  · exact u _ ((List.mem_append.mp hy).resolve_left m) d ⟨py,a,m⟩

omit [DecidableRel G.Adj] in
theorem RingSet.blockOne {P : Fin n → Prop}
    (r : RingSet G S L P) (x : Fin n) (hx : P x) (k : Fin n)
    (l : ∀ y ∈ L, y ≠ k → ¬ (P y ∧ G.Adj x y)) : False := by
  obtain ⟨y,hy,py,a,d⟩ := r.step x hx k
  exact l _ hy d ⟨py,a⟩

def OrderedBy (A R : List (Fin n)) : Prop :=
  ∀ (i j : ℕ) (hi : i+1 < R.length) (hj : j < A.length),
    R[i+1] = A[j] → R[i] ∈ A.take j

theorem sortedRow (v : Fin n) (L A : List (Fin n)) (k : ℕ)
    (d : G.degree v = L.length + k) (nd : L.Nodup) (ad : A.Nodup) (a : ∀ w ∈ L, G.Adj v w) :
    ∃ R : List (Fin n), R.length = k ∧ Row G v (L ++ R) ∧ OrderedBy A R := by
  obtain ⟨U,len,r⟩ := completeRow v L k d nd a
  let cmp := fun x y => decide (A.idxOf x ≤ A.idxOf y)
  let R := U.mergeSort cmp
  have perm : R.Perm U := List.mergeSort_perm _ _
  have pn := perm.append_left L
  have ndR := perm.nodup_iff.mpr r.nd.of_append_right
  refine ⟨R,perm.length_eq.trans len,⟨pn.nodup_iff.mpr r.nd,
    fun w => (r.adj w).trans pn.mem_iff.symm⟩,?_⟩
  have sorted : R.Pairwise (fun x y => cmp x y = true) := by
    apply List.pairwise_mergeSort
    · simpa [cmp] using (fun x y z (a : A.idxOf x ≤ A.idxOf y)
        (b : A.idxOf y ≤ A.idxOf z) => a.trans b)
    · simp [cmp,le_total]
  intro i j hi hj e
  have hi' : i < R.length := by omega
  have le : A.idxOf R[i] ≤ A.idxOf R[i+1] :=
    of_decide_eq_true (List.pairwise_iff_getElem.mp sorted i (i+1) hi' hi (by omega))
  rw [e, ad.idxOf_getElem j hj] at le
  have lt := le.trans_lt hj
  have ne : A.idxOf R[i] ≠ j := by
    intro eq
    have pe := List.getElem_idxOf lt
    have peq := congrArg A.get (Fin.ext eq : (⟨_,lt⟩ : Fin A.length) = ⟨j,hj⟩)
    have h : R[i] = R[i+1] := pe.symm.trans (peq.trans e.symm)
    have := ndR.getElem_inj_iff.mp h
    omega
  have bound : A.idxOf R[i] < (A.take j).length := by rw [List.length_take]; omega
  have mem := List.getElem_mem bound
  rwa [List.getElem_take,List.getElem_idxOf lt] at mem

end NineQuarters
