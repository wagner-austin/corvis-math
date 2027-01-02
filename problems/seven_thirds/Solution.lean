import problems.seven_thirds.Statement

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

omit [DecidableRel G.Adj] in
lemma edge {a b : V} (h : G.Adj a b) : a ≠ b ∧ G.Adj b a := ⟨h.ne,h.symm⟩

lemma Hyp.expand (H : Hyp G) (s : Finset V) (hs : s.Nonempty) (hc : s.card ≤ 5) :
    4 ≤ (boundary G s).card := by
  by_contra! h
  let B := boundary G s
  have hB : B.card ≤ 3 := by unfold B; omega
  have he : (s ∪ B).card < (univ : Finset V).card := by
    have := card_union_le s B
    have := H.big
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card he
  have hx' : x ∉ B := by simp [B,boundary,hx]
  rw [mem_union,not_or] at hy
  let X : {v // v ∉ B} := ⟨x,hx'⟩
  let Y : {v // v ∉ B} := ⟨y,hy.2⟩
  have hr := (H.conn B hB).preconnected X Y
  apply hy.1
  change Y.val ∈ s
  rw [reachable_iff_reflTransGen] at hr
  suffices ∀ Z : {v // v ∉ B}, Relation.ReflTransGen (G.induce {v | v ∉ B}).Adj X Z →
      Z.val ∈ s from this Y hr
  intro Z hZ
  induction hZ with
  | refl => exact hx
  | @tail v w _ adj ih =>
    by_contra hw
    exact w.property (mem_filter.mpr ⟨mem_univ _,hw,v.val,ih,induce_adj.mp adj⟩)

lemma Hyp.min (H : Hyp G) (v : V) : 4 ≤ G.degree v := by
  have eq : boundary G {v} = N v := by
    ext x
    simp [boundary,mem_neighborFinset]
    exact fun h => h.ne.symm
  simpa only [eq,card_neighborFinset_eq_degree] using
    H.expand {v} (singleton_nonempty _) (by simp)

def RingOn (G : SimpleGraph (Fin n)) (P : Fin n → Prop) : Prop :=
  (∃ x, P x) ∧ ∀ x, P x → ∃ y z, P y ∧ P z ∧ y ≠ z ∧ G.Adj x y ∧ G.Adj x z

lemma Hyp.ring (H : Hyp G) (a b : V) :
    ∃ P, RingOn G P ∧ ∀ x, P x → x ≠ a ∧ x ≠ b ∧ (A a x ∨ A b x) := by
  let S : Finset V := {a,b}
  let T := boundary G S
  have hT (v : V) : v ∈ T ↔ v ≠ a ∧ v ≠ b ∧ (A a v ∨ A b v) := by
    simp [T,boundary,S,and_assoc]
  have hS : S.Nonempty := ⟨a,by simp [S]⟩
  have hc : S.card ≤ 2 := by simpa using card_insert_le a ({b} : Finset V)
  rcases H.cyc S hS hc with dom|cyc
  · refine ⟨(· ∈ T), ⟨?_,?_⟩, fun x => (hT x).mp⟩
    · exact card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by decide : 0 < 4)
        (H.expand S hS (by omega)))
    intro x _
    have hdeg := H.min x
    have hcard : 1 < ((N x) \ S).card := by
      have := le_card_sdiff S (N x)
      rw [card_neighborFinset_eq_degree] at this
      omega
    obtain ⟨y,hy,z,hz,hne⟩ := Finset.one_lt_card.mp hcard
    simp only [mem_sdiff,mem_neighborFinset] at hy hz
    exact ⟨y,z,dom _ hy.2,dom _ hz.2,hne,hy.1,hz.1⟩
  · obtain ⟨v,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp cyc
    let P (x : V) := ∃ t : (↑T : Set V), t.val = x ∧ t ∈ p.support
    refine ⟨P, ⟨⟨v.val,v,rfl,p.start_mem_support⟩,?_⟩,?_⟩
    · rintro _ ⟨t,rfl,ht⟩
      have h := hp.ncard_neighborSet_toSubgraph_eq_two ht
      obtain ⟨y,hy,z,hz,ne⟩ := Set.one_lt_ncard_iff_nontrivial.mp
        (show 1 < (p.toSubgraph.neighborSet t).ncard by omega)
      change p.toSubgraph.Adj t y at hy
      change p.toSubgraph.Adj t z at hz
      exact ⟨y.val,z.val,⟨y,rfl,p.mem_verts_toSubgraph.mp hy.snd_mem⟩,
        ⟨z,rfl,p.mem_verts_toSubgraph.mp hz.snd_mem⟩,fun e => ne (Subtype.ext e),
        induce_adj.mp hy.adj_sub, induce_adj.mp hz.adj_sub⟩
    · rintro _ ⟨t,rfl,_⟩
      exact (hT _).mp t.property

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

section

lemma Hyp.cut (H : Hyp G) (s t : Finset V) (hn : s.Nonempty) (hs : s.card ≤ 5)
    (ht : t.card ≤ 3) (h : ∀ x ∈ s, ∀ y, A x y → y ∈ s ∨ y ∈ t) : False := by
  have hh : boundary G s ⊆ t := by
    intro y hy
    obtain ⟨_,ny,x,hx,ha⟩ := mem_filter.mp hy
    exact (h x hx y ha).resolve_left ny
  have := H.expand s hn hs
  have := card_le_card hh
  omega

lemma extra2 {v a b : V} (dv : 2 < D v) (_ha : A v a) (_hb : A v b) :
    ∃ u, A v u ∧ u ≠ a ∧ u ≠ b := by
  have hl : ({a,b} : Finset V).card ≤ 2 := by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b}) (t := N v) (by
    rw [card_neighborFinset_eq_degree]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hnu
  exact ⟨u,(G.mem_neighborFinset v _).mp hu,hnu⟩

lemma extra3 {v a b c : V} (dv : 3 < D v) (_ha : A v a) (_hb : A v b) (_hc : A v c) :
    ∃ u, A v u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c := by
  have hl : ({a,b,c} : Finset V).card ≤ 3 := by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b,c}) (t := N v) (by
    rw [card_neighborFinset_eq_degree]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hnu
  exact ⟨u,(G.mem_neighborFinset v _).mp hu,hnu⟩

lemma extra4 {v a b c d : V} (dv : 4 < D v) (_ha : A v a) (_hb : A v b) (_hc : A v c) (_hd : A v d) :
    ∃ u, A v u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := by
  have hl : ({a,b,c,d} : Finset V).card ≤ 4 := by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b,c,d}) (t := N v) (by
    rw [card_neighborFinset_eq_degree]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hnu
  exact ⟨u,(G.mem_neighborFinset v _).mp hu,hnu⟩

lemma full4 {v a b c d : V} (dv : D v = 4) (ha : A v a) (hb : A v b) (hc : A v c) (hd : A v d)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) : ∀ u, A v u → u = a ∨ u = b ∨ u = c ∨ u = d := by
  have sub : ({a,b,c,d} : Finset V) ⊆ N v := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rw [mem_neighborFinset]
    grind
  have num : ({a,b,c,d} : Finset V).card = 4 := by
    rcases ne with ⟨e0,e1,e2,e3,e4,e5⟩
    simp [e0,e1,e2,e3,e4,e5, card_insert_of_notMem]
  have eq := eq_of_subset_of_card_le sub (by rw [card_neighborFinset_eq_degree,num,dv])
  intro u hu
  have : u ∈ ({a,b,c,d} : Finset V) := eq.symm ▸ ((G.mem_neighborFinset v u).mpr hu)
  simpa only [mem_insert,mem_singleton] using this

lemma full5 {v a b c d e : V} (dv : D v = 5) (ha : A v a) (hb : A v b) (hc : A v c) (hd : A v d) (he : A v e)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) : ∀ u, A v u → u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e := by
  have sub : ({a,b,c,d,e} : Finset V) ⊆ N v := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rw [mem_neighborFinset]
    grind
  have num : ({a,b,c,d,e} : Finset V).card = 5 := by
    rcases ne with ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
    simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9, card_insert_of_notMem]
  have eq := eq_of_subset_of_card_le sub (by rw [card_neighborFinset_eq_degree,num,dv])
  intro u hu
  have : u ∈ ({a,b,c,d,e} : Finset V) := eq.symm ▸ ((G.mem_neighborFinset v u).mpr hu)
  simpa only [mem_insert,mem_singleton] using this

end

section

variable {P : Fin n → Prop} {a b c d : Fin n}
omit [DecidableRel G.Adj] in
lemma RingOn.escape (hp : RingOn G P) (a b : V) : ∃ v, P v ∧ v ≠ a ∧ v ≠ b := by
  obtain ⟨x,hx⟩ := hp.1
  obtain ⟨y,z,hy,hz,ne,e,f⟩ := hp.2 x hx
  have := e.ne
  have := f.ne
  by_contra! hf
  have hx1 := hf x hx
  have hy1 := hf y hy
  have hz1 := hf z hz
  grind

omit [DecidableRel G.Adj] in
lemma RingOn.tri (hp : RingOn G P) (h : ∀ v, P v → v = a ∨ v = b ∨ v = c) :
    A a b ∧ A b c ∧ A a c := by
  obtain ⟨x,hx,e,f⟩ := hp.escape b c
  obtain ⟨y,hy,g,i⟩ := hp.escape a c
  obtain ⟨p,q,r⟩ := hp.2 x hx
  obtain ⟨u,v,w⟩ := hp.2 y hy
  have h1 := h x hx
  have h2 := h y hy
  have h3 := h p r.1
  have h4 := h q r.2.1
  have h5 := h u w.1
  have h6 := h v w.2.1
  grind only [→ edge]

omit [DecidableRel G.Adj] in
lemma RingOn.peel (hp : RingOn G P) (a b : V)
    (h : ∀ v, P v → A a v → v = b) : ¬ P a := by
  intro ha
  obtain ⟨y,z,hy,hz,ne,e,f⟩ := hp.2 a ha
  exact ne ((h _ hy e).trans (h _ hz f).symm)

lemma Hyp.nr (H : Hyp G) (a : V) :
    ∃ P, RingOn G P ∧ ∀ x, P x → A a x := by
  obtain ⟨P,h,g⟩ := H.ring a a
  exact ⟨P,h,fun x hx => or_self_iff.mp (g x hx).2.2⟩

end

section

variable {a b c t x y z v : Fin n}

lemma Hyp.sep (H : Hyp G) (s : Finset V) (i j k : V) (hn : s.Nonempty) (hs : s.card ≤ 5)
    (h : ∀ u ∈ s, ∀ w, A u w → w ∈ s ∨ w = i ∨ w = j ∨ w = k) : False := by
  refine H.cut s {i,j,k} hn hs ?_ ?_
  · exact le_trans (card_insert_le _ _) (Nat.add_le_add_right
      (le_trans (card_insert_le _ _) (by simp)) 1)
  · simpa only [mem_insert,mem_singleton] using h

lemma Hyp.kpair (H : Hyp G)
    (ra : ∀ u, A a u → u = b ∨ u = c ∨ u = t ∨ u = x)
    (rb : ∀ u, A b u → u = a ∨ u = c ∨ u = t ∨ u = y)
    (rc : ∀ u, A c u → u = a ∨ u = b ∨ u = t ∨ u = z)
    (cz : A c z)
    (xz : x ≠ z) (yz : y ≠ z) :
    A t x ∧ A x y ∧ A t y := by
  obtain ⟨P,hp,h⟩ := H.ring a b
  have hc := hp.peel c t (by logic)
  apply hp.tri
  logic

lemma Hyp.frame (H : Hyp G) (da : D a = 4) (db : D b = 4) (dc : D c = 4)
    (ab : A a b) (ac : A a c) (bc : A b c) (at' : A a t) (bt : A b t) (ct : A c t)
    (ax : A a x) (xb : x ≠ b) (xc : x ≠ c) (xt : x ≠ t) :
    ∃ y z, A b y ∧ A c z ∧ A t x ∧ A t y ∧ A t z ∧ A x y ∧ A x z ∧
      y ≠ a ∧ y ≠ c ∧ y ≠ t ∧ z ≠ a ∧ z ≠ b ∧ z ≠ t ∧ y ≠ z := by
  obtain ⟨y,by',ya,yc,yt⟩ := extra3 (by omega : 3 < D b) ab.symm bc bt
  obtain ⟨z,cz,za,zb,zt⟩ := extra3 (by omega : 3 < D c) ac.symm bc.symm ct
  have ra := full4 da ab ac at' ax (by logic)
  have rb := full4 db ab.symm bc bt by' (by logic)
  have rc := full4 dc ac.symm bc.symm ct cz (by logic)
  have xy : x ≠ y := by
    intro he
    apply H.sep {a,b,c} t x z (by simp) (by small)
    close_cut
  have xz : x ≠ z := by
    intro he
    apply H.sep {a,b,c} t x y (by simp) (by small)
    close_cut
  have yz : y ≠ z := by
    intro he
    apply H.sep {a,b,c} t x y (by simp) (by small)
    close_cut
  obtain ⟨tx,exy,ty⟩ := H.kpair ra rb rc cz xz yz
  obtain ⟨_,exz,tz⟩ := H.kpair (a:=a) (b:=c) (c:=b) (x:=x) (y:=z) (z:=y)
    (t:=t) (by logic) (by logic) rb by' xy yz.symm
  exact ⟨y,z,by',cz,tx,ty,tz,exy,exz,ya,yc,yt,za,zb,zt,yz⟩

lemma Hyp.clique (H : Hyp G) (da : D a = 4) (db : D b = 4) (dc : D c = 4)
    (ab : A a b) (ac : A a c) (bc : A b c) (at' : A a t) (bt : A b t) (ct : A c t)
    (ax : A a x) (xb : x ≠ b) (xc : x ≠ c) (xt : x ≠ t) :
    6 ≤ D t ∧ D x ≠ 4 := by
  obtain ⟨y,z,by',cz,tx,ty,tz,exy,exz,ya,yc,yt,za,zb,zt,yz⟩ :=
    H.frame da db dc ab ac bc at' bt ct ax xb xc xt
  have ra := full4 da ab ac at' ax (by logic)
  have rb := full4 db ab.symm bc bt by' (by logic)
  have rc := full4 dc ac.symm bc.symm ct cz (by logic)
  constructor
  · have := H.min t
    by_contra! bad
    by_cases h : D t = 4
    · have h' := full4 h at'.symm bt.symm ct.symm tx (by logic)
      logic
    · have h' := full5 (by omega : D t = 5) at'.symm bt.symm ct.symm tx ty (by logic)
      logic
  · intro dx
    have rx := full4 dx ax.symm tx.symm exy exz (by logic)
    apply H.sep {a,b,c,x} t y z (by simp) (by small)
    close_cut

end

section

variable {a b c d v p q : Fin n}

def OutAt (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v p : Fin n) : Prop :=
  p ≠ v ∧ ¬ G.Adj v p ∧ ∃ x, G.Adj v x ∧ G.degree x = 4 ∧ G.Adj x p

lemma Hyp.noTri (H : Hyp G) (dv : D v = 4) (da : D a = 4) (db : D b = 4) (dc : D c = 4)
    (va : A v a) (vb : A v b) (vc : A v c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (i j k : V) (vi : A v i) (vj : A v j) (vk : A v k)
    (ij : A i j) (jk : A j k) (ik : A i k) : False := by
  obtain ⟨d,vd,nda,ndb,ndc⟩ := extra3 (by omega : 3 < D v) va vb vc
  have rv := full4 dv va vb vc vd (by logic)
  have bad : ∀ x y t, A v x → A v y → A v t → D x = 4 → D y = 4 →
      A x y → A y t → A x t → False := by
    intro x y t vx vy vt dx dy xy yt xt
    obtain ⟨w,vw,wx,wy,wt⟩ := extra3 (by omega : 3 < D v) vx vy vt
    have h := H.clique dv dx dy vx vy xy vt xt yt vw wx wy wt
    have rx := full4 dv vx vy vt vw (by logic)
    have e : D t ≠ 4 := by omega
    rcases h with ⟨_,e'⟩
    have := rx _ va
    have := rx _ vb
    have := rx _ vc
    grind
  by_cases di : D i = 4
  · by_cases dj : D j = 4
    · exact bad i j k vi vj vk di dj ij jk ik
    · exact bad i k j vi vk vj di (by logic) ik jk.symm ij
  · exact bad j k i vj vk vi (by logic) (by logic) jk ik.symm ij.symm

lemma Hyp.three (H : Hyp G) (dv : D v = 4) (da : D a = 4) (db : D b = 4) (dc : D c = 4)
    (va : A v a) (vb : A v b) (vc : A v c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    False := by
  obtain ⟨d,vd,nda,ndb,ndc⟩ := extra3 (by omega : 3 < D v) va vb vc
  have rv := full4 dv va vb vc vd (by logic)
  have ban := H.noTri dv da db dc va vb vc ab ac bc
  have allP (P : V → Prop) (hp : RingOn G P) (sub : ∀ u, P u → A v u) :
      ∀ x, A v x → P x := by
    intro x vx
    by_contra hx
    have ban3 : ∀ i j k, A v i → A v j → A v k →
        (∀ u, P u → u = i ∨ u = j ∨ u = k) → False := by
      intro i j k vi vj vk s
      obtain ⟨ij,jk,ik⟩ := hp.tri s
      exact ban i j k vi vj vk ij jk ik
    rcases rv x vx with rfl | rfl | rfl | rfl
    · exact ban3 b c d vb vc vd (by grind)
    · exact ban3 a c d va vc vd (by grind)
    · exact ban3 a b d va vb vd (by grind)
    · exact ban3 a b c va vb vc (by grind)
  clear ban
  have uniq (x : V) (vx : A v x) (dx : D x = 4) (p : V) (px : A x p)
      (pv : p ≠ v) (np : ¬ A v p) :
      ∀ z, A x z → z = v ∨ z = p ∨ A v z := by
    obtain ⟨P,hp,h⟩ := H.nr v
    obtain ⟨i,j,hi,hj,ne,xi,xj⟩ := hp.2 _ (allP P hp h _ vx)
    have := h _ hi
    have := h _ hj
    have rx := full4 dx vx.symm px xi xj (by logic)
    grind
  have pair (p : V) (out : OutAt G v p) :
      ∃ x y, x ≠ y ∧ A v x ∧ A v y ∧ D x = 4 ∧ D y = 4 ∧ A x p ∧ A y p := by
    obtain ⟨pv,np,x,vx,dx,xp⟩ := out
    have rx := uniq x vx dx p xp pv np
    obtain ⟨P,hp,h⟩ := H.ring v x
    have hpp : P p := by
      by_contra he
      have := allP P hp (by grind) x vx
      exact (h x this).2.1 rfl
    obtain ⟨i,j,hi,hj,ne,pi',pj⟩ := hp.2 _ hpp
    have vi : A v i := by logic
    have vj : A v j := by logic
    by_cases di : D i = 4
    · exact ⟨x,i,(h _ hi).2.1.symm,vx,vi,dx,di,xp,pi'.symm⟩
    · exact ⟨x,j,(h _ hj).2.1.symm,vx,vj,dx,by grind,xp,pj.symm⟩
  have two : ∃ p q, ∀ z, OutAt G v z → z = p ∨ z = q := by
    by_cases h : ∃ p, OutAt G v p
    · obtain ⟨p,hp⟩ := h
      by_cases hh : ∃ q, OutAt G v q ∧ q ≠ p
      · obtain ⟨q,hq,qp⟩ := hh
        refine ⟨p,q,?_⟩
        intro r hr
        obtain ⟨i,j,ij,vi,vj,di,dj,ip,jp⟩ := pair p hp
        obtain ⟨k,l,kl,vk,vl,dk,dl,kq,lq⟩ := pair q hq
        obtain ⟨u,w,uw,vu,vw,du,dw,ur,wr⟩ := pair r hr
        have separate (x y p q : V) (vx : A v x) (dx : D x = 4)
            (xp : A x p) (yq : A y q) (sp : OutAt G v p) (sq : OutAt G v q)
            (neq : q ≠ p) : x ≠ y := by
          rintro rfl
          exact (uniq x vx dx p xp sp.1 sp.2.1 q yq).elim sq.1
            (fun z => z.elim neq sq.2.1)
        by_contra! bad
        have a1 := separate i k p q vi di ip kq hp hq qp
        have a2 := separate i l p q vi di ip lq hp hq qp
        have b1 := separate j k p q vj dj jp kq hp hq qp
        have b2 := separate j l p q vj dj jp lq hp hq qp
        have e1 := separate i u p r vi di ip ur hp hr bad.1
        have e2 := separate j u p r vj dj jp ur hp hr bad.1
        have e3 := separate k u q r vk dk kq ur hq hr bad.2
        have e4 := separate l u q r vl dl lq ur hq hr bad.2
        have ru := full4 dv vi vj vk vl (by grind)
        exact (ru u vu).elim e1.symm (fun e => e.elim e2.symm (fun z => z.elim e3.symm e4.symm))
      · exact ⟨p,p,fun q hq => Or.inl (by by_contra he; exact hh ⟨q,hq,he⟩)⟩
    · exact ⟨v,v,fun q hq => (h ⟨q,hq⟩).elim⟩
  obtain ⟨p,q,pq⟩ := two
  have cover (x : V) (vx : A v x) (dx : D x = 4) (z : V) (xz : A x z) :
      z = v ∨ A v z ∨ z = p ∨ z = q := by
    by_cases zv : z = v
    · exact .inl zv
    by_cases vz : A v z
    · exact .inr (.inl vz)
    exact .inr (.inr (pq z ⟨zv,vz,x,vx,dx,xz⟩))
  have ha := cover a va da
  have hb := cover b vb db
  have hc := cover c vc dc
  by_cases dd : D d = 4
  · have hd := cover d vd dd
    apply H.sep {v,a,b,c,d} p q p (by simp) (by small)
    close_cut
  · apply H.sep {v,a,b,c} p q d (by simp) (by small)
    close_cut

end

section

lemma indic {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, if p i then (1:ℕ) else 0 := by
  rw [← sum_filter]
  simp

lemma splitDegree (H : Hyp G) (x : V) :
    (lows G x).card + (large G x).card + (fives G x).card = D x := by
  unfold lows large fives
  rw [← card_neighborFinset_eq_degree]
  simp only [indic, ← Finset.sum_add_distrib]
  conv_rhs => rw [show (N x).card = ∑ _ ∈ N x, (1:ℕ) by simp]
  apply Finset.sum_congr rfl
  intro i _
  have := H.min i
  split_ifs <;> omega

end

section

variable {v h a b c d x y z t p q r s : Fin n}

lemma Hyp.triple5 (H : Hyp G) (dh : D h = 5)
    (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (hx : A h x) (hy : A h y) (hz : A h z) (xy : A x y) (yz : A y z) (xz : A x z) : False := by
  obtain ⟨p,xp,py,pz,ph⟩ := extra3 (by omega : 3 < D x) xy xz hx.symm
  have := H.clique dx dy dz xy xz yz hx.symm hy.symm hz.symm xp py pz ph
  omega

lemma Hyp.path (H : Hyp G) (dh : D h = 5)
    (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (hx : A h x) (hy : A h y) (hz : A h z) (xy : A x y) (yz : A y z) (ne : x ≠ z) :
    False := by
  have xz := H.triple5 dh dx dy dz hx hy hz xy yz
  obtain ⟨t,yt,th,tx,tz⟩ := extra3 (by omega : 3 < D y) hy.symm xy.symm yz
  have ry := full4 dy hy.symm xy.symm yz yt (by logic)
  by_cases ht : A h t
  · obtain ⟨r,hr,rx,ry',rz,rt⟩ := extra4 (by omega : 4 < D h) hx hy hz ht
    have rh := full5 dh hx hy hz ht hr (by logic)
    obtain ⟨P,hp,sub⟩ := H.ring h y
    obtain ⟨i,hi,it,ir⟩ := hp.escape t r
    obtain ⟨u,w,hu,hw,uw,iu,iw⟩ := hp.2 i hi
    have either : i = x ∨ i = z := by grind
    have it' : A i t := by logic
    have ir' : A i r := by logic
    rcases either with rfl | rfl
    · have ri := full4 dx hx.symm xy it' ir' (by logic)
      apply H.sep {h,y,i} t r z (by simp) (by small)
      close_cut
    · have ri := full4 dz hz.symm yz.symm it' ir' (by logic)
      apply H.sep {h,y,i} t r x (by simp) (by small)
      close_cut
  · have xt : A x t ∧ A z t := by
      obtain ⟨P,hp,sub⟩ := H.nr y
      constructor
      · by_contra he
        have out := hp.peel x h (by logic)
        have hh := hp.tri (a:=h) (b:=t) (c:=z) (by grind)
        exact ht hh.1
      · by_contra he
        have out := hp.peel z h (by logic)
        have hh := hp.tri (a:=h) (b:=t) (c:=x) (by grind)
        exact ht hh.1
    obtain ⟨r,hr,rx,ry',rz⟩ := extra3 (by omega : 3 < D h) hx hy hz
    obtain ⟨s,hs,sx,sy,sz,sr⟩ := extra4 (by omega : 4 < D h) hx hy hz hr
    have rh := full5 dh hx hy hz hr hs (by logic)
    obtain ⟨p,xp,ph,py,pt⟩ := extra3 (by omega : 3 < D x) hx.symm xy xt.1
    obtain ⟨q,zq,qh,qy,qt⟩ := extra3 (by omega : 3 < D z) hz.symm yz.symm xt.2
    have rowx := full4 dx hx.symm xy xt.1 xp (by logic)
    have rowz := full4 dz hz.symm yz.symm xt.2 zq (by logic)
    obtain ⟨P,hp,sub⟩ := H.nr h
    have iny : P y := by
      by_contra ny
      have nx := hp.peel x p (by logic)
      have nz := hp.peel z q (by logic)
      obtain ⟨i,hi,_,_⟩ := hp.escape r s
      grind
    obtain ⟨i,j,hi,hj,ij,yi,yj⟩ := hp.2 y iny
    have px : P x := by logic
    have pz : P z := by logic
    have pp : P p := by
      by_contra np
      exact hp.peel x y (by logic) px
    have pq : P q := by
      by_contra nq
      exact hp.peel z y (by logic) pz
    have := sub p pp
    have := sub q pq
    apply H.sep {h,x,y,z} r s t (by simp) (by small)
    close_cut

end

section

variable {v h a b c d x y z t p q r s : Fin n}

lemma Hyp.spokes (H : Hyp G) (da : D a = 4) (db : D b = 4) (dc : D c = 4)
    (ab : A a b) (ac : A a c) (bc : A b c) (at' : A a t) (bt : A b t) (ct : A c t)
    (ax : A a x) (xb : x ≠ b) (xc : x ≠ c) (xt : x ≠ t) :
    ∃ y z, A x t ∧ A x y ∧ A x z ∧ y ≠ t ∧ z ≠ t ∧ y ≠ z ∧ D t ≠ 4 ∧ D y ≠ 4 ∧ D z ≠ 4 := by
  obtain ⟨y,z,by',cz,tx,ty,tz,exy,exz,ya,yc,yt,za,zb,zt,yz⟩ :=
    H.frame da db dc ab ac bc at' bt ct ax xb xc xt
  have dt := (H.clique da db dc ab ac bc at' bt ct ax xb xc xt).1
  exact ⟨y,z,tx.symm,exy,exz,yt,zt,yz,by omega,
    (H.clique db da dc ab.symm bc ac bt at' ct by' ya yc yt).2,
    (H.clique dc da db ac.symm bc.symm ab ct at' bt cz za zb zt).2⟩

lemma Hyp.isolated (H : Hyp G) (dh : D h = 5)
    (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (hx : A h x) (hy : A h y) (hz : A h z) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (dp : D p = 4) (dq : D q = 4) (xp : A x p) (xq : A x q) (pq : p ≠ q)
    (nhp : ¬ A h p) (nhq : ¬ A h q) : False := by
  obtain ⟨u,xu,uh,up,uq⟩ := extra3 (by omega : 3 < D x) hx.symm xp xq
  have rx := full4 dx hx.symm xp xq xu (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr x
  have out := hP.peel h u (by logic)
  obtain ⟨epq,qu,pu⟩ := hP.tri (a:=p) (b:=q) (c:=u) (by grind)
  obtain ⟨i,j,hu,hi,hj,iu,ju,ij,du,di,dj⟩ :=
    H.spokes dx dp dq xp xq epq xu pu qu hx.symm (by logic) (by logic) uh.symm
  have rh := full5 dh hx hy hz hu hi (by grind)
  have := rh j hj
  grind

lemma Hyp.shared (H : Hyp G) (dh : D h = 5) (dx : D x = 4) (dy : D y = 4)
    (dp : D p = 4) (hx : A h x) (hy : A h y) (xy : A x y)
    (xp : A x p) (yp : A y p) (nhp : ¬ A h p) : False := by
  obtain ⟨t,xt,th,ty,tp⟩ := extra3 (by omega : 3 < D x) hx.symm xy xp
  have rx := full4 dx hx.symm xy xp xt (by logic)
  obtain ⟨u,yu,uh,ux,up⟩ := extra3 (by omega : 3 < D y) hy.symm xy.symm yp
  have ry := full4 dy hy.symm xy.symm yp yu (by logic)
  obtain ⟨r,pr,px,py⟩ := extra2 (by omega : 2 < D p) xp.symm yp.symm
  obtain ⟨s,ps,sx,sy,sr⟩ := extra3 (by omega : 3 < D p) xp.symm yp.symm pr
  have rp := full4 dp xp.symm yp.symm pr ps (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr p
  have pt : A p t := by
    by_contra he
    have out := hP.peel x y (by logic)
    obtain ⟨yr,rs,ys⟩ := hP.tri (a:=y) (b:=r) (c:=s) (by grind)
    logic
  have pu : A p u := by
    by_contra he
    have out := hP.peel y x (by logic)
    obtain ⟨xr,rs,xs⟩ := hP.tri (a:=x) (b:=r) (c:=s) (by grind)
    logic
  apply H.sep {x,y,p} h r s (by simp) (by small)
  close_cut

end

section

variable {v h a b c d x y z t p q r s : Fin n}

lemma Hyp.distinct (H : Hyp G) (dh : D h = 5) (dx : D x = 4) (dy : D y = 4)
    (dp : D p = 4) (dq : D q = 4) (hx : A h x) (hy : A h y) (xy : A x y)
    (xp : A x p) (yq : A y q) (nhp : ¬ A h p) (nhq : ¬ A h q) (pq : p ≠ q) : False := by
  have npy : ¬ A p y := fun py => H.three dy dx dp dq xy.symm py.symm yq
    (by logic) (by logic) pq
  obtain ⟨t,xt,th,ty,tp⟩ := extra3 (by omega : 3 < D x) hx.symm xy xp
  have rx := full4 dx hx.symm xy xp xt (by logic)
  have dt : D t ≠ 4 := fun e => H.three dx dy dp e xy xp xt (by logic) ty.symm tp.symm
  have yt : A y t := by
    obtain ⟨P,hP,sub⟩ := H.nr x
    have out := hP.peel p t (by logic)
    exact (hP.tri (a:=h) (b:=y) (c:=t) (by grind)).2.1
  have ry := full4 dy hy.symm xy.symm yq yt (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have out := hP.peel h t (by logic)
  obtain ⟨pt,tq,epq⟩ := hP.tri (a:=p) (b:=t) (c:=q) (by grind)
  obtain ⟨r,pr,rx',rq,rt⟩ := extra3 (by omega : 3 < D p) xp.symm epq pt
  have rp := full4 dp xp.symm epq pt pr (by logic)
  obtain ⟨Q,hQ,sub'⟩ := H.nr p
  have out' := hQ.peel x t (by logic)
  obtain ⟨_,qr,_⟩ := hQ.tri (a:=t) (b:=q) (c:=r) (by grind)
  have rowq := full4 dq yq.symm epq.symm tq.symm qr (by logic)
  apply H.sep {x,y,p,q} h t r (by simp) (by small)
  close_cut

end

section

variable {v h a b c d x y z t p q r s : Fin n}

lemma Hyp.support (H : Hyp G) (dh : D h = 5)
    (dx : D x = 4) (dy : D y = 4) (dp : D p = 4)
    (hx : A h x) (hy : A h y)
    (xy : A x y) (xp : A x p) (nhp : ¬ A h p)
    (onlyX : ∀ i, A y i → D i = 4 → i = x) : ∃ t, A x t ∧ A h t ∧ A y t ∧ 6 ≤ D t := by
  have nyp : ¬ A y p := fun e => xp.ne (onlyX p e dp).symm
  obtain ⟨t,xt,th,ty,tp⟩ := extra3 (by omega : 3 < D x) hx.symm xy xp
  have rx := full4 dx hx.symm xy xp xt (by logic)
  have dt : D t ≠ 4 := fun e => H.three dx dy dp e xy xp xt (by logic) ty.symm tp.symm
  obtain ⟨ht,yt⟩ : A h t ∧ A y t := by
    obtain ⟨P,hP,sub⟩ := H.nr x
    have out := hP.peel p t (by logic)
    exact (hP.tri (a:=h) (b:=y) (c:=t) (by grind)).2.symm
  refine ⟨t,xt,ht,yt,?_⟩
  by_contra! lt
  have := H.min t
  have five : D t = 5 := by omega
  have ntp : ¬ A t p := fun e => H.path five dy dx dp yt.symm xt.symm e xy.symm xp (by logic)
  obtain ⟨u,yu,uh,ux,ut⟩ := extra3 (by omega : 3 < D y) hy.symm xy.symm yt
  have ry := full4 dy hy.symm xy.symm yt yu (by logic)
  have du : D u ≠ 4 := fun e => ux (onlyX u yu e)
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have out := hP.peel p u (by logic)
  obtain ⟨_,tu,hu⟩ := hP.tri (a:=h) (b:=t) (c:=u) (by grind)
  obtain ⟨z,hz,zx,zy,zt,zu⟩ := extra4 (by omega : 4 < D h) hx hy ht hu
  have rh := full5 dh hx hy hz ht hu (by logic)
  obtain ⟨Q,hQ,sub'⟩ := H.ring h y
  have out' := hQ.peel x t (by logic)
  obtain ⟨tz,_,_⟩ := hQ.tri (a:=t) (b:=z) (c:=u) (by grind)
  have rt := full5 five ht.symm xt.symm yt.symm tu tz (by logic)
  apply H.sep {h,t,x,y} p u z (by simp) (by small)
  close_cut

end

section

variable {v h a b c d x y z t p q r s : Fin n}

lemma Hyp.four5 (H : Hyp G) (dh : D h = 5) (da : D a = 5)
    (dx : D x = 4) (dy : D y = 4) (dv : D v = 4) (dz : D z = 4)
    (ha : A h a) (hx : A h x) (hy : A h y) (hv : A h v) (hz : A h z)
    (xv : x ≠ v) (yv : y ≠ v) (xz : x ≠ z) (yz : y ≠ z) (vz : v ≠ z)
    (ax : A a x) (ay : A a y) (xy : A x y) : False := by
  have rh := full5 dh ha hx hy hv hz (by logic)
  have nxv : ¬ A x v := fun e => H.path dh dy dx dv hy hx hv xy.symm e yv
  have nxz : ¬ A x z := fun e => H.path dh dy dx dz hy hx hz xy.symm e yz
  have nyv : ¬ A y v := fun e => H.path dh dx dy dv hx hy hv xy e xv
  have nyz : ¬ A y z := fun e => H.path dh dx dy dz hx hy hz xy e xz
  obtain ⟨p,xp,ph,pa,py⟩ := extra3 (by omega : 3 < D x) hx.symm ax.symm xy
  obtain ⟨q,yq,qh,qa,qx⟩ := extra3 (by omega : 3 < D y) hy.symm ay.symm xy.symm
  have rx := full4 dx hx.symm ax.symm xy xp (by logic)
  have ry := full4 dy hy.symm ay.symm xy.symm yq (by logic)
  have pq : p ≠ q := by
    intro e
    apply H.sep {x,y} h a p (by simp) (by small)
    close_cut
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have out := hP.peel h a (by logic)
  obtain ⟨ap,epq,aq⟩ := hP.tri (a:=a) (b:=p) (c:=q) (by grind)
  have ra := full5 da ha.symm ax ay ap aq (by logic)
  obtain ⟨Q,hQ,sub'⟩ := H.ring h x
  have oy := hQ.peel y a (by logic)
  have oa := hQ.peel a p (by logic)
  obtain ⟨evz,zp,vp⟩ := hQ.tri (a:=v) (b:=z) (c:=p) (by grind)
  obtain ⟨R,hR,sub''⟩ := H.ring h y
  have ox := hR.peel x a (by logic)
  have oa' := hR.peel a q (by logic)
  obtain ⟨_,zq,vq⟩ := hR.tri (a:=v) (b:=z) (c:=q) (by grind)
  have rv := full4 dv hv.symm evz vp vq (by logic)
  have rz := full4 dz hz.symm evz.symm zp zq (by logic)
  apply H.sep {h,x,y,v,z} a p q (by simp) (by small)
  close_cut

end

section

variable {v h a b c d x y z t p q r s : Fin n}

lemma memLow : x ∈ lows G h ↔ A h x ∧ D x = 4 := by
  simp [lows,mem_neighborFinset]

lemma hasLarge (hx : A h x) (dx : 6 ≤ D x) : 0 < (large G h).card :=
  card_pos.mpr ⟨x,by simp [large,mem_neighborFinset,hx,dx]⟩

lemma more {s : Finset (Fin n)} {k : ℕ} (hs : k ≤ s.card) (u : Finset (Fin n))
    (hu : u.card < k) : ∃ i ∈ s, i ∉ u :=
  exists_mem_notMem_of_card_lt_card (lt_of_lt_of_le hu hs)

lemma Hyp.highAt (H : Hyp G) (dh : D h = 5) :
    ∃ i, A h i ∧ D i ≠ 4 := by
  by_contra! allLow
  obtain ⟨P,hP,sub⟩ := H.nr h
  obtain ⟨x,px⟩ := hP.1
  obtain ⟨y,z,py,pz,yz,xy,xz⟩ := hP.2 x px
  exact H.path dh (allLow y (sub y py)) (allLow x (sub x px)) (allLow z (sub z pz))
    (sub y py) (sub x px) (sub z pz) xy.symm xz yz

lemma Hyp.atFive (H : Hyp G) (dh : D h = 5) :
    (lows G h).card ≤ 4 ∧ ((lows G h).card = 4 → 0 < (large G h).card) := by
  obtain ⟨a,ha,na⟩ := H.highAt dh
  have sub : insert a (lows G h) ⊆ N h := insert_subset
    (by simp [mem_neighborFinset,ha]) (filter_subset _ _)
  have count := card_insert_of_notMem (show a ∉ lows G h by simp [memLow,na])
  have ch : (N h).card = 5 := by rw [card_neighborFinset_eq_degree,dh]
  have := card_le_card sub
  refine ⟨by omega,fun eq => hasLarge ha ?_⟩
  by_contra! lt
  have := H.min a
  have da : D a = 5 := by omega
  have row := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨P,hP,inside⟩ := H.nr h
  have low (i : V) (pi : P i) (ne : i ≠ a) : D i = 4 := by
    have hi : i ∈ N h := by simpa [mem_neighborFinset] using inside i pi
    rw [← row, mem_insert, memLow] at hi
    exact (hi.resolve_left ne).2
  have pair (i : V) (pi : P i) (di : D i = 4) :
      A a i ∧ ∃ j, P j ∧ D j = 4 ∧ A i j := by
    obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
    by_cases ja : j = a
    · exact ⟨ja ▸ ij.symm,k,pk,low k pk (by grind),ik⟩
    by_cases ka : k = a
    · exact ⟨ka ▸ ik.symm,j,pj,low j pj ja,ij⟩
    exact (H.path dh (low j pj ja) di (low k pk ka) (inside j pj) (inside i pi)
      (inside k pk) ij.symm ik jk).elim
  obtain ⟨x,px,xa,_⟩ := hP.escape a a
  have dx := low x px xa
  obtain ⟨ax,y,py,dy,xy⟩ := pair x px dx
  obtain ⟨v,hv,nv⟩ := more eq.ge {x,y} (by small)
  obtain ⟨z,hz,nz⟩ := more eq.ge {x,y,v} (by small)
  simp only [mem_insert,mem_singleton] at nv nz
  rw [memLow] at hv hz
  exact H.four5 dh da dx dy hv.2 hz.2 ha (inside x px) (inside y py) hv.1 hz.1
    (by grind) (by grind) (by grind) (by grind) (by grind) ax (pair y py dy).1 xy

end

section

variable {v h a b c d x y z t p q r s : Fin n}

lemma Hyp.pairLow (H : Hyp G) (dh : D h = 5) (dx : D x = 4)
    (dy : D y = 4) (dp : D p = 4) (hx : A h x) (hy : A h y) (xy : A x y)
    (xp : A x p) (yp : y ≠ p) : ∀ i, A y i → D i = 4 → i = x := by
  have nhp : ¬ A h p := fun hp => H.path dh dy dx dp hy hx hp xy.symm xp yp
  intro q yq dq
  by_contra qx
  have nhq : ¬ A h q := fun hq => H.path dh dx dy dq hx hy hq xy yq (Ne.symm qx)
  by_cases e : p = q
  · exact H.shared dh dx dy dp hx hy xy xp (e.symm ▸ yq) nhp
  exact H.distinct dh dx dy dp dq hx hy xy xp yq nhp nhq e

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.expandSix (H : Hyp G) (s : Finset V) (hs : s.Nonempty) (hc : s.card ≤ 6) :
    3 ≤ (boundary G s).card := by
  by_contra! h
  let fringe := boundary G s
  have hB : fringe.card ≤ 3 := by unfold fringe; omega
  have hB2 : fringe.card ≤ 2 := by unfold fringe; omega
  have he : (s ∪ fringe).card < (univ : Finset V).card := by
    have := card_union_le s fringe
    have := H.big
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card he
  have hx' : x ∉ fringe := by simp [fringe,boundary,hx]
  rw [mem_union,not_or] at hy
  let X : {v // v ∉ fringe} := ⟨x,hx'⟩
  let Y : {v // v ∉ fringe} := ⟨y,hy.2⟩
  have hr := (H.conn fringe hB).preconnected X Y
  apply hy.1
  change Y.val ∈ s
  rw [reachable_iff_reflTransGen] at hr
  suffices ∀ Z : {v // v ∉ fringe}, Relation.ReflTransGen (G.induce {v | v ∉ fringe}).Adj X Z →
      Z.val ∈ s from this Y hr
  intro Z hZ
  induction hZ with
  | refl => exact hx
  | @tail v w _ adj ih =>
    by_contra hw
    exact w.property (mem_filter.mpr ⟨mem_univ _,hw,v.val,ih,induce_adj.mp adj⟩)

lemma Hyp.sepSix (H : Hyp G) (s : Finset V) (i j : V) (hn : s.Nonempty) (hs : s.card ≤ 6)
    (h : ∀ u ∈ s, ∀ w, A u w → w ∈ s ∨ w = i ∨ w = j) : False := by
  have sub : boundary G s ⊆ ({i,j} : Finset V) := by
    intro y hy
    obtain ⟨_,ny,x,hx,ha⟩ := mem_filter.mp hy
    simpa only [mem_insert,mem_singleton] using (h x hx y ha).resolve_left ny
  have := H.expandSix s hn hs
  have := card_le_card sub
  have := card_insert_le i ({j} : Finset V)
  rw [card_singleton] at this
  omega

lemma memBig : x ∈ B h ↔ A h x ∧ 6 ≤ D x := by simp [large,mem_neighborFinset]

lemma Hyp.low (H : Hyp G) (dx : D x = 4) : (L x).card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (L x).card by omega)
  obtain ⟨c,hc,nc⟩ := more (show 3 ≤ (L x).card by omega) {a,b} (by small)
  rw [memLow] at ha hb hc
  simp only [mem_insert,mem_singleton] at nc
  exact H.three dx ha.2 hb.2 hc.2 ha.1 hb.1 hc.1 ab (by grind) (by grind)

lemma highUnique (dh : D h = 5) (k : (L h).card = 4) (ha : A h a) (da : D a ≠ 4)
    (hb : A h b) (db : D b ≠ 4) : a = b := by
  have sub : insert a (L h) ⊆ N h := insert_subset
    (by simp [mem_neighborFinset,ha]) (filter_subset _ _)
  have c := card_insert_of_notMem (show a ∉ L h by simp [memLow,da])
  have eq := eq_of_subset_of_card_le sub (by rw [card_neighborFinset_eq_degree]; omega)
  have m : b ∈ N h := by simp [mem_neighborFinset,hb]
  rw [←eq, mem_insert, memLow] at m
  grind

lemma fewLow (xy : A x y) (dy : D y = 4) (one : ∀ z, A x z → D z = 4 → z = y) :
    (L x).card = 1 := by
  have eq : L x = {y} := by ext z; rw [memLow,mem_singleton]; grind
  simp [eq]

lemma twoLow (xy : A x y) (dy : D y = 4) (xz : A x z) (dz : D z = 4) (yz : y ≠ z) :
    2 ≤ (L x).card := one_lt_card.mpr ⟨y,memLow.mpr ⟨xy,dy⟩,z,memLow.mpr ⟨xz,dz⟩,yz⟩

lemma getTwo (k : 2 ≤ (L x).card) : ∃ y z, A x y ∧ A x z ∧ D y = 4 ∧ D z = 4 ∧ y ≠ z := by
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp k
  rw [memLow] at hy hz
  exact ⟨y,z,hy.1,hz.1,hy.2,hz.2,yz⟩
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.six (H : Hyp G) (dh : D h = 6) : (L h).card ≤ 5 := by
  classical
  by_contra! bad
  have eq := eq_of_subset_of_card_le (show L h ⊆ N h from filter_subset _ _)
    (by rw [card_neighborFinset_eq_degree]; omega)
  have allLow (i : V) (hi : A h i) : D i = 4 :=
    (memLow.mp (show i ∈ L h by rw [eq,mem_neighborFinset]; exact hi)).2
  obtain ⟨P,hP,sub⟩ := H.nr h
  have forced (i j k u : V) (pi : P i) (pj : P j) (pk : P k) (ij : A i j)
      (ik : A i k) (jk : j ≠ k) (iu : A i u) (uh : u ≠ h) (du : D u ≠ 4) :
      A j u ∧ A k u := by
    have hi := sub i pi
    have hj := sub j pj
    have hk := sub k pk
    have di := allLow i hi
    have dj := allLow j hj
    have dk := allLow k hk
    have nh : ¬ A h u := fun hu => du (allLow u hu)
    have njk : ¬ A j k := by
      intro e
      obtain ⟨y,z,hy,_,_,_,_,_,_,_,_⟩ :=
        H.spokes di dj dk ij ik e hi.symm hj.symm hk.symm iu (by logic) (by logic) uh
      exact du (allLow _ hy.symm)
    have ri := full4 di hi.symm ij ik iu (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.nr i
    constructor
    · by_contra he
      have out := hQ.peel j h (by logic)
      exact nh (hQ.tri (a:=h) (b:=u) (c:=k) (by grind)).1
    · by_contra he
      have out := hQ.peel k h (by logic)
      exact nh (hQ.tri (a:=h) (b:=u) (c:=j) (by grind)).1
  obtain ⟨x,px⟩ := hP.1
  obtain ⟨y,z,py,pz,yz,xy,xz⟩ := hP.2 x px
  have hx := sub x px
  have dx := allLow _ hx
  obtain ⟨t,xt,th,ty,tz⟩ := extra3 (by omega : 3 < D x) hx.symm xy xz
  have dt : D t ≠ 4 := fun d => H.three dx (allLow _ (sub _ py)) (allLow _ (sub _ pz))
    d xy xz xt yz ty.symm tz.symm
  apply H.sepSix ((N h).filter fun i => P i ∧ A i t) h t
    ⟨x,by simp [mem_neighborFinset,hx,px,xt]⟩
    (le_trans (card_filter_le _ _) (by rw [card_neighborFinset_eq_degree,dh]))
  simp only [mem_filter,mem_neighborFinset]
  rintro i ⟨hi,pi,it⟩ j ij
  obtain ⟨u,w,pu,pw,uw,iu,iw⟩ := hP.2 i pi
  obtain ⟨ut,wt⟩ := forced i u w t pi pu pw iu iw uw it th dt
  have hu := sub u pu
  have hw := sub w pw
  have := full4 (allLow _ hi) hi.symm iu iw it (by logic) j ij
  logic
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma extra5 {v a b c d e : V} (dv : 5 < D v) (_ha : A v a) (_hb : A v b) (_hc : A v c) (_hd : A v d) (_he : A v e) :
    ∃ u, A v u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e := by
  have hl : ({a,b,c,d,e} : Finset V).card ≤ 5 := by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b,c,d,e}) (t := N v) (by
    rw [card_neighborFinset_eq_degree]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hnu
  exact ⟨u,(G.mem_neighborFinset v _).mp hu,hnu⟩

lemma extra6 {v a b c d e f : V} (dv : 6 < D v) (_ha : A v a) (_hb : A v b) (_hc : A v c) (_hd : A v d) (_he : A v e) (_hf : A v f) :
    ∃ u, A v u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e ∧ u ≠ f := by
  have hl : ({a,b,c,d,e,f} : Finset V).card ≤ 6 := by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b,c,d,e,f}) (t := N v) (by
    rw [card_neighborFinset_eq_degree]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hnu
  exact ⟨u,(G.mem_neighborFinset v _).mp hu,hnu⟩

lemma full6 {v a b c d e f : V} (dv : D v = 6) (ha : A v a) (hb : A v b) (hc : A v c) (hd : A v d) (he : A v e) (hf : A v f)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f) : ∀ u, A v u → u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e ∨ u = f := by
  have sub : ({a,b,c,d,e,f} : Finset V) ⊆ N v := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rw [mem_neighborFinset]
    grind
  have num : ({a,b,c,d,e,f} : Finset V).card = 6 := by
    rcases ne with ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14⟩
    simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14, card_insert_of_notMem]
  have eq := eq_of_subset_of_card_le sub (by rw [card_neighborFinset_eq_degree,num,dv])
  intro u hu
  have : u ∈ ({a,b,c,d,e,f} : Finset V) := eq.symm ▸ ((G.mem_neighborFinset v u).mpr hu)
  simpa only [mem_insert,mem_singleton] using this

lemma extra7 {v a b c d e f g : V} (dv : 7 < D v) (_ha : A v a) (_hb : A v b) (_hc : A v c) (_hd : A v d) (_he : A v e) (_hf : A v f) (_hg : A v g) :
    ∃ u, A v u ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d ∧ u ≠ e ∧ u ≠ f ∧ u ≠ g := by
  have hl : ({a,b,c,d,e,f,g} : Finset V).card ≤ 7 := by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b,c,d,e,f,g}) (t := N v) (by
    rw [card_neighborFinset_eq_degree]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hnu
  exact ⟨u,(G.mem_neighborFinset v _).mp hu,hnu⟩

lemma full7 {v a b c d e f g : V} (dv : D v = 7) (ha : A v a) (hb : A v b) (hc : A v c) (hd : A v d) (he : A v e) (hf : A v f) (hg : A v g)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g ∧ c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ c ≠ g ∧ d ≠ e ∧ d ≠ f ∧ d ≠ g ∧ e ≠ f ∧ e ≠ g ∧ f ≠ g) : ∀ u, A v u → u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e ∨ u = f ∨ u = g := by
  have sub : ({a,b,c,d,e,f,g} : Finset V) ⊆ N v := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rw [mem_neighborFinset]
    grind
  have num : ({a,b,c,d,e,f,g} : Finset V).card = 7 := by
    rcases ne with ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20⟩
    simp [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20, card_insert_of_notMem]
  have eq := eq_of_subset_of_card_le sub (by rw [card_neighborFinset_eq_degree,num,dv])
  intro u hu
  have : u ∈ ({a,b,c,d,e,f,g} : Finset V) := eq.symm ▸ ((G.mem_neighborFinset v u).mpr hu)
  simpa only [mem_insert,mem_singleton] using this

lemma Hyp.pays (_H : Hyp G) (dt : 6 ≤ D t) (ht : A h t) (ut : A v t)
    (dh : D h ≠ 4) (dv : D v ≠ 4) (hv : h ≠ v) : Pays G t := by
  by_cases ge : 7 ≤ D t
  · exact .inl ge
  have sub : insert h (insert v (L t)) ⊆ N t := insert_subset
    (by simp [mem_neighborFinset,ht.symm]) (insert_subset (by simp [mem_neighborFinset,ut.symm])
      (filter_subset _ _))
  have := card_le_card sub
  rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,dh,hv]),
    card_insert_of_notMem (by simp [memLow,dv])] at this
  exact .inr ⟨dt,by omega⟩

lemma Hyp.matchedPays (H : Hyp G) (dh : D h = 5) (dx : D x = 4) (dy : D y = 4)
    (dp : D p = 4) (hx : A h x) (hy : A h y) (xy : A x y) (xp : A x p)
    (yp : y ≠ p) : ∃ t, A h t ∧ A x t ∧ A y t ∧ 6 ≤ D t ∧ Pays G t := by
  have nhp : ¬ A h p := fun e => H.path dh dy dx dp hy hx e xy.symm xp yp
  have onlyX := H.pairLow dh dx dy dp hx hy xy xp yp
  obtain ⟨t,xt,ht,yt,dt⟩ := H.support dh dx dy dp hx hy xy xp nhp onlyX
  refine ⟨t,ht,xt,yt,dt,?_⟩
  by_contra bad
  have six : D t = 6 := by
    have lt : ¬ 7 ≤ D t := fun e => bad (.inl e)
    omega
  have onlyH (i : V) (ti : A t i) (di : D i ≠ 4) : i = h := by
    by_contra ne
    exact bad (H.pays dt ht ti.symm (by omega) di (Ne.symm ne))
  have rx := full4 dx hx.symm xy xp xt (by logic)
  obtain ⟨u,yu,uh,ux,ut⟩ := extra3 (by omega : 3 < D y) hy.symm xy.symm yt
  have du : D u ≠ 4 := fun e => ux (onlyX u yu e)
  have ntu : ¬ A t u := fun e => uh (onlyH u e du)
  have ry := full4 dy hy.symm xy.symm yt yu (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have pt : A p t := by
    by_contra no
    have out := hP.peel p u (by logic)
    exact ntu (hP.tri (a:=t) (b:=u) (c:=h) (by grind)).1
  have hu : A h u := by
    by_contra no
    have out := hP.peel h t (by logic)
    exact ntu (hP.tri (a:=t) (b:=u) (c:=p) (by grind)).1
  obtain ⟨v,tv,vh,vx,vy,vp⟩ := extra4 (by omega : 4 < D t) ht.symm xt.symm yt.symm pt.symm
  obtain ⟨w,tw,wh,wx,wy,wp,wv⟩ := extra5 (by omega : 5 < D t) ht.symm xt.symm yt.symm pt.symm tv
  have dv : D v = 4 := by by_contra no; exact vh (onlyH _ tv no)
  have dw : D w = 4 := by by_contra no; exact wh (onlyH _ tw no)
  have rt := full6 six ht.symm xt.symm yt.symm pt.symm tv tw (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring t x
  have oy := hQ.peel y h (by logic)
  obtain ⟨r,hr,rt',rx',ry',ru⟩ := extra4 (by omega : 4 < D h) ht hx hy hu
  have rh := full5 dh ht hx hy hu hr (by logic)
  have oh := hQ.peel h r (by logic)
  obtain ⟨pv,_,pw⟩ := hQ.tri (a:=p) (b:=v) (c:=w) (by grind)
  exact H.three dp dx dv dw xp.symm pv pw vx.symm wx.symm wv.symm

lemma Hyp.fromM (H : Hyp G) (dh : D h = 5) (dx : D x = 4) (hx : A h x)
    (m : 2 ≤ (L x).card) : ∃ t, A h t ∧ A x t ∧ 6 ≤ D t ∧ Pays G t := by
  obtain ⟨y,p,xy,xp,dy,dp,yp⟩ := getTwo m
  by_cases hy : A h y
  · obtain ⟨t,ht,xt,_,dt,ok⟩ := H.matchedPays dh dx dy dp hx hy xy xp yp
    exact ⟨t,ht,xt,dt,ok⟩
  by_cases hp : A h p
  · obtain ⟨t,ht,xt,_,dt,ok⟩ := H.matchedPays dh dx dp dy hx hp xp xy yp.symm
    exact ⟨t,ht,xt,dt,ok⟩
  obtain ⟨t,xt,th,ty,tp⟩ := extra3 (by omega : 3 < D x) hx.symm xy xp
  have rx := full4 dx hx.symm xy xp xt (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr x
  have out := hP.peel h t (by logic)
  obtain ⟨ep,pt,yt⟩ := hP.tri (a:=y) (b:=p) (c:=t) (by grind)
  obtain ⟨u,yu,ux,up,ut⟩ := extra3 (by omega : 3 < D y) xy.symm ep yt
  have dt := (H.clique dx dy dp xy xp ep xt yt pt hx.symm (by logic) (by logic) th.symm).1
  obtain ⟨_,_,tu,_,_,_,_,_,_,_,_⟩ := H.spokes dy dx dp xy.symm ep xp yt xt pt yu ux up ut
  obtain ⟨_,_,ht,_,_,_,_,_,_,_,_⟩ :=
    H.spokes dx dy dp xy xp ep xt yt pt hx.symm (by logic) (by logic) th.symm
  have du := (H.clique dy dx dp xy.symm ep xp yt xt pt yu ux up ut).2
  exact ⟨t,ht,xt,dt,H.pays dt ht tu (by omega) du (by logic)⟩

lemma Hyp.mPair (H : Hyp G) (dh : D h = 5) (dx : D x = 4) (hx : A h x)
    (m : 2 ≤ (L x).card) (many : 3 ≤ (L h).card) :
    ∃ y p t, A h y ∧ A x y ∧ A x p ∧ D y = 4 ∧ D p = 4 ∧ ¬ A h p ∧
      (L y).card = 1 ∧ A h t ∧ A x t ∧ A y t ∧ 6 ≤ D t := by
  obtain ⟨a,b,xa,xb,da,db,ab⟩ := getTwo m
  obtain ⟨y,p,xy,xp,dy,dp,yp,hy⟩ :
      ∃ y p, A x y ∧ A x p ∧ D y = 4 ∧ D p = 4 ∧ y ≠ p ∧ A h y := by
    by_cases ha : A h a
    · exact ⟨a,b,xa,xb,da,db,ab,ha⟩
    by_cases hb : A h b
    · exact ⟨b,a,xb,xa,db,da,ab.symm,hb⟩
    obtain ⟨i,hi,ni⟩ := more many {x} (by simp)
    obtain ⟨j,hj,nj⟩ := more many {x,i} (by small)
    rw [memLow] at hi hj
    simp only [mem_singleton,mem_insert] at ni nj
    exact (H.isolated dh dx hi.2 hj.2 hx hi.1 hj.1 (Ne.symm ni) (by grind) (by grind)
      da db xa xb ab ha hb).elim
  obtain ⟨t,ht,xt,yt,dt,_⟩ := H.matchedPays dh dx dy dp hx hy xy xp yp
  exact ⟨y,p,t,hy,xy,xp,dy,dp,fun hp => H.path dh dy dx dp hy hx hp xy.symm xp yp,
    fewLow xy.symm dx (H.pairLow dh dx dy dp hx hy xy xp yp),ht,xt,yt,dt⟩
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.exits (H : Hyp G) (dh : D h = 5) (many : (L h).card = 4)
    (dx : D x = 4) (dy : D y = 4) (hx : A h x) (hy : A h y) (xy : A x y)
    (ht : A h t) (xt : A x t) (yt : A y t) (dt : D t ≠ 4)
    (xp : A x p) (ph : p ≠ h) (py : p ≠ y) (pt : p ≠ t) :
    ∃ u, A y u ∧ u ≠ h ∧ u ≠ t ∧ u ≠ x ∧ p ≠ u ∧ ¬ A h p ∧ ¬ A h u ∧ A t p ∧ A t u := by
  obtain ⟨u,yu,uh,ut,ux⟩ := extra3 (by omega : 3 < D y) hy.symm yt xy.symm
  have rx := full4 dx hx.symm xt xy xp (by logic)
  have ry := full4 dy hy.symm yt xy.symm yu (by logic)
  have pu : p ≠ u := by
    intro he
    apply H.sep {x,y} h t p (by simp) (by small)
    close_cut
  have nhp : ¬ A h p := by
    intro hp
    have dp : D p = 4 := by by_contra e; exact pt (highUnique dh many hp e ht dt)
    exact H.path dh dy dx dp hy hx hp xy.symm xp py.symm
  have nhu : ¬ A h u := by
    intro hu
    have du : D u = 4 := by by_contra e; exact ut (highUnique dh many hu e ht dt)
    exact H.path dh dx dy du hx hy hu xy yu ux.symm
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have out := hP.peel h t (by logic)
  have tri := hP.tri (a:=t) (b:=p) (c:=u) (by grind)
  exact ⟨u,yu,uh,ut,ux,pu,nhp,nhu,tri.1,tri.2.2⟩

lemma Hyp.fourPays (H : Hyp G) (dh : D h = 5) (eq : (L h).card = 4) :
    ∃ a, A h a ∧ Pays G a := by
  obtain ⟨a,ma⟩ := card_pos.mp ((H.atFive dh).2 eq)
  obtain ⟨ha,da⟩ := memBig.mp ma
  have na : D a ≠ 4 := by omega
  have sub : insert a (lows G h) ⊆ N h := insert_subset
    (by simp [mem_neighborFinset,ha]) (filter_subset _ _)
  have count := card_insert_of_notMem (show a ∉ lows G h by simp [memLow,na])
  have ch : (N h).card = 5 := by rw [card_neighborFinset_eq_degree,dh]
  have := card_le_card sub
  have row := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨P,hP,inside⟩ := H.nr h
  have low (i : V) (pi : P i) (ne : i ≠ a) : D i = 4 := by
    have hi : i ∈ N h := by simpa [mem_neighborFinset] using inside i pi
    rw [← row, mem_insert, memLow] at hi
    exact (hi.resolve_left ne).2
  have pair (i : V) (pi : P i) (di : D i = 4) :
      A a i ∧ ∃ j, P j ∧ D j = 4 ∧ A i j := by
    obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
    by_cases ja : j = a
    · exact ⟨ja ▸ ij.symm,k,pk,low k pk (by grind),ik⟩
    by_cases ka : k = a
    · exact ⟨ka ▸ ik.symm,j,pj,low j pj ja,ij⟩
    exact (H.path dh (low j pj ja) di (low k pk ka) (inside j pj) (inside i pi)
      (inside k pk) ij.symm ik jk).elim
  obtain ⟨x,px,xa,_⟩ := hP.escape a a
  have dx := low x px xa
  obtain ⟨ax,y,py,dy,xy⟩ := pair x px dx
  have hx := inside x px
  have hy := inside y py
  obtain ⟨p,xp,ph,py',pa⟩ := extra3 (by omega : 3 < D x) hx.symm xy ax.symm
  obtain ⟨u,_,_,_,_,_,_,_,ap,_⟩ :=
    H.exits dh eq dx dy hx hy xy ha ax.symm (pair y py dy).1.symm na xp ph py' pa
  by_cases dp : D p = 4
  · obtain ⟨t,ht,_,_,ok⟩ := H.fromM dh dx hx (twoLow xy dy xp dp py'.symm)
    exact ⟨t,ht,ok⟩
  exact ⟨a,ha,H.pays da ha ap.symm (by omega) dp ph.symm⟩

lemma Hyp.sixBad (H : Hyp G) (dh : D h = 5) (eq : (L h).card = 4)
    (dx : D x = 4) (dy : D y = 4) (dp : D p = 4) (dv : D v = 4) (dz : D z = 4)
    (dt : D t = 6) (hx : A h x) (hy : A h y) (ht : A h t) (hv : A h v) (hz : A h z)
    (xy : A x y) (xp : A x p) (xt : A x t) (yt : A y t) (tv : A t v)
    (nhp : ¬ A h p) (ne : v ≠ x ∧ v ≠ y ∧ z ≠ x ∧ z ≠ y ∧ v ≠ z) : False := by
  obtain ⟨u,yu,uh,ut,ux,pu,_,nhu,tp,tu⟩ :=
    H.exits dh eq dx dy hx hy xy ht xt yt (by omega) xp (by logic) (by logic) (by logic)
  have rh := full5 dh hx hy ht hv hz (by logic)
  have rx := full4 dx hx.symm xy xp xt (by logic)
  have ry := full4 dy hy.symm xy.symm yu yt (by logic)
  have rt := full6 dt ht.symm xt.symm yt.symm tp tu tv (by logic)
  have nzm : ¬ 2 ≤ (L z).card := by
    intro e
    obtain ⟨a,ha,za,da,_⟩ := H.fromM dh dz hz e
    have := highUnique dh eq ha (by omega) ht (by omega)
    logic
  obtain ⟨P,hP,sub⟩ := H.ring h x
  have oy := hP.peel y t (by logic)
  have oz : ¬ P z := by
    by_cases zp : A z p
    · have nzv : ¬ A z v := fun e => nzm (twoLow zp dp e dv (by logic))
      exact hP.peel z p (by logic)
    exact hP.peel z v (by logic)
  have vp := (hP.tri (a:=v) (b:=p) (c:=t) (by grind)).1
  have nzv : ¬ A z v := by
    intro e
    obtain ⟨i,j,a,hi,vi,vj,di,dj,_,_,ha,va,ia,da⟩ := H.mPair dh dv hv (twoLow vp dp e.symm dz (by logic)) (by omega)
    have := highUnique dh eq ha (by omega) ht (by omega)
    have ex : i = z := by
      by_contra bad
      exact H.three dv di dp dz vi vp e.symm (by logic) bad (by logic)
    logic
  obtain ⟨Q,hQ,sQ⟩ := H.ring h y
  have ox := hQ.peel x t (by logic)
  have oz' := hQ.peel z u (by logic)
  have vu := (hQ.tri (a:=v) (b:=u) (c:=t) (by grind)).1
  have rv := full4 dv hv.symm tv.symm vp vu (by logic)
  apply H.sep {h,t,x,y,v} p u z (by simp) (by small)
  close_cut

lemma Hyp.seven (H : Hyp G) (dh : D h = 5) (eq : (L h).card = 4)
    (dx : D x = 4) (hx : A h x) (mx : 2 ≤ (L x).card) : ∃ t, A h t ∧ 7 ≤ D t := by
  obtain ⟨y,p,t,hy,xy,xp,dy,dp,nhp,_,ht,xt,yt,dt⟩ := H.mPair dh dx hx mx (by omega)
  refine ⟨t,ht,?_⟩
  by_contra! bad
  have six : D t = 6 := by omega
  obtain ⟨v,hv,nv⟩ := more eq.ge {x,y} (by small)
  obtain ⟨z,hz,nz⟩ := more eq.ge {x,y,v} (by small)
  simp only [mem_insert,mem_singleton] at nv nz
  obtain ⟨hv,dv⟩ := memLow.mp hv
  obtain ⟨hz,dz⟩ := memLow.mp hz
  have rh := full5 dh hx hy ht hv hz (by logic)
  have rx := full4 dx hx.symm xy xp xt (by logic)
  obtain ⟨u,yu,uh,ut,ux,pu,_,nhu,tp,tu⟩ :=
    H.exits dh eq dx dy hx hy xy ht xt yt (by omega) xp (by logic) (by logic) (by logic)
  have ry := full4 dy hy.symm xy.symm yu yt (by logic)
  by_cases tv : A t v
  · exact H.sixBad dh eq dx dy dp dv dz six hx hy ht hv hz xy xp xt yt tv nhp (by logic)
  by_cases tz : A t z
  · exact H.sixBad dh eq dx dy dp dz dv six hx hy ht hz hv xy xp xt yt tz nhp (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring h x
  have oy := hP.peel y t (by logic)
  have ot := hP.peel t p (by logic)
  obtain ⟨pv,_,pz⟩ := hP.tri (a:=p) (b:=v) (c:=z) (by grind)
  exact H.three dp dx dv dz xp.symm pv pz (by logic) (by logic) (by logic)

lemma Hyp.eight (H : Hyp G) (dh : D h = 5) (eq : (L h).card = 4)
    (dx : D x = 4) (hx : A h x) (mx : 2 ≤ (L x).card)
    (dz : D z = 4) (hz : A h z) (mz : 2 ≤ (L z).card) (xz : x ≠ z) :
    ∃ t, A h t ∧ 8 ≤ D t := by
  obtain ⟨t,ht,dt⟩ := H.seven dh eq dx hx mx
  refine ⟨t,ht,?_⟩
  by_contra! bad
  have seven : D t = 7 := by omega
  obtain ⟨y,p,i,hy,xy,xp,dy,dp,nhp,ey,hi,xi,yi,di⟩ := H.mPair dh dx hx mx (by omega)
  obtain ⟨w,q,j,hw,zw,zq,dw,dq,nhq,ew,hj,zj,wj,dj⟩ := H.mPair dh dz hz mz (by omega)
  have := highUnique dh eq hi (by omega) ht (by omega)
  subst i
  have := highUnique dh eq hj (by omega) ht (by omega)
  subst j
  have zy : z ≠ y := by grind
  have xw : x ≠ w := by grind
  have yw : y ≠ w := by
    rintro rfl
    have := twoLow xy.symm dx zw.symm dz xz
    omega
  obtain ⟨u,yu,uh,ut,ux,pu,_,nhu,tp,tu⟩ :=
    H.exits dh eq dx dy hx hy xy ht xi yi (by omega) xp (by logic) (by logic) (by logic)
  obtain ⟨v,wv,vh,vt,vz,qv,_,nhv,tq,tv⟩ :=
    H.exits dh eq dz dw hz hw zw ht zj wj (by omega) zq (by logic) (by logic) (by logic)
  have rt := full7 seven ht.symm xi.symm yi.symm zj.symm wj.symm tp tu (by logic)
  have := rt q tq
  have := rt v tv
  have rh := full5 dh hx hy ht hw hz (by logic)
  have rx := full4 dx hx.symm xy xp xi (by logic)
  have ry := full4 dy hy.symm xy.symm yu yi (by logic)
  have rz := full4 dz hz.symm zw zq zj (by logic)
  have rw := full4 dw hw.symm zw.symm wv wj (by logic)
  apply H.sep {h,x,y,z,w} t p u (by simp) (by small)
  close_cut
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.common (H : Hyp G) (dh : D h = 5) (dx : D x = 4) (dy : D y = 4)
    (hx : A h x) (hy : A h y) (xy : A x y) :
    ∃ a, A x a ∧ A y a ∧ a ≠ h := by
  by_contra! bad
  obtain ⟨p,xp,ph,py⟩ := extra2 (by omega : 2 < D x) hx.symm xy
  obtain ⟨q,xq,qh,qy,qp⟩ := extra3 (by omega : 3 < D x) hx.symm xy xp
  obtain ⟨r,yr,rh,rx⟩ := extra2 (by omega : 2 < D y) hy.symm xy.symm
  obtain ⟨s,ys,sh,sx,sr⟩ := extra3 (by omega : 3 < D y) hy.symm xy.symm yr
  have rowx := full4 dx hx.symm xy xp xq (by logic)
  have rowy := full4 dy hy.symm xy.symm yr ys (by logic)
  have np : ¬ A y p := fun e => ph (bad p xp e)
  have nq : ¬ A y q := fun e => qh (bad q xq e)
  obtain ⟨P,hP,sub⟩ := H.nr x
  obtain ⟨Q,hQ,sQ⟩ := H.nr y
  have oy := hP.peel y h (by logic)
  have ox := hQ.peel x h (by logic)
  obtain ⟨hp,_,hq⟩ := hP.tri (a:=h) (b:=p) (c:=q) (by grind)
  obtain ⟨hr,_,hs⟩ := hQ.tri (a:=h) (b:=r) (c:=s) (by grind)
  have := full5 dh hx hy hp hq hr (by logic) s hs
  logic

lemma Hyp.noCross (H : Hyp G) (dh : D h = 5) (da : D a = 5)
    (dx : D x = 4) (dy : D y = 4) (hx : A h x) (hy : A h y)
    (ax : A a x) (ay : A a y) (xy : A x y) (ha : A h a)
    (xp : A x p) (ph : p ≠ h) (pa : p ≠ a) (py : p ≠ y) (hp : A h p) : False := by
  obtain ⟨q,yq,qh,qa,qx⟩ := extra3 (by omega : 3 < D y) hy.symm ay.symm xy.symm
  have rx := full4 dx hx.symm ax.symm xy xp (by logic)
  have ry := full4 dy hy.symm ay.symm xy.symm yq (by logic)
  have pq : p ≠ q := by
    intro he
    apply H.sep {x,y} h a p (by simp) (by small)
    close_cut
  obtain ⟨r,hr,rx',ry',ra,rp⟩ := extra4 (by omega : 4 < D h) hx hy ha hp
  have rh := full5 dh hx hy ha hp hr (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring x h
  by_cases e : r = q
  · have ap : ¬ A a p := by
      intro he
      obtain ⟨i,ai,ix,iy,ih,ip⟩ := extra4 (by omega : 4 < D a) ax ay ha.symm he
      have row := full5 da ax ay ha.symm he ai (by logic)
      apply H.sep {x,y,h,a} p q i (by simp) (by small)
      close_cut
    have aq : ¬ A a q := by
      intro he
      obtain ⟨i,ai,ix,iy,ih,ip⟩ := extra4 (by omega : 4 < D a) ax ay ha.symm he
      have row := full5 da ax ay ha.symm he ai (by logic)
      apply H.sep {x,y,h,a} p q i (by simp) (by small)
      close_cut
    have oa := hP.peel a y (by logic)
    have oy := hP.peel y q (by logic)
    obtain ⟨i,hi,_,_⟩ := hP.escape p q
    grind
  have oy := hP.peel y a (by logic)
  obtain ⟨ap,_,ar⟩ := hP.tri (a:=a) (b:=p) (c:=r) (by grind)
  have row := full5 da ax ay ha.symm ap ar (by logic)
  apply H.sep {x,y,h,a} p q r (by simp) (by small)
  close_cut

lemma Hyp.noAdj (H : Hyp G) (dh : D h = 5) (da : D a = 5)
    (dx : D x = 4) (dy : D y = 4) (hx : A h x) (hy : A h y)
    (ax : A a x) (ay : A a y) (xy : A x y) (ha : A h a) : False := by
  obtain ⟨p,xp,ph,pa,py⟩ := extra3 (by omega : 3 < D x) hx.symm ax.symm xy
  obtain ⟨q,yq,qh,qa,qx⟩ := extra3 (by omega : 3 < D y) hy.symm ay.symm xy.symm
  have rx := full4 dx hx.symm ax.symm xy xp (by logic)
  have ry := full4 dy hy.symm ay.symm xy.symm yq (by logic)
  have hp := H.noCross dh da dx dy hx hy ax ay xy ha xp ph pa py
  have hq := H.noCross dh da dy dx hy hx ay ax xy.symm ha yq qh qa qx
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have oh := hP.peel h a (by logic)
  have ap := (hP.tri (a:=a) (b:=p) (c:=q) (by grind)).1
  exact H.noCross da dh dx dy ax ay hx hy xy ha.symm xp pa ph py ap

lemma Hyp.wings (H : Hyp G) (dx : D x = 4) (hx : A h x) (ax : A a x) (xy : A x y)
    (ha : h ≠ a) (hy : h ≠ y) (ay : a ≠ y) (nha : ¬ A h a) (nyp : ¬ A y p)
    (xp : A x p) (ph : p ≠ h) (pa : p ≠ a) (py : p ≠ y) : A h p ∧ A a p := by
  have rx := full4 dx hx.symm ax.symm xy xp (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr x
  constructor
  · by_contra he
    have oh := hP.peel h y (by logic)
    have oa := hP.tri (a:=a) (b:=y) (c:=p) (by grind)
    exact False.elim (by logic)
  · by_contra he
    have oa := hP.peel a y (by logic)
    have oh := hP.tri (a:=h) (b:=y) (c:=p) (by grind)
    logic

lemma Hyp.corners (H : Hyp G) (dh : D h = 5) (da : D a = 5) (ne : h ≠ a)
    (dx : D x = 4) (dy : D y = 4) (hx : A h x) (hy : A h y)
    (ax : A a x) (ay : A a y) (xy : A x y)
    (xp : A x p) (ph : p ≠ h) (pa : p ≠ a) (py : p ≠ y)
    (yq : A y q) (qh : q ≠ h) (qa : q ≠ a) (qx : q ≠ x) :
    ¬ A h a ∧ p ≠ q ∧ A h p ∧ A a p ∧ A h q ∧ A a q := by
  have nha := H.noAdj dh da dx dy hx hy ax ay xy
  have rx := full4 dx hx.symm ax.symm xy xp (by logic)
  have ry := full4 dy hy.symm ay.symm xy.symm yq (by logic)
  have pq : p ≠ q := by
    intro he
    apply H.sep {x,y} h a p (by simp) (by small)
    close_cut
  have hp := H.wings dx hx ax xy ne hy.ne ay.ne nha (by logic) xp ph pa py
  have hq := H.wings dy hy ay xy.symm ne hx.ne ax.ne nha (by logic) yq qh qa qx
  exact ⟨nha,pq,hp.1,hp.2,hq⟩
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.lost (H : Hyp G) (dx : D x = 4) (dp : D p = 5)
    (hx : A h x) (ax : A a x) (xy : A x y) (xp : A x p)
    (hp : A h p) (ap : A a p) (ha : h ≠ a) (nha : ¬ A h a)
    (nyp : ¬ A y p) (npq : ¬ A p q) (rs : r ≠ s) (rhx : r ≠ h ∧ r ≠ a ∧ r ≠ y ∧ s ≠ h ∧ s ≠ a ∧ s ≠ y)
    (rh : ∀ i, A h i → i = x ∨ i = y ∨ i = p ∨ i = q ∨ i = r)
    (ra : ∀ i, A a i → i = x ∨ i = y ∨ i = p ∨ i = q ∨ i = s)
    (ry : ∀ i, A y i → i = h ∨ i = a ∨ i = x ∨ i = q) :
    ∀ i, A p i → i = x ∨ i = h ∨ i = a ∨ i = r ∨ i = s := by
  obtain ⟨u,pu,ux,uh,ua⟩ := extra3 (by omega : 3 < D p) xp.symm hp.symm ap.symm
  obtain ⟨w,pw,wx,wh,wa,wu⟩ := extra4 (by omega : 4 < D p) xp.symm hp.symm ap.symm pu
  have rx := full4 dx hx.symm ax.symm xy xp (by logic)
  have rp := full5 dp xp.symm hp.symm ap.symm pu pw (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring x p
  have hr : P r := by
    by_contra bad
    have oh := hP.peel h y (by logic)
    have oy := hP.peel y a (by logic)
    obtain ⟨au,_,aw⟩ := hP.tri (a:=a) (b:=u) (c:=w) (by grind)
    logic
  have hs : P s := by
    by_contra bad
    have oa := hP.peel a y (by logic)
    have oy := hP.peel y h (by logic)
    obtain ⟨hu,_,hw⟩ := hP.tri (a:=h) (b:=u) (c:=w) (by grind)
    logic
  have := sub _ hr
  have := sub _ hs
  logic

lemma Hyp.oct (H : Hyp G) (dh : D h = 5) (da : D a = 5) (ne : h ≠ a)
    (dx : D x = 4) (dy : D y = 4) (hx : A h x) (hy : A h y)
    (ax : A a x) (ay : A a y) (xy : A x y)
    (xp : A x p) (ph : p ≠ h) (pa : p ≠ a) (py : p ≠ y)
    (yq : A y q) (qh : q ≠ h) (qa : q ≠ a) (qx : q ≠ x)
    (dp : D p = 5) (dq : D q = 5) : A p q := by
  obtain ⟨nha,pq,hp,ap,hq,aq⟩ := H.corners dh da ne dx dy hx hy ax ay xy
    xp ph pa py yq qh qa qx
  have rx := full4 dx hx.symm ax.symm xy xp (by logic)
  have ry := full4 dy hy.symm ay.symm xy.symm yq (by logic)
  obtain ⟨r,hr,rx',ry',rp,rq⟩ := extra4 (by omega : 4 < D h) hx hy hp hq
  obtain ⟨s,sa,sx,sy,sp,sq⟩ := extra4 (by omega : 4 < D a) ax ay ap aq
  have rh := full5 dh hx hy hp hq hr (by logic)
  have ra := full5 da ax ay ap aq sa (by logic)
  have rs : r ≠ s := by
    intro he
    apply H.sep {x,y,h,a} p q r (by simp) (by small)
    close_cut
  by_contra bad
  have rowp := H.lost dx dp hx ax xy xp hp ap ne nha (by logic) bad rs (by logic) rh ra ry
  have rowq := H.lost dy dq hy ay xy.symm yq hq aq ne nha (by logic)
    (fun e => bad e.symm) rs (by logic) (by logic) (by logic) rx
  apply H.sepSix {x,y,h,a,p,q} r s (by simp) (by
      repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
      simp)
  close_cut
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Pure.row (pure : Pure G x) (xy : A x y) (dy : D y = 4) :
    ∀ u, A x u → u ≠ y → D u = 5 := by
  obtain ⟨i,xi,di,rest⟩ := pure
  have e : y = i := by by_contra ne; have := rest _ xy ne; omega
  exact e.symm ▸ rest

lemma Hyp.twoFives (H : Hyp G) (dx : D x = 4) (pure : Pure G x)
    (dh : D h = 5) (hx : A h x) (miss : ∀ y, A x y → D y = 4 → ¬ A h y) :
    ∃ a b, D a = 5 ∧ D b = 5 ∧ A h a ∧ A h b ∧ A x a ∧ A x b ∧ a ≠ b := by
  obtain ⟨y,xy,dy,rest⟩ := pure
  have nhy := miss _ xy dy
  obtain ⟨a,xa,ah,ay⟩ := extra2 (by omega : 2 < D x) hx.symm xy
  obtain ⟨b,xb,bh,by',ba⟩ := extra3 (by omega : 3 < D x) hx.symm xy xa
  have da := rest _ xa ay
  have db := rest _ xb by'
  have rx := full4 dx hx.symm xy xa xb (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr x
  have inner : P h := by
    by_contra no
    obtain ⟨ya,ab,yb⟩ := hP.tri (a:=y) (b:=a) (c:=b) (by grind)
    exact H.noAdj da db dx dy xa.symm ya.symm xb.symm yb.symm xy ab
  obtain ⟨u,v,pu,pv,uv,hu,hv⟩ := hP.2 h inner
  exact ⟨a,b,da,db,by logic,by logic,xa,xb,ba.symm⟩

lemma Hyp.port (H : Hyp G) (dp : D p = 5) (dx : D x = 4) (px : A p x)
    (port : Port G p x) (pv : A p v) (dv : D v = 4) (vx : v ≠ x) :
    (L p).card ≤ 2 ∧ (L v).card < 2 ∧ ¬ Pure G v := by
  obtain ⟨pure,y,xy,dy,pureY,npy,rest⟩ := port
  obtain ⟨h,xh,hp,hy⟩ := extra2 (by omega : 2 < D x) px.symm xy
  obtain ⟨a,xa,ap,ay,ah⟩ := extra3 (by omega : 3 < D x) px.symm xy xh
  have dh := pure.row xy dy _ xh hy
  have da := pure.row xy dy _ xa ay
  have yh := rest _ xh hy hp
  have ya := rest _ xa ay ap
  obtain ⟨q,yq,qx,qh,qa⟩ := extra3 (by omega : 3 < D y) xy.symm yh ya
  have dq := pureY.row xy.symm dx _ yq qx
  obtain ⟨nha,pq,hhp,aap,hq,aq⟩ := H.corners dh da ah.symm dx dy xh.symm yh.symm
    xa.symm ya.symm xy px.symm hp.symm ap.symm (by logic) yq qh qa qx
  have epq := H.oct dh da ah.symm dx dy xh.symm yh.symm xa.symm ya.symm xy
    px.symm hp.symm ap.symm (by logic) yq qh qa qx dp dq
  have rp := full5 dp px hhp.symm aap.symm epq pv (by logic)
  have rx := full4 dx xh xa xy px.symm (by logic)
  have ry := full4 dy yh ya xy.symm yq (by logic)
  refine ⟨?_,?_,?_⟩
  · have sub : L p ⊆ ({x,v} : Finset V) := by
      intro i hi
      simp only [memLow,mem_insert,mem_singleton] at *
      logic
    exact le_trans (card_le_card sub) (by small)
  · by_contra! bad
    obtain ⟨t,pt,_,dt,_⟩ := H.fromM dp dv pv bad
    have := rp _ pt
    grind
  intro pureV
  have miss : ∀ i, A v i → D i = 4 → ¬ A p i := by
    intro i vi di pi
    have := rp i pi
    have nvx : ¬ A v x := by logic
    logic
  obtain ⟨i,j,di,dj,pi,pj,vi,vj,ij⟩ := H.twoFives dv pureV dp pv miss
  obtain ⟨r,hr,rx',ry',rp',rq⟩ := extra4 (by omega : 4 < D h) xh.symm yh.symm hhp hq
  obtain ⟨s,as',sx,sy,sp,sq⟩ := extra4 (by omega : 4 < D a) xa.symm ya.symm aap aq
  obtain ⟨t,qt,ty,tp,th,ta⟩ := extra4 (by omega : 4 < D q) yq.symm epq.symm hq.symm aq.symm
  have rh := full5 dh xh.symm yh.symm hhp hq hr (by logic)
  have ra := full5 da xa.symm ya.symm aap aq as' (by logic)
  have rt := full5 dq yq.symm epq.symm hq.symm aq.symm qt (by logic)
  have cases : (r = v ∧ s = v) ∨ (r = v ∧ t = v) ∨ (s = v ∧ t = v) := by logic
  rcases cases with hh|hh|hh
  · apply H.sepSix {x,y,h,a,p,q} v t (by simp) (by
      repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
      simp)
    close_cut
  · apply H.sepSix {x,y,h,a,p,q} v s (by simp) (by
      repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
      simp)
    close_cut
  · apply H.sepSix {x,y,h,a,p,q} v r (by simp) (by
      repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
      simp)
    close_cut
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.noTriple (H : Hyp G) (dh : D h = 5) (da : D a = 5) (db : D b = 5)
    (dx : D x = 4) (dy : D y = 4) (du : D v = 4) (xv : x ≠ v)
    (hx : A h x) (ax : A a x) (bx : A b x) (xy : A x y)
    (ha : A h a) (hb : A h b) (ab : a ≠ b) (nhy : ¬ A h y)
    (hv : A h v) (av : A a v) (bv : A b v) : False := by
  have rx := full4 dx hx.symm ax.symm bx.symm xy (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr x
  have nay : ¬ A a y := by
    intro ay
    obtain ⟨i,xi,yi,ia⟩ := H.common da dx dy ax ay xy
    have ib : i = b := by logic
    subst i
    obtain ⟨q,yq,qx,qa,qb⟩ := extra3 (by omega : 3 < D y) xy.symm ay.symm yi
    obtain ⟨_,_,_,_,aq,bq⟩ := H.corners da db ab dx dy ax ay bx yi.symm xy
      hx.symm (by logic) (by logic) (by logic) yq qa qb qx
    have ry := full4 dy xy.symm ay.symm yi yq (by logic)
    by_cases e : v = q
    · exact H.path da dx dy du ax ay av xy (by logic) xv
    have ra := full5 da ax ay ha.symm av aq (by logic)
    have rb := full5 db bx yi.symm hb.symm bv bq (by logic)
    apply H.sep {x,y,a,b} h v q (by simp) (by small)
    close_cut
  have nby : ¬ A b y := by
    intro by'
    obtain ⟨i,xi,yi,ib⟩ := H.common db dx dy bx by' xy
    logic
  have oy := hP.peel y h (by logic)
  have eab := (hP.tri (a:=h) (b:=a) (c:=b) (by grind)).2.1
  obtain ⟨r,hr,rx',rv,ra,rb⟩ := extra4 (by omega : 4 < D h) hx hv ha hb
  obtain ⟨s,as',sx,sv,sh,sb⟩ := extra4 (by omega : 4 < D a) ax av ha.symm eab
  obtain ⟨t,bt,tx,tv,th,ta⟩ := extra4 (by omega : 4 < D b) bx bv hb.symm eab.symm
  have rowh := full5 dh hx hv ha hb hr (by logic)
  have rowa := full5 da ax av ha.symm eab as' (by logic)
  have rowb := full5 db bx bv hb.symm eab.symm bt (by logic)
  obtain ⟨z,vz,zh,za,zb⟩ := extra3 (by omega : 3 < D v) hv.symm av.symm bv.symm
  have rowv := full4 du hv.symm av.symm bv.symm vz (by logic)
  have step (i j k u w : V)
      (ri : ∀ m, A i m → m = x ∨ m = v ∨ m = j ∨ m = k ∨ m = u)
      (rj : ∀ m, A j m → m = x ∨ m = v ∨ m = i ∨ m = k ∨ m = w)
      (rk : ∀ m, A k m → m = x ∨ m = v ∨ m = i ∨ m = j ∨ m = t)
      (nx : ¬ A x u) (nx' : ¬ A x w) (uv : u ≠ v) (wv : w ≠ v)
      (uk : u ≠ k) (wk : w ≠ k) (nz : u ≠ h ∧ u ≠ a ∧ u ≠ b ∧ w ≠ h ∧ w ≠ a ∧ w ≠ b) :
      u = t ∨ w = t := by
    by_contra! bad
    obtain ⟨Q,hQ,sQ⟩ := H.ring i j
    have ox := hQ.peel x k (by logic)
    have ok := hQ.peel k v (by logic)
    have ov := hQ.peel v z (by logic)
    obtain ⟨m,hm,_,_⟩ := hQ.escape u w
    grind
  have rs : r = t ∨ s = t := step h a b r s rowh rowa rowb (by logic) (by logic) rv sv rb sb (by logic)
  have equal (i j k u : V)
      (ri : ∀ m, A i m → m = x ∨ m = v ∨ m = j ∨ m = k ∨ m = u)
      (rj : ∀ m, A j m → m = x ∨ m = v ∨ m = i ∨ m = k ∨ m = u)
      (nx : ¬ A x u) : A k u ∧ A v u := by
    obtain ⟨Q,hQ,sQ⟩ := H.ring i j
    have ox := hQ.peel x k (by logic)
    have tri := hQ.tri (a:=v) (b:=u) (c:=k) (by grind)
    exact ⟨tri.2.1.symm,tri.1⟩
  rcases rs with e|e
  · obtain ⟨at',vt⟩ := equal h b a t (by logic) (by logic) (by logic)
    apply H.sep {x,v,h,a,b} y t t (by simp) (by small)
    close_cut
  · obtain ⟨ht,vt⟩ := equal a b h t (by logic) (by logic) (by logic)
    apply H.sep {x,v,h,a,b} y t t (by simp) (by small)
    close_cut
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.thirdHigh (H : Hyp G) (dx : D x = 4) (dy : D y = 4)
    (da : D a = 5) (db : D b = 5) (xy : A x y) (xa : A x a) (xb : A x b)
    (ab : a ≠ b) (xp : A x p) (py : p ≠ y) : D p ≠ 4 := by
  intro dp
  obtain ⟨t,_,xt,dt,_⟩ := H.fromM da dx xa.symm (twoLow xp dp xy dy py)
  have := full4 dx xy xa xb xp (by logic) t xt
  grind

lemma Hyp.finishMiss (H : Hyp G) (dh : D h = 5) (da : D a = 5) (db : D b = 5)
    (dx : D x = 4) (dy : D y = 4) (dv : D v = 4) (dz : D z = 4)
    (hx : A h x) (hv : A h v) (hz : A h z) (ha : A h a) (hb : A h b)
    (xa : A x a) (xb : A x b) (xy : A x y) (nhy : ¬ A h y)
    (ab : a ≠ b) (xv : x ≠ v) (xz : x ≠ z) (vz : A v z) (av : A a v) (bz : A b z)
    (nav : ¬ A b v) (naz : ¬ A a z)
    (cases : A a b ∨ (A y a ∧ A y b)) : False := by
  have rh := full5 dh hx hv hz ha hb (by logic)
  have rx := full4 dx hx.symm xa xb xy (by logic)
  obtain ⟨t,vt,zt,th⟩ := H.common dh dv dz hv hz vz
  have nt : ¬ A h t := by logic
  have ta : A t a := by
    obtain ⟨P,hP,sub⟩ := H.nr v
    have rv := full4 dv hv.symm av.symm vz vt (by logic)
    by_contra no
    have ot := hP.peel t z (by logic)
    exact naz (hP.tri (a:=a) (b:=z) (c:=h) (by grind)).1
  have tb : A t b := by
    obtain ⟨P,hP,sub⟩ := H.nr z
    have rz := full4 dz hz.symm bz.symm vz.symm zt (by logic)
    by_contra no
    have ot := hP.peel t v (by logic)
    exact nav (hP.tri (a:=b) (b:=v) (c:=h) (by grind)).1
  have rv := full4 dv hv.symm av.symm vz vt (by logic)
  have rz := full4 dz hz.symm bz.symm vz.symm zt (by logic)
  have dt := H.thirdHigh dv dz dh da vz hv.symm av.symm ha.ne vt (by logic)
  rcases cases with e | ⟨ya,yb⟩
  · have ra := full5 da ha.symm xa.symm av ta.symm e (by logic)
    have rb := full5 db hb.symm xb.symm bz tb.symm e.symm (by logic)
    apply H.sepSix {x,h,a,b,v,z} y t (by simp) (by
      repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
      simp)
    close_cut
  · have ra := full5 da ha.symm xa.symm av ta.symm ya.symm (by logic)
    have rb := full5 db hb.symm xb.symm bz tb.symm yb.symm (by logic)
    apply H.sepSix {x,h,a,b,v,z} y t (by simp) (by
      repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
      simp)
    close_cut
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Hyp.force (H : Hyp G) (dh : D h = 5) (dx : D x = 4)
    (hx : A h x) (pure : Pure G x) (many : 3 ≤ (L h).card)
    (xy : A x y) (dy : D y = 4) : A h y := by
  by_contra nhy
  have miss : ∀ i, A x i → D i = 4 → ¬ A h i := by
    intro i xi di hi
    have := pure.row xy dy i xi (by logic)
    omega
  obtain ⟨a,b,da,db,ha,hb,xa,xb,ab⟩ := H.twoFives dx pure dh hx miss
  obtain ⟨v,hv,nv⟩ := more many {x} (by simp)
  obtain ⟨z,hz,nz⟩ := more many {x,v} (by small)
  simp only [mem_insert,mem_singleton] at nv nz
  obtain ⟨hv,dv⟩ := memLow.mp hv
  obtain ⟨hz,dz⟩ := memLow.mp hz
  have rx := full4 dx hx.symm xa xb xy (by logic)
  have rh := full5 dh hx hv hz ha hb (by logic)
  have nv' := H.noTriple dh da db dx dy dv (by logic) hx xa.symm xb.symm xy ha hb ab nhy hv
  have nz' := H.noTriple dh da db dx dy dz (by logic) hx xa.symm xb.symm xy ha hb ab nhy hz
  have modes : (A a b ∧ ¬ A y a ∧ ¬ A y b) ∨ (¬ A a b ∧ A y a ∧ A y b ∧ ¬ A y v ∧ ¬ A y z) := by
    by_cases e : A y a
    · obtain ⟨i,xi,yi,ia⟩ := H.common da dx dy xa.symm e.symm xy
      have ib : i = b := by logic
      subst i
      have ne := H.noAdj da db dx dy xa.symm e.symm xb.symm yi.symm xy
      exact .inr ⟨ne,e,yi,fun yv => H.thirdHigh dy dx da db xy.symm e yi ab yv nv dv,
        fun yz => H.thirdHigh dy dx da db xy.symm e yi ab yz (by logic) dz⟩
    have f : ¬ A y b := by
      intro yb
      obtain ⟨i,xi,yi,ib⟩ := H.common db dx dy xb.symm yb.symm xy
      logic
    obtain ⟨P,hP,sub⟩ := H.nr x
    have oy := hP.peel y h (by logic)
    exact .inl ⟨(hP.tri (a:=a) (b:=b) (c:=h) (by grind)).1,e,f⟩
  obtain ⟨P,hP,sub⟩ := H.ring h x
  have narrow : ∀ i, P i → i = y ∨ i = a ∨ i = b ∨ i = v ∨ i = z := by logic
  have noY : ¬ A y a → ¬ P y := by
    intro no
    by_cases e : A y v
    · have yz : ¬ A y z := fun yz => H.three dy dx dv dz xy.symm e yz (by logic) (by logic) (by logic)
      exact hP.peel y v (by logic)
    exact hP.peel y z (by logic)
  have py : P y → ¬ A y v ∧ ¬ A y z := by grind
  have pv : P v := by
    by_contra no
    have oz : ¬ P z := by
      by_cases az : A a z
      · have := nz' az
        exact hP.peel z a (by logic)
      exact hP.peel z b (by logic)
    obtain ⟨ya,ea,yb⟩ := hP.tri (a:=y) (b:=a) (c:=b) (by grind)
    logic
  obtain ⟨i,j,pi,pj,ij,vi,vj⟩ := hP.2 v pv
  have vz : A v z := by logic
  have pz : P z := by logic
  obtain ⟨u,w,pu,pw,uw,zu,zw⟩ := hP.2 z pz
  have nav := H.noAdj dh da dv dz hv hz
  have nbv := H.noAdj dh db dv dz hv hz
  have cases : A a b ∨ (A y a ∧ A y b) := by grind
  have orient : (A a v ∧ A b z) ∨ (A b v ∧ A a z) := by
    have na : A a v → ¬ A a z := fun i j => nav i j vz ha
    have nb : A b v → ¬ A b z := fun i j => nbv i j vz hb
    logic
  rcases orient with ⟨av,bz⟩|⟨bv,az⟩
  · exact H.finishMiss dh da db dx dy dv dz hx hv hz ha hb xa xb xy nhy ab
      (by logic) (by logic) vz av bz (nv' av) (by logic) cases
  · exact H.finishMiss dh db da dx dy dv dz hx hv hz hb ha xb xa xy nhy ab.symm
      (by logic) (by logic) vz bv az (by logic) (nz' az) (by logic)
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

lemma Pure.small (pure : Pure G x) (xt : A x t) (dt : 6 ≤ D t) : False := by
  obtain ⟨y,_,dy,rest⟩ := pure
  have := rest _ xt (by grind)
  omega

lemma Hyp.pureThree (H : Hyp G) (dh : D h = 5) (dx : D x = 4)
    (hx : A h x) (pure : Pure G x) (many : 3 ≤ (L h).card) :
    (L h).card = 3 ∧ (Special G x ∨ ∃ t, A h t ∧ Pays G t) ∧
    ∃ y, A x y ∧ A h y ∧ D y = 4 ∧ (L y).card = 1 := by
  obtain ⟨y,xy,dy,rest⟩ := pure
  have hy := H.force dh dx hx ⟨y,xy,dy,rest⟩ many xy dy
  obtain ⟨a,xa,ya,ah⟩ := H.common dh dx dy hx hy xy
  have da := rest a xa (by logic)
  obtain ⟨p,xp,ph,pa,py⟩ := extra3 (by omega : 3 < D x) hx.symm xa xy
  obtain ⟨q,yq,qh,qa,qx⟩ := extra3 (by omega : 3 < D y) hy.symm ya xy.symm
  have dp := rest p xp py
  have dq := H.thirdHigh dy dx dh da xy.symm hy.symm ya ah.symm yq qx
  obtain ⟨nha,pq,hp,ap,hq,aq⟩ := H.corners dh da ah.symm dx dy hx hy xa.symm ya.symm xy
    xp ph pa py yq qh qa qx
  have rx := full4 dx hx.symm xa xy xp (by logic)
  have ry := full4 dy hy.symm ya xy.symm yq (by logic)
  refine ⟨?_,?_,y,xy,hy,dy,fewLow xy.symm dx (by logic)⟩
  · have := (H.atFive dh).1
    by_contra bad
    exact pq (highUnique dh (by omega) hp (by omega) hq dq)
  by_cases e : D q = 5
  · left
    refine ⟨p,xp,dp,⟨y,xy,dy,rest⟩,y,xy,dy,⟨x,xy.symm,dx,?_⟩,?_,?_⟩ <;> logic
  have := H.min q
  exact .inr ⟨q,hq,H.pays (by omega) hq aq (by omega) (by omega) ah.symm⟩

lemma Pure.one (pure : Pure G x) : (L x).card = 1 := by
  obtain ⟨y,xy,dy,rest⟩ := pure
  apply fewLow xy dy
  intro i xi di
  by_contra ne
  have := rest i xi ne
  omega

lemma Hyp.noMix (H : Hyp G) (dh : D h = 5) (dx : D x = 4)
    (hx : A h x) (pure : Pure G x) (many : 3 ≤ (L h).card)
    (hz : A h z) (dz : D z = 4) (mz : 2 ≤ (L z).card) : False := by
  obtain ⟨k,_,y,xy,hy,dy,ey⟩ := H.pureThree dh dx hx pure many
  obtain ⟨v,p,t,hv,zv,zp,dv,_,_,ev,ht,zt,vt,dt⟩ := H.mPair dh dz hz mz many
  have ex := pure.one
  have xz : x ≠ z := by grind
  have xv : x ≠ v := fun e => pure.small (e.symm ▸ vt) dt
  have yz : y ≠ z := by grind
  have yv : y ≠ v := fun e => H.path dh dx dy dz hx hy hz xy (e.symm ▸ zv.symm) xz
  have eq : ({x,y,z} : Finset V) = L h := by
    apply eq_of_subset_of_card_le
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [memLow]
      logic
    rw [k]
    simp [xy.ne,xz,yz]
  have m := (memLow.mpr ⟨hv,dv⟩ : v ∈ L h)
  rw [←eq] at m
  simp only [mem_insert,mem_singleton] at m
  logic
end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

variable {S T : Finset (Fin n)}

lemma octTotal (os : Octa G S) :
    (∑ u ∈ univ \ S, (N u ∩ S).card) ≤ 4 := by
  have eq (x : V) (T : Finset V) : N x ∩ T = T.filter (A x) := by
    ext i
    simp [mem_neighborFinset,and_comm]
  have swap : (∑ u ∈ univ \ S, (N u ∩ S).card) =
      ∑ i ∈ S, (N i ∩ (univ \ S)).card := by
    simp only [eq,indic]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun u _ => by split_ifs <;> logic
  rw [swap]
  have bound : ∀ i ∈ S, (N i ∩ (univ \ S)).card + (if D i = 4 then 1 else 0) ≤ 1 := by
    intro i hi
    obtain ⟨deg,cap⟩ := os.2.2 i hi
    have e : N i ∩ (univ \ S) = N i \ S := by ext; simp
    have := card_sdiff_add_card_inter (N i) S
    rw [card_neighborFinset_eq_degree] at this
    rw [e]
    split_ifs <;> omega
  have h := sum_le_sum bound
  rw [sum_add_distrib,←indic,os.2.1,sum_const,smul_eq_mul,os.1] at h
  omega

lemma Hyp.exterior (H : Hyp G) (os : Octa G S) : 4 ≤ (boundary G S).card := by
  by_contra! h
  let B := boundary G S
  have hB : B.card ≤ 3 := by unfold B; omega
  have cs := os.1
  have hs : S.Nonempty := card_pos.mp (by omega)
  have sub : univ \ S ⊆ B := by
    intro y hy
    rw [mem_sdiff] at hy
    by_contra notB
    obtain ⟨x,hx⟩ := hs
    have hx' : x ∉ B := by simp [B,boundary,hx]
    let X : {v // v ∉ B} := ⟨x,hx'⟩
    let Y : {v // v ∉ B} := ⟨y,notB⟩
    have hr := (H.conn B hB).preconnected X Y
    apply hy.2
    change Y.val ∈ S
    rw [reachable_iff_reflTransGen] at hr
    suffices ∀ Z : {v // v ∉ B}, Relation.ReflTransGen (G.induce {v | v ∉ B}).Adj X Z →
        Z.val ∈ S from this Y hr
    intro Z hZ
    induction hZ with
    | refl => exact hx
    | @tail v w _ adj ih =>
      by_contra hw
      exact w.property (mem_filter.mpr ⟨mem_univ _,hw,v.val,ih,induce_adj.mp adj⟩)
  have c : (univ \ S).card = 3 := by
    have := card_le_card sub
    have := H.big
    simp only [card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin] at *
    omega
  have bound : ∀ i ∈ univ \ S, 2 ≤ (N i ∩ S).card := by
    intro i hi
    have sub' : N i \ S ⊆ (univ \ S).erase i := by
      intro j hj
      simp only [mem_sdiff,mem_neighborFinset,mem_univ,mem_erase] at *
      logic
    have h1 := card_le_card sub'
    rw [card_erase_of_mem hi,c] at h1
    have h2 := card_sdiff_add_card_inter (N i) S
    rw [card_neighborFinset_eq_degree] at h2
    have := H.min i
    omega
  have aux := sum_le_sum bound
  rw [sum_const,c,smul_eq_mul] at aux
  have := octTotal os
  omega

lemma Hyp.oneContact (H : Hyp G) (os : Octa G S) (out : x ∉ S) :
    (N x ∩ S).card ≤ 1 := by
  by_contra! bad
  let f (i : V) := if i ∈ boundary G S then 1 else (0 : ℕ)
  have eq : (univ \ S).filter (· ∈ boundary G S) = boundary G S := by
    ext i
    simp [boundary]
  have aux : (∑ i ∈ univ \ S, f i) = (boundary G S).card := by
    rw [←eq]
    exact (indic _ _).symm
  have lt : (∑ i ∈ univ \ S, f i) < ∑ i ∈ univ \ S, (N i ∩ S).card := by
    apply sum_lt_sum
    · intro i _
      unfold f
      split_ifs with hi
      · obtain ⟨_,_,j,hj,ji⟩ := mem_filter.mp hi
        exact card_pos.mpr ⟨j,by simp [mem_neighborFinset,ji.symm,hj]⟩
      · omega
    · exact ⟨x,by simp [out],by unfold f; split_ifs <;> omega⟩
  have := octTotal os
  have := H.exterior os
  omega

lemma Hyp.exitEq (H : Hyp G) (os : Octa G S) (out : x ∉ S)
    (hs : h ∈ S) (bs : b ∈ S) (hx : A h x) (bx : A b x) : h = b := by
  by_contra ne
  exact (not_lt.mpr (H.oneContact os out)) (one_lt_card.mpr
    ⟨h,by simp [mem_neighborFinset,hx.symm,hs],b,by simp [mem_neighborFinset,bx.symm,bs],ne⟩)

lemma Hyp.blocks (H : Hyp G) (os : Octa G S) (ot : Octa G T)
    (xs : x ∈ S) (xt : x ∈ T) : S = T := by
  have cap := (os.2.2 x xs).2
  have c : 3 ≤ (S ∩ T).card := by
    have aux := card_union_add_card_inter (N x ∩ S) (N x ∩ T)
    have sub : (N x ∩ S) ∪ (N x ∩ T) ⊆ N x := by intro i hi; simp only [mem_inter,mem_union] at *; grind
    have sub' : (N x ∩ S) ∩ (N x ∩ T) ⊆ S ∩ T := by intro i hi; simp only [mem_inter] at *; grind
    have h1 := card_le_card sub
    rw [card_neighborFinset_eq_degree] at h1
    rw [(os.2.2 x xs).1,(ot.2.2 x xt).1] at aux
    have := card_le_card sub'
    omega
  apply eq_of_subset_of_card_le _ (by rw [os.1,ot.1])
  intro y ys
  by_contra no
  have h1 := H.oneContact ot no
  have sub : (N y ∩ S) ∪ (S ∩ T) ⊆ S.erase y := by
    intro i hi
    simp only [mem_inter,mem_union,mem_neighborFinset,mem_erase] at *
    logic
  have sub' : (N y ∩ S) ∩ (S ∩ T) ⊆ N y ∩ T := by
    intro i hi; simp only [mem_inter] at *; grind
  have h2 := card_le_card sub
  have h3 := card_le_card sub'
  rw [card_erase_of_mem ys,os.1] at h2
  have aux := card_union_add_card_inter (N y ∩ S) (S ∩ T)
  rw [(os.2.2 y ys).1] at aux
  omega

lemma Hyp.exitLow (H : Hyp G) (os : Octa G S) (out : x ∉ S)
    (dx : D x = 4) (hs : h ∈ S) (hx : A h x) :
    (L x).card ≤ 1 ∧ ¬ Pure G x ∧ ∀ i, A x i → ¬ A h i := by
  obtain ⟨ins,cap⟩ := os.2.2 h hs
  have aux := card_sdiff_add_card_inter (N h) S
  rw [card_neighborFinset_eq_degree,ins] at aux
  have mx : x ∈ N h \ S := by simp [mem_neighborFinset,hx,out]
  have first := card_pos.mpr ⟨x,mx⟩
  have dh : D h = 5 := by omega
  have inside (i : V) (hi : A h i) (ix : i ≠ x) : i ∈ S := by
    by_contra no
    have : 1 < (N h \ S).card := one_lt_card.mpr ⟨i,by simp [mem_neighborFinset,hi,no],x,mx,ix⟩
    omega
  have iso (i : V) (xi : A x i) (hi : A h i) : False :=
    hi.ne (H.exitEq os out hs (inside i hi xi.ne.symm) hx xi.symm)
  refine ⟨?_,?_,iso⟩
  · by_contra! bad
    obtain ⟨t,ht,xt,_,_⟩ := H.fromM dh dx hx bad
    exact iso t xt ht
  intro pure
  obtain ⟨a,_,_,_,ha,_,xa,_⟩ := H.twoFives dx pure dh hx (fun i xi _ => iso i xi)
  exact iso a xa ha

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.makeOct (_H : Hyp G) (dx : D x = 4) (dy : D y = 4) (da : D a = 5)
    (db : D b = 5) (dc : D c = 5) (dd : D d = 5)
    (xy : x ≠ y) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (adj : ∀ i ∈ ({x,y,a,b,c,d} : Finset V),
      ∃ j ∈ ({x,y,a,b,c,d} : Finset V), i ≠ j ∧
      ∀ k ∈ ({x,y,a,b,c,d} : Finset V), A i k ↔ k ≠ i ∧ k ≠ j) :
    Octa G {x,y,a,b,c,d} := by
  let S : Finset V := {x,y,a,b,c,d}
  have size : S.card = 6 := by
    have xa : x ≠ a := by grind
    have xb : x ≠ b := by grind
    have xc : x ≠ c := by grind
    have xd : x ≠ d := by grind
    have ya : y ≠ a := by grind
    have yb : y ≠ b := by grind
    have yc : y ≠ c := by grind
    have yd : y ≠ d := by grind
    simp [S,card_insert_of_notMem,xy,ab,ac,ad,bc,bd,cd,xa,xb,xc,xd,ya,yb,yc,yd]
  refine ⟨size,?_,?_⟩
  · have eq : S.filter (fun i => D i = 4) = {x,y} := by
      ext i
      simp only [S,mem_filter,mem_insert,mem_singleton]
      grind
    rw [show ({x,y,a,b,c,d} : Finset V) = S by rfl,eq]
    simp [xy]
  intro i hi
  obtain ⟨j,hj,ne,row⟩ := adj i hi
  have eq : N i ∩ S = (S.erase i).erase j := by
    ext k
    simp only [mem_inter,mem_neighborFinset,mem_erase]
    grind
  have js : j ∈ S.erase i := mem_erase.mpr ⟨ne.symm,hj⟩
  constructor
  · change (N i ∩ S).card = 4
    rw [eq,card_erase_of_mem js,card_erase_of_mem hi,size]
  simp only [mem_insert,mem_singleton] at hi
  grind

lemma Hyp.square (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (ne : x ≠ y)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dd : D d = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ya : A y a) (yb : A y b) (yc : A y c) (yd : A y d)
    (ab : A a b) (bc : A b c) (cd : A c d) (ad : A a d) (ac : a ≠ c) (bd : b ≠ d)
    (nac : ¬ A a c) (nbd : ¬ A b d) : Octa G {x,y,a,b,c,d} := by
  have nxy : ¬ A x y := fun e => H.noAdj da db dx dy xa.symm ya.symm xb.symm yb.symm e ab
  apply H.makeOct dx dy da db dc dd ne ab.ne ac ad.ne bc.ne bd cd.ne
  intro i hi
  simp only [mem_insert,mem_singleton] at *
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨y,by logic⟩
  · exact ⟨x,by logic⟩
  · exact ⟨c,by logic⟩
  · exact ⟨d,by logic⟩
  · exact ⟨a,by logic⟩
  · exact ⟨b,by logic⟩

lemma Hyp.specialOct (H : Hyp G) (dx : D x = 4) (sx : Special G x) :
    ∃ S, Octa G S ∧ x ∈ S := by
  obtain ⟨p,xp,dp,pure,y,xy,dy,pureY,npy,rest⟩ := sx
  obtain ⟨h,xh,hp,hy⟩ := extra2 (by omega : 2 < D x) xp xy
  obtain ⟨a,xa,ap,ay,ah⟩ := extra3 (by omega : 3 < D x) xp xy xh
  have dh := pure.row xy dy _ xh hy
  have da := pure.row xy dy _ xa ay
  have yh := rest _ xh hy hp
  have ya := rest _ xa ay ap
  obtain ⟨q,yq,qx,qh,qa⟩ := extra3 (by omega : 3 < D y) xy.symm yh ya
  have dq := pureY.row xy.symm dx _ yq qx
  obtain ⟨nha,pq,hhp,aap,hq,aq⟩ := H.corners dh da ah.symm dx dy xh.symm yh.symm
    xa.symm ya.symm xy xp hp.symm ap.symm (by logic) yq qh qa qx
  have epq := H.oct dh da ah.symm dx dy xh.symm yh.symm xa.symm ya.symm xy
    xp hp.symm ap.symm (by logic) yq qh qa qx dp dq
  have rx := full4 dx xh xa xy xp (by logic)
  have nxq : ¬ A x q := by logic
  refine ⟨{x,y,h,a,p,q},?_,by simp⟩
  apply H.makeOct dx dy dh da dp dq xy.ne ah.symm hp qh.symm ap qa.symm pq
  intro i hi
  simp only [mem_insert,mem_singleton] at *
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨q,by logic⟩
  · exact ⟨p,by logic⟩
  · exact ⟨a,by logic⟩
  · exact ⟨h,by logic⟩
  · exact ⟨y,by logic⟩
  · exact ⟨x,by logic⟩

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.fourCorner (H : Hyp G) (dh : D h = 5) (dt : D t = 6)
    (dx : D x = 4) (dy : D y = 4) (dv : D v = 4) (dz : D z = 4)
    (hx : A h x) (hy : A h y) (hv : A h v) (hz : A h z) (ht : A h t)
    (xy : A x y) (xt : A x t) (yt : A y t) (xp : A x p) (yq : A y q)
    (tp : A t p) (tq : A t q) (tv : A t v)
    (nhp : ¬ A h p) (nhq : ¬ A h q) (pq : p ≠ q)
    (dp : D p ≠ 4) (dq : D q ≠ 4) (ph : p ≠ h) (qh : q ≠ h)
    (ne : v ≠ x ∧ v ≠ y ∧ z ≠ x ∧ z ≠ y ∧ v ≠ z) : False := by
  have rh := full5 dh hx hy hv hz ht (by logic)
  have rx := full4 dx hx.symm xy xt xp (by logic)
  have ry := full4 dy hy.symm xy.symm yt yq (by logic)
  have rt := full6 dt ht.symm xt.symm yt.symm tp tq tv (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring h x
  obtain ⟨Q,hQ,sQ⟩ := H.ring h y
  have oy := hP.peel y t (by logic)
  have ox := hQ.peel x t (by logic)
  by_cases vz : A v z
  · by_cases vp : A v p
    · have rv := full4 dv hv.symm tv.symm vz vp (by logic)
      apply H.sep {h,t,x,y,v} p q z (by simp) (by small)
      close_cut
    by_cases vq : A v q
    · have rv := full4 dv hv.symm tv.symm vz vq (by logic)
      apply H.sep {h,t,x,y,v} p q z (by simp) (by small)
      close_cut
    have zp : A z p := by
      by_contra bad
      have op := hP.peel p t (by logic)
      exact (show ¬ A t z by logic) (hP.tri (a:=t) (b:=z) (c:=v) (by grind)).1
    have zq : A z q := by
      by_contra bad
      have oq := hQ.peel q t (by logic)
      exact (show ¬ A t z by logic) (hQ.tri (a:=t) (b:=z) (c:=v) (by grind)).1
    have rz := full4 dz hz.symm vz.symm zp zq (by logic)
    obtain ⟨i,vi,ih,it,iz⟩ := extra3 (by omega : 3 < D v) hv.symm tv.symm vz
    have rv := full4 dv hv.symm tv.symm vz vi (by logic)
    obtain ⟨R,hR,sR⟩ := H.nr v
    have oi := hR.peel i h (by logic)
    exact (show ¬ A t z by logic) (hR.tri (a:=t) (b:=z) (c:=h) (by grind)).1
  have oz := hP.peel z p (by logic)
  have oz' := hQ.peel z q (by logic)
  have vp := (hP.tri (a:=v) (b:=p) (c:=t) (by grind)).1
  have vq := (hQ.tri (a:=v) (b:=q) (c:=t) (by grind)).1
  have rv := full4 dv hv.symm tv.symm vp vq (by logic)
  apply H.sep {h,t,x,y,v} p q z (by simp) (by small)
  close_cut
lemma Hyp.fourSeven (H : Hyp G) (dh : D h = 5) (eq : (L h).card = 4) :
    ∃ a, A h a ∧ 7 ≤ D a := by
  obtain ⟨a,ma⟩ := card_pos.mp ((H.atFive dh).2 eq)
  obtain ⟨ha,da⟩ := memBig.mp ma
  have na : D a ≠ 4 := by omega
  have sub : insert a (lows G h) ⊆ N h := insert_subset
    (by simp [mem_neighborFinset,ha]) (filter_subset _ _)
  have count := card_insert_of_notMem (show a ∉ lows G h by simp [memLow,na])
  have ch : (N h).card = 5 := by rw [card_neighborFinset_eq_degree,dh]
  have := card_le_card sub
  have row := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨P,hP,inside⟩ := H.nr h
  have low (i : V) (pi : P i) (ne : i ≠ a) : D i = 4 := by
    have hi : i ∈ N h := by simpa [mem_neighborFinset] using inside i pi
    rw [← row, mem_insert, memLow] at hi
    exact (hi.resolve_left ne).2
  have pair (i : V) (pi : P i) (di : D i = 4) :
      A a i ∧ ∃ j, P j ∧ D j = 4 ∧ A i j := by
    obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
    by_cases ja : j = a
    · exact ⟨ja ▸ ij.symm,k,pk,low k pk (by grind),ik⟩
    by_cases ka : k = a
    · exact ⟨ka ▸ ik.symm,j,pj,low j pj ja,ij⟩
    exact (H.path dh (low j pj ja) di (low k pk ka) (inside j pj) (inside i pi)
      (inside k pk) ij.symm ik jk).elim
  obtain ⟨x,px,xa,_⟩ := hP.escape a a
  have dx := low x px xa
  obtain ⟨ax,y,py,dy,xy⟩ := pair x px dx
  have hx := inside x px
  have hy := inside y py
  obtain ⟨p,xp,ph,py',pa⟩ := extra3 (by omega : 3 < D x) hx.symm xy ax.symm
  obtain ⟨q,yq,qh,qa,qx,pq,nhp,nhq,ap,aq⟩ :=
    H.exits dh eq dx dy hx hy xy ha ax.symm (pair y py dy).1.symm na xp ph py' pa
  by_cases dp : D p = 4
  · exact H.seven dh eq dx hx (twoLow xy dy xp dp py'.symm)
  by_cases dq : D q = 4
  · exact H.seven dh eq dy hy (twoLow xy.symm dx yq dq qx.symm)
  refine ⟨a,ha,?_⟩
  by_contra! bad
  have six : D a = 6 := by omega
  have ay := (pair y py dy).1
  obtain ⟨v,hv,nv⟩ := more eq.ge {x,y} (by small)
  obtain ⟨z,hz,nz⟩ := more eq.ge {x,y,v} (by small)
  simp only [mem_insert,mem_singleton] at nv nz
  obtain ⟨hv,dv⟩ := memLow.mp hv
  obtain ⟨hz,dz⟩ := memLow.mp hz
  by_cases av : A a v
  · exact H.fourCorner dh six dx dy dv dz hx hy hv hz ha xy ax.symm ay.symm xp yq ap aq
      av nhp nhq pq dp dq ph qh (by logic)
  by_cases az : A a z
  · exact H.fourCorner dh six dx dy dz dv hx hy hz hv ha xy ax.symm ay.symm xp yq ap aq
      az nhp nhq pq dp dq ph qh (by logic)
  have rh := full5 dh hx hy hv hz ha (by logic)
  have rx := full4 dx hx.symm xy ax.symm xp (by logic)
  have ry := full4 dy hy.symm xy.symm ay.symm yq (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring h x
  have oy := hQ.peel y a (by logic)
  have oa := hQ.peel a p (by logic)
  obtain ⟨vp,zp,vz⟩ := hQ.tri (a:=v) (b:=p) (c:=z) (by grind)
  obtain ⟨R,hR,sR⟩ := H.ring h y
  have ox := hR.peel x a (by logic)
  have oa' := hR.peel a q (by logic)
  obtain ⟨vq,zq,_⟩ := hR.tri (a:=v) (b:=q) (c:=z) (by grind)
  have rv := full4 dv hv.symm vz vp vq (by logic)
  have rz := full4 dz hz.symm vz.symm zp.symm zq.symm (by logic)
  apply H.sep {h,x,y,v,z} a p q (by simp) (by small)
  close_cut

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.noLowSix (H : Hyp G) (dt : D t = 6) (dx : D x = 4) (dy : D y = 4)
    (dp : D p = 4) (xt : A x t) (yt : A y t) (pt : A p t) (xy : A x y) (xp : A x p)
    (yp : A y p) : False := by
  obtain ⟨a,xa,ay,ap,at'⟩ := extra3 (by omega : 3 < D x) xy xp xt
  obtain ⟨b,c,yb,pc,ta,tb,tc,ab,ac,bx,bp,bt,cx,cy,ct,bc⟩ :=
    H.frame dx dy dp xy xp yp xt yt pt xa ay ap at'
  have rx := full4 dx xt xy xp xa (by logic)
  have ry := full4 dy yt xy.symm yp yb (by logic)
  have rp := full4 dp pt xp.symm yp.symm pc (by logic)
  have rt := full6 dt xt.symm yt.symm pt.symm ta tb tc (by logic)
  apply H.sep {x,y,p,t} a b c (by simp) (by small)
  close_cut

variable {u w : Fin n}

lemma Hyp.sixTu (H : Hyp G) (dt : D t = 6) (dh : D h = 5)
    (dx : D x = 4) (dy : D y = 4) (dp : D p = 4) (du : D u ≠ 4)
    (ht : A h t) (hx : A h x) (hy : A h y) (xy : A x y) (xt : A x t)
    (yt : A y t) (xp : A x p) (yu : A y u) (uh : u ≠ h) (ut : u ≠ t)
    (nhp : ¬ A h p) : A t u := by
  by_contra ntu
  have rx := full4 dx hx.symm xy xp xt (by logic)
  have ry := full4 dy hy.symm xy.symm yt yu (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have pt : A p t := by
    by_contra no
    have out := hP.peel p u (by logic)
    exact ntu (hP.tri (a:=t) (b:=u) (c:=h) (by grind)).1
  have hu : A h u := by
    by_contra no
    have out := hP.peel h t (by logic)
    exact ntu (hP.tri (a:=t) (b:=u) (c:=p) (by grind)).1
  have pu : A p u := by
    by_contra no
    have out := hP.peel u h (by logic)
    exact nhp (hP.tri (a:=h) (b:=p) (c:=t) (by grind)).1
  obtain ⟨v,tv,vh,vx,vy,vp⟩ := extra4 (by omega : 4 < D t) ht.symm xt.symm yt.symm pt.symm
  obtain ⟨w,tw,wh,wx,wy,wp,wv⟩ := extra5 (by omega : 5 < D t) ht.symm xt.symm yt.symm pt.symm tv
  have rt := full6 dt ht.symm xt.symm yt.symm pt.symm tv tw (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring t x
  have oy := hQ.peel y h (by logic)
  obtain ⟨r,hr,rh,rx',ry',ru⟩ := extra4 (by omega : 4 < D h) ht hx hy hu
  have hrow := full5 dh ht hx hy hu hr (by logic)
  have oh := hQ.peel h r (by logic)
  obtain ⟨pv,_,pw⟩ := hQ.tri (a:=p) (b:=v) (c:=w) (by grind)
  have := full4 dp xp.symm pt pu pv (by logic) w pw
  logic

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

variable {u w : Fin n}

lemma Hyp.sixMatched (H : Hyp G) (dt : D t = 6) (dh : D h = 5)
    (dx : D x = 4) (dy : D y = 4) (dp : D p = 4)
    (ht : A h t) (hx : A h x) (hy : A h y) (xy : A x y) (xt : A x t)
    (yt : A y t) (xp : A x p) (nhp : ¬ A h p) : (L h).card = 2 ∧ ¬ Exceptional G t := by
  have onlyX := H.pairLow dh dx dy dp hx hy xy xp (by logic)
  obtain ⟨u,yu,uh,ux,ut⟩ := extra3 (by omega : 3 < D y) hy.symm xy.symm yt
  have du : D u ≠ 4 := fun e => ux (onlyX u yu e)
  have tu := H.sixTu dt dh dx dy dp du ht hx hy xy xt yt xp yu uh ut nhp
  have pay := H.pays (by omega) ht tu.symm (by omega) du uh.symm
  refine ⟨?_,by unfold Pays at pay; unfold Exceptional; omega⟩
  have low := twoLow hx dx hy dy xy.ne
  by_contra bad
  obtain ⟨w,hw,nw⟩ := more (show 3 ≤ (L h).card by omega) {x,y} (by small)
  simp only [mem_insert,mem_singleton] at nw
  obtain ⟨hw,dw⟩ := memLow.mp hw
  have rx := full4 dx hx.symm xy xp xt (by logic)
  have ry := full4 dy hy.symm xy.symm yt yu (by logic)
  by_cases hu : A h u
  · have rh := full5 dh hx hy ht hu hw (by logic)
    obtain ⟨P,hP,sub⟩ := H.ring h y
    have ox := hP.peel x t (by logic)
    obtain ⟨tw,wu,_⟩ := hP.tri (a:=t) (b:=w) (c:=u) (by grind)
    obtain ⟨r,tr,rh',rx',ry',ru,rw⟩ := extra5 (by omega : 5 < D t)
      ht.symm xt.symm yt.symm tu tw
    have rt := full6 dt ht.symm xt.symm yt.symm tu tw tr (by logic)
    obtain ⟨b,wb,bh,bt,bu⟩ := extra3 (by omega : 3 < D w) hw.symm tw.symm wu
    have roww := full4 dw hw.symm tw.symm wu wb (by logic)
    have alt : r = b ∨ r = p := by
      by_contra no
      obtain ⟨Q,hQ,sQ⟩ := H.ring h t
      have ox' := hQ.peel x y (by logic)
      have oy := hQ.peel y u (by logic)
      have := (hQ.tri (a:=w) (b:=r) (c:=u) (by grind)).1
      logic
    apply H.sep {h,t,x,y,w} u p b (by simp) (by small)
    close_cut
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have oh := hP.peel h t (by logic)
  obtain ⟨tp,pu,_⟩ := hP.tri (a:=t) (b:=p) (c:=u) (by grind)
  obtain ⟨a,ha,ax,ay,at',aw⟩ := extra4 (by omega : 4 < D h) hx hy ht hw
  have rh := full5 dh hx hy ht hw ha (by logic)
  obtain ⟨r,tr,rh',rx',ry',ru,rp⟩ := extra5 (by omega : 5 < D t)
    ht.symm xt.symm yt.symm tu tp
  have rt := full6 dt ht.symm xt.symm yt.symm tu tp tr (by logic)
  obtain ⟨b,pb,bx,bt,bu⟩ := extra3 (by omega : 3 < D p) xp.symm tp.symm pu
  have rowp := full4 dp xp.symm tp.symm pu pb (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring h x
  have oy := hQ.peel y t (by logic)
  have ra : r = a ∨ r = w := by
    by_contra no
    have ot := hQ.peel t p (by logic)
    obtain ⟨pa,_,pw⟩ := hQ.tri (a:=p) (b:=a) (c:=w) (by grind)
    logic
  have ba : b = a ∨ b = w := by
    by_contra no
    have op := hQ.peel p t (by logic)
    obtain ⟨ta,_,tw⟩ := hQ.tri (a:=t) (b:=a) (c:=w) (by grind)
    logic
  apply H.sep {h,t,x,y,p} u a w (by simp) (by small)
  close_cut

lemma Hyp.sixM (H : Hyp G) (dx : D x = 4) (mx : 2 ≤ (L x).card) (dh : D h = 5)
    (dt : D t = 6) (hx : A h x) (tx : A t x) : (L h).card = 2 ∧ ¬ Exceptional G t := by
  obtain ⟨y,p,xy,xp,dy,dp,yp⟩ := getTwo mx
  have rx := full4 dx hx.symm tx.symm xy xp (by logic)
  obtain ⟨s,hs,xs,ds,_⟩ := H.fromM dh dx hx mx
  have st : s = t := by logic
  subst s
  by_cases hy : A h y
  · have nhp : ¬ A h p := fun e => H.path dh dy dx dp hy hx e xy.symm xp yp
    obtain ⟨i,_,xi,yi,di,_⟩ := H.matchedPays dh dx dy dp hx hy xy xp yp
    exact H.sixMatched dt dh dx dy dp hs hx hy xy tx.symm (by logic) xp nhp
  by_cases hp : A h p
  · obtain ⟨i,_,xi,pi,di,_⟩ := H.matchedPays dh dx dp dy hx hp xp xy yp.symm
    exact H.sixMatched dt dh dx dp dy hs hx hp xp tx.symm (by logic) xy hy
  obtain ⟨P,hP,sub⟩ := H.nr x
  have oh := hP.peel h t (by logic)
  obtain ⟨yt,tp,e⟩ := hP.tri (a:=y) (b:=t) (c:=p) (by grind)
  exact (H.noLowSix dt dx dy dp tx.symm yt tp.symm xy xp e).elim

lemma Hyp.singleHigh (H : Hyp G) (ex : Exceptional G t) (th : A t h) (dh : D h ≠ 4)
    (ta : A t a) (da : D a ≠ 4) : h = a := by
  by_contra ne
  have := H.pays ex.1.ge th.symm ta.symm dh da ne
  unfold Pays at this
  unfold Exceptional at ex
  omega

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.sixEdge (H : Hyp G) (dx : D x = 4) (dy : D y = 4)
    (dh : D h = 5) (da : D a = 5) (ha : h ≠ a)
    (hx : A h x) (ax : A a x) (tx : A t x) (xy : A x y)
    (th : A t h) (ty : A t y) (ex : Exceptional G t) : False := by
  have dt := ex.1
  have nta : ¬ A t a := fun e => ha (H.singleHigh ex th (by omega) e (by omega))
  have rx := full4 dx xy hx.symm ax.symm tx.symm (by logic)
  have hy : A h y := by
    by_contra no
    obtain ⟨P,hP,sub⟩ := H.nr x
    have ay : A a y := by
      by_contra nay
      have oy := hP.peel y t (by logic)
      exact nta (hP.tri (a:=t) (b:=a) (c:=h) (by grind)).1
    obtain ⟨u,yu,ux,ua,ut⟩ := extra3 (by omega : 3 < D y) xy.symm ay.symm ty.symm
    have du : D u ≠ 4 := fun e =>
      (H.sixM dy (twoLow yu e xy.symm dx ux) da dt ay ty).2 ex
    have ntu : ¬ A t u := fun tu => (show h ≠ u by logic) (H.singleHigh ex th (by omega) tu du)
    have ry := full4 dy xy.symm ay.symm ty.symm yu (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.nr y
    have ot := hQ.peel t x (by logic)
    have := (hQ.tri (a:=x) (b:=u) (c:=a) (by grind)).1
    logic
  obtain ⟨u,yu,ux,uh,ut⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm ty.symm
  have du : D u ≠ 4 := fun e =>
    (H.sixM dy (twoLow yu e xy.symm dx ux) dh dt hy ty).2 ex
  have ntu : ¬ A t u := fun tu => uh (H.singleHigh ex tu du th (by omega))
  have ry := full4 dy xy.symm hy.symm ty.symm yu (by logic)
  have au : a ≠ u := by
    intro e
    apply H.sep {x,y} h a t (by simp) (by small)
    close_cut
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have ot := hP.peel t h (by logic)
  obtain ⟨eha,eau,hu⟩ := hP.tri (a:=h) (b:=a) (c:=u) (by grind)
  have rh := full5 dh hx hy th.symm eha hu (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring x h
  have ot' := hQ.peel t y (by logic)
  have := (hQ.tri (a:=y) (b:=a) (c:=u) (by grind)).1
  logic

lemma Hyp.sixE (H : Hyp G) (dx : D x = 4) (ex : (L x).card = 1)
    (dh : D h = 5) (da : D a = 5) (ha : h ≠ a) (hx : A h x) (ax : A a x)
    (tx : A t x) (bad : Exceptional G t) : False := by
  have dt := bad.1
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < (L x).card by omega)
  obtain ⟨xy,dy⟩ := memLow.mp my
  have rx := full4 dx xy hx.symm ax.symm tx.symm (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr x
  have pt : P t := by
    by_contra out
    obtain ⟨hy,ya,e⟩ := hP.tri (a:=h) (b:=y) (c:=a) (by grind)
    exact H.noAdj dh da dx dy hx hy ax ya.symm xy e
  obtain ⟨u,w,pu,pw,uw,tu,tw⟩ := hP.2 t pt
  have ne : ¬ (A t h ∧ A t a) := fun e => ha (H.singleHigh bad e.1 (by omega) e.2 (by omega))
  by_cases th : A t h
  · exact H.sixEdge dx dy dh da ha hx ax tx xy th (by logic) bad
  exact H.sixEdge dx dy da dh ha.symm ax hx tx xy (by logic) (by logic) bad

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.sixMeet (H : Hyp G) (dx : D x = 4) (mx : 2 ≤ (L x).card) (ea : Exceptional G a)
    (ax : A a x) (tx : A t x) (dt : 5 ≤ D t) (ne : t ≠ a) : A a t := by
  classical
  by_contra nat'
  have da := ea.1
  obtain ⟨y,p,xy,xp,dy,dp,yp⟩ := getTwo mx
  have rx := full4 dx ax.symm tx.symm xy xp (by logic)
  have nyp : ¬ A y p := by
    intro e
    obtain ⟨P,hP,sub⟩ := H.nr x
    by_cases ay : A a y
    · by_cases ap : A a p
      · exact H.noLowSix da dx dy dp ax.symm ay.symm ap.symm xy xp e
      have oa := hP.peel a y (by logic)
      obtain ⟨ty,_,tp⟩ := hP.tri (a:=t) (b:=y) (c:=p) (by grind)
      have := H.frame dx dy dp xy xp e tx.symm ty.symm tp.symm ax.symm
        (by logic) (by logic) ne.symm
      obtain ⟨_,_,_,_,ta,_⟩ := this
      exact nat' ta.symm
    have oa := hP.peel a p (by logic)
    obtain ⟨ty,_,tp⟩ := hP.tri (a:=t) (b:=y) (c:=p) (by grind)
    obtain ⟨_,_,_,_,ta,_⟩ := H.frame dx dy dp xy xp e tx.symm ty.symm tp.symm ax.symm
      (by logic) (by logic) ne.symm
    exact nat' ta.symm
  obtain ⟨ay,ty⟩ := H.wings dx ax tx xp ne.symm (by logic) (by logic)
    nat' (by logic) xy (by logic) (by logic) yp
  obtain ⟨b,ab,db⟩ : ∃ b, A a b ∧ D b ≠ 4 := by
    obtain ⟨b,nb,ob⟩ := more (show 6 ≤ (N a).card by rw [card_neighborFinset_eq_degree,da])
      (L a) (by rw [ea.2]; decide)
    rw [mem_neighborFinset] at nb
    exact ⟨b,nb,fun low => ob (memLow.mpr ⟨nb,low⟩)⟩
  let S := (L a).filter fun i => A t i ∧ ∃ j, A i j ∧ A a j ∧ A t j ∧ D j = 4
  apply H.sep S a t b
  · exact ⟨x,mem_filter.mpr ⟨memLow.mpr ⟨ax,dx⟩,tx,y,xy,ay,ty,dy⟩⟩
  · exact (card_filter_le _ _).trans ea.2.le
  intro i mi
  obtain ⟨mi,ti,j,ij,aj,tj,dj⟩ := mem_filter.mp mi
  obtain ⟨ai,di⟩ := memLow.mp mi
  obtain ⟨w,iw,wa,wt,wj⟩ := extra3 (by omega : 3 < D i) ai.symm ti.symm ij
  have ri := full4 di ai.symm ti.symm ij iw (by logic)
  have njw : ¬ A j w := by
    intro jw
    have rj := full4 dj aj.symm tj.symm ij.symm jw (by logic)
    apply H.sep {i,j} a t w (by simp) (by small)
    close_cut
  obtain ⟨aw,tw⟩ := H.wings di ai ti ij ne.symm aj.ne tj.ne nat' njw iw wa wt wj
  have mj : j ∈ S := mem_filter.mpr ⟨memLow.mpr ⟨aj,dj⟩,tj,i,ij.symm,ai,ti,di⟩
  have mw : w ∈ S ∨ w = b := by
    by_cases dw : D w = 4
    · exact .inl (mem_filter.mpr ⟨memLow.mpr ⟨aw,dw⟩,tw,i,iw.symm,ai,ti,di⟩)
    exact .inr (H.singleHigh ea aw dw ab db)
  logic

lemma Hyp.sixPair (H : Hyp G) (dx : D x = 4) (mx : 2 ≤ (L x).card) (ea : Exceptional G a)
    (ax : A a x) (tx : A t x) (ne : t ≠ a) (et : Exceptional G t) : False := by
  classical
  have da := ea.1
  have dt := et.1
  have at' := H.sixMeet dx mx ea ax tx (by omega) ne
  obtain ⟨P,hP,sub⟩ := H.ring a t
  have low (i : V) (pi : P i) : D i = 4 := by
    obtain ⟨ia,it,ai|ti⟩ := sub i pi
    · by_contra no
      exact it (H.singleHigh ea ai no at' (by omega))
    · by_contra no
      exact ia (H.singleHigh et ti no at'.symm (by omega))
  have both (i : V) (pi : P i) : A a i ∧ A t i := by
    obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
    have mi := twoLow ij (low _ pj) ik (low _ pk) jk
    obtain ⟨ia,it,ai|ti⟩ := sub i pi
    · obtain ⟨u,iu,uj,uk,ua⟩ := extra3 (by have := low _ pi; omega : 3 < D i) ij ik ai.symm
      have du : D u ≠ 4 := fun e => H.three (low _ pi) (low _ pj) (low _ pk) e ij ik iu jk uj.symm uk.symm
      have au := H.sixMeet (low _ pi) mi ea ai iu.symm (by have := H.min u; omega) ua
      have := H.singleHigh ea au du at' (by omega)
      exact ⟨ai,by logic⟩
    · obtain ⟨u,iu,uj,uk,ut⟩ := extra3 (by have := low _ pi; omega : 3 < D i) ij ik ti.symm
      have du : D u ≠ 4 := fun e => H.three (low _ pi) (low _ pj) (low _ pk) e ij ik iu jk uj.symm uk.symm
      have tu := H.sixMeet (low _ pi) mi et ti iu.symm (by have := H.min u; omega) ut
      have := H.singleHigh et tu du at'.symm (by omega)
      exact ⟨by logic,ti⟩
  have mem (i : V) (pi : P i) : i ∈ (L a).filter P :=
    mem_filter.mpr ⟨memLow.mpr ⟨(both _ pi).1,low _ pi⟩,pi⟩
  obtain ⟨v,pv⟩ := hP.1
  apply H.sep ((L a).filter P) a t t ⟨v,mem _ pv⟩ ((card_filter_le _ _).trans ea.2.le)
  intro i hi u iu
  have pi := (mem_filter.mp hi).2
  obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
  obtain ⟨ai,ti⟩ := both i pi
  have := low _ pj
  have := low _ pk
  have := full4 (low _ pi) ai.symm ti.symm ij ik (by logic) u iu
  have := mem _ pj
  have := mem _ pk
  logic

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

variable {w u : Fin n}

lemma Hyp.otherPort (H : Hyp G) (dp : D p = 5) (da : D a = 5) (db : D b = 5)
    (dx : D x = 4) (dw : D w = 4) (px : A p x) (pa : A p a) (pb : A p b)
    (pw : A p w) (xw : x ≠ w) (ab : a ≠ b) (nab : ¬ A a b) (_nxw : ¬ A x w)
    (miss : ∀ i, A w i → D i = 4 → ¬ A p i) :
    (L w).card < 2 := by
  by_contra! bad
  obtain ⟨t,pt,wt,dt,_⟩ := H.fromM dp dw pw bad
  have rp := full5 dp px pa pb pw pt (by logic)
  obtain ⟨y,z,wy,wz,dy,dz,yz⟩ := getTwo bad
  have nyp := miss y wy dy
  have nzp := miss z wz dz
  have rw := full4 dw wy wz pw.symm wt (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr w
  have op := hP.peel p t (by logic)
  obtain ⟨yt,tz,eyz⟩ := hP.tri (a:=y) (b:=t) (c:=z) (by grind)
  obtain ⟨i,j,yi,zj,_,_,_,pi,pj,iw,iz,it,jw,jy,jt,ij⟩ :=
    H.frame dw dy dz wy wz eyz wt yt tz.symm pw.symm (by logic) (by logic) (by logic)
  have ry := full4 dy wy.symm eyz yt yi (by logic)
  have rz := full4 dz wz.symm eyz.symm tz.symm zj (by logic)
  have e := (H.kpair (a:=y) (b:=z) (c:=w) (t:=t) (x:=i) (y:=j) (z:=p)
    (by logic) (by logic) (by logic) pw.symm (by logic) (by logic)).2.1
  have di := (H.clique dy dw dz wy.symm eyz wz yt wt tz.symm yi iw iz it).2
  have dj := (H.clique dz dw dy wz.symm eyz.symm wy tz.symm wt yt zj jw jy jt).2
  logic

lemma Hyp.blockPure (H : Hyp G) (da : D a = 5) (dp : D p = 5) (dt : 6 ≤ D t)
    (dx : D x = 4) (dy : D y = 4) (dw : D w = 4) (xw : x ≠ w)
    (ax : A a x) (ay : A a y) (ap : A a p) (at' : A a t)
    (pw : A p w) (aw : A a w) (wa : A w u) (du : D u = 5)
    (ua : u ≠ a) (up : u ≠ p) (nxw : ¬ A x w) (nyw : ¬ A y w)
    (pure : Pure G w) (miss : ∀ i, A w i → D i = 4 → ¬ A p i)
    (xy : A x y) : False := by
  obtain ⟨v,wv,dv,rest⟩ := pure
  have npv := miss v wv dv
  have rw := full4 dw pw.symm aw.symm wa wv (by logic)
  have ra := full5 da ax ay ap at' aw (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.nr w
  have oa := hQ.peel a p (by logic)
  exact npv (hQ.tri (a:=p) (b:=v) (c:=u) (by grind)).1

lemma Hyp.marked (H : Hyp G) (dx : D x = 4) (mx : Marked G x) (dp : D p = 5) (px : A p x)
    (xy : A x y) (dy : D y = 4) (npy : ¬ A p y) :
    (L p).card ≤ 2 ∧ ∀ w, A p w → D w = 4 → w ≠ x → (L w).card < 2 ∧ ¬ Pure G w := by
  obtain ⟨pure,ns,two⟩ := mx
  have cap : (L p).card ≤ 2 := by
    by_contra! bad
    exact npy (H.force dp dx px pure bad xy dy)
  refine ⟨cap,?_⟩
  intro w pw dw wx
  obtain ⟨a,ma,b,mb,ab⟩ := one_lt_card.mp two
  simp only [fives,mem_filter,mem_neighborFinset] at ma mb
  obtain ⟨⟨xa,da⟩,ka⟩ := ma
  obtain ⟨⟨xb,db⟩,kb⟩ := mb
  have ay := H.force da dx xa.symm pure ka xy dy
  have by' := H.force db dx xb.symm pure kb xy dy
  obtain ⟨t,yt,tx,ta,tb⟩ := extra3 (by omega : 3 < D y) xy.symm ay.symm by'.symm
  have rx := full4 dx xy xa xb px.symm (by logic)
  have ry := full4 dy xy.symm ay.symm by'.symm yt (by logic)
  obtain ⟨nab,pt,ap,bp,at',bt⟩ := H.corners da db ab dx dy xa.symm ay xb.symm by' xy
    px.symm (by logic) (by logic) (by logic) yt ta tb tx
  have dt : 6 ≤ D t := by
    have := H.thirdHigh dy dx da db xy.symm ay.symm by'.symm ab yt tx
    have := H.min t
    by_contra! bad
    have d : D t = 5 := by omega
    apply ns
    exact ⟨p,px.symm,dp,pure,y,xy,dy,⟨x,xy.symm,dx,by logic⟩,npy,by logic⟩
  have nxw : ¬ A x w := by logic
  have nyw : ¬ A y w := by logic
  have miss : ∀ i, A w i → D i = 4 → ¬ A p i := by
    intro i wi di pi
    have sub : ({x,w,i} : Finset V) ⊆ L p := by
      intro j mj
      simp only [mem_insert,mem_singleton] at mj
      rw [memLow]
      logic
    have aux := card_le_card sub
    have xi : x ≠ i := by logic
    simp [xi,wx.symm,wi.ne] at aux
    omega
  refine ⟨H.otherPort dp da db dx dw px ap.symm bp.symm pw wx.symm ab nab nxw miss,?_⟩
  intro pw'
  obtain ⟨i,j,di,dj,pi,pj,wi,wj,ij⟩ := H.twoFives dw pw' dp pw miss
  have alt : i = a ∨ i = b ∨ j = a ∨ j = b := by
    by_contra no
    have := full5 dp px pw ap.symm bp.symm pi (by logic) j pj
    logic
  rcases alt with rfl|rfl|rfl|rfl
  · exact H.blockPure da dp dt dx dy dw wx.symm xa.symm ay ap at' pw wi.symm wj dj
      (by logic) (by logic) nxw nyw pw' miss xy
  · exact H.blockPure db dp dt dx dy dw wx.symm xb.symm by' bp bt pw wi.symm wj dj
      (by logic) (by logic) nxw nyw pw' miss xy
  · exact H.blockPure da dp dt dx dy dw wx.symm xa.symm ay ap at' pw wj.symm wi di
      (by logic) (by logic) nxw nyw pw' miss xy
  · exact H.blockPure db dp dt dx dy dw wx.symm xb.symm by' bp bt pw wj.symm wi di
      (by logic) (by logic) nxw nyw pw' miss xy

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.slots (H : Hyp G) (dh : D h = 5) (k : 3 ≤ (L h).card)
    (da : D a = 5) (db : D b = 5) (ha : A h a) (hb : A h b) (ab : a ≠ b) :
    (∀ i, A h i → i ≠ a → i ≠ b → D i = 4) ∧
    (∀ i, A h i → D i = 4 → (L i).card < 2) := by
  have sub : insert a (insert b (L h)) ⊆ N h := insert_subset
    (by simp [mem_neighborFinset,ha]) (insert_subset (by simp [mem_neighborFinset,hb])
      (filter_subset _ _))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,da,ab]),
      card_insert_of_notMem (by simp [memLow,db])]
    omega)
  have row (i : V) (hi : A h i) : i = a ∨ i = b ∨ D i = 4 := by
    have m : i ∈ N h := by simp [mem_neighborFinset,hi]
    rw [←eq,mem_insert,mem_insert,memLow] at m
    grind
  refine ⟨by grind,?_⟩
  intro i hi di
  by_contra! bad
  obtain ⟨t,ht,_,dt,_⟩ := H.fromM dh di hi bad
  have := row t ht
  grind

lemma Hyp.thirdPair (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (ab : A a b) (ac : A a c) (bc : A b c)
    (ka : 3 ≤ (L a).card) (kb : 3 ≤ (L b).card) :
    ∃ i j, A c i ∧ A c j ∧ D i = 4 ∧ D j = 4 ∧ A i j ∧ i ≠ x ∧ j ≠ x ∧ (A a i ∨ A b i) := by
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  obtain ⟨la,ea⟩ := H.slots da ka db dc ab ac bc.ne
  obtain ⟨lb,eb⟩ := H.slots db kb da dc ab.symm bc ac.ne
  obtain ⟨P,hP,sub⟩ := H.ring a b
  have low (i : V) (pi : P i) (ic : i ≠ c) : D i = 4 := by
    obtain ⟨ia,ib,ai|bi⟩ := sub i pi
    · exact la i ai ib ic
    · exact lb i bi ia ic
  have paired (i : V) (pi : P i) (ic : i ≠ c) :
      A c i ∧ ∃ j, P j ∧ j ≠ c ∧ A i j := by
    have di := low i pi ic
    have cap : (L i).card < 2 := by
      rcases (sub _ pi).2.2 with ai|bi
      · exact ea _ ai di
      · exact eb _ bi di
    obtain ⟨u,v,pu,pv,uv,iu,iv⟩ := hP.2 i pi
    by_cases uc : u = c
    · exact ⟨by logic,v,pv,by logic,iv⟩
    by_cases vc : v = c
    · exact ⟨by logic,u,pu,uc,iu⟩
    exact (not_le.mpr cap (twoLow iu (low u pu uc) iv (low v pv vc) uv)).elim
  obtain ⟨i,pi,ic,_⟩ := hP.escape c c
  obtain ⟨ci,j,pj,jc,ij⟩ := paired i pi ic
  have di := low i pi ic
  have dj := low j pj jc
  have ix : i ≠ x := by rintro rfl; have := five _ ij; omega
  have jx : j ≠ x := by rintro rfl; have := five _ ij.symm; omega
  exact ⟨i,j,ci,(paired j pj jc).1,di,dj,ij,ix,jx,(sub _ pi).2.2⟩

lemma Hyp.twoT (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (ab : A a b) (ac : A a c) (bc : A b c)
    (ka : 3 ≤ (L a).card) (kb : 3 ≤ (L b).card) : False := by
  obtain ⟨i,j,ci,cj,di,dj,ij,ix,jx,loc⟩ := H.thirdPair dx five xa xb xc ab ac bc ka kb
  have dc := five c xc
  have kc : 3 ≤ (L c).card := by
    have sub : ({i,j,x} : Finset V) ⊆ L c := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rw [memLow]
      logic
    have aux := card_le_card sub
    simpa [ix,jx,ij.ne] using aux
  have cap := (H.slots dc kc (five a xa) (five b xb) ac.symm bc.symm ab.ne).2 i ci di
  have stop (p q : V) (xp : A x p) (xq : A x q) (pc : A p c) (qc : A q c)
      (pq : A p q) (kq : 3 ≤ (L q).card) (pi : A p i) : False := by
    have dp := five p xp
    have dq := five q xq
    have npj := fun pj => H.noAdj dp dc di dj pi pj ci cj ij pc
    obtain ⟨u,v,pu,pv,du,dv,uv,ux,vx,_⟩ := H.thirdPair dx five xc xq xp qc.symm pc.symm pq.symm kc kq
    have rp := full5 dp xp.symm pc pq pu pv (by logic)
    have only (m : V) (im : A i m) (dm : D m = 4) : m = j := by
      by_contra ne
      exact not_le.mpr cap (twoLow im dm ij dj ne)
    have := rp _ pi
    logic
  rcases loc with ai|bi
  · exact stop a b xa xb ac bc ab kb ai
  exact stop b a xb xa bc ac ab.symm ka bi

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.crossing (H : Hyp G) (da : D a = 5) (db : D b = 5)
    (dc : D c = 5) (dd : D d = 5) (dz : D z = 4) (dv : D v = 4)
    (ab : A a b) (ac : A a c) (bd : A b d) (ad : a ≠ d)
    (bc : b ≠ c) (nbc : ¬ A b c) (ka : 3 ≤ (L a).card) (kb : 3 ≤ (L b).card)
    (az : A a z) (av : A a v) (zv : A z v) (bz : A b z) (cv : A c v) : False := by
  obtain ⟨g,zg,vg,ga⟩ := H.common da dz dv az av zv
  have nbv : ¬ A b v := fun e => H.noAdj da db dz dv az av bz e zv ab
  have ncz : ¬ A c z := fun e => H.noAdj da dc dz dv az av e cv zv ac
  have dg : D g ≠ 4 := by
    intro e
    by_cases ag : A a g
    · exact H.path da dv dz e av az ag zv.symm zg (by logic)
    exact H.shared da dz dv e az av zv zg vg ag
  have nag : ¬ A a g := fun e => dg ((H.slots da ka db dc ab ac bc).1 g e (by logic) (by logic))
  have bg := (H.wings dz az zg.symm zv ga.symm av.ne vg.ne.symm nag
    (by logic) bz.symm (by logic) (by logic) (by logic)).2
  have gd : g = d := by
    by_contra ne
    exact dg ((H.slots db kb da dd ab.symm bd ad).1 _ bg.symm ga ne)
  subst g
  exact nbc (H.oct da dd ad dz dv az av zg.symm vg.symm zv bz.symm
    (by logic) (by logic) (by logic) cv.symm (by logic) (by logic) (by logic) db dc)

lemma Hyp.twin (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ab : A a b) (ac : A a c) (bd : A b d) (cd : A c d) (ad : a ≠ d)
    (bc : b ≠ c) (nbc : ¬ A b c) (ka : 3 ≤ (L a).card)
    (kb : 3 ≤ (L b).card) (kc : 3 ≤ (L c).card) :
    ∃ z, D z = 4 ∧ z ≠ x ∧ A a z ∧ A b z ∧ A c z := by
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  have dd := five d xd
  obtain ⟨u,au,ux,ub,uc⟩ := extra3 (by omega : 3 < D a) xa.symm ab ac
  obtain ⟨w,aw,wx,wb,wc,wu⟩ := extra4 (by omega : 4 < D a) xa.symm ab ac au
  have la := (H.slots da ka db dc ab ac bc).1
  have du := la _ au ub uc
  have dw := la _ aw wb wc
  have ra := full5 da xa.symm ab ac au aw (by logic)
  have nxu : ¬ A x u := fun e => (show D u ≠ 5 by omega) (five _ e)
  have nxw : ¬ A x w := fun e => (show D w ≠ 5 by omega) (five _ e)
  obtain ⟨P,hP,sub⟩ := H.nr a
  have atLeast : P u ∨ P w := by
    by_contra! no
    exact nbc (hP.tri (a:=b) (b:=c) (c:=x) (by grind)).1
  by_contra! bad
  have uh := bad u du ux au
  have wh := bad w dw wx aw
  have edges : A u w ∧ ((A b u ∧ A c w) ∨ (A b w ∧ A c u)) := by
    have aux : A u w ∧ P u ∧ P w := by
      rcases atLeast with pu|pw
      · obtain ⟨i,j,pi,pj,ij,ui,uj⟩ := hP.2 u pu
        logic
      obtain ⟨i,j,pi,pj,ij,wi,wj⟩ := hP.2 w pw
      logic
    obtain ⟨i,j,pi,pj,ij,ui,uj⟩ := hP.2 u aux.2.1
    obtain ⟨l,m,pl,pm,lm,wl,wm⟩ := hP.2 w aux.2.2
    have nu : A b u → ¬ A b w := fun e f => H.noAdj da db du dw au aw e f aux.1 ab
    have nw : A c u → ¬ A c w := fun e f => H.noAdj da dc du dw au aw e f aux.1 ac
    logic
  rcases edges.2 with ⟨bu,cw⟩|⟨bw,cu⟩
  · exact H.crossing da db dc dd du dw ab ac bd ad bc nbc ka kb au aw edges.1 bu cw
  exact H.crossing da db dc dd dw du ab ac bd ad bc nbc ka kb aw au edges.1.symm bw cu

end

section
variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G

lemma Hyp.builtSquare (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ab : A a b) (ac : A a c) (bd : A b d) (cd : A c d) (ad : a ≠ d)
    (bc : b ≠ c) (nbc : ¬ A b c) (nad : ¬ A a d) (ka : 3 ≤ (L a).card)
    (kb : 3 ≤ (L b).card) (kc : 3 ≤ (L c).card) : ∃ S, Octa G S ∧ x ∈ S := by
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  have dd := five d xd
  obtain ⟨z,dz,zx,az,bz,cz⟩ := H.twin dx five xa xb xc xd ab ac bd cd ad bc nbc ka kb kc
  obtain ⟨v,zv,va,vb,vc⟩ := extra3 (by omega : 3 < D z) az.symm bz.symm cz.symm
  have rz := full4 dz az.symm bz.symm cz.symm zv (by logic)
  have dv : D v ≠ 4 := by
    intro e
    have pure : Pure G z := ⟨v,zv,e,by logic⟩
    have av := H.force da dz az pure ka zv e
    have bv := H.force db dz bz pure kb zv e
    exact H.noAdj da db dz e az av bz bv zv ab
  have nav : ¬ A a v := fun av => dv ((H.slots da ka db dc ab ac bc).1 v av vb vc)
  obtain ⟨P,hP,sub⟩ := H.nr z
  have bv : A b v := by
    by_contra no
    have ob := hP.peel b a (by logic)
    exact nav (hP.tri (a:=a) (b:=v) (c:=c) (by grind)).1
  have e : v = d := by
    by_contra no
    exact dv ((H.slots db kb da dd ab.symm bd ad).1 v bv va no)
  subst v
  exact ⟨_,H.square dx dz zx.symm da db dd dc xa xb xd xc az.symm bz.symm zv cz.symm
    ab bd cd.symm ac ad bc nad nbc,by simp⟩

lemma Hyp.ordinary (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (out : ∀ S, Octa G S → x ∉ S) : ∃ i, A x i ∧ (L i).card ≤ 2 := by
  by_contra! bad
  obtain ⟨P,hP,sub⟩ := H.nr x
  obtain ⟨a,pa⟩ := hP.1
  obtain ⟨b,c,pb,pc,bc,ab,ac⟩ := hP.2 a pa
  have xa := sub a pa
  have xb := sub b pb
  have xc := sub c pc
  obtain ⟨d,xd,da,db,dc⟩ := extra3 (by omega : 3 < D x) xa xb xc
  have rx := full4 dx xa xb xc xd (by logic)
  have ka := bad a xa
  have kb := bad b xb
  have kc := bad c xc
  have nbc : ¬ A b c := fun e => H.twoT dx five xa xb xc ab ac e ka kb
  have bd : A b d := by
    obtain ⟨i,j,pi,pj,ij,bi,bj⟩ := hP.2 b pb
    logic
  have cd : A c d := by
    obtain ⟨i,j,pi,pj,ij,ci,cj⟩ := hP.2 c pc
    logic
  have nad : ¬ A a d := fun e => H.twoT dx five xa xb xd ab e bd ka kb
  obtain ⟨S,oct,mem⟩ := H.builtSquare dx five xa xb xc xd ab ac bd cd da.symm bc nbc nad ka kb kc
  exact out S oct mem

lemma Hyp.near (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (S : Finset V) (oct : Octa G S) (out : x ∉ S) (hs : h ∈ S) (hx : A h x) :
    ∃ i j, A x i ∧ A x j ∧ i ≠ h ∧ j ≠ h ∧ i ≠ j ∧ (L i).card ≤ 2 ∧ (L j).card ≤ 2 := by
  have iso := (H.exitLow oct out dx hs hx).2.2
  obtain ⟨a,xa,ah⟩ : ∃ a, A x a ∧ a ≠ h := by
    have size : (N x).card = 4 := by rw [card_neighborFinset_eq_degree,dx]
    obtain ⟨i,hi,nh⟩ := more size.ge {h} (by simp)
    exact ⟨i,by simpa [mem_neighborFinset] using hi,by simpa using nh⟩
  obtain ⟨b,xb,bh,ba⟩ := extra2 (by omega : 2 < D x) hx.symm xa
  obtain ⟨c,xc,ch,ca,cb⟩ := extra3 (by omega : 3 < D x) hx.symm xa xb
  have rx := full4 dx hx.symm xa xb xc (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr x
  have oh := hP.peel h a (fun i pi e => (iso i (sub i pi) e).elim)
  obtain ⟨ab,bc,ac⟩ := hP.tri (a:=a) (b:=b) (c:=c) (by grind)
  by_cases ka : 3 ≤ (L a).card
  · have eb : ¬ 3 ≤ (L b).card := H.twoT dx five xa xb xc ab ac bc ka
    have ec : ¬ 3 ≤ (L c).card := H.twoT dx five xa xc xb ac ab bc.symm ka
    exact ⟨b,c,xb,xc,bh,ch,cb.symm,by omega,by omega⟩
  by_cases kb : 3 ≤ (L b).card
  · have ec : ¬ 3 ≤ (L c).card := H.twoT dx five xb xc xa bc ab.symm ac.symm kb
    exact ⟨a,c,xa,xc,ah,ch,ca.symm,by omega,by omega⟩
  exact ⟨a,b,xa,xb,ah,bh,ba.symm,by omega,by omega⟩

end

section
local notation "L" => lows G
variable {v h a b c d x y z t p q r s : Fin n}

theorem obs_one (H : Hyp G) (dh : D h = 5) (dx : D x = 4) (hx : A h x) (mx : 2 ≤ (L x).card) :
    ∃ t, A h t ∧ A x t ∧ 6 ≤ D t ∧ Pays G t :=
  H.fromM dh dx hx mx

theorem obs_two (H : Hyp G) (dh : D h = 5) (four : (L h).card = 4) :
    ∃ t, A h t ∧ 7 ≤ D t :=
  H.fourSeven dh four

theorem obs_three (H : Hyp G) (dt : D t = 6) : (L t).card ≤ 5 :=
  H.six dt

theorem adjacent (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (dh : D h = 5)
    (xy : A x y) (hx : A h x) (hy : A h y) : ∃ a, A x a ∧ A y a ∧ a ≠ h :=
  H.common dh dx dy hx hy xy

theorem common_fives (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (dh : D h = 5) (da : D a = 5)
    (xy : A x y) (hx : A h x) (hy : A h y) (ax : A a x) (ay : A a y) :
    ¬ A h a :=
  H.noAdj dh da dx dy hx hy ax ay xy

theorem at_three (H : Hyp G) (dx : D x = 4) (dh : D h = 5) (hx : A h x) (px : Pure G x)
    (three : 3 ≤ (L h).card) :
    (L h).card = 3 ∧ (Special G x ∨ ∃ t, A h t ∧ Pays G t) ∧
    ∃ y, A x y ∧ A h y ∧ D y = 4 ∧ (L y).card = 1 :=
  H.pureThree dh dx hx px three

theorem six_m (H : Hyp G) (dx : D x = 4) (mx : 2 ≤ (L x).card) (dh : D h = 5) (dt : D t = 6)
    (hx : A h x) (tx : A t x) : (L h).card = 2 ∧ ¬ Exceptional G t :=
  H.sixM dx mx dh dt hx tx

theorem six_e (H : Hyp G) (dx : D x = 4) (ex : (L x).card = 1) (dh : D h = 5) (da : D a = 5)
    (ha : h ≠ a) (hx : A h x) (ax : A a x) (tx : A t x) : ¬ Exceptional G t :=
  H.sixE dx ex dh da ha hx ax tx

theorem six_meet (H : Hyp G) (dx : D x = 4) (mx : 2 ≤ (L x).card) (ea : Exceptional G a)
    (ax : A a x) (tx : A t x) (dt : 5 ≤ D t) (ne : t ≠ a) : A a t :=
  H.sixMeet dx mx ea ax tx dt ne

theorem six_pair (H : Hyp G) (dx : D x = 4) (mx : 2 ≤ (L x).card) (ea : Exceptional G a)
    (ax : A a x) (tx : A t x) (ne : t ≠ a) : ¬ Exceptional G t :=
  H.sixPair dx mx ea ax tx ne

theorem oct_special (H : Hyp G) (dx : D x = 4) (sx : Special G x) : ∃ S, Octa G S ∧ x ∈ S :=
  H.specialOct dx sx

theorem oct_square (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (ne : x ≠ y)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dd : D d = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ya : A y a) (yb : A y b) (yc : A y c) (yd : A y d)
    (ab : A a b) (bc : A b c) (cd : A c d) (ad : A a d) (ac : a ≠ c) (bd : b ≠ d)
    (nac : ¬ A a c) (nbd : ¬ A b d) : Octa G {x,y,a,b,c,d} :=
  H.square dx dy ne da db dc dd xa xb xc xd ya yb yc yd ab bc cd ad ac bd nac nbd

theorem exits_distinct (H : Hyp G) (S : Finset V) (oct : Octa G S) (out : x ∉ S)
    (hs : h ∈ S) (bs : b ∈ S) (hx : A h x) (bx : A b x) : h = b :=
  H.exitEq oct out hs bs hx bx

theorem exit_low (H : Hyp G) (S : Finset V) (oct : Octa G S) (out : x ∉ S) (dx : D x = 4)
    (hs : h ∈ S) (hx : A h x) :
    (L x).card ≤ 1 ∧ ¬ Pure G x ∧ ∀ i, A x i → ¬ A h i :=
  H.exitLow oct out dx hs hx

theorem blocks (H : Hyp G) (S T : Finset V) (os : Octa G S) (ot : Octa G T)
    (xs : x ∈ S) (xt : x ∈ T) : S = T :=
  H.blocks os ot xs xt

theorem marked (H : Hyp G) (dx : D x = 4) (mx : Marked G x) (dp : D p = 5) (px : A p x)
    (xy : A x y) (dy : D y = 4) (npy : ¬ A p y) :
    (L p).card ≤ 2 ∧ ∀ w, A p w → D w = 4 → w ≠ x → (L w).card < 2 ∧ ¬ Pure G w :=
  H.marked dx mx dp px xy dy npy

theorem ordinary_i (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (out : ∀ S, Octa G S → x ∉ S) : ∃ i, A x i ∧ (L i).card ≤ 2 :=
  H.ordinary dx five out

theorem near_block (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (S : Finset V) (oct : Octa G S) (out : x ∉ S) (hs : h ∈ S) (hx : A h x) :
    ∃ i j, A x i ∧ A x j ∧ i ≠ h ∧ j ≠ h ∧ i ≠ j ∧ (L i).card ≤ 2 ∧ (L j).card ≤ 2 :=
  H.near dx five S oct out hs hx

end

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
theorem missed_six (H : Hyp G) (dh : D h = 5) (dt : D t = 6)
    (dx : D x = 4) (dy : D y = 4) (db : 5 ≤ D b) (bt : b ≠ t)
    (hx : A h x) (hy : A h y) (ht : A h t) (xy : A x y) (xt : A x t)
    (yt : A y t) (xb : A x b) (ntb : ¬ A t b) :
    (L h).card = 2 := by
  have count := twoLow hx dx hy dy xy.ne
  by_contra bad
  obtain ⟨w,hw,nw⟩ := more (show 3 ≤ (L h).card by omega) {x,y} (by small)
  simp only [mem_insert,mem_singleton] at nw
  obtain ⟨hw,dw⟩ := memLow.mp hw
  obtain ⟨u,yu,ux,uh,ut⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm yt
  have du : D u ≠ 4 := fun e => bad (H.sixM dy (twoLow yu e xy.symm dx ux) dh dt hy yt.symm).1
  have rx := full4 dx hx.symm xy xt xb (by logic)
  have ry := full4 dy hy.symm xy.symm yt yu (by logic)
  have ub : u ≠ b := by
    intro e
    apply H.sep {x,y} h t b (by simp) (by small)
    close_cut
  have nhb : ¬ A h b := by
    intro hb
    have rh := full5 dh hx hy ht hw hb (by logic)
    obtain ⟨P,hP,sub⟩ := H.ring h x
    have oy := hP.peel y t (by logic)
    exact ntb (hP.tri (a:=t) (b:=b) (c:=w) (by grind)).1
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have ob := hP.peel b u (by logic)
  obtain ⟨hu,_,_⟩ := hP.tri (a:=h) (b:=u) (c:=t) (by grind)
  have rh := full5 dh hx hy ht hw hu (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring h y
  have ox := hQ.peel x t (by logic)
  obtain ⟨tw,wu,et⟩ := hQ.tri (a:=t) (b:=w) (c:=u) (by grind)
  obtain ⟨r,tr,rt1,rt2,rt3,rt4,rt5⟩ := extra5 (by omega : 5 < D t) ht.symm xt.symm yt.symm et tw
  have rt := full6 dt ht.symm xt.symm yt.symm et tw tr (by logic)
  obtain ⟨R,hR,sR⟩ := H.ring h t
  have ox' := hR.peel x y (by logic)
  have oy := hR.peel y u (by logic)
  have wr := (hR.tri (a:=w) (b:=r) (c:=u) (by grind)).1
  have rw' := full4 dw hw.symm tw.symm wu wr (by logic)
  apply H.sep {x,y,h,t,w} b r u (by simp) (by small)
  close_cut

theorem common_middle_edge (H : Hyp G) (dt : D t = 6) (du : D u = 6)
    (dc : D c = 4) (dd : D d = 4) (dp : D p = 4) (dq : D q = 4)
    (tu : A t u) (tc : A t c) (td : A t d) (uc : A u c) (ud : A u d)
    (cd : A c d) (cp : A c p) (dp' : d ≠ p) (dqs : A d q) (cq : c ≠ q)
    (np : ¬ (A t p ∧ A u p)) (nq : ¬ (A t q ∧ A u q)) : False := by
  have rc := full4 dc tc.symm uc.symm cd cp (by logic)
  have rd := full4 dd td.symm ud.symm cd.symm dqs (by logic)
  have pq : p ≠ q := by
    intro e
    apply H.sep {c,d} t u p (by simp) (by small)
    close_cut
  obtain ⟨P,hP,sub⟩ := H.ring c d
  have epq : A p q := by
    by_contra no
    by_cases tp : A t p
    · have op := hP.peel p t (by logic)
      obtain ⟨tq,qu,_⟩ := hP.tri (a:=t) (b:=q) (c:=u) (by grind)
      exact nq ⟨tq,qu.symm⟩
    have op := hP.peel p u (by logic)
    obtain ⟨tq,qu,_⟩ := hP.tri (a:=t) (b:=q) (c:=u) (by grind)
    exact nq ⟨tq,qu.symm⟩
  have choose : A t p ∨ A u p := by
    by_contra no
    have op := hP.peel p q (by logic)
    obtain ⟨tq,qu,_⟩ := hP.tri (a:=t) (b:=q) (c:=u) (by grind)
    exact nq ⟨tq,qu.symm⟩
  have finish (a : V) (ap : A a p) (ha : a = t ∨ a = u) : False := by
    obtain ⟨r,pr,rc',rq,ra⟩ := extra3 (by omega : 3 < D p) cp.symm epq ap.symm
    have rp := full4 dp cp.symm epq ap.symm pr (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.nr p
    have oc := hQ.peel c a (by logic)
    obtain ⟨qa,_,qr⟩ := hQ.tri (a:=q) (b:=a) (c:=r) (by grind)
    have rowq := full4 dq dqs.symm epq.symm qa qr (by logic)
    apply H.sep {c,d,p,q} t u r (by simp) (by small)
    close_cut
  exact choose.elim (fun e => finish t e (.inl rfl)) (fun e => finish u e (.inr rfl))

theorem shared_mate (H : Hyp G) (dh : D h = 5) (dg : D g = 5)
    (dt : D t = 6) (dx : D x = 4) (dy : D y = 4)
    (lh : (L h).card = 3) (lg : (L g).card = 3)
    (nhg : ¬ A h g) (ht : A h t) (gt : A g t) (hx : A h x) (gx : A g x)
    (xt : A x t) (xy : A x y) (hy : A h y) : A g y := by
  by_contra ngy
  have rx := full4 dx hx.symm gx.symm xy xt (by logic)
  obtain ⟨a,xa,ya,ah⟩ := H.common dh dx dy hx hy xy
  have yt : A y t := by logic
  obtain ⟨u,yu,ux,uh,ut⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm yt
  have du : D u ≠ 4 := by
    intro e
    have := (H.sixM dy (twoLow yu e xy.symm dx ux) dh dt hy yt.symm).1
    omega
  have ry := full4 dy hy.symm xy.symm yt yu (by logic)
  obtain ⟨i,hi,ni⟩ := more lh.ge {x,y} (by small)
  obtain ⟨hi,di⟩ := memLow.mp hi
  simp only [mem_insert,mem_singleton,not_or] at ni
  obtain ⟨r,hr,rx',ry',ri',rt'⟩ := extra4 (by omega : 4 < D h) hx hy hi ht
  have rh := full5 dh hx hy hi ht hr (by logic)
  have dr : D r ≠ 4 := by
    intro e
    have sub : ({x,y,i,r} : Finset V) ⊆ L h := by
      intro v hv
      rw [memLow]
      simp only [mem_insert,mem_singleton] at hv
      logic
    have := card_le_card sub
    have key : ({x,y,i,r} : Finset V).card = 4 := by
      simp [xy.ne,Ne.symm ni.1,Ne.symm ni.2,rx'.symm,ry'.symm,ri'.symm]
    omega
  obtain ⟨Q,hQ,sQ⟩ := H.ring h y
  have ox := hQ.peel x t (by logic)
  by_cases hu : A h u
  · have ru : r = u := by logic
    obtain ⟨tu,ui,ti⟩ := hQ.tri (a:=t) (b:=u) (c:=i) (by grind)
    have rt := full6 dt ht.symm gt.symm xt.symm yt.symm tu ti (by logic)
    obtain ⟨s,is',sh,st,su⟩ := extra3 (by omega : 3 < D i) hi.symm ti.symm ui.symm
    have row := full4 di hi.symm ti.symm ui.symm is' (by logic)
    apply H.sep {h,t,x,y,i} g u s (by simp) (by small)
    close_cut
  obtain ⟨P,hP,sP⟩ := H.ring x y
  have oh := hP.peel h t (by logic)
  obtain ⟨gu,_,tu⟩ := hP.tri (a:=u) (b:=g) (c:=t) (by grind)
  have ngr : ¬ A g r := by
    intro gr
    have sub : insert t (insert u (L g)) ⊆ N g := insert_subset
      (by simp [mem_neighborFinset,gt]) (insert_subset (by simp [mem_neighborFinset,gu.symm])
        (filter_subset _ _))
    have eq := eq_of_subset_of_card_le sub (by
      rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,dt,ut.symm]),
        card_insert_of_notMem (by simp [memLow,du])]
      omega)
    have m : r ∈ N g := by simp [mem_neighborFinset,gr]
    rw [←eq,mem_insert,mem_insert,memLow] at m
    logic
  obtain ⟨R,hR,sR⟩ := H.ring h x
  have oy := hR.peel y t (by logic)
  have gi : A g i := by
    by_contra no
    have og := hR.peel g t (by logic)
    obtain ⟨tr,_,ti⟩ := hR.tri (a:=t) (b:=r) (c:=i) (by grind)
    have := full6 dt ht.symm gt.symm xt.symm yt.symm tu.symm ti (by logic) r tr
    logic
  by_cases ti : A t i
  · have rt := full6 dt ht.symm gt.symm xt.symm yt.symm tu.symm ti (by logic)
    obtain ⟨s,is',sh,sg,st⟩ := extra3 (by omega : 3 < D i) hi.symm gi.symm ti.symm
    have row := full4 di hi.symm gi.symm ti.symm is' (by logic)
    have alt : s = u ∨ s = r := by
      by_contra no
      have oi := hQ.peel i t (by logic)
      have := (hQ.tri (a:=t) (b:=r) (c:=u) (by grind)).1
      logic
    apply H.sep {h,t,x,y,i} g r u (by simp) (by small)
    close_cut
  have tr : A t r := by
    by_contra no
    have ot := hR.peel t g (by logic)
    exact ngr (hR.tri (a:=g) (b:=r) (c:=i) (by grind)).1
  have ri : A r i := by
    by_contra no
    have or' := hR.peel r t (by logic)
    exact ti (hR.tri (a:=t) (b:=i) (c:=g) (by grind)).1
  obtain ⟨s,is',sh,sg,sr⟩ := extra3 (by omega : 3 < D i) hi.symm gi.symm ri.symm
  have row := full4 di hi.symm gi.symm ri.symm is' (by logic)
  obtain ⟨W,hW,sW⟩ := H.nr i
  have og := hW.peel g s (by logic)
  have := (hW.tri (a:=h) (b:=s) (c:=r) (by grind)).1
  logic

theorem forced_contact (H : Hyp G) (dh : D h = 5) (dz : D z = 4) (dw : D w = 4)
    (ht : A h t) (hz : A h z) (hw : A h w) (zw : A z w) (zt : A z t)
    (zg : A z g) (wt : A w t) (wa : A w a) (nhg : ¬ A h g) (ngw : ¬ A g w)
    (gt : g ≠ t) (gh : g ≠ h) (ah : a ≠ h) (at' : a ≠ t)
    (az : a ≠ z) : A t a := by
  have rz := full4 dz hz.symm zw zt zg (by logic)
  have rw' := full4 dw hw.symm zw.symm wt wa (by logic)
  by_cases ha : A h a
  · obtain ⟨r,hr,rz',rw'',rt,ra⟩ := extra4 (by omega : 4 < D h) hz hw ht ha
    have rh := full5 dh hz hw ht ha hr (by logic)
    obtain ⟨P,hP,sub⟩ := H.ring h w
    have oz := hP.peel z t (by logic)
    exact (hP.tri (a:=t) (b:=a) (c:=r) (by grind)).1
  obtain ⟨P,hP,sub⟩ := H.ring z w
  have oh := hP.peel h t (by logic)
  exact (hP.tri (a:=t) (b:=a) (c:=g) (by grind)).1

theorem square_chord_full (H : Hyp G) (dh : D h = 5) (hx : A h x) (hg : A h g)
    (ht : A h t) (hi : A h i) (hj : A h j) (dj : D j = 4) (jt : A j t) (jr : A j r)
    (xj : x ≠ j) (gj : g ≠ j) (ij : i ≠ j)
    (nxj : ¬ A x j) (ngj : ¬ A g j) (nij : ¬ A i j)
    (hr : h ≠ r) (tr : t ≠ r) (xg : x ≠ g) (xt : x ≠ t) (xi : x ≠ i)
    (gt : g ≠ t) (gi : g ≠ i) (ti : t ≠ i) : A t r := by
  have rh := full5 dh hx hg ht hi hj (by logic)
  obtain ⟨v,jv,vh,vt,vr⟩ := extra3 (by omega : 3 < D j) hj.symm jt jr
  have row := full4 dj hj.symm jt jr jv (by logic)
  obtain ⟨P,hP,sub⟩ := H.nr j
  have oh := hP.peel h t (by logic)
  exact (hP.tri (a:=t) (b:=r) (c:=v) (by grind)).1

theorem private_five (H : Hyp G) (dx : D x = 4) (pure : Pure G x)
    (ns : ¬ Special G x) (dp : D p = 5) (px : A p x) (xy : A x y)
    (dy : D y = 4) (npy : ¬ A p y) (da : D a = 5) (db : D b = 5)
    (xa : A x a) (xb : A x b) (ay : A a y) (by' : A b y) (ab : a ≠ b) :
    (L p).card ≤ 2 ∧ ∀ w, A p w → D w = 4 → w ≠ x → (L w).card < 2 ∧ ¬ Pure G w := by
  have cap : (L p).card ≤ 2 := by
    by_contra! bad
    exact npy (H.force dp dx px pure bad xy dy)
  refine ⟨cap,?_⟩
  intro w pw dw wx
  obtain ⟨t,yt,tx,ta,tb⟩ := extra3 (by omega : 3 < D y) xy.symm ay.symm by'.symm
  have rx := full4 dx xy xa xb px.symm (by logic)
  have ry := full4 dy xy.symm ay.symm by'.symm yt (by logic)
  obtain ⟨nab,pt,ap,bp,at',bt⟩ := H.corners da db ab dx dy xa.symm ay xb.symm by' xy
    px.symm (by logic) (by logic) (by logic) yt ta tb tx
  have dt : 6 ≤ D t := by
    have := H.thirdHigh dy dx da db xy.symm ay.symm by'.symm ab yt tx
    have := H.min t
    by_contra! bad
    have d : D t = 5 := by omega
    apply ns
    exact ⟨p,px.symm,dp,pure,y,xy,dy,⟨x,xy.symm,dx,by logic⟩,npy,by logic⟩
  have nxw : ¬ A x w := by logic
  have nyw : ¬ A y w := by logic
  have miss : ∀ i, A w i → D i = 4 → ¬ A p i := by
    intro i wi di pi
    have sub : ({x,w,i} : Finset V) ⊆ L p := by
      intro j mj
      simp only [mem_insert,mem_singleton] at mj
      rw [memLow]
      logic
    have aux := card_le_card sub
    have xi : x ≠ i := by logic
    simp [xi,wx.symm,wi.ne] at aux
    omega
  refine ⟨H.otherPort dp da db dx dw px ap.symm bp.symm pw wx.symm ab nab nxw miss,?_⟩
  intro pw'
  obtain ⟨i,j,di,dj,pi,pj,wi,wj,ij⟩ := H.twoFives dw pw' dp pw miss
  have alt : i = a ∨ i = b ∨ j = a ∨ j = b := by
    by_contra no
    have := full5 dp px pw ap.symm bp.symm pi (by logic) j pj
    logic
  rcases alt with rfl|rfl|rfl|rfl
  · exact H.blockPure da dp dt dx dy dw wx.symm xa.symm ay ap at' pw wi.symm wj dj
      (by logic) (by logic) nxw nyw pw' miss xy
  · exact H.blockPure db dp dt dx dy dw wx.symm xb.symm by' bp bt pw wi.symm wj dj
      (by logic) (by logic) nxw nyw pw' miss xy
  · exact H.blockPure da dp dt dx dy dw wx.symm xa.symm ay ap at' pw wj.symm wi di
      (by logic) (by logic) nxw nyw pw' miss xy
  · exact H.blockPure db dp dt dx dy dw wx.symm xb.symm by' bp bt pw wj.symm wi di
      (by logic) (by logic) nxw nyw pw' miss xy
end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}

lemma Hyp.commonAtX (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : 5 ≤ D t)
    (dx : D x = 4) (dy : D y = 4) (ax : A a x) (ay : A a y) (xy : A x y) : A t x := by
  by_contra no
  have da := ex.1
  obtain ⟨p,xp,pa,py⟩ := extra2 (by omega : 2 < D x) ax.symm xy
  obtain ⟨q,xq,qa,qy,qp⟩ := extra3 (by omega : 3 < D x) ax.symm xy xp
  have rx := full4 dx ax.symm xy xp xq (by logic)
  have high (v w : V) (xv : A x v) (xw : A x w) (va : v ≠ a) (wa : w ≠ a)
      (vy : v ≠ y) (wy : w ≠ y) (vw : v ≠ w) : D v ≠ 4 := by
    intro e
    have dw : D w ≠ 4 := fun f => H.three dx dy e f xy xv xw vy.symm wy.symm vw
    have aw := H.sixMeet dx (twoLow xy dy xv e vy.symm) ex ax xw.symm (by have := H.min w; omega) wa
    have := H.singleHigh ex aw dw at' (by omega)
    logic
  have dp := high p q xp xq pa qa py qy qp.symm
  have dq := high q p xq xp qa pa qy py qp
  have nap : ¬ A a p := fun e => no ((H.singleHigh ex e dp at' (by omega)) ▸ xp.symm)
  have naq : ¬ A a q := fun e => no ((H.singleHigh ex e dq at' (by omega)) ▸ xq.symm)
  obtain ⟨P,hP,sub⟩ := H.nr x
  have oa := hP.peel a y (by logic)
  obtain ⟨yp,_,yq⟩ := hP.tri (a:=y) (b:=p) (c:=q) (by grind)
  have ry := full4 dy ay.symm xy.symm yp yq (by logic)
  apply H.sep {x,y} a p q (by simp) (by small)
  close_cut

theorem exceptional_overlap (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : D t = 6) :
    ((L a).filter (A t)).card ≤ 3 := by
  classical
  by_contra! bad
  have da := ex.1
  let C := (L a).filter (A t)
  have sub : insert a C ⊆ N t := by
    intro i hi
    simp only [mem_insert,C,mem_filter,mem_neighborFinset] at *
    logic
  have card : 5 ≤ (insert a C).card := by
    rw [card_insert_of_notMem (by simp [C,memLow])]
    exact Nat.succ_le_succ bad
  obtain ⟨v,hv⟩ : ∃ v, ∀ i, A t i → i ≠ a → i ≠ v → A a i := by
    by_cases all : ∀ i, A t i → i ≠ a → A a i
    · exact ⟨a,fun i ti ia _ => all i ti ia⟩
    push Not at all
    obtain ⟨v,tv,va,nav⟩ := all
    have eq := eq_of_subset_of_card_le (insert_subset (show v ∈ N t by simp [mem_neighborFinset,tv]) sub) (by
      rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [C,memLow,va,nav])]
      omega)
    refine ⟨v,?_⟩
    intro i ti ia iv
    have mi : i ∈ N t := by simp [mem_neighborFinset,ti]
    rw [←eq,mem_insert,mem_insert] at mi
    exact (memLow.mp (mem_filter.mp ((mi.resolve_left iv).resolve_left ia)).1).1
  obtain ⟨P,hP,sP⟩ := H.ring a t
  have ax (i : V) (pi : P i) (iv : i ≠ v) : A a i := by
    rcases sP _ pi with ⟨ia,_,ai|ti⟩
    · exact ai
    exact hv _ ti ia iv
  have low (i : V) (pi : P i) (iv : i ≠ v) : D i = 4 := by
    by_contra no
    exact (sP i pi).2.1 (H.singleHigh ex (ax _ pi iv) no at' (by omega))
  have tx (i : V) (pi : P i) (iv : i ≠ v) : A t i := by
    obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
    by_cases jv : j = v
    · have kv : k ≠ v := by grind
      exact H.commonAtX ex at' (by omega) (low _ pi iv) (low _ pk kv) (ax _ pi iv) (ax _ pk kv) ik
    exact H.commonAtX ex at' (by omega) (low _ pi iv) (low _ pj jv) (ax _ pi iv) (ax _ pj jv) ij
  let S := (L a).filter (fun i => P i ∧ i ≠ v)
  have mem (i : V) (pi : P i) : i ∈ S ∨ i = v := by
    by_cases iv : i = v
    · exact .inr iv
    exact .inl (mem_filter.mpr ⟨memLow.mpr ⟨ax _ pi iv,low _ pi iv⟩,pi,iv⟩)
  obtain ⟨x,px,xv,_⟩ := hP.escape v v
  apply H.sep S a t v ⟨x,(mem _ px).resolve_right xv⟩ ((card_filter_le _ _).trans ex.2.le)
  intro i hi w iw
  obtain ⟨_,pi,iv⟩ := mem_filter.mp hi
  obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
  have := full4 (low _ pi iv) (ax _ pi iv).symm (tx _ pi iv).symm ij ik (by logic) w iw
  have := mem j pj
  have := mem k pk
  logic

theorem exceptional_middle (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : D t = 6) :
    ((L a).filter (fun i => 2 ≤ (L i).card)).card ≤ 3 := by
  refine le_trans (card_le_card ?_) (exceptional_overlap H ex at' dt)
  intro i hi
  obtain ⟨mi,m⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mi,?_⟩
  obtain ⟨ai,di⟩ := memLow.mp mi
  obtain ⟨j,k,ij,_,dj,_,_⟩ := getTwo m
  obtain ⟨u,iu,ua,uj⟩ := extra2 (by omega : 2 < D i) ai.symm ij
  obtain ⟨v,iv,va,vj,vu⟩ := extra3 (by omega : 3 < D i) ai.symm ij iu
  have force (w : V) (iw : A i w) (wa : w ≠ a) (dw : D w ≠ 4) : A t i := by
    have aw := H.sixMeet di m ex ai iw.symm (by have := H.min w; omega) wa
    have := H.singleHigh ex aw dw at' (by omega)
    logic
  by_cases du : D u = 4
  · exact force v iv va (fun dv => H.three di dj du dv ij iu iv uj.symm vj.symm vu.symm)
  exact force u iu ua du

theorem exit_contact (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (xy : A x y)
    (S : Finset V) (oct : Octa G S) (out : x ∉ S) (bs : b ∈ S) (bx : A b x)
    (dh : D h = 5) (hx : A h x) (dt : 6 ≤ D t) (tx : A t x) (bh : b ≠ h) :
    A h t ∧ A h y ∧ A t y ∧ (L y).card = 1 ∧
      (∃ u, A y u ∧ A h u ∧ A t u ∧ 5 ≤ D u) ∧
      (L h).card ≤ 3 ∧ (D t = 6 → (L h).card = 2) := by
  obtain ⟨ins,cap⟩ := oct.2.2 b bs
  have aux := card_sdiff_add_card_inter (N b) S
  rw [card_neighborFinset_eq_degree,ins] at aux
  have mx : x ∈ N b \ S := by simp [mem_neighborFinset,bx,out]
  have first := card_pos.mpr ⟨x,mx⟩
  have db : D b = 5 := by omega
  have iso := (H.exitLow oct out dx bs bx).2.2
  have nby := iso y xy
  have nbh := iso h hx.symm
  have nbt := iso t tx.symm
  have rx := full4 dx hx.symm tx.symm bx.symm xy (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have ob := hP.peel b t (by logic)
  obtain ⟨ht,ty,hy⟩ := hP.tri (a:=h) (b:=t) (c:=y) (by grind)
  obtain ⟨u,yu,ux,uh,ut⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm ty.symm
  have ry := full4 dy hy.symm ty.symm xy.symm yu (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring x y
  have ob' := hQ.peel b u (by logic)
  obtain ⟨hu,_,_⟩ := hQ.tri (a:=h) (b:=u) (c:=t) (by grind)
  have tu := (hQ.tri (a:=t) (b:=u) (c:=h) (by grind)).1
  have du : 5 ≤ D u := by
    have ne : D u ≠ 4 := fun e => H.path dh dx dy e hx hy hu xy yu ux.symm
    have := H.min u
    omega
  have eye := fewLow xy.symm dx (by logic)
  have bound : (L h).card ≤ 3 := by
    have high := (H.atFive dh).1
    by_contra! bad
    exact ut (highUnique dh (by omega) hu (by omega) ht (by omega))
  exact ⟨ht,hy,ty,eye,⟨u,yu,hu,tu,du⟩,bound,fun e =>
    missed_six H dh e dx dy db.ge (by logic) hx hy ht xy tx.symm ty.symm bx.symm (by logic)⟩

lemma twoHighSlots (dh : D h = 5) (lh : 3 ≤ (L h).card) (ha : A h a) (hb : A h b)
    (da : D a ≠ 4) (db : D b ≠ 4) (ab : a ≠ b) :
    ∀ i, A h i → i ≠ a → i ≠ b → D i = 4 := by
  have sub : insert a (insert b (L h)) ⊆ N h := insert_subset
    (by simp [mem_neighborFinset,ha]) (insert_subset (by simp [mem_neighborFinset,hb])
      (filter_subset _ _))
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,da,ab]),
      card_insert_of_notMem (by simp [memLow,db])]
    omega)
  intro i hi ia ib
  have m : i ∈ N h := by simp [mem_neighborFinset,hi]
  rw [←eq,mem_insert,mem_insert,memLow] at m
  grind

theorem missed_five (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (xy : A x y)
    (dh : D h = 5) (db : D b = 5) (dt : D t = 6) (hb : h ≠ b)
    (hx : A h x) (bx : A b x) (tx : A t x) (nbt : ¬ A b t) (lh : (L h).card = 3) :
    ¬ A h y ∧ A h b ∧ A h t ∧ A b y ∧ A t y ∧ (L y).card = 1 ∧
    ∃ u, A y u ∧ 5 ≤ D u ∧ A b u ∧ A t u ∧ u ≠ h ∧
      ((L b).card = 2 ∨ ((L b).card = 3 ∧ 6 ≤ D u ∧ ¬ Exceptional G u)) := by
  have rx := full4 dx hx.symm bx.symm tx.symm xy (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have ht : A h t := by
    by_contra no
    have ot := hP.peel t y (by logic)
    obtain ⟨hy,yb,hb'⟩ := hP.tri (a:=h) (b:=y) (c:=b) (by grind)
    exact H.noAdj dh db dx dy hx hy bx yb.symm xy hb'
  have nhy : ¬ A h y := by
    intro hy
    obtain ⟨v,xv,yv,vh⟩ := H.common dh dx dy hx hy xy
    by_cases yt : A y t
    · have := missed_six H dh dt dx dy db.ge (by logic) hx hy ht xy tx.symm yt bx.symm (by logic)
      omega
    have by' : A b y := by logic
    obtain ⟨u,yu,ux,uh,ub⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm by'.symm
    exact nbt (H.corners dh db hb dx dy hx hy bx by' xy tx.symm (by logic) (by logic)
      (by logic) yu uh ub ux).2.2.2.1
  obtain ⟨by',ty⟩ := H.wings dx bx tx hx.symm (by logic) hb.symm (by logic) nbt nhy
    xy (by logic) (by logic) (by logic)
  have ehb : A h b := by
    by_contra no
    have ob := hP.peel b y (by logic)
    exact nhy (hP.tri (a:=h) (b:=y) (c:=t) (by grind)).1
  obtain ⟨u,yu,ux,ub,ut⟩ := extra3 (by omega : 3 < D y) xy.symm by'.symm ty.symm
  have ry := full4 dy xy.symm by'.symm ty.symm yu (by logic)
  have uh : u ≠ h := by logic
  have du : 5 ≤ D u := by
    have ne : D u ≠ 4 := by
      intro e
      obtain ⟨a,ba,ya,da,_⟩ := H.fromM db dy by' (twoLow xy.symm dx yu e ux.symm)
      logic
    have := H.min u
    omega
  obtain ⟨bu,tu⟩ := H.wings dy by' ty xy.symm (by logic) bx.ne tx.ne nbt
    (by logic) yu ub ut ux
  refine ⟨nhy,ehb,ht,by',ty,fewLow xy.symm dx (by logic),u,yu,du,bu,tu,uh,?_⟩
  have bound := (H.atFive db).1
  have two := twoLow bx dx by' dy xy.ne
  by_cases lb : (L b).card = 2
  · exact .inl lb
  have less : (L b).card ≠ 4 := fun e =>
    uh (highUnique db e bu (by omega) ehb.symm (by omega))
  have three : (L b).card = 3 := by omega
  obtain ⟨i,bi,ix,iy,ih,iu⟩ := extra4 (by omega : 4 < D b) bx by' ehb.symm bu
  have rb := full5 db bx by' ehb.symm bu bi (by logic)
  have di := twoHighSlots db three.ge ehb.symm bu (by omega) (by omega) uh.symm i bi ih iu
  have nhu : ¬ A h u := fun hu =>
    (show D u ≠ 4 by omega) (twoHighSlots dh lh.ge ehb ht (by omega) (by omega)
      (by logic) u hu ub ut)
  obtain ⟨Q,hQ,sQ⟩ := H.nr b
  have hi : A h i := by
    by_contra no
    have oh := hQ.peel h x (by logic)
    have ox := hQ.peel x y (by logic)
    have := (hQ.tri (a:=y) (b:=i) (c:=u) (by grind)).1
    logic
  have ui : A u i := by
    by_contra no
    have ou := hQ.peel u y (by logic)
    have oy := hQ.peel y x (by logic)
    have := (hQ.tri (a:=x) (b:=i) (c:=h) (by grind)).1
    logic
  obtain ⟨j,hj,jx,jb,jt,ji⟩ := extra4 (by omega : 4 < D h) hx ehb ht hi
  have rh := full5 dh hx ehb ht hi hj (by logic)
  have dj := twoHighSlots dh lh.ge ehb ht (by omega) (by omega) (by logic) j hj jb jt
  have nti : ¬ A t i := by
    intro ti
    have ri := full4 di hi.symm bi.symm ui.symm ti.symm (by logic)
    apply H.sep {x,y,h,b,i} t u j (by simp) (by small)
    close_cut
  obtain ⟨R,hR,sR⟩ := H.nr h
  have ij : A i j := by
    by_contra no
    have oi := hR.peel i b (by logic)
    have ob := hR.peel b x (by logic)
    have := (hR.tri (a:=x) (b:=j) (c:=t) (by grind)).1
    logic
  have ri := full4 di hi.symm bi.symm ui.symm ij (by logic)
  have big : 6 ≤ D u := by
    by_contra! bad
    have pure : Pure G i := ⟨j,ij,dj,by logic⟩
    have := H.force db di bi pure three.ge ij dj
    logic
  exact .inr ⟨three,big,fun ex =>
    (show b ≠ t by logic) (H.singleHigh ex bu.symm (by omega) tu.symm (by omega))⟩

lemma Hyp.spareLow (H : Hyp G) (dh : D h = 5) (lh : (L h).card = 2)
    (hx : A h x) (dx : D x = 4) (ha : A h a) (hb : A h b)
    (da : 5 ≤ D a) (db : 5 ≤ D b) (ab : a ≠ b) :
    ∃ p u, A h p ∧ D p = 4 ∧ p ≠ x ∧ A h u ∧ 5 ≤ D u ∧ u ≠ a ∧ u ≠ b ∧
      (∀ v, A h v → v = x ∨ v = a ∨ v = b ∨ v = p ∨ v = u) := by
  obtain ⟨p,hp,npx⟩ := more lh.ge {x} (by simp)
  obtain ⟨hp,dp⟩ := memLow.mp hp
  simp only [mem_singleton] at npx
  obtain ⟨u,hu,ux,ua,ub,up⟩ := extra4 (by omega : 4 < D h) hx ha hb hp
  have du : D u ≠ 4 := by
    intro e
    have sub : ({u,p,x} : Finset V) ⊆ L h := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [memLow]
      logic
    have := card_le_card sub
    simp [up,ux,npx] at this
    omega
  exact ⟨p,u,hp,dp,npx,hu,by have := H.min u; omega,ua,ub,full5 dh hx ha hb hp hu (by logic)⟩

lemma Hyp.oneDuplicate (H : Hyp G)
    (dx : D x = 4) (dy : D y = 4) (da : D a = 5) (db : D b = 5) (dc : D c = 5)
    (dp : D p = 4) (dr : D r = 4) (du : 5 ≤ D u) (dv : 5 ≤ D v) (dw : 5 ≤ D w)
    (xy : A x y) (xa : A x a) (xb : A x b) (xc : A x c)
    (ab : A a b) (ac : A a c) (bc : A b c)
    (ap : A a p) (bp : A b p) (cr : A c r)
    (au : A a u) (bv : A b v) (cw : A c w)
    (px : p ≠ x) (rx' : r ≠ x) (pr : p ≠ r)
    (ub : u ≠ b) (uc : u ≠ c) (va : v ≠ a) (vc : v ≠ c) (wa : w ≠ a) (wb : w ≠ b)
    (nya : ¬ A y a) (nyb : ¬ A y b) (nyc : ¬ A y c) : False := by
  have ra := full5 da xa.symm ab ac ap au (by logic)
  have rb := full5 db xb.symm ab.symm bc bp bv (by logic)
  have rc := full5 dc xc.symm ac.symm bc.symm cr cw (by logic)
  have rx := full4 dx xy xa xb xc (by logic)
  obtain ⟨P,hP,sP⟩ := H.ring a b
  have ox := hP.peel x c (by logic)
  have oc := hP.peel c w (by logic)
  obtain ⟨pu,uv,pv⟩ := hP.tri (a:=p) (b:=u) (c:=v) (by grind)
  have rp := full4 dp ap.symm bp.symm pu pv (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring x a
  have oy := hQ.peel y u (by logic)
  have wu : w = u := by
    by_contra ne
    have oc' := hQ.peel c b (by logic)
    have := (hQ.tri (a:=b) (b:=u) (c:=p) (by grind)).1
    logic
  obtain ⟨R,hR,sR⟩ := H.ring x b
  have oy' := hR.peel y v (by logic)
  have oc'' := hR.peel c a (by logic)
  have := (hR.tri (a:=a) (b:=v) (c:=p) (by grind)).1
  logic

theorem unshared_endpoint (H : Hyp G) (dx : D x = 4) (xy : A x y) (dy : D y = 4)
    (other : ∀ a, A x a → a ≠ y → D a = 5 ∧ ¬ A y a) :
    ∃ a, A x a ∧ D a = 5 ∧ (L a).card = 1 := by
  by_contra! bad
  obtain ⟨a,xa,ay,_⟩ := extra2 (by omega : 2 < D x) xy xy
  obtain ⟨b,xb,by',ba⟩ := extra2 (by omega : 2 < D x) xy xa
  obtain ⟨c,xc,cy,ca,cb⟩ := extra3 (by omega : 3 < D x) xy xa xb
  obtain ⟨da,nya⟩ := other a xa ay
  obtain ⟨db,nyb⟩ := other b xb by'
  obtain ⟨dc,nyc⟩ := other c xc cy
  have rx := full4 dx xy xa xb xc (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have oy := hP.peel y a (by logic)
  obtain ⟨ab,bc,ac⟩ := hP.tri (a:=a) (b:=b) (c:=c) (by grind)
  have pure : Pure G x := ⟨y,xy,dy,fun i xi iy => (other i xi iy).1⟩
  have count (h : V) (xh : A x h) (dh : D h = 5) (nyh : ¬ A y h) : (L h).card = 2 := by
    have pos := card_pos.mpr (show (L h).Nonempty from ⟨x,memLow.mpr ⟨xh.symm,dx⟩⟩)
    have := bad h xh dh
    by_contra ne
    exact nyh (H.force dh dx xh.symm pure (by omega) xy dy).symm
  obtain ⟨p,u,ap,dp,px,au,du,ub,uc,ra⟩ := H.spareLow da (count a xa da nya) xa.symm dx ab ac db.ge dc.ge bc.ne
  obtain ⟨q,v,bq,dq,qx,bv,dv,va,vc,rb⟩ := H.spareLow db (count b xb db nyb) xb.symm dx ab.symm bc da.ge dc.ge ac.ne
  obtain ⟨r,w,cr,dr,rx',cw,dw,wa,wb,rc⟩ := H.spareLow dc (count c xc dc nyc) xc.symm dx ac.symm bc.symm da.ge db.ge ab.ne
  by_cases pq : p = q
  · subst q
    by_cases pr : p = r
    · subst r
      obtain ⟨s,ps,sa,sb,sc⟩ := extra3 (by omega : 3 < D p) ap.symm bq.symm cr.symm
      have rp := full4 dp ap.symm bq.symm cr.symm ps (by logic)
      obtain ⟨Q,hQ,sQ⟩ := H.ring a b
      have ox := hQ.peel x c (by logic)
      have ww : w = u ∨ w = v := by
        by_contra no
        have oc := hQ.peel c p (by logic)
        obtain ⟨pu,uv,pv⟩ := hQ.tri (a:=p) (b:=u) (c:=v) (by grind)
        logic
      obtain ⟨R,hR,sR⟩ := H.ring b c
      have ox' := hR.peel x a (by logic)
      have uu : u = v ∨ u = w := by
        by_contra no
        have oa := hR.peel a p (by logic)
        obtain ⟨pv,vw,pw⟩ := hR.tri (a:=p) (b:=v) (c:=w) (by grind)
        logic
      obtain ⟨T,hT,sT⟩ := H.ring a c
      have ox'' := hT.peel x b (by logic)
      have vv : v = u ∨ v = w := by
        by_contra no
        have ob := hT.peel b p (by logic)
        obtain ⟨pu,uw,pw⟩ := hT.tri (a:=p) (b:=u) (c:=w) (by grind)
        logic
      apply H.sep {x,a,b,c,p} y u s (by simp) (by small)
      close_cut
    exact H.oneDuplicate dx dy da db dc dp dr du dv dw xy xa xb xc ab ac bc ap bq cr au bv cw
      px rx' pr ub uc va vc wa wb nya nyb nyc
  by_cases pr : p = r
  · subst r
    exact H.oneDuplicate dx dy da dc db dp dq du dw dv xy xa xc xb ac ab bc.symm ap cr bq au cw bv
      px qx pq uc ub wa wb va vc nya nyc nyb
  by_cases qr : q = r
  · subst r
    exact H.oneDuplicate dx dy db dc da dq dp dv dw du xy xb xc xa bc ab.symm ac.symm bq cr ap bv cw au
      qx px (Ne.symm pq) vc va wb wa ub uc nyb nyc nya
  have eq : v = u ∧ w = u := by
    by_cases yp : A y p
    · have yq : ¬ A y q := fun e => H.three dy dx dp dq xy.symm yp e px.symm qx.symm pq
      obtain ⟨Q,hQ,sQ⟩ := H.ring x b
      have oy' := hQ.peel y v (by logic)
      have oq := hQ.peel q v (by logic)
      obtain ⟨av,_,cv⟩ := hQ.tri (a:=v) (b:=a) (c:=c) (by grind)
      logic
    obtain ⟨Q,hQ,sQ⟩ := H.ring x a
    have oy' := hQ.peel y u (by logic)
    have op := hQ.peel p u (by logic)
    obtain ⟨bu,_,cu⟩ := hQ.tri (a:=u) (b:=b) (c:=c) (by grind)
    logic
  obtain ⟨ev,ew⟩ := eq
  subst v w
  obtain ⟨Q,hQ,sQ⟩ := H.ring a b
  have ox := hQ.peel x c (by logic)
  have oc := hQ.peel c u (by logic)
  obtain ⟨epq,qu,pu⟩ := hQ.tri (a:=p) (b:=q) (c:=u) (by grind)
  obtain ⟨R,hR,sR⟩ := H.ring a c
  have ox' := hR.peel x b (by logic)
  have ob := hR.peel b u (by logic)
  obtain ⟨epr,ru,_⟩ := hR.tri (a:=p) (b:=r) (c:=u) (by grind)
  obtain ⟨T,hT,sT⟩ := H.ring b c
  have ox'' := hT.peel x a (by logic)
  have oa := hT.peel a u (by logic)
  have eqr := (hT.tri (a:=q) (b:=r) (c:=u) (by grind)).1
  have rp := full4 dp ap.symm epq epr pu (by logic)
  have rq := full4 dq bq.symm epq.symm eqr qu (by logic)
  have rr := full4 dr cr.symm epr.symm eqr.symm ru (by logic)
  apply H.sepSix {a,b,c,p,q,r} x u (by simp) (by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp)
  close_cut

lemma Hyp.exitMisses (H : Hyp G) (S : Finset V) (oct : Octa G S) (out : x ∉ S)
    (hs : h ∈ S) (hx : A h x) (ax : A a x) (ah : a ≠ h)
    (di : D i = 4) (ix : i ≠ x) (ai : A a i) : ¬ A h i := by
  intro hi
  have ins : i ∈ S := by
    by_contra no
    have lower : 1 < (N h \ S).card := one_lt_card.mpr
      ⟨i,by simp [mem_neighborFinset,hi,no],x,by simp [mem_neighborFinset,hx,out],ix⟩
    obtain ⟨num,cap⟩ := oct.2.2 h hs
    have aux := card_sdiff_add_card_inter (N h) S
    rw [card_neighborFinset_eq_degree] at aux
    omega
  have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := N i) (s₂ := S)) (by
    rw [card_neighborFinset_eq_degree,di,(oct.2.2 i ins).1])
  have m : a ∈ N i := by simp [mem_neighborFinset,ai.symm]
  rw [←eq,mem_inter] at m
  exact ah (H.exitEq oct out m.2 hs ax hx)

lemma Hyp.crossCut (H : Hyp G) (dx : D x = 4)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (di : D i = 4) (dj : D j = 4)
    (xa : A x a) (xb : A x b) (xc : A x c) (xh : A x h)
    (ha : h ≠ a) (hb : h ≠ b) (hc : h ≠ c)
    (ab : A a b) (ac : A a c) (bc : A b c)
    (ka : 3 ≤ (L a).card) (ai : A a i) (aj : A a j)
    (ix : i ≠ x) (jx : j ≠ x) (ij : A i j) (bi : A b i) (cj : A c j) : False := by
  obtain ⟨g,ig,jg,ga⟩ := H.common da di dj ai aj ij
  have nbj : ¬ A b j := fun e => H.noAdj da db di dj ai aj bi e ij ab
  have nci : ¬ A c i := fun e => H.noAdj da dc di dj ai aj e cj ij ac
  have dg : D g ≠ 4 := fun e =>
    (not_le.mpr ((H.slots da ka db dc ab ac bc.ne).2 i ai di)) (twoLow ij dj ig e jg.ne)
  have nag : ¬ A a g := fun e =>
    dg ((H.slots da ka db dc ab ac bc.ne).1 _ e (by logic) (by logic))
  have bg := (H.wings di ai ig.symm ij ga.symm aj.ne jg.ne.symm nag (by logic)
    bi.symm (by logic) (by logic) (by logic)).2
  have cg := (H.wings dj aj jg.symm ij.symm ga.symm ai.ne ig.ne.symm nag (by logic)
    cj.symm (by logic) (by logic) (by logic)).2
  have rx := full4 dx xa xb xc xh (by logic)
  have ra := full5 da xa.symm ab ac ai aj (by logic)
  have rb := full5 db xb.symm ab.symm bc bi bg.symm (by logic)
  have rc := full5 dc xc.symm ac.symm bc.symm cj cg.symm (by logic)
  have ri := full4 di ai.symm bi.symm ij ig (by logic)
  have rj := full4 dj aj.symm cj.symm ij.symm jg (by logic)
  apply H.sepSix {x,a,b,c,i,j} h g (by simp) (by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp)
  close_cut

theorem near_three (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (S : Finset V) (oct : Octa G S) (out : x ∉ S) (hs : h ∈ S) (hx : A h x)
    (many : ∀ i, A x i → i ≠ h → 2 ≤ (L i).card) :
    ∀ i, A x i → i ≠ h → (L i).card = 2 := by
  intro a xa ah
  have lower := many a xa ah
  by_contra bad
  have ka : 3 ≤ (L a).card := by omega
  obtain ⟨b,xb,bh,ba⟩ := extra2 (by omega : 2 < D x) hx.symm xa
  obtain ⟨c,xc,ch,ca,cb⟩ := extra3 (by omega : 3 < D x) hx.symm xa xb
  have rx := full4 dx hx.symm xa xb xc (by logic)
  have iso := (H.exitLow oct out dx hs hx).2.2
  obtain ⟨P,hP,sP⟩ := H.nr x
  have oh := hP.peel h a (fun i pi e => (iso i (sP i pi) e).elim)
  obtain ⟨ab,bc,ac⟩ := hP.tri (a:=a) (b:=b) (c:=c) (by grind)
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  have kb : (L b).card = 2 := by
    have := many b xb bh
    have bound : ¬ 3 ≤ (L b).card := H.twoT dx five xa xb xc ab ac bc ka
    omega
  have kc : (L c).card = 2 := by
    have := many c xc ch
    have bound : ¬ 3 ≤ (L c).card := H.twoT dx five xa xc xb ac ab bc.symm ka
    omega
  obtain ⟨p,u,bp,dp,px,bu,du,ua,uc,rb⟩ := H.spareLow db kb xb.symm dx ab.symm bc da.ge dc.ge ac.ne
  obtain ⟨q,v,cq,dq,qx,cv,dv,va,vb,rc⟩ := H.spareLow dc kc xc.symm dx ac.symm bc.symm da.ge db.ge ab.ne
  obtain ⟨i,ai,ix,ib,ic⟩ := extra3 (by omega : 3 < D a) xa.symm ab ac
  obtain ⟨j,aj,jx,jb,jc,ji⟩ := extra4 (by omega : 4 < D a) xa.symm ab ac ai
  have la := (H.slots da ka db dc ab ac bc.ne).1
  have di := la i ai ib ic
  have dj := la j aj jb jc
  have ra := full5 da xa.symm ab ac ai aj (by logic)
  have nhi := H.exitMisses S oct out hs hx xa.symm ah di ix ai
  have nhj := H.exitMisses S oct out hs hx xa.symm ah dj jx aj
  have nhb := iso b xb
  have nhc := iso c xc
  obtain ⟨Q,hQ,sQ⟩ := H.ring x a
  have oh' := hQ.peel h b (by logic)
  have no (z : V) (dz : D z = 4) (az : A a z) (zx : z ≠ x) (bz : A b z) (cz : A c z) : False := by
    obtain ⟨w,zw,wa,wb,wc⟩ := extra3 (by omega : 3 < D z) az.symm bz.symm cz.symm
    have rz := full4 dz az.symm bz.symm cz.symm zw (by logic)
    obtain ⟨R,hR,sR⟩ := H.ring b c
    have ox := hR.peel x a (by logic)
    have oa := hR.peel a z (by logic)
    have oz := hR.peel z w (by logic)
    obtain ⟨k,pk,ku,kv⟩ := hR.escape u v
    logic
  have ni := no i di ai ix
  have nj := no j dj aj jx
  have edges : A i j ∧ ((A b i ∧ A c j) ∨ (A b j ∧ A c i)) := by
    have both : A i j ∧ Q i ∧ Q j := by
      obtain ⟨k,pk,kb',kc'⟩ := hQ.escape b c
      obtain ⟨l,m,pl,pm,lm,kl,km⟩ := hQ.2 k pk
      logic
    obtain ⟨k,l,pk,pl,kl,ik,il⟩ := hQ.2 i both.2.1
    obtain ⟨m,o,pm,po,mo,jm,jo⟩ := hQ.2 j both.2.2
    logic
  rcases edges.2 with ⟨bi,cj⟩|⟨bj,ci⟩
  · exact H.crossCut dx da db dc di dj xa xb xc hx.symm ah.symm bh.symm ch.symm
      ab ac bc ka ai aj ix jx edges.1 bi cj
  exact H.crossCut dx da db dc dj di xa xb xc hx.symm ah.symm bh.symm ch.symm
    ab ac bc ka aj ai jx ix edges.1.symm bj ci

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}

lemma Hyp.crowd (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : 5 ≤ D t)
    (ai : A a i) (it : i ≠ t) : D i = 4 := by
  by_contra bad
  exact it (H.singleHigh ex ai bad at' (by omega))

lemma Hyp.commonEdge (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : 5 ≤ D t) :
    ∃ x y, D x = 4 ∧ D y = 4 ∧ A a x ∧ A a y ∧ A t x ∧ A t y ∧ A x y := by
  obtain ⟨P,hP,sub⟩ := H.nr a
  obtain ⟨x,px,xt,_⟩ := hP.escape t t
  obtain ⟨i,j,pi,pj,ij,xi,xj⟩ := hP.2 x px
  obtain ⟨y,py,yt,xy⟩ : ∃ y, P y ∧ y ≠ t ∧ A x y := by
    by_cases it : i = t
    · exact ⟨j,pj,by grind,xj⟩
    exact ⟨i,pi,it,xi⟩
  have ax := sub x px
  have ay := sub y py
  have dx := H.crowd ex at' dt ax xt
  have dy := H.crowd ex at' dt ay yt
  exact ⟨x,y,dx,dy,ax,ay,H.commonAtX ex at' dt dx dy ax ay xy,
    H.commonAtX ex at' dt dy dx ay ax xy.symm,xy⟩

lemma Hyp.attachment (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : 5 ≤ D t)
    (cap : ((L a).filter (A t)).card ≤ 3)
    (dx : D x = 4) (dy : D y = 4) (ax : A a x) (ay : A a y)
    (tx : A t x) (ty : A t y) (xy : A x y) (xp : A x p) (pa : p ≠ a)
    (pt : p ≠ t) (py : p ≠ y) :
    ¬ A a p ∧ ((∀ v, A y v → A a v → v = x ∨ v = t) → A t p ∧ ∃ z, D z = 4 ∧ A a z ∧ A t z ∧ A p z ∧ z ≠ x ∧ z ≠ y) := by
  have da := ex.1
  have rx := full4 dx ax.symm tx.symm xy xp (by logic)
  have nyp : ¬ A y p := by
    intro yp
    have ry := full4 dy ay.symm ty.symm xy.symm yp (by logic)
    apply H.sep {x,y} a t p (by simp) (by small)
    close_cut
  obtain ⟨P,hP,sub⟩ := H.ring a x
  have eligible (i : V) (pi : P i) : i = t ∨ i = p ∨ (A a i ∧ D i = 4 ∧ A t i) := by
    by_cases it : i = t
    · exact .inl it
    by_cases ip : i = p
    · exact .inr (.inl ip)
    have ai : A a i := by logic
    have di := H.crowd ex at' dt ai it
    refine .inr (.inr ⟨ai,di,?_⟩)
    by_contra no
    apply hP.peel i p _ pi
    intro j pj ij
    by_contra jp
    have jt : j ≠ t := by logic
    have aj : A a j := by logic
    exact no (H.commonAtX ex at' dt di (H.crowd ex at' dt aj jt) ai aj ij)
  have fill (z : V) (az : A a z) (dz : D z = 4) (tz : A t z) (zx : z ≠ x) (zy : z ≠ y) :
      ∀ i, P i → i = t ∨ i = p ∨ i = y ∨ i = z := by
    have incl : ({x,y,z} : Finset V) ⊆ (L a).filter (A t) := by
      intro j hj
      simp only [mem_insert,mem_singleton] at hj
      rw [mem_filter,memLow]
      logic
    have eq := eq_of_subset_of_card_le incl (by simp [xy.ne,zx.symm,zy.symm]; exact cap)
    intro i pi
    rcases eligible i pi with it|ip|⟨ai,di,ti⟩
    · exact .inl it
    · exact .inr (.inl ip)
    have mi : i ∈ (L a).filter (A t) := mem_filter.mpr ⟨memLow.mpr ⟨ai,di⟩,ti⟩
    rw [←eq,mem_insert,mem_insert,mem_singleton] at mi
    logic
  have nap : ¬ A a p := by
    intro ap
    have dp := H.crowd ex at' dt ap pt
    have tp := H.commonAtX ex at' dt dp dx ap ax xp.symm
    have f := fill p ap dp tp xp.ne.symm py
    exact nyp (hP.tri (a:=y) (b:=p) (c:=t) (by grind)).1
  refine ⟨nap,?_⟩
  intro away
  have zy : ∃ z, P z ∧ z ≠ t ∧ z ≠ p ∧ z ≠ y := by
    by_contra! bad
    exact nyp (hP.tri (a:=y) (b:=p) (c:=t) (by grind)).1
  obtain ⟨w,pw,wt,wp,wy⟩ := zy
  obtain ⟨aw,dw,tw⟩ := ((eligible w pw).resolve_left wt).resolve_left wp
  have wx := (sub w pw).2.1
  have f := fill w aw dw tw wx wy
  have oy := hP.peel y t (by
    intro v pv yv
    have := f v pv
    by_contra vt
    have av : A a v := by logic
    have := away v yv av
    logic)
  obtain ⟨tp,pw',_⟩ := hP.tri (a:=t) (b:=p) (c:=w) (by grind)
  exact ⟨tp,w,dw,aw,tw,pw',wx,wy⟩
theorem exceptional_high (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : 5 ≤ D t) :
    7 ≤ D t := by
  by_contra! bad
  have da := ex.1
  have cap : ((L a).filter (A t)).card ≤ 3 := by
    by_cases dt6 : D t = 6
    · exact exceptional_overlap H ex at' dt6
    have dt5 : D t = 5 := by omega
    have sub : (L a).filter (A t) ⊆ L t := by
      intro i hi
      simp only [mem_filter,memLow] at *
      grind
    have count := card_le_card sub
    by_contra! fail
    have first := (H.atFive dt5).1
    obtain ⟨s,ts,ds⟩ := H.fourSeven dt5 (by omega)
    have := highUnique dt5 (by omega) ts (by omega) at'.symm (by omega)
    logic
  obtain ⟨x,y,dx,dy,ax,ay,tx,ty,xy⟩ := H.commonEdge ex at' dt
  obtain ⟨p,xp,pa,pt,py⟩ := extra3 (by omega : 3 < D x) ax.symm tx.symm xy
  obtain ⟨q,yq,qa,qt,qx⟩ := extra3 (by omega : 3 < D y) ay.symm ty.symm xy.symm
  have rx := full4 dx ax.symm tx.symm xy xp (by logic)
  have ry := full4 dy ay.symm ty.symm xy.symm yq (by logic)
  have pq : p ≠ q := by
    intro e
    apply H.sep {x,y} a t p (by simp) (by small)
    close_cut
  obtain ⟨nap,left⟩ := H.attachment ex at' dt cap dx dy ax ay tx ty xy xp pa pt py
  obtain ⟨naq,right⟩ := H.attachment ex at' dt cap dy dx ay ax ty tx xy.symm yq qa qt qx
  obtain ⟨tp,z,dz,az,tz,pz,zx,zy⟩ := left (by logic)
  obtain ⟨tq,w,dw,aw,tw,qw,wy,wx⟩ := right (by logic)
  have zw : z = w := by
    by_contra ne
    have incl : ({x,y,z,w} : Finset V) ⊆ (L a).filter (A t) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_filter,memLow]
      logic
    have := card_le_card incl
    simp [xy.ne,zx.symm,zy.symm,wx.symm,wy.symm,ne] at this
    omega
  subst w
  have rz := full4 dz az.symm tz.symm pz.symm qw.symm (by logic)
  have six : D t = 6 := by
    by_contra ne
    have := full5 (show D t = 5 by omega) at'.symm tx ty tp tq (by logic) z tz
    logic
  have rt := full6 six at'.symm tx ty tp tq tz (by logic)
  apply H.sep {x,y,z,t} a p q (by simp) (by small)
  close_cut

theorem seven_beside_exception (H : Hyp G) (ex : Exceptional G a) (at' : A a t) (dt : D t = 7) :
    (L t).card ≤ 5 := by
  classical
  by_contra! bad
  have da := ex.1
  have incl : insert a (L t) ⊆ N t := insert_subset
    (by simp [mem_neighborFinset,at'.symm]) (filter_subset _ _)
  have size := card_le_card incl
  rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,da])] at size
  have eq := eq_of_subset_of_card_le incl (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,da])]
    omega)
  have tl (i : V) (ti : A t i) (ia : i ≠ a) : D i = 4 := by
    have mi : i ∈ N t := by simp [mem_neighborFinset,ti]
    rw [←eq,mem_insert,memLow] at mi
    grind
  obtain ⟨P,hP,sP⟩ := H.ring a t
  have low (i : V) (pi : P i) : D i = 4 := by
    rcases sP _ pi with ⟨ia,it,ai|ti⟩
    · exact H.crowd ex at' (by omega) ai it
    exact tl i ti ia
  have both (i : V) (pi : P i) : A t i := by
    obtain ⟨ia,it,ai|ti⟩ := sP i pi
    · obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
      obtain ⟨u,iu,uj,uk,ua⟩ := extra3 (by have := low i pi; omega : 3 < D i) ij ik ai.symm
      have du : D u ≠ 4 := fun e => H.three (low _ pi) (low _ pj) (low _ pk) e ij ik iu jk uj.symm uk.symm
      have au := H.sixMeet (low _ pi) (twoLow ij (low _ pj) ik (low _ pk) jk) ex ai
        iu.symm (by have := H.min u; omega) ua
      have := H.singleHigh ex au du at' (by omega)
      logic
    exact ti
  have all (i : V) (pi : P i) : A a i := by
    by_contra no
    obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
    have ti := both i pi
    obtain ⟨u,iu,uj,uk,ut⟩ := extra3 (by have := low i pi; omega : 3 < D i) ij ik ti.symm
    have du : D u ≠ 4 := fun e => H.three (low _ pi) (low _ pj) (low _ pk) e ij ik iu jk uj.symm uk.symm
    have ntu : ¬ A t u := fun tu => du (tl u tu (by logic))
    apply H.sepSix ((L t).filter fun v => P v ∧ A v u) t u
      ⟨i,mem_filter.mpr ⟨memLow.mpr ⟨ti,low i pi⟩,pi,iu⟩⟩ ((card_filter_le _ _).trans (by omega))
    intro v mv r vr
    obtain ⟨mv,pv,vu⟩ := mem_filter.mp mv
    obtain ⟨tv,dv⟩ := memLow.mp mv
    obtain ⟨b,c,pb,pc,bc,vb,vc⟩ := hP.2 v pv
    have db := low b pb
    have dc := low c pc
    have tb := both b pb
    have tc := both c pc
    have nbc : ¬ A b c := by
      intro e
      obtain ⟨_,_,_,_,tu,_⟩ := H.frame dv db dc vb vc e tv.symm tb.symm tc.symm vu
        (by logic) (by logic) ut
      exact ntu tu
    obtain ⟨_,uc⟩ := H.wings dv tv vu.symm vb ut.symm (by logic) (by logic) ntu nbc
      vc (by logic) (by logic) bc.symm
    obtain ⟨_,ub⟩ := H.wings dv tv vu.symm vc ut.symm (by logic) (by logic) ntu (by logic)
      vb (by logic) (by logic) bc
    have := full4 dv tv.symm vu vb vc (by logic) r vr
    rw [mem_filter,memLow]
    logic
  have mem (i : V) (pi : P i) : i ∈ (L a).filter P :=
    mem_filter.mpr ⟨memLow.mpr ⟨all _ pi,low _ pi⟩,pi⟩
  obtain ⟨v,pv⟩ := hP.1
  apply H.sep ((L a).filter P) a t t ⟨v,mem _ pv⟩ ((card_filter_le _ _).trans ex.2.le)
  intro i hi u iu
  have pi := (mem_filter.mp hi).2
  obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
  have := low _ pj
  have := low _ pk
  have := full4 (low _ pi) (all _ pi).symm (both _ pi).symm ij ik (by logic) u iu
  have := mem _ pj
  have := mem _ pk
  logic

lemma threeHighSix (dt : D t = 6) (ta : A t a) (tb : A t b) (tc : A t c)
    (da : D a ≠ 4) (db : D b ≠ 4) (dc : D c ≠ 4)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : (L t).card ≤ 3 := by
  have sub : insert a (insert b (insert c (L t))) ⊆ N t := insert_subset
    (by simp [mem_neighborFinset,ta]) (insert_subset (by simp [mem_neighborFinset,tb])
      (insert_subset (by simp [mem_neighborFinset,tc]) (filter_subset _ _)))
  have bound := card_le_card sub
  rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,ab,ac,da]),
    card_insert_of_notMem (by simp [memLow,bc,db]),card_insert_of_notMem (by simp [memLow,dc])] at bound
  omega

lemma noMoreLow (lh : (L h).card = 2) (hx : A h x) (hy : A h y) (dx : D x = 4)
    (dy : D y = 4) (xy : x ≠ y) (hi : A h i) (ix : i ≠ x) (iy : i ≠ y) : D i ≠ 4 := by
  intro e
  have sub : ({i,x,y} : Finset V) ⊆ L h := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rw [memLow]
    grind
  have := card_le_card sub
  simp [ix,iy,xy] at this
  omega

theorem isolated_six_pair (H : Hyp G) (dh : D h = 5) (dt : D t = 6) (dx : D x = 4)
    (dy : D y = 4) (db : 5 ≤ D b) (bt : b ≠ t) (hx : A h x) (hy : A h y)
    (ht : A h t) (xy : A x y) (xt : A x t) (yt : A y t) (xb : A x b)
    (ntb : ¬ A t b) :
    ¬ A h b ∧ (L h).card = 2 ∧ (L t).card ≤ 3 ∧
    ∃ u r, A y u ∧ 6 ≤ D u ∧ A h u ∧ A t u ∧ A h r ∧ A t r ∧ A u r ∧ 5 ≤ D r := by
  have lh := missed_six H dh dt dx dy db bt hx hy ht xy xt yt xb ntb
  obtain ⟨u,yu,ux,uh,ut⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm yt
  have rx := full4 dx hx.symm xy xt xb (by logic)
  have ry := full4 dy hy.symm xy.symm yt yu (by logic)
  have ub : u ≠ b := by
    intro e
    apply H.sep {x,y} h t b (by simp) (by small)
    close_cut
  have nhb : ¬ A h b := by
    intro hb
    by_cases hu : A h u
    · have rh := full5 dh hx hy ht hb hu (by logic)
      apply H.sep {x,y,h} b t u (by simp) (by small)
      close_cut
    obtain ⟨w,hw,wx,wy,wt,wb⟩ := extra4 (by omega : 4 < D h) hx hy ht hb
    have rh := full5 dh hx hy ht hb hw (by logic)
    obtain ⟨P,hP,sub⟩ := H.ring h x
    have oy := hP.peel y t (by logic)
    exact ntb (hP.tri (a:=t) (b:=b) (c:=w) (by grind)).1
  obtain ⟨P,hP,sub⟩ := H.ring x y
  have ob := hP.peel b u (by logic)
  obtain ⟨hu,_,_⟩ := hP.tri (a:=h) (b:=u) (c:=t) (by grind)
  have du := noMoreLow lh hx hy dx dy xy.ne hu ux yu.ne.symm
  obtain ⟨r,hr,rx',ry',rt',ru⟩ := extra4 (by omega : 4 < D h) hx hy ht hu
  have dr := noMoreLow lh hx hy dx dy xy.ne hr rx' ry'
  have rh := full5 dh hx hy ht hu hr (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring h y
  have ox := hQ.peel x t (by logic)
  obtain ⟨tu,ur,tr⟩ := hQ.tri (a:=t) (b:=u) (c:=r) (by grind)
  refine ⟨nhb,lh,threeHighSix dt ht.symm tu tr (by omega) du dr (by logic) (by logic)
    (by logic),u,r,yu,?_,hu,tu,hr,tr,ur,by have := H.min r; omega⟩
  by_contra! bad
  have five : D u = 5 := by have := H.min u; omega
  obtain ⟨s,ts,sh,sx,sy,su,sr⟩ := extra5 (by omega : 5 < D t) ht.symm xt.symm yt.symm tu tr
  have rt := full6 dt ht.symm xt.symm yt.symm tu tr ts (by logic)
  obtain ⟨R,hR,sR⟩ := H.ring h t
  have ox' := hR.peel x y (by logic)
  have oy := hR.peel y u (by logic)
  have us := (hR.tri (a:=u) (b:=s) (c:=r) (by grind)).1
  have row := full5 five yu.symm hu.symm tu.symm ur us (by logic)
  apply H.sep {x,y,h,t,u} b r s (by simp) (by small)
  close_cut

theorem middle_six_pair (H : Hyp G) (dh : D h = 5) (dt : D t = 6)
    (dx : D x = 4) (dy : D y = 4) (dp : D p = 4) (hx : A h x) (hy : A h y)
    (xy : A x y) (xp : A x p) (py : p ≠ y) (xt : A x t) :
    A h t ∧ A y t ∧ (L h).card = 2 ∧ (L t).card ≤ 3 ∧
    ∃ u, A y u ∧ 6 ≤ D u ∧ A h u ∧ A t u := by
  have rx := full4 dx hx.symm xy xp xt (by logic)
  obtain ⟨v,hv,xv,yv,dv,_⟩ := H.matchedPays dh dx dy dp hx hy xy xp py.symm
  have vt : v = t := by logic
  subst v
  have nhp : ¬ A h p := fun e => H.path dh dy dx dp hy hx e xy.symm xp py.symm
  have lh := (H.sixM dx (twoLow xy dy xp dp py.symm) dh dt hx xt.symm).1
  obtain ⟨u,yu,ux,uh,ut⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm yv
  have du : D u ≠ 4 := fun e => ux (H.pairLow dh dx dy dp hx hy xy xp py.symm u yu e)
  have tu := H.sixTu dt dh dx dy dp du hv hx hy xy xt yv xp yu uh ut nhp
  have ry := full4 dy hy.symm xy.symm yv yu (by logic)
  have hu : A h u := by
    by_contra no
    obtain ⟨P,hP,sub⟩ := H.ring x y
    have oh := hP.peel h t (by logic)
    obtain ⟨tp,pu,_⟩ := hP.tri (a:=t) (b:=p) (c:=u) (by grind)
    obtain ⟨a,ha,ax,ay,at'⟩ := extra3 (by omega : 3 < D h) hx hy hv
    obtain ⟨b,hb,bx,by',bt,ba⟩ := extra4 (by omega : 4 < D h) hx hy hv ha
    have da := noMoreLow lh hx hy dx dy xy.ne ha ax ay
    have db := noMoreLow lh hx hy dx dy xy.ne hb bx by'
    have rh := full5 dh hx hy hv ha hb (by logic)
    obtain ⟨s,ps,sx,st,su⟩ := extra3 (by omega : 3 < D p) xp.symm tp.symm pu
    have rp := full4 dp xp.symm tp.symm pu ps (by logic)
    obtain ⟨r,tr,rh',rx',ry',ru,rp'⟩ := extra5 (by omega : 5 < D t) hv.symm xt.symm yv.symm tu tp
    have rt := full6 dt hv.symm xt.symm yv.symm tu tp tr (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.ring h x
    have oy := hQ.peel y t (by logic)
    have alt : r = a ∨ r = b := by
      by_contra bad
      have ot := hQ.peel t p (by logic)
      obtain ⟨pa,_,pb⟩ := hQ.tri (a:=p) (b:=a) (c:=b) (by grind)
      logic
    have alt' : s = a ∨ s = b := by
      by_contra bad
      have op := hQ.peel p t (by logic)
      obtain ⟨ta,_,tb⟩ := hQ.tri (a:=t) (b:=a) (c:=b) (by grind)
      logic
    apply H.sep {h,t,x,y,p} u a b (by simp) (by small)
    close_cut
  obtain ⟨r,hr,rx',ry',rt',ru⟩ := extra4 (by omega : 4 < D h) hx hy hv hu
  have dr := noMoreLow lh hx hy dx dy xy.ne hr rx' ry'
  have rh := full5 dh hx hy hv hu hr (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring h y
  have ox := hQ.peel x t (by logic)
  obtain ⟨_,ur,tr⟩ := hQ.tri (a:=t) (b:=u) (c:=r) (by grind)
  refine ⟨hv,yv,lh,threeHighSix dt hv.symm tu tr (by omega) du dr (by logic) (by logic)
    (by logic),u,yu,?_,hu,tu⟩
  by_contra! bad
  have five : D u = 5 := by have := H.min u; omega
  obtain ⟨s,ts,sh,sx,sy,su,sr⟩ := extra5 (by omega : 5 < D t) hv.symm xt.symm yv.symm tu tr
  have rt := full6 dt hv.symm xt.symm yv.symm tu tr ts (by logic)
  by_cases sp : s = p
  · obtain ⟨w,uw,wy,wh,wt,wr⟩ := extra4 (by omega : 4 < D u) yu.symm hu.symm tu.symm ur
    have row := full5 five yu.symm hu.symm tu.symm ur uw (by logic)
    apply H.sep {h,t,x,y,u} p r w (by simp) (by small)
    close_cut
  obtain ⟨R,hR,sR⟩ := H.ring h t
  have ox' := hR.peel x y (by logic)
  have oy := hR.peel y u (by logic)
  have us := (hR.tri (a:=u) (b:=s) (c:=r) (by grind)).1
  have row := full5 five yu.symm hu.symm tu.symm ur us (by logic)
  apply H.sep {x,y,h,t,u} p r s (by simp) (by small)
  close_cut

theorem four_with_middle (H : Hyp G) (dh : D h = 5) (lh : (L h).card = 4)
    (dx : D x = 4) (hx : A h x) (mx : 2 ≤ (L x).card) :
    ∃ t, A h t ∧ 8 ≤ D t := by
  obtain ⟨t,ht,dt⟩ := H.fourSeven dh lh
  refine ⟨t,ht,?_⟩
  by_contra! bad
  have seven : D t = 7 := by omega
  have unm (z : V) (hz : A h z) (dz : D z = 4) (zx : z ≠ x) : ¬ 2 ≤ (L z).card := by
    intro mz
    obtain ⟨v,hv,dv⟩ := H.eight dh lh dx hx mx dz hz mz zx.symm
    have := highUnique dh lh hv (by omega) ht (by omega)
    logic
  obtain ⟨y,p,i,hy,xy,xp,dy,dp,nhp,ey,hi,xi,yi,di⟩ := H.mPair dh dx hx mx (by omega)
  have := highUnique dh lh hi (by omega) ht (by omega)
  subst i
  obtain ⟨u,yu,uh,ut,ux,pu,_,nhu,tp,tu⟩ :=
    H.exits dh lh dx dy hx hy xy ht xi yi (by omega) xp (by logic) (by logic) (by logic)
  have rx := full4 dx hx.symm xy xp xi (by logic)
  have ry := full4 dy hy.symm xy.symm yi yu (by logic)
  have du : D u ≠ 4 := by
    intro e
    have := twoLow xy.symm dx yu e ux.symm
    omega
  have epu : A p u := by
    obtain ⟨P,hP,sP⟩ := H.ring x y
    have oh := hP.peel h t (by logic)
    exact (hP.tri (a:=p) (b:=u) (c:=t) (by grind)).1
  obtain ⟨a,ha,na⟩ := more lh.ge {x,y} (by small)
  obtain ⟨b,hb,nb⟩ := more lh.ge {x,y,a} (by small)
  simp only [mem_insert,mem_singleton] at na nb
  obtain ⟨ha,da⟩ := memLow.mp ha
  obtain ⟨hb,db⟩ := memLow.mp hb
  have rh := full5 dh hx hy ht ha hb (by logic)
  obtain ⟨P,hP,sP⟩ := H.ring h x
  have oy := hP.peel y t (by logic)
  have nab : ¬ A a b := by
    intro ab
    have npa : ¬ A a p := fun e => unm a ha da (by logic) (twoLow ab db e dp (by logic))
    have npb : ¬ A b p := fun e => unm b hb db (by logic) (twoLow ab.symm da e dp (by logic))
    have op := hP.peel p t (by logic)
    obtain ⟨ta,_,tb⟩ := hP.tri (a:=t) (b:=a) (c:=b) (by grind)
    obtain ⟨v,av,vh,vt,vb⟩ := extra3 (by omega : 3 < D a) ha.symm ta.symm ab
    obtain ⟨w,bw,wh,wt,wa,vw,nhv,nhw,tv,tw⟩ :=
      H.exits dh lh da db ha hb ab ht ta.symm tb.symm (by omega) av vh vb vt
    have row := full7 seven ht.symm xi.symm yi.symm tp tu ta tb (by logic)
    have := row v tv
    have := row w tw
    logic
  have edgep : (A t a ∧ A p a) ∨ (A t b ∧ A p b) := by
    by_cases pa : A p a
    · have npb : ¬ A p b := fun e => H.three dp dx da db xp.symm pa e (by logic) (by logic) (by logic)
      have ob := hP.peel b t (by logic)
      exact .inl ⟨(hP.tri (a:=t) (b:=a) (c:=p) (by grind)).1,pa⟩
    have oa := hP.peel a t (by logic)
    obtain ⟨tb,bp,_⟩ := hP.tri (a:=t) (b:=b) (c:=p) (by grind)
    exact .inr ⟨tb,bp.symm⟩
  have finish (r s : V) (hr : A h r) (hs : A h s) (dr : D r = 4) (ds : D s = 4)
      (rs : ¬ A r s) (tr : A t r) (pr : A p r) (ns : r ≠ s) (ne : r ≠ x ∧ r ≠ y ∧ s ≠ x ∧ s ≠ y) : False := by
    have rx' : r ≠ x := by logic
    have ry' : r ≠ y := by logic
    have sx : s ≠ x := by logic
    have sy : s ≠ y := by logic
    have rowh := full5 dh hx hy ht hr hs (by logic)
    have rp := full4 dp xp.symm tp.symm epu pr (by logic)
    by_cases ru : A r u
    · have rr := full4 dr hr.symm tr.symm pr.symm ru (by logic)
      apply H.sep {h,x,y,p,r} t u s (by simp) (by small)
      close_cut
    obtain ⟨Q,hQ,sQ⟩ := H.ring h y
    have ox := hQ.peel x t (by logic)
    have or' := hQ.peel r t (by logic)
    have ts := (hQ.tri (a:=t) (b:=s) (c:=u) (by grind)).1
    have rt := full7 seven ht.symm xi.symm yi.symm tp tu tr ts (by logic)
    apply H.sep {h,t,x,y,p} r u s (by simp) (by small)
    close_cut
  rcases edgep with ⟨ta,pa⟩|⟨tb,pb⟩
  · exact finish a b ha hb da db nab ta pa (by logic) (by logic)
  exact finish b a hb ha db da (by logic) tb pb (by logic) (by logic)

lemma Hyp.noCrowdedM (H : Hyp G) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (lh : (L h).card = 3) (hg : A h g) (ht : A h t) (hp : A h p) (dp : D p = 4) :
    ¬ 2 ≤ (L p).card := by
  intro m
  obtain ⟨a,ha,pa,da,_⟩ := H.fromM dh dp hp m
  have at' : a = t := by
    by_contra ne
    have := twoHighSlots dh lh.ge hg ht (by omega) (by omega) (by logic) a ha (by logic) ne
    omega
  subst a
  have := (H.sixM dp m dh dt hp pa.symm).1
  omega

lemma Hyp.sharedCrowded (H : Hyp G) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (lh : (L h).card = 3) (hg : A h g) (ht : A h t) (gt : A g t)
    (dp : D p = 4) (dq : D q = 4) (hp : A h p) (hq : A h q)
    (tp : A t p) (tq : A t q) (pq : A p q) (gp : A g p) : False := by
  have ngq : ¬ A g q := fun e => H.noAdj dh dg dp dq hp hq gp e pq hg
  have rp := full4 dp hp.symm gp.symm tp.symm pq (by logic)
  obtain ⟨w,qw,wh,wt,wp⟩ := extra3 (by omega : 3 < D q) hq.symm tq.symm pq.symm
  have dw : D w ≠ 4 := fun e =>
    H.noCrowdedM dh dg dt lh hg ht hq dq (twoLow qw e pq.symm dp wp)
  have rq := full4 dq hq.symm tq.symm pq.symm qw (by logic)
  obtain ⟨v,hv,vh⟩ := more lh.ge {p,q} (by small)
  simp only [mem_insert,mem_singleton] at vh
  obtain ⟨hv,dv⟩ := memLow.mp hv
  have rh := full5 dh hg ht hp hq hv (by logic)
  obtain ⟨P,hP,sP⟩ := H.ring h p
  have oq := hP.peel q t (by logic)
  obtain ⟨tv,vg,_⟩ := hP.tri (a:=t) (b:=v) (c:=g) (by grind)
  obtain ⟨s,vs,sh,st,sg⟩ := extra3 (by omega : 3 < D v) hv.symm tv.symm vg
  have rv := full4 dv hv.symm tv.symm vg vs (by logic)
  obtain ⟨r,tr,rh',rg,rp',rq',rv'⟩ := extra5 (by omega : 5 < D t) ht.symm gt.symm tp tq tv
  have rt := full6 dt ht.symm gt.symm tp tq tv tr (by logic)
  have alt : r = w ∨ r = s := by
    by_contra bad
    obtain ⟨Q,hQ,sQ⟩ := H.ring t h
    have or' := hQ.peel r g (by logic)
    have oq' := hQ.peel q p (by logic)
    have := (hQ.tri (a:=p) (b:=v) (c:=g) (by grind)).1
    logic
  apply H.sep {h,t,p,q,v} g w s (by simp) (by small)
  close_cut

lemma Hyp.crowdedPair (H : Hyp G) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (lh : (L h).card = 3) (hg : A h g) (ht : A h t) (gt : A g t)
    (dx : D x = 4) (hx : A h x) (gx : A g x) (xt : A x t)
    (dp : D p = 4) (dq : D q = 4) (hp : A h p) (hq : A h q)
    (tp : A t p) (tq : A t q) (pq : A p q) : False := by
  by_cases gp : A g p
  · exact H.sharedCrowded dh dg dt lh hg ht gt dp dq hp hq tp tq pq gp
  by_cases gq : A g q
  · exact H.sharedCrowded dh dg dt lh hg ht gt dq dp hq hp tq tp pq.symm gq
  obtain ⟨u,pu,uh,ut,uq⟩ := extra3 (by omega : 3 < D p) hp.symm tp.symm pq
  obtain ⟨v,qv,vh,vt,vp⟩ := extra3 (by omega : 3 < D q) hq.symm tq.symm pq.symm
  have du : D u ≠ 4 := fun e => H.noCrowdedM dh dg dt lh hg ht hp dp (twoLow pu e pq dq uq)
  have dv : D v ≠ 4 := fun e => H.noCrowdedM dh dg dt lh hg ht hq dq (twoLow qv e pq.symm dp vp)
  have rp := full4 dp hp.symm tp.symm pq pu (by logic)
  have rq := full4 dq hq.symm tq.symm pq.symm qv (by logic)
  have rh := full5 dh ht hg hp hq hx (by logic)
  obtain ⟨P,hP,sP⟩ := H.ring p q
  have oh := hP.peel h t (by logic)
  obtain ⟨tu,uv,tv⟩ := hP.tri (a:=t) (b:=u) (c:=v) (by grind)
  have := full6 dt ht.symm gt.symm tp tq xt.symm tu (by logic) v tv
  logic

lemma Hyp.splitCrowded (H : Hyp G) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (lh : (L h).card = 3) (lg : (L g).card = 3) (hg : A h g) (ht : A h t) (gt : A g t)
    (dx : D x = 4) (hx : A h x) (gx : A g x) (xt : A x t)
    (dp : D p = 4) (dq : D q = 4) (hp : A h p) (gq : A g q)
    (tp : A t p) (tq : A t q) (pq : A p q) (ngp : ¬ A g p) (nhq : ¬ A h q) : False := by
  obtain ⟨u,pu,uh,ut,uq⟩ := extra3 (by omega : 3 < D p) hp.symm tp.symm pq
  have du : D u ≠ 4 := fun e => H.noCrowdedM dh dg dt lh hg ht hp dp (twoLow pu e pq dq uq)
  have nhu : ¬ A h u := fun e =>
    du (twoHighSlots dh lh.ge hg ht (by omega) (by omega) (by logic) u e (by logic) ut)
  have rp := full4 dp hp.symm tp.symm pq pu (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr p
  have oh := hP.peel h t (by logic)
  obtain ⟨tu,_,qu⟩ := hP.tri (a:=u) (b:=t) (c:=q) (by grind)
  have rq := full4 dq gq.symm tq.symm pq.symm qu.symm (by logic)
  have rt := full6 dt ht.symm gt.symm tp tq xt.symm tu.symm (by logic)
  obtain ⟨i,hi,ix,ip,ig,it⟩ := extra4 (by omega : 4 < D h) hx hp hg ht
  have rh := full5 dh hx hp hg ht hi (by logic)
  have di := twoHighSlots dh lh.ge hg ht (by omega) (by omega) (by logic) i hi ig it
  obtain ⟨z,xz,zh,zg,zt⟩ := extra3 (by omega : 3 < D x) hx.symm gx.symm xt
  have rx := full4 dx hx.symm gx.symm xt xz (by logic)
  have zu : z ≠ u := by
    intro e
    apply H.sep {h,t,p,q,x} g i u (by simp) (by small)
    close_cut
  have ntz : ¬ A t z := by logic
  have nhz : ¬ A h z := by
    intro hz
    have dz := twoHighSlots dh lh.ge hg ht (by omega) (by omega) (by logic) z hz zg zt
    obtain ⟨a,xa,za,ah⟩ := H.common dh dx dz hx hz xz
    exact H.noAdj dh dg dx dz hx hz gx (by logic) xz hg
  have ngz : ¬ A g z := by
    intro gz
    have dz := twoHighSlots dg lg.ge hg.symm gt (by omega) (by omega) (by logic) z gz zh zt
    obtain ⟨a,xa,za,ag⟩ := H.common dg dx dz gx gz xz
    logic
  obtain ⟨Q,hQ,sQ⟩ := H.ring h x
  have op := hQ.peel p t (by logic)
  have oz := hQ.peel z i (by logic)
  have := (hQ.tri (a:=t) (b:=i) (c:=g) (by grind)).1
  logic

theorem three_contact (H : Hyp G) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (dx : D x = 4) (lh : (L h).card = 3) (lg : (L g).card = 3)
    (ht : A h t) (gt : A g t) (hx : A h x) (gx : A g x) (xt : A x t) : ¬ A h g := by
  intro hg
  obtain ⟨P,hP,sP⟩ := H.ring h g
  have low (i : V) (pi : P i) (it : i ≠ t) : D i = 4 ∧ ¬ 2 ≤ (L i).card := by
    rcases sP i pi with ⟨ih,ig,hi|gi⟩
    · have di := twoHighSlots dh lh.ge hg ht (by omega) (by omega) (by logic) i hi ig it
      exact ⟨di,H.noCrowdedM dh dg dt lh hg ht hi di⟩
    have di := twoHighSlots dg lg.ge hg.symm gt (by omega) (by omega) (by logic) i gi ih it
    exact ⟨di,H.noCrowdedM dg dh dt lg hg.symm gt gi di⟩
  have paired (i : V) (pi : P i) (it : i ≠ t) : A t i ∧ ∃ j, P j ∧ j ≠ t ∧ A i j := by
    obtain ⟨b,c,pb,pc,bc,ib,ic⟩ := hP.2 i pi
    by_cases bt : b = t
    · exact ⟨by logic,c,pc,by logic,ic⟩
    by_cases ct : c = t
    · exact ⟨by logic,b,pb,bt,ib⟩
    exact ((low i pi it).2 (twoLow ib (low b pb bt).1 ic (low c pc ct).1 bc)).elim
  obtain ⟨p,pp,pt,_⟩ := hP.escape t t
  obtain ⟨tp,q,pq,qt,epq⟩ := paired p pp pt
  have tq := (paired q pq qt).1
  have dp := (low p pp pt).1
  have dq := (low q pq qt).1
  by_cases hh : A h p ∧ A h q
  · exact H.crowdedPair dh dg dt lh hg ht gt dx hx gx xt dp dq hh.1 hh.2 tp tq epq
  by_cases gg : A g p ∧ A g q
  · exact H.crowdedPair dg dh dt lg hg.symm gt ht dx gx hx xt dp dq gg.1 gg.2 tp tq epq
  by_cases hp : A h p
  · exact H.splitCrowded dh dg dt lh lg hg ht gt dx hx gx xt dp dq hp (by logic)
      tp tq epq (by logic) (by logic)
  exact H.splitCrowded dh dg dt lh lg hg ht gt dx hx gx xt dq dp (by logic) (by logic)
    tq tp epq.symm (by logic) hp

lemma Hyp.noMissedThree (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (xy : A x y)
    (dh : D h = 5) (db : D b = 5) (dt : D t = 6) (hb : h ≠ b)
    (hx : A h x) (bx : A b x) (tx : A t x) (nbt : ¬ A b t) (lh : (L h).card = 3)
    (three : (L b).card = 3) : False := by
  obtain ⟨nhy,ehb,ht,by',ty,_,u,yu,du,bu,tu,uh,_⟩ :=
    missed_five H dx dy xy dh db dt hb hx bx tx nbt lh
  have rx := full4 dx hx.symm bx.symm tx.symm xy (by logic)
  have ry := full4 dy xy.symm by'.symm ty.symm yu (by logic)
  have ub := bu.ne.symm
  have ut := tu.ne.symm
  obtain ⟨i,bi,ix,iy,ih,iu⟩ := extra4 (by omega : 4 < D b) bx by' ehb.symm bu
  have rb := full5 db bx by' ehb.symm bu bi (by logic)
  have di := twoHighSlots db three.ge ehb.symm bu (by omega) (by omega) uh.symm i bi ih iu
  have nhu : ¬ A h u := fun hu =>
    (show D u ≠ 4 by omega) (twoHighSlots dh lh.ge ehb ht (by omega) (by omega)
      (by logic) u hu ub ut)
  obtain ⟨Q,hQ,sQ⟩ := H.nr b
  have hi : A h i := by
    by_contra no
    have oh := hQ.peel h x (by logic)
    have ox := hQ.peel x y (by logic)
    have := (hQ.tri (a:=y) (b:=i) (c:=u) (by grind)).1
    logic
  have ui : A u i := by
    by_contra no
    have ou := hQ.peel u y (by logic)
    have oy := hQ.peel y x (by logic)
    have := (hQ.tri (a:=x) (b:=i) (c:=h) (by grind)).1
    logic
  obtain ⟨j,hj,jx,jb,jt,ji⟩ := extra4 (by omega : 4 < D h) hx ehb ht hi
  have rh := full5 dh hx ehb ht hi hj (by logic)
  have dj := twoHighSlots dh lh.ge ehb ht (by omega) (by omega) (by logic) j hj jb jt
  have nti : ¬ A t i := by
    intro ti
    have ri := full4 di hi.symm bi.symm ui.symm ti.symm (by logic)
    apply H.sep {x,y,h,b,i} t u j (by simp) (by small)
    close_cut
  obtain ⟨R,hR,sR⟩ := H.nr h
  have ij : A i j := by
    by_contra no
    have oi := hR.peel i b (by logic)
    have ob := hR.peel b x (by logic)
    have := (hR.tri (a:=x) (b:=j) (c:=t) (by grind)).1
    logic
  have ri := full4 di hi.symm bi.symm ui.symm ij (by logic)
  apply H.sep {x,y,h,b,i} t u j (by simp) (by small)
  close_cut

theorem two_crowded (H : Hyp G) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (dx : D x = 4) (dy : D y = 4) (lh : (L h).card = 3) (lg : (L g).card = 3) (hg : h ≠ g)
    (hx : A h x) (gx : A g x) (xt : A x t) (xy : A x y) :
    A h t ∧ A g t ∧ ¬ A h g ∧ A h y ∧ A g y := by
  have both (a b : V) (da : D a = 5) (db : D b = 5) (la : (L a).card = 3)
      (lb : (L b).card = 3) (ab : a ≠ b) (ax : A a x) (bx : A b x) : A b t := by
    by_contra no
    exact H.noMissedThree dx dy xy da db dt ab ax bx xt.symm no la lb
  have ht := both g h dg dh lg lh hg.symm gx hx
  have gt := both h g dh dg lh lg hg hx gx
  have nhg := three_contact H dh dg dt dx lh lg ht gt hx gx xt
  have rx := full4 dx hx.symm gx.symm xy xt (by logic)
  have hy : A h y := by
    by_contra no
    have ngy : ¬ A g y := fun gy =>
      no (shared_mate H dg dh dt dx dy lg lh (by logic) gt ht gx hx xt xy gy)
    obtain ⟨P,hP,sP⟩ := H.nr x
    have oy := hP.peel y t (by logic)
    exact nhg (hP.tri (a:=h) (b:=g) (c:=t) (by grind)).1
  exact ⟨ht,gt,nhg,hy,shared_mate H dh dg dt dx dy lh lg nhg ht gt hx gx xt xy hy⟩

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}

lemma Hyp.pathEnds (H : Hyp G)
    (dt : D t = 6) (du : D u = 6) (tu : A t u)
    (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (tx : A t x) (ty : A t y) (tz : A t z) (ux : A u x) (uy : A u y) (uz : A u z)
    (xy : A x y) (yz : A y z) (xz : x ≠ z)
    (ta : A t a) (tb : A t b) (ab : a ≠ b)
    (ne : a ≠ u ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ b ≠ u ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z)
    (xp : A x p) (zq : A z q) (np : p ≠ t ∧ p ≠ u ∧ p ≠ y ∧ p ≠ z)
    (nq : q ≠ t ∧ q ≠ u ∧ q ≠ x ∧ q ≠ y) (nub : ¬ A u b) :
    (p = a ∨ p = b ∨ q = a ∨ q = b) ∧
    (¬ A u a → (p = a ∨ p = b) ∧ (q = a ∨ q = b)) := by
  have rx := full4 dx tx.symm ux.symm xy xp (by logic)
  have ry := full4 dy ty.symm uy.symm xy.symm yz (by logic)
  have rz := full4 dz tz.symm uz.symm yz.symm zq (by logic)
  have rt := full6 dt tu tx ty tz ta tb (by logic)
  obtain ⟨P,hP,sub⟩ := H.ring t y
  have ox (e : p ≠ a) (f : p ≠ b) : ¬ P x := hP.peel x u (by logic)
  have oz (e : q ≠ a) (f : q ≠ b) : ¬ P z := hP.peel z u (by logic)
  constructor
  · by_contra! bad
    have outx := ox bad.1 bad.2.1
    have outz := oz bad.2.2.1 bad.2.2.2
    exact nub (hP.tri (a:=u) (b:=b) (c:=a) (by grind)).1
  intro nua
  constructor
  · by_contra! bad
    have outx := ox bad.1 bad.2
    have outu := hP.peel u z (by logic)
    obtain ⟨za,_,zb⟩ := hP.tri (a:=z) (b:=a) (c:=b) (by grind)
    logic
  by_contra! bad
  have outz := oz bad.1 bad.2
  have outu := hP.peel u x (by logic)
  obtain ⟨xa,_,xb⟩ := hP.tri (a:=x) (b:=a) (c:=b) (by grind)
  logic

lemma Hyp.pathShared (H : Hyp G)
    (dt : D t = 6) (du : D u = 6) (tu : A t u)
    (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (tx : A t x) (ty : A t y) (tz : A t z) (ux : A u x) (uy : A u y) (uz : A u z)
    (xy : A x y) (yz : A y z) (xz : x ≠ z)
    (tw : A t w) (ta : A t a) (uw : A u w) (ub : A u b) (dw : D w ≤ 5)
    (nw : w ≠ x ∧ w ≠ y ∧ w ≠ z)
    (na : a ≠ u ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w)
    (nb : b ≠ t ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧ b ≠ w)
    (xp : A x p) (zq : A z q) (np : p ≠ t ∧ p ≠ u ∧ p ≠ y ∧ p ≠ z)
    (nq : q ≠ t ∧ q ≠ u ∧ q ≠ x ∧ q ≠ y) : False := by
  have rx := full4 dx tx.symm ux.symm xy xp (by logic)
  have ry := full4 dy ty.symm uy.symm xy.symm yz (by logic)
  have rz := full4 dz tz.symm uz.symm yz.symm zq (by logic)
  have rt := full6 dt tu tx ty tz tw ta (by logic)
  have ru := full6 du tu.symm ux uy uz uw ub (by logic)
  have outside : ¬ ((p = a ∨ p = b ∨ p = w) ∧ (q = a ∨ q = b ∨ q = w)) := by
    intro bad
    apply H.sep {t,u,x,y,z} w a b (by simp) (by small)
    close_cut
  have ab : a ≠ b := by
    intro e
    have common : ∀ v, A t v → v ≠ u → A u v := by logic
    obtain ⟨P,hP,sP⟩ := H.ring t u
    have all (v : V) (pv : P v) : v = x ∨ v = y ∨ v = z ∨ v = a ∨ v = w := by logic
    by_cases ep : p = a ∨ p = w
    · have oz := hP.peel z y (by logic)
      have oy := hP.peel y x (by logic)
      obtain ⟨xa,_,xw⟩ := hP.tri (a:=x) (b:=a) (c:=w) (by grind)
      logic
    have ox := hP.peel x y (by logic)
    have oy := hP.peel y z (by logic)
    obtain ⟨za,_,zw⟩ := hP.tri (a:=z) (b:=a) (c:=w) (by grind)
    logic
  have nua : ¬ A u a := by logic
  have ntb : ¬ A t b := by logic
  obtain ⟨P,hP,sP⟩ := H.ring t u
  have tri : A w a ∧ A a b ∧ A w b := by
    by_cases ep : p = a ∨ p = b ∨ p = w
    · have oz := hP.peel z y (by logic)
      have oy := hP.peel y x (by logic)
      have ox := hP.peel x p (by logic)
      exact hP.tri (by grind)
    have ox := hP.peel x y (by logic)
    have oy := hP.peel y z (by logic)
    have oz := hP.peel z q (by logic)
    exact hP.tri (by grind)
  obtain ⟨wa,_,wb⟩ := tri
  have wx' (v : V) (wv : A w v) (dv : v = x ∨ v = z) :
      ∀ i, A w i → i = t ∨ i = u ∨ i = a ∨ i = b ∨ i = v := by
    have five : D w = 5 := by
      have low := H.min w
      by_contra ne
      have := full4 (show D w = 4 by omega) tw.symm uw.symm wa wb (by logic) v wv
      logic
    exact full5 five tw.symm uw.symm wa wb wv (by logic)
  have pw : p ≠ w := by
    intro e
    have row := wx' x (by logic) (.inl rfl)
    apply H.sep {t,u,x,y,w} a b z (by simp) (by small)
    close_cut
  have qw : q ≠ w := by
    intro e
    have row := wx' z (by logic) (.inr rfl)
    apply H.sep {t,u,z,y,w} a b x (by simp) (by small)
    close_cut
  have left := (H.pathEnds dt du tu dx dy dz tx ty tz ux uy uz xy yz xz tw ta
    (by logic) (by logic) xp zq np nq nua).1
  have right := (H.pathEnds du dt tu.symm dx dy dz ux uy uz tx ty tz xy yz xz uw ub
    (by logic) (by logic) xp zq (by logic) (by logic) ntb).1
  logic

theorem no_common_path (H : Hyp G) (dt : D t = 6) (du : D u = 6)
    (tu : A t u) (lh : (L t).card = 4) (th : A t h) (dh : D h = 5)
    (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (tx : A t x) (ty : A t y) (tz : A t z) (ux : A u x) (uy : A u y) (uz : A u z)
    (xy : A x y) (yz : A y z) (xz : x ≠ z) : False := by
  obtain ⟨f,hf,nf⟩ := more lh.ge {x,y,z} (by small)
  simp only [mem_insert,mem_singleton] at nf
  obtain ⟨tf,df⟩ := memLow.mp hf
  obtain ⟨p,xp,pt,pu,py⟩ := extra3 (by omega : 3 < D x) tx.symm ux.symm xy
  obtain ⟨q,zq,qt,qu,qy⟩ := extra3 (by omega : 3 < D z) tz.symm uz.symm yz.symm
  have nxz : ¬ A x z := fun e => H.noLowSix dt dx dy dz tx.symm ty.symm tz.symm xy e yz
  have pz : p ≠ z := by logic
  have qx : q ≠ x := by logic
  by_cases uh : A u h
  · obtain ⟨b,ub,bt,bx,by',bz,bh⟩ := extra5 (by omega : 5 < D u) tu.symm ux uy uz uh
    exact H.pathShared dt du tu dx dy dz tx ty tz ux uy uz xy yz xz th tf uh ub dh.le
      (by logic) (by logic) (by logic) xp zq (by logic) (by logic)
  by_cases uf : A u f
  · obtain ⟨b,ub,bt,bx,by',bz,bf⟩ := extra5 (by omega : 5 < D u) tu.symm ux uy uz uf
    exact H.pathShared dt du tu dx dy dz tx ty tz ux uy uz xy yz xz tf th uf ub
      (by omega) (by logic) (by logic) (by logic) xp zq (by logic) (by logic)
  obtain ⟨a,ua,at',ax,ay,az⟩ := extra4 (by omega : 4 < D u) tu.symm ux uy uz
  obtain ⟨b,ub,bt,bx,by',bz,ba⟩ := extra5 (by omega : 5 < D u) tu.symm ux uy uz ua
  have rt := full6 dt tu tx ty tz th tf (by logic)
  have left := (H.pathEnds dt du tu dx dy dz tx ty tz ux uy uz xy yz xz th tf
    (by logic) (by logic) xp zq (by logic) (by logic) uf).2 uh
  have right := (H.pathEnds du dt tu.symm dx dy dz ux uy uz tx ty tz xy yz xz ua ub
    (by logic) (by logic) xp zq (by logic) (by logic) (by logic)).1
  logic

theorem common_limit (H : Hyp G) (dt : D t = 6) (du : D u = 6)
    (tu : A t u) (lh : (L t).card = 4) (th : A t h) (dh : D h = 5) :
    ((L t).filter (A u)).card ≤ 3 := by
  classical
  by_contra! bad
  have eq := eq_of_subset_of_card_le (filter_subset (A u) (L t)) (by omega)
  have share (v : V) (mv : v ∈ L t) : A u v := (mem_filter.mp (eq.symm ▸ mv : v ∈ (L t).filter (A u))).2
  have sub : insert h (insert u (L t)) ⊆ N t := insert_subset
    (by simp [mem_neighborFinset,th]) (insert_subset (by simp [mem_neighborFinset,tu]) (filter_subset _ _))
  have row := eq_of_subset_of_card_le sub (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [memLow,dh,show h ≠ u by logic]),
      card_insert_of_notMem (by simp [memLow,du])]
    omega)
  have rt (v : V) (tv : A t v) : v = h ∨ v = u ∨ v ∈ L t := by
    have m : v ∈ N t := by simp [mem_neighborFinset,tv]
    rwa [←row,mem_insert,mem_insert] at m
  have tlo : t ∉ L t := by simp [memLow]
  obtain ⟨w,mw,nw⟩ := more (show 6 ≤ (N u).card by rw [card_neighborFinset_eq_degree,du])
    (insert t (L t)) (by rw [card_insert_of_notMem tlo,lh]; decide)
  rw [mem_neighborFinset] at mw
  simp only [mem_insert,not_or] at nw
  have sub' : insert w (insert t (L t)) ⊆ N u := by
    apply insert_subset (by simp [mem_neighborFinset,mw])
    apply insert_subset (by simp [mem_neighborFinset,tu.symm])
    intro v mv
    exact (G.mem_neighborFinset u v).mpr (share v mv)
  have row' := eq_of_subset_of_card_le sub' (by
    rw [card_neighborFinset_eq_degree,card_insert_of_notMem (by simp [nw.1,nw.2]),
      card_insert_of_notMem tlo,lh,du])
  have ru (v : V) (uv : A u v) : v = w ∨ v = t ∨ v ∈ L t := by
    have m : v ∈ N u := by simp [mem_neighborFinset,uv]
    rwa [←row',mem_insert,mem_insert] at m
  have wh : w ≠ h := by
    intro e
    obtain ⟨P,hP,sP⟩ := H.ring t u
    have loc (i : V) (pi : P i) : i ∈ (L t).filter P ∨ i = h := by
      rw [mem_filter]
      logic
    obtain ⟨x,px,xh,_⟩ := hP.escape h h
    apply H.sep ((L t).filter P) t u h ⟨x,(loc x px).resolve_right xh⟩
      ((card_filter_le _ _).trans (by omega))
    intro i mi v iv
    obtain ⟨mi,pi⟩ := mem_filter.mp mi
    obtain ⟨ti,di⟩ := memLow.mp mi
    obtain ⟨j,k,pj,pk,jk,ij,ik⟩ := hP.2 i pi
    have := full4 di ti.symm (share _ mi).symm ij ik (by logic) v iv
    have := loc j pj
    have := loc k pk
    logic
  have inside (x : V) (mx : x ∈ L t) (p : V) (xp : A x p) :
      p = t ∨ p = u ∨ p ∈ L t ∨ p = h ∨ p = w := by
    by_contra! no
    obtain ⟨tx,dx⟩ := memLow.mp mx
    have ux := share _ mx
    have ntp : ¬ A t p := by logic
    have nup : ¬ A u p := by logic
    obtain ⟨y,xy,yt,yu,yp⟩ := extra3 (by omega : 3 < D x) tx.symm ux.symm xp
    have rx := full4 dx tx.symm ux.symm xp xy (by logic)
    obtain ⟨P,hP,sP⟩ := H.nr x
    have op := hP.peel p y (by logic)
    obtain ⟨ty,_,uy⟩ := hP.tri (a:=y) (b:=t) (c:=u) (by grind)
    have my : y ∈ L t := by logic
    have dy := (memLow.mp my).2
    obtain ⟨z,yz,zt,zu,zx⟩ := extra3 (by omega : 3 < D y) ty uy xy.symm
    have ry := full4 dy ty uy xy.symm yz (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.ring x y
    have op' := hQ.peel p z (by logic)
    obtain ⟨tz,_,uz⟩ := hQ.tri (a:=z) (b:=t) (c:=u) (by grind)
    have mz : z ∈ L t := by logic
    exact no_common_path H dt du tu lh th dh dx dy (memLow.mp mz).2 tx ty.symm tz.symm
      ux uy.symm uz.symm xy yz zx.symm
  apply H.sepSix (insert t (insert u (L t))) h w (by simp) (by
    exact le_trans (card_insert_le _ _) (Nat.add_le_add_right
      (le_trans (card_insert_le _ _) (by omega)) 1))
  simp only [mem_insert]
  logic

lemma Hyp.triangleSix (H : Hyp G) (dc : D c = 4) (dx : D x = 4) (dp : D p = 4)
    (dt : D t = 6) (du : D u = 6) (tc : A t c) (uc : A u c)
    (cx : A c x) (cp : A c p) (xp : A x p) (tu : A t u) : False := by
  have rc := full4 dc tc.symm uc.symm cx cp (by logic)
  obtain ⟨a,xa,ac,ap⟩ := extra2 (by omega : 2 < D x) cx.symm xp
  obtain ⟨b,xb,bc,bp,ba⟩ := extra3 (by omega : 3 < D x) cx.symm xp xa
  obtain ⟨i,pi,ic,ix⟩ := extra2 (by omega : 2 < D p) cp.symm xp.symm
  obtain ⟨j,pj,jc,jx,ji⟩ := extra3 (by omega : 3 < D p) cp.symm xp.symm pi
  have rx := full4 dx cx.symm xp xa xb (by logic)
  have rp := full4 dp cp.symm xp.symm pi pj (by logic)
  have nt : ¬ (A t x ∧ A t p) := fun e =>
    H.noLowSix dt dc dx dp tc.symm e.1.symm e.2.symm cx cp xp
  have nu : ¬ (A u x ∧ A u p) := fun e =>
    H.noLowSix du dc dx dp uc.symm e.1.symm e.2.symm cx cp xp
  obtain ⟨P,hP,sP⟩ := H.nr c
  have tx : A t x ∨ A u x := by
    by_contra no
    have ox := hP.peel x p (by logic)
    obtain ⟨pt,_,pu⟩ := hP.tri (a:=p) (b:=t) (c:=u) (by grind)
    have row := full4 dp cp.symm xp.symm pt pu (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.nr x
    have oc := hQ.peel c p (by logic)
    have := (hQ.tri (a:=p) (b:=a) (c:=b) (by grind)).1
    logic
  have tp : A t p ∨ A u p := by
    by_contra no
    have op := hP.peel p x (by logic)
    obtain ⟨xt,_,xu⟩ := hP.tri (a:=x) (b:=t) (c:=u) (by grind)
    have row := full4 dx cx.symm xp xt xu (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.nr p
    have oc := hQ.peel c x (by logic)
    have := (hQ.tri (a:=x) (b:=i) (c:=j) (by grind)).1
    logic
  obtain ⟨Q,hQ,sQ⟩ := H.nr x
  by_cases out : Q p
  · obtain ⟨r,s,pr,ps,rs,erp,esp⟩ := hQ.2 p out
    apply H.sep {x,c,p} t u (if r = c then s else r) (by simp) (by small)
    split_ifs <;> close_cut
  obtain ⟨ca,_,cb⟩ := hQ.tri (a:=c) (b:=a) (c:=b) (by grind)
  logic

theorem common_middle_limit (H : Hyp G) (dt : D t = 6) (du : D u = 6)
    (tu : A t u) (lh : (L t).card = 4) (th : A t h) (dh : D h = 5) :
    ((L t).filter fun i => A u i ∧ 2 ≤ (L i).card).card ≤ 1 := by
  by_contra! bad
  let C := (L t).filter (A u)
  have cap : C.card ≤ 3 := common_limit H dt du tu lh th dh
  have endLow (c : V) (mc : c ∈ C) (m : 2 ≤ (L c).card) :
      ∃ x p, x ∈ C ∧ A c x ∧ A c p ∧ D p = 4 ∧ x ≠ p ∧ ¬ (A t p ∧ A u p) := by
    obtain ⟨mc,uc⟩ := mem_filter.mp mc
    obtain ⟨tc,dc⟩ := memLow.mp mc
    obtain ⟨x,p,cx,cp,dx,dp,xp⟩ := getTwo m
    have rc := full4 dc tc.symm uc.symm cx cp (by logic)
    have nxp : ¬ A x p := fun e => H.triangleSix dc dx dp dt du tc uc cx cp e tu
    obtain ⟨P,hP,sP⟩ := H.nr c
    obtain ⟨v,pv,vt,vu⟩ := hP.escape t u
    obtain ⟨a,b,pa,pb,ab,va,vb⟩ := hP.2 v pv
    have alt : (A t x ∧ A u x) ∨ (A t p ∧ A u p) := by logic
    rcases alt with ⟨tx,ux⟩|⟨tp,up⟩
    · refine ⟨x,p,mem_filter.mpr ⟨memLow.mpr ⟨tx,dx⟩,ux⟩,cx,cp,dp,xp,?_⟩
      exact fun e => no_common_path H dt du tu lh th dh dx dc dp tx tc e.1 ux uc e.2 cx.symm cp xp
    exact ⟨p,x,mem_filter.mpr ⟨memLow.mpr ⟨tp,dp⟩,up⟩,cp,cx,dx,xp.symm,
      fun e => no_common_path H dt du tu lh th dh dx dc dp e.1 tc tp e.2 uc up cx.symm cp xp⟩
  obtain ⟨c,mc,d,md,cd⟩ := one_lt_card.mp bad
  obtain ⟨mc,uc,m⟩ := mem_filter.mp mc
  obtain ⟨md,ud,n⟩ := mem_filter.mp md
  have cc : c ∈ C := mem_filter.mpr ⟨mc,uc⟩
  have dd : d ∈ C := mem_filter.mpr ⟨md,ud⟩
  obtain ⟨tc,dc⟩ := memLow.mp mc
  obtain ⟨td,dd'⟩ := memLow.mp md
  obtain ⟨x,p,mx,cx,cp,dp,xp,np⟩ := endLow c cc m
  obtain ⟨y,q,my,dy',dq,dq',yq,nq⟩ := endLow d dd n
  obtain ⟨mx',ux⟩ := mem_filter.mp mx
  obtain ⟨my',uy⟩ := mem_filter.mp my
  obtain ⟨tx,dx⟩ := memLow.mp mx'
  obtain ⟨ty,dy⟩ := memLow.mp my'
  have xd : x = d := by
    by_contra ne
    have cy : c ≠ y := fun e => no_common_path H dt du tu lh th dh dx dc dd'
      tx tc td ux uc ud cx.symm (by logic) ne
    have xy : x ≠ y := fun e => no_common_path H dt du tu lh th dh dc dx dd'
      tc tx td uc ux ud cx (by logic) cd
    have sub : ({c,d,x,y} : Finset V) ⊆ C := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      grind
    have := card_le_card sub
    simp [cd,cx.ne,cy,Ne.symm ne,dy'.ne,xy] at this
    omega
  subst x
  have cy : c = y := by
    by_contra no
    exact no_common_path H dt du tu lh th dh dc dd' dy tc td ty uc ud uy cx dy' no
  subst y
  exact common_middle_edge H dt du dc dd' dp dq' tu tc td uc ud cx cp xp dq yq np nq

theorem no_common_exit (H : Hyp G) (dt : D t = 6) (du : D u = 6)
    (tu : A t u) (lh : (L t).card = 4) (th : A t h) (dh : D h = 5)
    (dx : D x = 4) (tx : A t x) (ux : A u x) (xy : A x y) (dy : D y = 4)
    (S : Finset V) (oct : Octa G S) (out : x ∉ S) (bs : b ∈ S) (bx : A b x) :
    False := by
  have cap := common_limit H dt du tu lh th dh
  have iso := (H.exitLow oct out dx bs bx).2.2
  have nbt := iso t tx.symm
  have nbu := iso u ux.symm
  have nby := iso y xy
  have db : D b = 5 := by
    have pos := card_pos.mpr (show (N b \ S).Nonempty from ⟨x,by simp [mem_neighborFinset,bx,out]⟩)
    have aux := card_sdiff_add_card_inter (N b) S
    rw [card_neighborFinset_eq_degree,(oct.2.2 _ bs).1] at aux
    have := (oct.2.2 _ bs).2
    omega
  have rx := full4 dx bx.symm tx.symm ux.symm xy (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have ob := hP.peel b t (by logic)
  obtain ⟨ty,_,uy⟩ := hP.tri (a:=y) (b:=t) (c:=u) (by grind)
  obtain ⟨a,ya,ax,at',au⟩ := extra3 (by omega : 3 < D y) xy.symm ty uy
  have rya := full4 dy xy.symm ty uy ya (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring x y
  have ob' := hQ.peel b a (by logic)
  obtain ⟨ta,_,ua⟩ := hQ.tri (a:=a) (b:=t) (c:=u) (by grind)
  have da : D a ≠ 4 := fun e => no_common_path H dt du tu lh th dh dx dy e
    tx ty.symm ta.symm ux uy.symm ua.symm xy ya ax.symm
  have ah : a = h := by
    by_contra ne
    have := threeHighSix dt tu th ta.symm (by omega) (by omega) da (by logic) (by logic) (by logic)
    omega
  subst a
  obtain ⟨c,tc,nc⟩ := more lh.ge {x,y} (by small)
  obtain ⟨d,td,nd⟩ := more lh.ge {x,y,c} (by small)
  simp only [mem_insert,mem_singleton] at nc nd
  obtain ⟨tc,dc⟩ := memLow.mp tc
  obtain ⟨td,dd⟩ := memLow.mp td
  have row := full6 dt tu th tx ty.symm tc td (by logic)
  obtain ⟨R,hR,sR⟩ := H.ring t y
  have ox := hR.peel x u (by logic)
  obtain ⟨T,hT,sT⟩ := H.ring u y
  have ox' := hT.peel x t (by logic)
  have either : A u c ∨ A u d := by
    by_contra no
    have ou := hR.peel u h (by logic)
    obtain ⟨hc,_,hd⟩ := hR.tri (a:=h) (b:=c) (c:=d) (by grind)
    have rh := full5 dh th.symm ua ya.symm hc hd (by logic)
    obtain ⟨i,ui,it,ih,ix,iy⟩ := extra4 (by omega : 4 < D u) tu.symm ua.symm ux uy.symm
    obtain ⟨j,uj,jt,jh,jx,jy,ji⟩ := extra5 (by omega : 5 < D u) tu.symm ua.symm ux uy.symm ui
    have ru := full6 du tu.symm ua.symm ux uy.symm ui uj (by logic)
    have ot := hT.peel t h (by logic)
    have := (hT.tri (a:=h) (b:=i) (c:=j) (by grind)).1
    logic
  obtain ⟨f,g,tf,tg,df,dg,uf,ne⟩ : ∃ f g, A t f ∧ A t g ∧ D f = 4 ∧ D g = 4 ∧ A u f ∧
      f ≠ x ∧ f ≠ y ∧ g ≠ x ∧ g ≠ y ∧ f ≠ g := by
    rcases either with uc|ud
    · exact ⟨c,d,tc,td,dc,dd,uc,by logic⟩
    exact ⟨d,c,td,tc,dd,dc,ud,by logic⟩
  have nug : ¬ A u g := by
    intro ug
    have sub : ({x,y,f,g} : Finset V) ⊆ (L t).filter (A u) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_filter,memLow]
      logic
    have := card_le_card sub
    obtain ⟨fx,fy,gx,gy,fg⟩ := ne
    simp [xy.ne,fx.symm,fy.symm,gx.symm,gy.symm,fg] at this
    omega
  obtain ⟨j,uj,jt,jh,jx,jy,jf⟩ := extra5 (by omega : 5 < D u) tu.symm ua.symm ux uy.symm uf
  have rt := full6 dt tu th tx ty.symm tf tg (by logic)
  have ru := full6 du tu.symm ua.symm ux uy.symm uf uj (by logic)
  have ntj : ¬ A t j := by logic
  by_cases hf : A h f
  · obtain ⟨r,hr,rh1,rh2,rh3,rh4⟩ := extra4 (by omega : 4 < D h) th.symm ua ya.symm hf
    have rh := full5 dh th.symm ua ya.symm hf hr (by logic)
    obtain ⟨s,fs,st,su,sh⟩ := extra3 (by omega : 3 < D f) tf.symm uf.symm hf.symm
    have rf := full4 df tf.symm uf.symm hf.symm fs (by logic)
    obtain ⟨W,hW,sW⟩ := H.ring t u
    have ox'' := hW.peel x y (by logic)
    have oy := hW.peel y h (by logic)
    have alt : r = g ∨ r = j := by
      by_contra no
      have oh := hW.peel h f (by logic)
      obtain ⟨fg,_,fj⟩ := hW.tri (a:=f) (b:=g) (c:=j) (by grind)
      logic
    have alt' : s = g ∨ s = j := by
      by_contra no
      have of' := hW.peel f h (by logic)
      obtain ⟨hg,_,hj⟩ := hW.tri (a:=h) (b:=g) (c:=j) (by grind)
      logic
    apply H.sep {t,u,y,f,h} x g j (by simp) (by small)
    close_cut
  have hg : A h g := by
    by_contra no
    have oh := hR.peel h u (by logic)
    exact nug (hR.tri (a:=u) (b:=g) (c:=f) (by grind)).1
  have fg : A f g := by
    by_contra no
    have of' := hR.peel f u (by logic)
    exact nug (hR.tri (a:=u) (b:=g) (c:=h) (by grind)).1
  have hj : A h j := by
    by_contra no
    have oh := hT.peel h t (by logic)
    exact ntj (hT.tri (a:=t) (b:=j) (c:=f) (by grind)).1
  have fj : A f j := by
    by_contra no
    have of' := hT.peel f t (by logic)
    exact ntj (hT.tri (a:=t) (b:=j) (c:=h) (by grind)).1
  have rh := full5 dh th.symm ua ya.symm hg hj (by logic)
  have rf := full4 df tf.symm uf.symm fg fj (by logic)
  apply H.sep {t,u,y,f,h} x g j (by simp) (by small)
  close_cut

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}

lemma Hyp.squareCross (H : Hyp G) (dx : D x = 4) (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d) (nad : ¬ A a d) (zx : z ≠ x) (vx : v ≠ x) (da : D a = 5) (db : D b = 5)
    (dc : D c = 5) (dd : D d = 5) (dz : D z = 4) (dv : D v = 4)
    (ab : A a b) (ac : A a c) (bd : A b d) (cd : A c d) (ad : a ≠ d)
    (bc : b ≠ c) (nbc : ¬ A b c) (ka : 3 ≤ (L a).card)
    (az : A a z) (av : A a v) (zv : A z v) (bz : A b z) (cv : A c v) : False := by
  obtain ⟨g,zg,vg,ga⟩ := H.common da dz dv az av zv
  have nbv : ¬ A b v := fun e => H.noAdj da db dz dv az av bz e zv ab
  have ncz : ¬ A c z := fun e => H.noAdj da dc dz dv az av e cv zv ac
  have dg : D g ≠ 4 := by
    intro e
    by_cases ag : A a g
    · exact H.path da dv dz e av az ag zv.symm zg (by logic)
    exact H.shared da dz dv e az av zv zg vg ag
  have nag : ¬ A a g := fun e => dg ((H.slots da ka db dc ab ac bc).1 g e (by logic) (by logic))
  have bg := (H.wings dz az zg.symm zv ga.symm av.ne vg.ne.symm nag
    (by logic) bz.symm (by logic) (by logic) (by logic)).2
  have rz := full4 dz az.symm bz.symm zg zv (by logic)
  have cg := (H.wings dv av vg.symm zv.symm ga.symm az.ne zg.ne.symm nag
    (by logic) cv.symm (by logic) (by logic) (by logic)).2
  have gd : g = d := by
    by_contra ne
    have rx := full4 dx xa xb xc xd (by logic)
    have ra := full5 da xa.symm ab ac az av (by logic)
    have rb := full5 db xb.symm ab.symm bd bz bg.symm (by logic)
    have rc := full5 dc xc.symm ac.symm cd cv cg.symm (by logic)
    have rv := full4 dv av.symm cv.symm vg zv.symm (by logic)
    apply H.sepSix {x,a,b,c,z,v} d g (by simp) (by
      repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
      simp)
    close_cut
  subst g
  exact nbc (H.oct da dd ad dz dv az av zg.symm vg.symm zv bz.symm
    (by logic) (by logic) (by logic) cv.symm (by logic) (by logic) (by logic) db dc)

lemma Hyp.getSquarePair (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ab : A a b) (ac : A a c) (bd : A b d) (cd : A c d) (ad : a ≠ d)
    (bc : b ≠ c) (nbc : ¬ A b c) (ka : 3 ≤ (L a).card)
    (nad : ¬ A a d) :
    ∃ z, D z = 4 ∧ z ≠ x ∧ A a z ∧ A b z ∧ A c z := by
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  have dd := five d xd
  obtain ⟨u,au,ux,ub,uc⟩ := extra3 (by omega : 3 < D a) xa.symm ab ac
  obtain ⟨w,aw,wx,wb,wc,wu⟩ := extra4 (by omega : 4 < D a) xa.symm ab ac au
  have la := (H.slots da ka db dc ab ac bc).1
  have du := la _ au ub uc
  have dw := la _ aw wb wc
  have ra := full5 da xa.symm ab ac au aw (by logic)
  have nxu : ¬ A x u := fun e => (show D u ≠ 5 by omega) (five _ e)
  have nxw : ¬ A x w := fun e => (show D w ≠ 5 by omega) (five _ e)
  obtain ⟨P,hP,sub⟩ := H.nr a
  have atLeast : P u ∨ P w := by
    by_contra! no
    exact nbc (hP.tri (a:=b) (b:=c) (c:=x) (by grind)).1
  by_contra! bad
  have uh := bad u du ux au
  have wh := bad w dw wx aw
  have edges : A u w ∧ ((A b u ∧ A c w) ∨ (A b w ∧ A c u)) := by
    have aux : A u w ∧ P u ∧ P w := by
      rcases atLeast with pu|pw
      · obtain ⟨i,j,pi,pj,ij,ui,uj⟩ := hP.2 u pu
        logic
      obtain ⟨i,j,pi,pj,ij,wi,wj⟩ := hP.2 w pw
      logic
    obtain ⟨i,j,pi,pj,ij,ui,uj⟩ := hP.2 u aux.2.1
    obtain ⟨l,m,pl,pm,lm,wl,wm⟩ := hP.2 w aux.2.2
    have nu : A b u → ¬ A b w := fun e f => H.noAdj da db du dw au aw e f aux.1 ab
    have nw : A c u → ¬ A c w := fun e f => H.noAdj da dc du dw au aw e f aux.1 ac
    logic
  rcases edges.2 with ⟨bu,cw⟩|⟨bw,cu⟩
  · exact H.squareCross dx xa xb xc xd nad ux wx da db dc dd du dw ab ac bd cd ad bc nbc ka au aw edges.1 bu cw
  exact H.squareCross dx xa xb xc xd nad wx ux da db dc dd dw du ab ac bd cd ad bc nbc ka aw au edges.1.symm bw cu

theorem square_corner (H : Hyp G) (dx : D x = 4) (five : ∀ u, A x u → D u = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ab : A a b) (ac : A a c) (bd : A b d) (cd : A c d) (ad : a ≠ d)
    (bc : b ≠ c) (nbc : ¬ A b c) (nad : ¬ A a d) (ka : 3 ≤ (L a).card) :
    ∃ S, Octa G S ∧ x ∈ S := by
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  have dd := five d xd
  obtain ⟨z,dz,zx,az,bz,cz⟩ := H.getSquarePair dx five xa xb xc xd ab ac bd cd ad bc nbc ka nad
  obtain ⟨v,zv,va,vb,vc⟩ := extra3 (by omega : 3 < D z) az.symm bz.symm cz.symm
  have rz := full4 dz az.symm bz.symm cz.symm zv (by logic)
  have dv : D v ≠ 4 := by
    intro e
    have pure : Pure G z := ⟨v,zv,e,by logic⟩
    have av := H.force da dz az pure ka zv e
    obtain ⟨r,zr,vr,ra⟩ := H.common da dz e az av zv
    have nbv : ¬ A b v := fun bv => H.noAdj da db dz e az av bz bv zv ab
    have ncv : ¬ A c v := fun cv => H.noAdj da dc dz e az av cz cv zv ac
    logic
  have nav : ¬ A a v := fun av => dv ((H.slots da ka db dc ab ac bc).1 v av vb vc)
  obtain ⟨P,hP,sub⟩ := H.nr z
  have bv : A b v := by
    by_contra no
    have ob := hP.peel b a (by logic)
    exact nav (hP.tri (a:=a) (b:=v) (c:=c) (by grind)).1
  have cv : A c v := by
    by_contra no
    have oc := hP.peel c a (by logic)
    exact nav (hP.tri (a:=a) (b:=v) (c:=b) (by grind)).1
  have e : v = d := by
    by_contra ne
    obtain ⟨j,aj,jx,jb,jc,jz⟩ := extra4 (by omega : 4 < D a) xa.symm ab ac az
    have rx := full4 dx xa xb xc xd (by logic)
    have ra := full5 da xa.symm ab ac az aj (by logic)
    have rb := full5 db xb.symm ab.symm bd bz bv (by logic)
    have rc := full5 dc xc.symm ac.symm cd cz cv (by logic)
    apply H.sep {x,a,b,c,z} d v j (by simp) (by small)
    close_cut
  subst v
  exact ⟨_,H.square dx dz zx.symm da db dd dc xa xb xd xc az.symm bz.symm zv cz.symm
    ab bd cd.symm ac ad bc nad nbc,by simp⟩
lemma Hyp.spareDuplicate (H : Hyp G)
    (dx : D x = 4) (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (da : D a = 5) (db : D b = 5) (dc : D c = 5)
    (dp : D p = 4) (dr : D r = 4) (du : 5 ≤ D u) (dv : 5 ≤ D v) (dw : 5 ≤ D w)
    (xy : A x y) (xa : A x a) (xb : A x b) (xc : A x c)
    (ab : A a b) (ac : A a c) (bc : A b c)
    (ap : A a p) (bp : A b p) (cr : A c r)
    (au : A a u) (bv : A b v) (cw : A c w)
    (px : p ≠ x) (rx' : r ≠ x) (pr : p ≠ r)
    (ub : u ≠ b) (uc : u ≠ c) (va : v ≠ a) (vc : v ≠ c) (wa : w ≠ a) (wb : w ≠ b)
    (nya : ¬ A y a) (nyb : ¬ A y b) (nyc : ¬ A y c) : False := by
  have ra := full5 da xa.symm ab ac ap au (by logic)
  have rb := full5 db xb.symm ab.symm bc bp bv (by logic)
  have rc := full5 dc xc.symm ac.symm bc.symm cr cw (by logic)
  have rx := full4 dx xy xa xb xc (by logic)
  obtain ⟨P,hP,sP⟩ := H.ring a b
  have ox := hP.peel x c (by logic)
  have oc := hP.peel c w (by logic)
  obtain ⟨pu,uv,pv⟩ := hP.tri (a:=p) (b:=u) (c:=v) (by grind)
  have rp := full4 dp ap.symm bp.symm pu pv (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring x a
  have oy := hQ.peel y u (by logic)
  have wu : w = u := by
    by_contra ne
    have oc' := hQ.peel c b (by logic)
    have := (hQ.tri (a:=b) (b:=u) (c:=p) (by grind)).1
    logic
  obtain ⟨R,hR,sR⟩ := H.ring x b
  have oy' := hR.peel y v (by logic)
  have oc'' := hR.peel c a (by logic)
  have := (hR.tri (a:=a) (b:=v) (c:=p) (by grind)).1
  logic

lemma Hyp.spareNoAll (H : Hyp G) (dx : D x = 4) (dy : D y = 5)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5)
    (dp : D p = 4) (dq : D q = 4) (dr : D r = 4)
    (xy : A x y) (xa : A x a) (xb : A x b) (xc : A x c)
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c)
    (ab : A a b) (ac : A a c) (bc : A b c) (ap : A a p) (bq : A b q) (cr : A c r)
    (px : p ≠ x) (qx : q ≠ x) (rx' : r ≠ x) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (nya : ¬ A y a) (nyb : ¬ A y b) (nyc : ¬ A y c)
    (ka : (L a).card = 2) (kb : (L b).card = 2) (kc : (L c).card = 2)
    (yp : A y p) (yq : A y q) (yr : A y r) : False := by
  obtain ⟨v,yv,vx,vp,vq,vr⟩ := extra4 (by omega : 4 < D y) xy.symm yp yq yr
  have row := full5 dy xy.symm yp yq yr yv (by logic)
  have rx := full4 dx xy xa xb xc (by logic)
  have need (i h j k : V) (di : D i = 4) (dh : D h = 5) (xh : A x h) (hi : A h i)
      (yi : A y i) (ix : i ≠ x) (hj : A h j) (hk : A h k) (jk : j ≠ k)
      (dj : D j = 5) (dk : D k = 5) (nyh : ¬ A y h) (yh : y ≠ h) (nxi : ¬ A x i)
      (nij : ¬ A i j) (nik : ¬ A i k) (no : ∀ z, A y z → A i z → z = v) : False := by
    obtain ⟨w,hw,wx,wi,wj,wk⟩ := extra4 (by omega : 4 < D h) xh.symm hi hj hk
    have rh := full5 dh xh.symm hi hj hk hw (by logic)
    obtain ⟨l,il,lh,ly⟩ := extra2 (by omega : 2 < D i) hi.symm yi.symm
    obtain ⟨m,im,mh,my,ml⟩ := extra3 (by omega : 3 < D i) hi.symm yi.symm il
    have ri := full4 di hi.symm yi.symm il im (by logic)
    obtain ⟨P,hP,sP⟩ := H.nr i
    have oy := hP.peel y v (by logic)
    have := hP.tri (a:=h) (b:=l) (c:=m) (by grind)
    logic
  have npb : ¬ A p b := fun e => noMoreLow kb xb.symm bq dx dq qx.symm e.symm px pq dp
  have npc : ¬ A p c := fun e => noMoreLow kc xc.symm cr dx dr rx'.symm e.symm px pr dp
  have nqa : ¬ A q a := fun e => noMoreLow ka xa.symm ap dx dp px.symm e.symm qx pq.symm dq
  have nqc : ¬ A q c := fun e => noMoreLow kc xc.symm cr dx dr rx'.symm e.symm qx qr dq
  have nra : ¬ A r a := fun e => noMoreLow ka xa.symm ap dx dp px.symm e.symm rx' pr.symm dr
  have nrb : ¬ A r b := fun e => noMoreLow kb xb.symm bq dx dq qx.symm e.symm rx' qr.symm dr
  have pe : A p q ∨ A p r := by
    by_contra no
    exact need p a b c dp da xa ap yp px ab ac bc.ne db dc nya ya (by clear need; logic) npb npc (by clear need; logic)
  rcases pe with epq|epr
  · have npr : ¬ A p r := fun e => H.path dy dq dp dr yq yp yr epq.symm e qr
    have nqr : ¬ A q r := fun e => H.path dy dp dq dr yp yq yr epq e pr
    exact need r c a b dr dc xc cr yr rx' ac.symm bc.symm ab.ne da db nyc yc (by clear need; logic) nra nrb (by clear need; logic)
  have npq : ¬ A p q := fun e => H.path dy dr dp dq yr yp yq epr.symm e qr.symm
  have nqr : ¬ A q r := fun e => H.path dy dp dr dq yp yr yq epr e.symm pq
  exact need q b a c dq db xb bq yq qx ab.symm bc ac.ne da dc nyb yb (by clear need; logic) nqa nqc (by clear need; logic)

lemma Hyp.spareAway (H : Hyp G) (dx : D x = 4)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dy : D y = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xy : A x y)
    (ab : A a b) (ac : A a c) (bc : A b c) (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c)
    (ka : (L a).card = 2) (kb : (L b).card = 2) (kc : (L c).card = 2)
    (nya : ¬ A y a) (nyb : ¬ A y b) (nyc : ¬ A y c) : False := by
  have rx := full4 dx xy xa xb xc (by logic)
  obtain ⟨p,u,ap,dp,px,au,du,ub,uc,ra⟩ := H.spareLow da ka xa.symm dx ab ac db.ge dc.ge bc.ne
  obtain ⟨q,v,bq,dq,qx,bv,dv,va,vc,rb⟩ := H.spareLow db kb xb.symm dx ab.symm bc da.ge dc.ge ac.ne
  obtain ⟨r,w,cr,dr,rx',cw,dw,wa,wb,rc⟩ := H.spareLow dc kc xc.symm dx ac.symm bc.symm da.ge db.ge ab.ne
  by_cases pq : p = q
  · subst q
    by_cases pr : p = r
    · subst r
      obtain ⟨s,ps,sa,sb,sc⟩ := extra3 (by omega : 3 < D p) ap.symm bq.symm cr.symm
      have rp := full4 dp ap.symm bq.symm cr.symm ps (by logic)
      obtain ⟨Q,hQ,sQ⟩ := H.ring a b
      have ox := hQ.peel x c (by logic)
      have ww : w = u ∨ w = v := by
        by_contra no
        have oc := hQ.peel c p (by logic)
        obtain ⟨pu,uv,pv⟩ := hQ.tri (a:=p) (b:=u) (c:=v) (by grind)
        logic
      obtain ⟨R,hR,sR⟩ := H.ring b c
      have ox' := hR.peel x a (by logic)
      have uu : u = v ∨ u = w := by
        by_contra no
        have oa := hR.peel a p (by logic)
        obtain ⟨pv,vw,pw⟩ := hR.tri (a:=p) (b:=v) (c:=w) (by grind)
        logic
      obtain ⟨T,hT,sT⟩ := H.ring a c
      have ox'' := hT.peel x b (by logic)
      have vv : v = u ∨ v = w := by
        by_contra no
        have ob := hT.peel b p (by logic)
        obtain ⟨pu,uw,pw⟩ := hT.tri (a:=p) (b:=u) (c:=w) (by grind)
        logic
      apply H.sep {x,a,b,c,p} y u s (by simp) (by small)
      close_cut
    exact H.spareDuplicate dx ya yb yc da db dc dp dr du dv dw xy xa xb xc ab ac bc ap bq cr au bv cw
      px rx' pr ub uc va vc wa wb nya nyb nyc
  by_cases pr : p = r
  · subst r
    exact H.spareDuplicate dx ya yc yb da dc db dp dq du dw dv xy xa xc xb ac ab bc.symm ap cr bq au cw bv
      px qx pq uc ub wa wb va vc nya nyc nyb
  by_cases qr : q = r
  · subst r
    exact H.spareDuplicate dx yb yc ya db dc da dq dp dv dw du xy xb xc xa bc ab.symm ac.symm bq cr ap bv cw au
      qx px (Ne.symm pq) vc va wb wa ub uc nyb nyc nya
  have eq : v = u ∧ w = u := by
    by_cases yp : A y p
    · by_cases yq : A y q
      · have yr : ¬ A y r := H.spareNoAll dx dy da db dc dp dq dr xy xa xb xc ya yb yc ab ac bc ap bq cr px qx rx' pq pr qr nya nyb nyc ka kb kc yp yq
        obtain ⟨Q,hQ,sQ⟩ := H.ring x c
        have oy' := hQ.peel y w (by logic)
        have or' := hQ.peel r w (by logic)
        obtain ⟨aw,_,bw⟩ := hQ.tri (a:=w) (b:=a) (c:=b) (by grind)
        logic
      obtain ⟨Q,hQ,sQ⟩ := H.ring x b
      have oy' := hQ.peel y v (by logic)
      have oq := hQ.peel q v (by logic)
      obtain ⟨av,_,cv⟩ := hQ.tri (a:=v) (b:=a) (c:=c) (by grind)
      logic
    obtain ⟨Q,hQ,sQ⟩ := H.ring x a
    have oy' := hQ.peel y u (by logic)
    have op := hQ.peel p u (by logic)
    obtain ⟨bu,_,cu⟩ := hQ.tri (a:=u) (b:=b) (c:=c) (by grind)
    logic
  obtain ⟨ev,ew⟩ := eq
  subst v w
  obtain ⟨Q,hQ,sQ⟩ := H.ring a b
  have ox := hQ.peel x c (by logic)
  have oc := hQ.peel c u (by logic)
  obtain ⟨epq,qu,pu⟩ := hQ.tri (a:=p) (b:=q) (c:=u) (by grind)
  obtain ⟨R,hR,sR⟩ := H.ring a c
  have ox' := hR.peel x b (by logic)
  have ob := hR.peel b u (by logic)
  obtain ⟨epr,ru,_⟩ := hR.tri (a:=p) (b:=r) (c:=u) (by grind)
  obtain ⟨T,hT,sT⟩ := H.ring b c
  have ox'' := hT.peel x a (by logic)
  have oa := hT.peel a u (by logic)
  have eqr := (hT.tri (a:=q) (b:=r) (c:=u) (by grind)).1
  have rp := full4 dp ap.symm epq epr pu (by logic)
  have rq := full4 dq bq.symm epq.symm eqr qu (by logic)
  have rr := full4 dr cr.symm epr.symm eqr.symm ru (by logic)
  apply H.sepSix {a,b,c,p,q,r} x u (by simp) (by
    repeat' (refine le_trans (card_insert_le _ _) (Nat.add_le_add_right ?_ 1))
    simp)
  close_cut
lemma Hyp.spareSome (H : Hyp G) (dx : D x = 4)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dz : D z = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xz : A x z)
    (ab : A a b) (ac : A a c) (bc : A b c) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
    (ka : (L a).card = 2) (kb : (L b).card = 2) (kc : (L c).card = 2)
    (eza : A z a) (nzc : ¬ A z c) :
    A z b ∧ ∃ p, D p = 4 ∧ p ≠ x ∧ A a p ∧ A c p ∧ ¬ A b p := by
  have rx := full4 dx xa xb xc xz (by logic)
  obtain ⟨p,u,ap,dp,px,au,du,ub,uc,ra⟩ := H.spareLow da ka xa.symm dx ab ac db.ge dc.ge bc.ne
  obtain ⟨q,v,bq,dq,qx,bv,dv,va,vc,rb⟩ := H.spareLow db kb xb.symm dx ab.symm bc da.ge dc.ge ac.ne
  obtain ⟨r,w,cr,dr,rx',cw,dw,wa,wb,rc⟩ := H.spareLow dc kc xc.symm dx ac.symm bc.symm da.ge db.ge ab.ne
  have uz : u = z := by logic
  subst u
  obtain ⟨P,hP,sP⟩ := H.ring x a
  have ezb : A z b := by
    by_contra no
    have oz := hP.peel z p (by logic)
    obtain ⟨pb,_,pc⟩ := hP.tri (a:=p) (b:=b) (c:=c) (by grind)
    obtain ⟨s,ps,sa,sb,sc⟩ := extra3 (by omega : 3 < D p) ap.symm pb pc
    have rp := full4 dp ap.symm pb pc ps (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.ring b c
    have ox := hQ.peel x a (by logic)
    have oa := hQ.peel a p (by logic)
    have op := hQ.peel p s (by logic)
    obtain ⟨i,pi,iv,iw⟩ := hQ.escape v w
    logic
  have vz : v = z := by logic
  subst v
  have nbp : ¬ A b p := by
    intro bp
    by_cases cp : A c p
    · obtain ⟨s,ps,sa,sb,sc⟩ := extra3 (by omega : 3 < D p) ap.symm bp.symm cp.symm
      have rp := full4 dp ap.symm bp.symm cp.symm ps (by logic)
      apply H.sep {x,a,b,c,p} z w s (by simp) (by small)
      close_cut
    obtain ⟨Q,hQ,sQ⟩ := H.ring a b
    have oc := hQ.peel c x (by logic)
    have := (hQ.tri (a:=x) (b:=p) (c:=z) (by grind)).1
    logic
  have cp : A c p := by
    by_contra no
    have op := hP.peel p z (by logic)
    exact nzc (hP.tri (a:=z) (b:=c) (c:=b) (by grind)).1
  exact ⟨ezb,p,dp,px,ap,cp,nbp⟩

lemma Hyp.sparePartial (H : Hyp G) (dx : D x = 4)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dz : D z = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xz : A x z)
    (ab : A a b) (ac : A a c) (bc : A b c) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
    (ka : (L a).card = 2) (kb : (L b).card = 2) (kc : (L c).card = 2)
    (eza : A z a) (nzc : ¬ A z c) : False := by
  obtain ⟨ezb,p,dp,px,_,cp,nbp⟩ :=
    H.spareSome dx da db dc dz xa xb xc xz ab ac bc za zb zc ka kb kc eza nzc
  obtain ⟨_,q,dq,qx,bq,cq,_⟩ :=
    H.spareSome dx db da dc dz xb xa xc xz ab.symm bc ac zb za zc kb ka kc ezb nzc
  exact noMoreLow kc xc.symm cp dx dp px.symm cq qx (by logic) dq

theorem triangle_spare (H : Hyp G) (dx : D x = 4)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dz : D z = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (xz : A x z)
    (ab : A a b) (ac : A a c) (bc : A b c) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
    (ka : (L a).card = 2) (kb : (L b).card = 2) (kc : (L c).card = 2) :
    A z a ∧ A z b ∧ A z c := by
  have f := H.sparePartial dx da db dc dz xa xb xc xz ab ac bc za zb zc ka kb kc
  have g := H.sparePartial dx db dc da dz xb xc xa xz bc ab.symm ac.symm zb zc za kb kc ka
  have h := H.sparePartial dx dc da db dz xc xa xb xz ac.symm bc.symm ab zc za zb kc ka kb
  have := H.spareAway dx da db dc dz xa xb xc xz ab ac bc za zb zc ka kb kc
  grind

lemma Hyp.cornerTouched (H : Hyp G) (dx : D x = 4)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dz : 5 ≤ D z)
    (xa : A x a) (xb : A x b) (xc : A x c) (xz : A x z)
    (ab : A a b) (ac : A a c) (bc : A b c) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
    (ka : 3 ≤ (L a).card) (kb : (L b).card = 2) (kc : (L c).card = 2) (ezb : A z b) : False := by
  have rx := full4 dx xa xb xc xz (by logic)
  obtain ⟨la,_⟩ := H.slots da ka db dc ab ac bc.ne
  have naz : ¬ A a z := fun e => (show D z ≠ 4 by omega) (la z e zb zc)
  obtain ⟨p,u,bp,dp,px,bu,du,ua,uc,rb⟩ := H.spareLow db kb xb.symm dx ab.symm bc da.ge dc.ge ac.ne
  obtain ⟨q,v,cq,dq,qx,cv,dv,va,vb,rc⟩ := H.spareLow dc kc xc.symm dx ac.symm bc.symm da.ge db.ge ab.ne
  have uz : u = z := by logic
  subst u
  obtain ⟨P,hP,sP⟩ := H.ring x b
  by_cases ezc : A z c
  · have vz : v = z := by logic
    subst v
    by_cases pq : p = q
    · subst q
      have ap : A a p := by
        by_contra no
        obtain ⟨Q,hQ,sQ⟩ := H.ring b c
        have oa := hQ.peel a x (by logic)
        have := (hQ.tri (a:=x) (b:=p) (c:=z) (by grind)).1
        logic
      obtain ⟨j,aj,jx,jb,jc,jp⟩ := extra4 (by omega : 4 < D a) xa.symm ab ac ap
      have ra := full5 da xa.symm ab ac ap aj (by logic)
      apply H.sep {x,a,b,c} z p j (by simp) (by small)
      close_cut
    have ap : A a p := by
      by_contra no
      have op := hP.peel p z (by logic)
      exact naz (hP.tri (a:=a) (b:=z) (c:=c) (by grind)).1
    have aq : A a q := by
      by_contra no
      obtain ⟨Q,hQ,sQ⟩ := H.ring x c
      have oq := hQ.peel q z (by logic)
      exact naz (hQ.tri (a:=a) (b:=z) (c:=b) (by grind)).1
    have ra := full5 da xa.symm ab ac ap aq (by logic)
    apply H.sep {x,a,b,c} z p q (by simp) (by small)
    close_cut
  have oz := hP.peel z p (by logic)
  obtain ⟨pa,_,pc⟩ := hP.tri (a:=p) (b:=a) (c:=c) (by grind)
  have pq : p = q := by logic
  subst q
  obtain ⟨j,aj,jx,jb,jc,jp⟩ := extra4 (by omega : 4 < D a) xa.symm ab ac pa.symm
  have dj := la _ aj jb jc
  have ra := full5 da xa.symm ab ac pa.symm aj (by logic)
  have npz : ¬ A p z := by
    intro e
    have rp := full4 dp pa bp.symm pc e (by logic)
    apply H.sep {x,a,b,c,p} z v j (by simp) (by small)
    close_cut
  have npj : ¬ A p j := by
    intro e
    have rp := full4 dp pa bp.symm pc e (by logic)
    obtain ⟨w,pw,jw,wa⟩ := H.common da dp dj pa.symm aj e
    logic
  obtain ⟨Q,hQ,sQ⟩ := H.ring a b
  have op := hQ.peel p c (by logic)
  have oj := hQ.peel j z (by logic)
  exact ezc (hQ.tri (a:=z) (b:=c) (c:=x) (by grind)).1

theorem triangle_corner (H : Hyp G) (dx : D x = 4)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dz : 5 ≤ D z)
    (xa : A x a) (xb : A x b) (xc : A x c) (xz : A x z)
    (ab : A a b) (ac : A a c) (bc : A b c) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c)
    (ka : 3 ≤ (L a).card) (kb : (L b).card = 2) (kc : (L c).card = 2) : False := by
  by_cases ezb : A z b
  · exact H.cornerTouched dx da db dc dz xa xb xc xz ab ac bc za zb zc ka kb kc ezb
  by_cases ezc : A z c
  · exact H.cornerTouched dx da dc db dz xa xc xb xz ac ab bc.symm za zc zb ka kc kb ezc
  have rx := full4 dx xa xb xc xz (by logic)
  obtain ⟨p,u,bp,dp,px,bu,du,ua,uc,rb⟩ := H.spareLow db kb xb.symm dx ab.symm bc da.ge dc.ge ac.ne
  obtain ⟨q,v,cq,dq,qx,cv,dv,va,vb,rc⟩ := H.spareLow dc kc xc.symm dx ac.symm bc.symm da.ge db.ge ab.ne
  obtain ⟨i,ai,ix,ib,ic⟩ := extra3 (by omega : 3 < D a) xa.symm ab ac
  obtain ⟨j,aj,jx,jb,jc,ji⟩ := extra4 (by omega : 4 < D a) xa.symm ab ac ai
  have la := (H.slots da ka db dc ab ac bc.ne).1
  have di := la i ai ib ic
  have dj := la j aj jb jc
  have ra := full5 da xa.symm ab ac ai aj (by logic)
  have naz : ¬ A a z := by logic
  obtain ⟨Q,hQ,sQ⟩ := H.ring x a
  have noTri (ij : A i j) (zi : A z i) (zj : A z j) : False := by
    obtain ⟨w,iw,wa,wj,wz⟩ := extra3 (by omega : 3 < D i) ai.symm ij zi.symm
    have njw : ¬ A j w := by
      intro jw
      have ri := full4 di ai.symm ij zi.symm iw (by logic)
      have rj := full4 dj aj.symm ij.symm zj.symm jw (by logic)
      apply H.sep {i,j} a z w (by simp) (by small)
      close_cut
    obtain ⟨aw,zw⟩ := H.wings di ai zi ij za.symm aj.ne zj.ne naz njw iw wa wz wj
    logic
  have qb : Q b := by
    by_contra miss
    have oc := hQ.peel c q (by logic)
    obtain ⟨ij,jz,iz⟩ := hQ.tri (a:=i) (b:=j) (c:=z) (by grind)
    exact noTri ij iz.symm jz.symm
  have qc : Q c := by
    by_contra miss
    have ob := hQ.peel b p (by logic)
    obtain ⟨ij,jz,iz⟩ := hQ.tri (a:=i) (b:=j) (c:=z) (by grind)
    exact noTri ij iz.symm jz.symm
  have no (t : V) (dz : D t = 4) (az : A a t) (zx : t ≠ x) (bz : A b t) (cz : A c t) : False := by
    obtain ⟨w,zw,wa,wb,wc⟩ := extra3 (by omega : 3 < D t) az.symm bz.symm cz.symm
    have rz := full4 dz az.symm bz.symm cz.symm zw (by logic)
    obtain ⟨R,hR,sR⟩ := H.ring b c
    have ox := hR.peel x a (by logic)
    have oa := hR.peel a t (by logic)
    have oz := hR.peel t w (by logic)
    obtain ⟨k,pk,ku,kv⟩ := hR.escape u v
    logic
  have ni := no i di ai ix
  have nj := no j dj aj jx
  have qp : Q p ∧ (p = i ∨ p = j) := by
    obtain ⟨k,l,pk,pl,kl,bk,bl⟩ := hQ.2 b qb
    logic
  have qq : Q q ∧ (q = i ∨ q = j) := by
    obtain ⟨k,l,pk,pl,kl,ck,cl⟩ := hQ.2 c qc
    logic
  have pq : p ≠ q := by logic
  have npq : ¬ A p q := by
    intro e
    rcases qp.2 with pi|pj
    · have qj : q = j := by grind
      subst p q
      exact H.crossCut dx da db dc di dj xa xb xc xz za zb zc ab ac bc ka ai aj ix jx e bp cq
    have qi : q = i := by grind
    subst p q
    exact H.crossCut dx da db dc dj di xa xb xc xz za zb zc ab ac bc ka aj ai jx ix e bp cq
  have pz : A p z := by
    obtain ⟨k,l,pk,pl,kl,ak,al⟩ := hQ.2 p qp.1
    logic
  have ap : A a p := by grind
  obtain ⟨w,pw,wa,wb,wz⟩ := extra3 (by omega : 3 < D p) ap.symm bp.symm pz
  have rp := full4 dp ap.symm bp.symm pz pw (by logic)
  obtain ⟨R,hR,sR⟩ := H.nr p
  have oa := hR.peel a b (by logic)
  exact ezb (hR.tri (a:=z) (b:=b) (c:=w) (by grind)).1

theorem exit_fives (H : Hyp G) (dx : D x = 4) (five : ∀ i, A x i → D i = 5)
    (S : Finset V) (oct : Octa G S) (out : x ∉ S) (hs : h ∈ S) (hx : A h x) :
    (∃ a, A x a ∧ a ≠ h ∧ (L a).card = 1) ∧
    ∀ a, A x a → a ≠ h → (L a).card ≤ 2 := by
  have iso := (H.exitLow oct out dx hs hx).2.2
  have one : ∃ a, A x a ∧ a ≠ h ∧ (L a).card = 1 := by
    by_contra! none
    have many (i : V) (xi : A x i) (ih : i ≠ h) : 2 ≤ (L i).card := by
      have pos := card_pos.mpr (show (L i).Nonempty from ⟨x,memLow.mpr ⟨xi.symm,dx⟩⟩)
      have := none i xi ih
      omega
    have two := near_three H dx five S oct out hs hx many
    obtain ⟨a,xa,ah,_⟩ := extra2 (by omega : 2 < D x) hx.symm hx.symm
    obtain ⟨b,xb,bh,ba⟩ := extra2 (by omega : 2 < D x) hx.symm xa
    obtain ⟨c,xc,ch,ca,cb⟩ := extra3 (by omega : 3 < D x) hx.symm xa xb
    have rx := full4 dx hx.symm xa xb xc (by logic)
    obtain ⟨P,hP,sP⟩ := H.nr x
    have oh := hP.peel h a (fun i pi e => (iso i (sP i pi) e).elim)
    obtain ⟨ab,bc,ac⟩ := hP.tri (a:=a) (b:=b) (c:=c) (by grind)
    exact iso a xa (triangle_spare H dx (five a xa) (five b xb) (five c xc)
      (five h hx.symm) xa xb xc hx.symm ab ac bc ah.symm bh.symm ch.symm
      (two a xa ah) (two b xb bh) (two c xc ch)).1
  refine ⟨one,?_⟩
  obtain ⟨a,xa,ah,ka⟩ := one
  intro b xb bh
  by_contra! high
  have ba : b ≠ a := by grind
  obtain ⟨c,xc,ch,ca,cb⟩ := extra3 (by omega : 3 < D x) hx.symm xa xb
  have rx := full4 dx hx.symm xa xb xc (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have oh := hP.peel h a (fun i pi e => (iso i (sP i pi) e).elim)
  obtain ⟨ab,bc,ac⟩ := hP.tri (a:=a) (b:=b) (c:=c) (by grind)
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  obtain ⟨i,bi,ix,ia,ic⟩ := extra3 (by omega : 3 < D b) xb.symm ab.symm bc
  obtain ⟨j,bj,jx,ja,jc,ji⟩ := extra4 (by omega : 4 < D b) xb.symm ab.symm bc bi
  have lb := (H.slots db high da dc ab.symm bc ac.ne).1
  have di := lb i bi ia ic
  have dj := lb j bj ja jc
  have rb := full5 db xb.symm ab.symm bc bi bj (by logic)
  have nhi := H.exitMisses S oct out hs hx xb.symm bh di ix bi
  have nhj := H.exitMisses S oct out hs hx xb.symm bh dj jx bj
  have nha := iso a xa
  have nhc := iso c xc
  have nai : ¬ A a i := fun e => (show ¬ 2 ≤ (L a).card by omega) (twoLow e di xa.symm dx ix)
  have naj : ¬ A a j := fun e => (show ¬ 2 ≤ (L a).card by omega) (twoLow e dj xa.symm dx jx)
  obtain ⟨Q,hQ,sQ⟩ := H.ring x b
  have oh' := hQ.peel h c (by logic)
  have oa := hQ.peel a c (by logic)
  obtain ⟨ci,ij,cj⟩ := hQ.tri (a:=c) (b:=i) (c:=j) (by grind)
  exact H.noAdj db dc di dj bi bj ci cj ij bc

lemma Hyp.exitAttached (H : Hyp G) (dx : D x = 4) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (db : D b = 5) (hx : A h x) (gx : A g x) (tx : A t x) (bx : A b x)
    (hg : A h g) (ht : A h t) (gt : A g t) (bh : b ≠ h) (bg : b ≠ g)
    (nbh : ¬ A b h) (nbg : ¬ A b g) (nbt : ¬ A b t)
    (lh : (L h).card = 3) (lg : (L g).card = 2)
    (di : D i = 4) (dj : D j = 4) (hi : A h i) (hj : A h j)
    (ix : i ≠ x) (jx : j ≠ x) (ij : i ≠ j) (nbi : ¬ A b i) (nbj : ¬ A b j) (gi : A g i) : False := by
  have rx := full4 dx hx.symm gx.symm tx.symm bx.symm (by logic)
  have rh := full5 dh hx hg ht hi hj (by logic)
  obtain ⟨p,r,gp,dp,px,gr,dr,rh',rt,rg⟩ := H.spareLow dg lg gx dx hg.symm gt dh.ge (by omega) ht.ne
  have pi : p = i := by logic
  subst p
  have ngj : ¬ A g j := by logic
  have nhr : ¬ A h r := by logic
  by_cases ti : A t i
  · have nij : ¬ A i j := by
      intro e
      obtain ⟨u,iu,ju,uh⟩ := H.common dh di dj hi hj e
      have ri := full4 di hi.symm gi.symm ti.symm e (by logic)
      have tj : A t j := by logic
      exact H.crowdedPair dh dg dt lh hg ht gt dx hx gx tx.symm di dj hi hj ti tj e
    obtain ⟨P,hP,sP⟩ := H.ring h g
    have ox := hP.peel x t (by logic)
    have tr : A t r := by
      by_contra no
      have pj : P j := by
        by_contra miss
        exact no (hP.tri (a:=t) (b:=r) (c:=i) (by grind)).1
      have jr : A j r ∧ A j t := by
        obtain ⟨k,l,pk,pl,kl,jk,jl⟩ := hP.2 j pj
        logic
      exact no (square_chord_full H dh hx hg ht hi hj dj jr.2 jr.1 jx.symm (by logic) ij
        (by logic) ngj nij rh'.symm rt.symm gx.ne.symm tx.ne.symm ix.symm gt.ne gi.ne ti.ne)
    obtain ⟨s,ts,sx,sg,sh,si,sr⟩ := extra5 (by omega : 5 < D t) tx gt.symm ht.symm ti tr
    have row := full6 dt tx gt.symm ht.symm ti tr ts (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.ring t g
    have ox' := hQ.peel x h (by logic)
    by_cases ir : A i r
    · have ri := full4 di hi.symm gi.symm ti.symm ir (by logic)
      have sj : s = j := by
        by_contra miss
        have oh := hQ.peel h i (by logic)
        have := (hQ.tri (a:=i) (b:=s) (c:=r) (by grind)).1
        logic
      subst s
      apply H.sep {h,g,t,i} x r j (by simp) (by small)
      close_cut
    have oi := hP.peel i t (by logic)
    have tj := (hP.tri (a:=t) (b:=j) (c:=r) (by grind)).1
    have sj : s = j := by logic
    subst s
    have oi' := hQ.peel i h (by logic)
    exact nhr (hQ.tri (a:=h) (b:=r) (c:=j) (by grind)).1
  obtain ⟨P,hP,sP⟩ := H.ring h x
  have ob := hP.peel b g (by logic)
  have need : A i j ∧ A t j := by
    have pj : P j := by
      by_contra miss
      exact ti (hP.tri (a:=t) (b:=i) (c:=g) (by grind)).1
    obtain ⟨k,l,pk,pl,kl,jk,jl⟩ := hP.2 j pj
    logic
  obtain ⟨u,iu,ju,uh⟩ := H.common dh di dj hi hj need.1
  have nlow : D u ≠ 4 := fun e =>
    H.noCrowdedM dh dg dt lh hg ht hi di (twoLow iu e need.1 dj ju.ne.symm)
  have nhu : ¬ A h u := by logic
  have gu := (H.wings di hi iu.symm need.1 uh.symm hj.ne ju.ne.symm nhu
    (by logic : ¬ A j g) gi.symm hg.ne.symm (by logic) (by logic)).2.symm
  have ur : u = r := by logic
  subst u
  have ri := full4 di hi.symm gi.symm need.1 iu (by logic)
  have rj := full4 dj hj.symm need.2.symm need.1.symm ju (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring g x
  have ob' := hQ.peel b r (by logic)
  have tr : A t r := by
    by_contra no
    have ot := hQ.peel t h (by logic)
    exact nhr (hQ.tri (a:=h) (b:=r) (c:=i) (by grind)).1
  obtain ⟨s,ts,sx,sg,sh,sj,sr⟩ := extra5 (by omega : 5 < D t) tx gt.symm ht.symm need.2 tr
  have row := full6 dt tx gt.symm ht.symm need.2 tr ts (by logic)
  apply H.sep {h,g,t,i,j} x r s (by simp) (by small)
  close_cut

theorem exit_six (H : Hyp G) (dx : D x = 4) (dh : D h = 5) (dg : D g = 5) (dt : D t = 6)
    (hx : A h x) (gx : A g x) (tx : A t x) (hg : h ≠ g)
    (S : Finset V) (oct : Octa G S) (out : x ∉ S) (bs : b ∈ S) (bx : A b x)
    (bh : b ≠ h) (bg : b ≠ g) (lh : (L h).card = 3) (lg : (L g).card = 2) : False := by
  obtain ⟨ins,cap⟩ := oct.2.2 b bs
  have aux := card_sdiff_add_card_inter (N b) S
  rw [card_neighborFinset_eq_degree,ins] at aux
  have mx : x ∈ N b \ S := by simp [mem_neighborFinset,bx,out]
  have first := card_pos.mpr ⟨x,mx⟩
  have db : D b = 5 := by omega
  have rx := full4 dx hx.symm gx.symm tx.symm bx.symm (by logic)
  have iso := (H.exitLow oct out dx bs bx).2.2
  have nbh := iso h hx.symm
  have nbg := iso g gx.symm
  have nbt := iso t tx.symm
  obtain ⟨P,hP,sP⟩ := H.nr x
  have ob := hP.peel b h (fun i pi e => (iso i (sP i pi) e).elim)
  obtain ⟨ehg,gt,ht⟩ := hP.tri (a:=h) (b:=g) (c:=t) (by grind)
  obtain ⟨i,hi,ix,ig,it⟩ := extra3 (by omega : 3 < D h) hx ehg ht
  obtain ⟨j,hj,jx,jg,jt,ji⟩ := extra4 (by omega : 4 < D h) hx ehg ht hi
  have low := twoHighSlots dh lh.ge ehg ht (by omega) (by omega) gt.ne
  have di := low i hi ig it
  have dj := low j hj jg jt
  have nbi := H.exitMisses S oct out bs bx hx bh.symm di ix hi
  have nbj := H.exitMisses S oct out bs bx hx bh.symm dj jx hj
  have no {i j : V} := H.exitAttached (i:=i) (j:=j) dx dh dg dt db hx gx tx bx ehg ht gt bh bg nbh nbg nbt lh lg
  by_cases gi : A g i
  · exact no di dj hi hj ix jx ji.symm nbi nbj gi
  by_cases gj : A g j
  · exact no dj di hj hi jx ix ji nbj nbi gj
  have rh := full5 dh hx ehg ht hi hj (by logic)
  obtain ⟨Q,hQ,sQ⟩ := H.ring h x
  have ob' := hQ.peel b g (by logic)
  have og := hQ.peel g t (by logic)
  obtain ⟨ti,ij,tj⟩ := hQ.tri (a:=t) (b:=i) (c:=j) (by grind)
  exact H.crowdedPair dh dg dt lh ehg ht gt dx hx gx tx.symm di dj hi hj ti tj ij

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
theorem missed_large (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (xy : A x y)
    (dh : D h = 5) (db : D b = 5) (dt : 6 ≤ D t) (hb : h ≠ b)
    (hx : A h x) (bx : A b x) (tx : A t x) (nbt : ¬ A b t) :
    A h t ∧ A t y ∧ (A h y ∨
      (A h b ∧ A b y ∧ (L y).card = 1 ∧
      ∃ u, A y u ∧ 5 ≤ D u ∧ A b u ∧ A t u ∧ u ≠ h ∧
      ((L b).card = 2 ∨ (L b).card = 3) ∧
      (3 ≤ (L h).card → (L b).card = 2 ∧ 7 ≤ D t))) := by
  have rx := full4 dx hx.symm bx.symm tx.symm xy (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have ht : A h t := by
    by_contra no
    have ot := hP.peel t y (by logic)
    obtain ⟨hy,yb,hb'⟩ := hP.tri (a:=h) (b:=y) (c:=b) (by grind)
    exact H.noAdj dh db dx dy hx hy bx yb.symm xy hb'
  by_cases nhy : A h y
  · refine ⟨ht,?_,.inl nhy⟩
    by_contra no
    obtain ⟨v,xv,yv,vh⟩ := H.common dh dx dy hx nhy xy
    have by' : A b y := by logic
    obtain ⟨u,yu,ux,uh,ub⟩ := extra3 (by omega : 3 < D y) xy.symm nhy.symm by'.symm
    exact nbt (H.corners dh db hb dx dy hx nhy bx by' xy tx.symm (by logic) (by logic)
      (by logic) yu uh ub ux).2.2.2.1
  obtain ⟨by',ty⟩ := H.wings dx bx tx hx.symm (by logic) hb.symm (by logic) nbt nhy
    xy (by logic) (by logic) (by logic)
  have ehb : A h b := by
    by_contra no
    have ob := hP.peel b y (by logic)
    exact nhy (hP.tri (a:=h) (b:=y) (c:=t) (by grind)).1
  obtain ⟨u,yu,ux,ub,ut⟩ := extra3 (by omega : 3 < D y) xy.symm by'.symm ty.symm
  have ry := full4 dy xy.symm by'.symm ty.symm yu (by logic)
  have uh : u ≠ h := by logic
  have du : 5 ≤ D u := by
    have ne : D u ≠ 4 := by
      intro e
      obtain ⟨a,ba,ya,da,_⟩ := H.fromM db dy by' (twoLow xy.symm dx yu e ux.symm)
      logic
    have := H.min u
    omega
  obtain ⟨bu,tu⟩ := H.wings dy by' ty xy.symm (by logic) bx.ne tx.ne nbt
    (by logic) yu ub ut ux
  have bound := (H.atFive db).1
  have two := twoLow bx dx by' dy xy.ne
  have less : (L b).card ≠ 4 := fun e =>
    uh (highUnique db e bu (by omega) ehb.symm (by omega))
  refine ⟨ht,ty,.inr ⟨ehb,by',fewLow xy.symm dx (by logic),u,yu,du,bu,tu,uh,by omega,?_⟩⟩
  intro lh
  have lb : (L b).card = 2 := by
    by_contra bad
    have three : (L b).card = 3 := by omega
    have ub := bu.ne.symm
    have ut := tu.ne.symm
    obtain ⟨i,bi,ix,iy,ih,iu⟩ := extra4 (by omega : 4 < D b) bx by' ehb.symm bu
    have rb := full5 db bx by' ehb.symm bu bi (by logic)
    have di := twoHighSlots db three.ge ehb.symm bu (by omega) (by omega) uh.symm i bi ih iu
    have nhu : ¬ A h u := fun hu =>
      (show D u ≠ 4 by omega) (twoHighSlots dh lh ehb ht (by omega) (by omega)
        (by logic) u hu ub ut)
    obtain ⟨Q,hQ,sQ⟩ := H.nr b
    have hi : A h i := by
      by_contra no
      have oh := hQ.peel h x (by logic)
      have ox := hQ.peel x y (by logic)
      have := (hQ.tri (a:=y) (b:=i) (c:=u) (by grind)).1
      logic
    have ui : A u i := by
      by_contra no
      have ou := hQ.peel u y (by logic)
      have oy := hQ.peel y x (by logic)
      have := (hQ.tri (a:=x) (b:=i) (c:=h) (by grind)).1
      logic
    obtain ⟨j,hj,jx,jb,jt,ji⟩ := extra4 (by omega : 4 < D h) hx ehb ht hi
    have rh := full5 dh hx ehb ht hi hj (by logic)
    have dj := twoHighSlots dh lh ehb ht (by omega) (by omega) (by logic) j hj jb jt
    have nti : ¬ A t i := by
      intro ti
      have ri := full4 di hi.symm bi.symm ui.symm ti.symm (by logic)
      apply H.sep {x,y,h,b,i} t u j (by simp) (by small)
      close_cut
    obtain ⟨R,hR,sR⟩ := H.nr h
    have ij : A i j := by
      by_contra no
      have oi := hR.peel i b (by logic)
      have ob := hR.peel b x (by logic)
      have := (hR.tri (a:=x) (b:=j) (c:=t) (by grind)).1
      logic
    have ri := full4 di hi.symm bi.symm ui.symm ij (by logic)
    apply H.sep {x,y,h,b,i} t u j (by simp) (by small)
    close_cut

  refine ⟨lb,?_⟩
  by_contra! smallT
  have six : D t = 6 := by omega
  have three : (L h).card = 3 := by
    have cap := (H.atFive dh).1
    have no : (L h).card ≠ 4 := fun e =>
      (show b ≠ t by logic) (highUnique dh e ehb (by omega) ht (by omega))
    omega
  obtain ⟨i,hi,ix,ib,it⟩ := extra3 (by omega : 3 < D h) hx ehb ht
  obtain ⟨j,hj,jx,jb,jt,ji⟩ := extra4 (by omega : 4 < D h) hx ehb ht hi
  have rh := full5 dh hx ehb ht hi hj (by logic)
  have low := twoHighSlots dh lh ehb ht (by omega) (by omega) (by logic)
  have di := low i hi ib it
  have dj := low j hj jb jt
  have nbi : ¬ A b i := fun e => noMoreLow lb bx by' dx dy xy.ne e ix (by logic) di
  have nbj : ¬ A b j := fun e => noMoreLow lb bx by' dx dy xy.ne e jx (by logic) dj
  obtain ⟨Q,hQ,sQ⟩ := H.ring h x
  have ob := hQ.peel b y (by logic)
  have oy := hQ.peel y t (by logic)
  obtain ⟨ti,ij,tj⟩ := hQ.tri (a:=t) (b:=i) (c:=j) (by grind)
  obtain ⟨v,iv,vh,vt,vj⟩ := extra3 (by omega : 3 < D i) hi.symm ti.symm ij
  obtain ⟨w,jw,wh,wt,wi⟩ := extra3 (by omega : 3 < D j) hj.symm tj.symm ij.symm
  have dv : D v ≠ 4 := fun e => H.noCrowdedM dh db six three ehb ht hi di (twoLow iv e ij dj vj)
  have dw : D w ≠ 4 := fun e => H.noCrowdedM dh db six three ehb ht hj dj (twoLow jw e ij.symm di wi)
  have ri := full4 di hi.symm ti.symm ij iv (by logic)
  have rj := full4 dj hj.symm tj.symm ij.symm jw (by logic)
  obtain ⟨R,hR,sR⟩ := H.ring i j
  have oh := hR.peel h t (by logic)
  obtain ⟨tv,vw,tw⟩ := hR.tri (a:=t) (b:=v) (c:=w) (by grind)
  have rt := full6 six ht.symm tx ty ti tj tu (by logic)
  logic

theorem missed_partner (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (xy : A x y)
    (dh : D h = 5) (db : D b = 5) (dt : 6 ≤ D t) (hb : h ≠ b)
    (hx : A h x) (bx : A b x) (tx : A t x) (nbt : ¬ A b t) (hy : A h y) (lh : 3 ≤ (L h).card) :
    (L h).card = 3 ∧ (L y).card = 1 := by
  obtain ⟨ht,ty,_⟩ := missed_large H dx dy xy dh db dt hb hx bx tx nbt
  obtain ⟨u,yu,ux,uh,ut⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm ty.symm
  have rx := full4 dx hx.symm bx.symm tx.symm xy (by logic)
  have ry := full4 dy xy.symm hy.symm ty.symm yu (by logic)
  obtain ⟨P,hP,sP⟩ := H.ring x y
  have need : A h b ∨ A h u := by
    by_contra! no
    have oh := hP.peel h t (by logic)
    exact nbt (hP.tri (a:=b) (b:=t) (c:=u) (by grind)).1
  have du : D u ≠ 4 := by
    intro low
    have nhu : ¬ A h u := fun hu => H.path dh dx dy low hx hy hu xy yu ux.symm
    have ehb := need.resolve_right nhu
    obtain ⟨v,hv,vx,vy,vt,vb⟩ := extra4 (by omega : 4 < D h) hx hy ht ehb
    have rh := full5 dh hx hy ht ehb hv (by logic)
    obtain ⟨Q,hQ,sQ⟩ := H.ring h x
    have oy := hQ.peel y t (by logic)
    exact nbt (hQ.tri (a:=b) (b:=t) (c:=v) (by grind)).1
  refine ⟨?_,fewLow xy.symm dx (by logic)⟩
  have cap := (H.atFive dh).1
  by_contra bad
  have eq : (L h).card = 4 := by omega
  rcases need with e|e
  · have := highUnique dh eq e (by omega) ht (by omega)
    logic
  exact ut (highUnique dh eq e du ht (by omega))

theorem y_corner (H : Hyp G) (dg : D g = 5) (db : D b = 5) (dt : D t = 6)
    (dp : D p = 4) (dq : D q = 4) (_dv : 5 ≤ D v) (gb : g ≠ b)
    (gp : A g p) (gq : A g q) (bp : A b p) (bq : A b q)
    (pq : A p q) (tp : A t p) (vq : A v q) (vg : v ≠ g) (vb : v ≠ b)
    (_lb : (L b).card = 3) (dz : D z = 4) (gz : A g z) (tz : A t z) (zp : z ≠ p) (zq : z ≠ q) (five : D v = 5) (vz : A v z)
    (az : A a z) (da : D a = 5) (ag : a ≠ g) (av : a ≠ v)
    (side : A v a ∨ A v t) : False := by
  obtain ⟨ngb,tv,gt,bt,gv,bv⟩ := H.corners dg db gb dp dq gp gq bp bq pq tp.symm
    (by logic) (by logic) (by logic) vq.symm vg vb (by logic)
  have rg := full5 dg gp gq gt gv gz (by logic)
  have rp := full4 dp gp.symm bp.symm pq tp.symm (by logic)
  have rq := full4 dq gq.symm bq.symm pq.symm vq.symm (by logic)
  have nbz : ¬ A b z := by
    intro bz
    have rb := full5 db bp bq bt bv bz (by logic)
    apply H.sep {g,b,p,q} t v z (by simp) (by small)
    close_cut
  have rz := full4 dz gz.symm vz.symm tz.symm az.symm (by logic)
  rcases side with va|vt
  · have rv := full5 five gv.symm bv.symm vq vz va (by logic)
    apply H.sep {g,p,q,z,v} t b a (by simp) (by small)
    close_cut
  have rv := full5 five gv.symm bv.symm vq vz vt (by logic)
  apply H.sep {g,p,q,z,v} t b a (by simp) (by small)
  close_cut

theorem y_request (H : Hyp G) (dg : D g = 5) (db : D b = 5) (dt : D t = 6)
    (dp : D p = 4) (dq : D q = 4) (dv : 5 ≤ D v) (gb : g ≠ b)
    (gp : A g p) (gq : A g q) (bp : A b p) (bq : A b q)
    (pq : A p q) (tp : A t p) (vq : A v q) (vg : v ≠ g) (vb : v ≠ b)
    (lb : (L b).card = 3) (dz : D z = 4) (gz : A g z) (tz : A t z) (zp : z ≠ p) (zq : z ≠ q) (dh : D h = 5) (hz : A h z) (hg : h ≠ g)
    (lh : (L h).card = 2) (dw : D w = 4) (zw : A z w) : False := by
  obtain ⟨ngb,tv,gt,bt,gv,bv⟩ := H.corners dg db gb dp dq gp gq bp bq pq tp.symm
    (by logic) (by logic) (by logic) vq.symm vg vb (by logic)
  have rg := full5 dg gp gq gt gv gz (by logic)
  have rp := full4 dp gp.symm bp.symm pq tp.symm (by logic)
  have rq := full4 dq gq.symm bq.symm pq.symm vq.symm (by logic)
  have nbz : ¬ A b z := by
    intro bz
    have rb := full5 db bp bq bt bv bz (by logic)
    apply H.sep {g,b,p,q} t v z (by simp) (by small)
    close_cut
  have rz := full4 dz gz.symm hz.symm tz.symm zw (by logic)
  have ngw : ¬ A g w := by logic
  have wp : w ≠ p := by logic
  have wq : w ≠ q := by logic
  have hb : h ≠ b := by logic
  by_cases hv : h = v
  · subst v
    have nhw : ¬ A h w := fun e => noMoreLow lh hz vq dz dq zq e zw.ne.symm wq dw
    have ht : A h t := by
      by_contra no
      obtain ⟨_,tw,gw|⟨_,hw,_⟩⟩ := missed_large H dz dw zw dg dh dt.ge hg.symm gz hz tz no
      · exact ngw gw
      exact nhw hw
    have rh := full5 dh gv.symm bv.symm vq hz ht (by logic)
    obtain ⟨s,ts,sg,sb,sp,sz,sh⟩ := extra5 (by omega : 5 < D t) gt.symm bt.symm tp tz ht.symm
    have rt := full6 dt gt.symm bt.symm tp tz ht.symm ts (by logic)
    apply H.sep {g,p,q,h,t} z b s (by simp) (by small)
    close_cut
  have nhg : ¬ A h g := by logic
  have nbh : ¬ A b h := by
    intro e
    have := twoHighSlots db lb.ge bt bv (by omega) (by omega) tv h e (by logic) hv
    omega
  obtain ⟨P,hP,sP⟩ := H.nr z
  have og := hP.peel g t (by logic)
  obtain ⟨ht,tw,hw⟩ := hP.tri (a:=h) (b:=t) (c:=w) (by grind)
  obtain ⟨a,wa,az,ah,at'⟩ := extra3 (by omega : 3 < D w) zw.symm hw.symm tw.symm
  have rw' := full4 dw zw.symm hw.symm tw.symm wa (by logic)
  have da : D a ≠ 4 := by
    intro e
    obtain ⟨_,_,_,_,u,zu,du,_⟩ := middle_six_pair H dh dt dw dz e hw hz zw.symm wa az tw.symm
    logic
  have ta := forced_contact H dh dz dw ht hz hw zw tz.symm gz.symm tw.symm wa nhg ngw
    gt.ne hg.symm ah at' az
  have rt := full6 dt gt.symm bt.symm tp ht.symm tz tw (by logic)
  have ab : a = b := by logic
  subst a
  obtain ⟨Q,hQ,sQ⟩ := H.ring z w
  have ob := hQ.peel b t (by logic)
  exact nhg (hQ.tri (a:=h) (b:=g) (c:=t) (by grind)).1

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
theorem other_low (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (dh : D h = 5) (db : D b = 5) (dt : D t = 6) (du : D u = 5)
    (hx : A h x) (bx : A b x) (tx : A t x) (xy : A x y) (yb : A y b)
    (ty : A t y) (yu : A y u) (hb : A h b) (ht : A h t) (bu : A b u) (tu : A t u)
    (uh : u ≠ h) (hz : A h z) (zx : z ≠ x) (zy : z ≠ y)
    (lh : (L h).card = 2) (lb : (L b).card = 3) :
    (L z).card < 2 ∧ ¬ Pure G z ∧ (∀ w, A z w → D w = 4 → ¬ A h w) ∧
      (0 < (L z).card → A h u ∧ ¬ A b z ∧ ¬ A u z) := by
  have rx := full4 dx hx.symm bx.symm tx.symm xy (by logic)
  have ry := full4 dy xy.symm yb ty.symm yu (by logic)
  obtain ⟨p,bp,px,py,ph,pu⟩ := extra4 (by omega : 4 < D b) bx yb.symm hb.symm bu
  have dp := twoHighSlots db lb.ge hb.symm bu (by omega) (by omega) uh.symm p bp ph pu
  have rb := full5 db bx yb.symm hb.symm bu bp (by logic)
  have nhy : ¬ A h y := fun e => noMoreLow lh hx hz dx dz zx.symm e xy.ne.symm zy.symm dy
  have miss (w : V) (zw : A z w) (dw : D w = 4) : ¬ A h w :=
    fun e => noMoreLow lh hx hz dx dz zx.symm e (by logic) zw.ne.symm dw
  have either : A h u ∨ (A b z ∧ A u z) := by
    by_cases hu : A h u
    · exact .inl hu
    obtain ⟨P,hP,sP⟩ := H.nr b
    have hp : A h p := by
      by_contra no
      have oh := hP.peel h x (by logic)
      have ox := hP.peel x y (by logic)
      have := (hP.tri (a:=y) (b:=p) (c:=u) (by grind)).1
      logic
    have pz : p = z := by
      by_contra ne
      exact noMoreLow lh hx hz dx dz zx.symm hp px ne dp
    subst p
    right
    refine ⟨bp,?_⟩
    by_contra no
    have ou := hP.peel u y (by logic)
    have oy := hP.peel y x (by logic)
    have := (hP.tri (a:=x) (b:=z) (c:=h) (by grind)).1
    logic
  have noPure : ¬ Pure G z := by
    intro pure
    obtain ⟨a,c,da,dc,ha,hc,za,zc,ac⟩ := H.twoFives dz pure dh hz miss
    obtain ⟨r,hr,rx',rz,rb',rt⟩ := extra4 (by omega : 4 < D h) hx hz hb ht
    have rh := full5 dh hx hz hb ht hr (by logic)
    have bz : A b z := by logic
    obtain ⟨w,zw,dw,other⟩ := pure
    have bw := H.force db dz bz ⟨w,zw,dw,other⟩ lb.ge zw dw
    logic
  have smallZ : (L z).card < 2 := by
    by_contra! m
    obtain ⟨i,j,zi,zj,di,dj,ij⟩ := getTwo m
    obtain ⟨s,hs,zs,ds,_⟩ := H.fromM dh dz hz m
    have rz := full4 dz hz.symm zi zj zs (by logic)
    have hu : A h u := by logic
    have rh := full5 dh hx hz hb ht hu (by logic)
    have st : s = t := by logic
    subst s
    obtain ⟨P,hP,sP⟩ := H.nr z
    have nhi := miss i zi di
    have nhj := miss j zj dj
    have oh := hP.peel h t (by logic)
    obtain ⟨eij,jt,it⟩ := hP.tri (a:=i) (b:=j) (c:=t) (by grind)
    exact H.noLowSix dt dz di dj zs it jt zi zj eij
  refine ⟨smallZ,noPure,miss,?_⟩
  intro pos
  obtain ⟨w,hw⟩ := card_pos.mp pos
  obtain ⟨zw,dw⟩ := memLow.mp hw
  have hu : A h u := by
    rcases either with e|⟨bz,uz⟩
    · exact e
    have rz := full4 dz hz.symm bz.symm uz.symm zw (by logic)
    exact (noPure ⟨w,zw,dw,by logic⟩).elim
  have rh := full5 dh hx hz hb ht hu (by logic)
  refine ⟨hu,?_,?_⟩
  · intro bz
    obtain ⟨v,uv,vy,vb,vt,vh⟩ := extra4 (by omega : 4 < D u) yu.symm bu.symm tu.symm hu.symm
    have ru := full5 du yu.symm bu.symm tu.symm hu.symm uv (by logic)
    apply H.sep {x,y,h,b,u} t z v (by simp) (by small)
    close_cut
  intro uz
  have ru := full5 du yu.symm bu.symm tu.symm hu.symm uz (by logic)
  apply H.sep {x,y,h,b,u} t z p (by simp) (by small)
  close_cut

theorem other_square (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (dh : D h = 5) (db : D b = 5) (dt : D t = 6) (du : D u = 5)
    (hx : A h x) (bx : A b x) (tx : A t x) (xy : A x y) (yb : A y b)
    (ty : A t y) (yu : A y u) (hb : A h b) (ht : A h t) (bu : A b u) (tu : A t u)
    (uh : u ≠ h) (hz : A h z) (zx : z ≠ x) (zy : z ≠ y)
    (lh : (L h).card = 2) (lb : (L b).card = 3)
    (dg : D g = 5) (ds : D s = 6) (dw : D w = 4)
    (gz : A g z) (sz : A s z) (zw : A z w) (gh : g ≠ h) :
    ¬ A h g ∧ A g w ∧ A s w ∧ A g s ∧ (L g).card ≤ 2 := by
  have other := other_low H dx dy dz dh db dt du hx bx tx xy yb ty yu hb ht bu tu uh hz zx zy lh lb
  have nhw := other.2.2.1 w zw dw
  obtain ⟨hu,nbz,nuz⟩ := other.2.2.2 (card_pos.mpr ⟨w,memLow.mpr ⟨zw,dw⟩⟩)
  have rh := full5 dh hx hz hb ht hu (by logic)
  have nhg : ¬ A h g := by logic
  have rz := full4 dz gz.symm sz.symm hz.symm zw (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr z
  have oh := hP.peel h s (by logic)
  obtain ⟨gw,ws,gs⟩ := hP.tri (a:=g) (b:=w) (c:=s) (by grind)
  refine ⟨nhg,gw,ws.symm,gs,?_⟩
  have nhs : ¬ A h s := by
    intro hs
    have st : s = t := by logic
    subst s
    have rx := full4 dx hx.symm bx.symm tx.symm xy (by logic)
    have ry := full4 dy xy.symm yb ty.symm yu (by logic)
    have rt := full6 dt ht.symm tx ty tu sz gs.symm (by logic)
    logic
  exact (missed_six H dg ds dz dw dh.ge (by logic) gz gw gs zw sz.symm ws hz.symm (by logic)).le

theorem other_exit (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (dz : D z = 4)
    (dh : D h = 5) (db : D b = 5) (dt : D t = 6) (du : D u = 5)
    (hx : A h x) (bx : A b x) (tx : A t x) (xy : A x y) (yb : A y b)
    (ty : A t y) (yu : A y u) (hb : A h b) (ht : A h t) (bu : A b u) (tu : A t u)
    (uh : u ≠ h) (hz : A h z) (zx : z ≠ x) (zy : z ≠ y)
    (lh : (L h).card = 2) (lb : (L b).card = 3)
    (dg : D g = 5) (ds : D s = 6) (gz : A g z) (sz : A s z)
    (hg : A h g) (hs : A h s) (gs : A g s)
    (da : D a = 5) (az : A a z) (ah : a ≠ h) (ag : a ≠ g) (nah : ¬ A a h) : False := by
  have rx := full4 dx hx.symm bx.symm tx.symm xy (by logic)
  have ry := full4 dy xy.symm yb ty.symm yu (by logic)
  obtain ⟨p,bp,px,py,ph,pu⟩ := extra4 (by omega : 4 < D b) bx yb.symm hb.symm bu
  have dp := twoHighSlots db lb.ge hb.symm bu (by omega) (by omega) uh.symm p bp ph pu
  have rb := full5 db bx yb.symm hb.symm bu bp (by logic)
  have nhy : ¬ A h y := fun e => noMoreLow lh hx hz dx dz zx.symm e xy.ne.symm zy.symm dy
  have either : A h u ∨ (A b z ∧ A u z) := by
    by_cases hu : A h u
    · exact .inl hu
    obtain ⟨P,hP,sP⟩ := H.nr b
    have hp : A h p := by
      by_contra no
      have oh := hP.peel h x (by logic)
      have ox := hP.peel x y (by logic)
      have := (hP.tri (a:=y) (b:=p) (c:=u) (by grind)).1
      logic
    have pz : p = z := by
      by_contra ne
      exact noMoreLow lh hx hz dx dz zx.symm hp px ne dp
    subst p
    right
    refine ⟨bp,?_⟩
    by_contra no
    have ou := hP.peel u y (by logic)
    have oy := hP.peel y x (by logic)
    have := (hP.tri (a:=x) (b:=z) (c:=h) (by grind)).1
    logic
  have rz := full4 dz hz.symm gz.symm sz.symm az.symm (by logic)
  have nbz : ¬ A b z := by logic
  have hu : A h u := by grind
  have rh := full5 dh hx hz hb ht hu (by logic)
  have gu : g = u := by logic
  subst g
  have ru := full5 du yu.symm bu.symm tu.symm hu.symm gz (by logic)
  apply H.sep {x,y,h,b,u} t z p (by simp) (by small)
  close_cut

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
theorem middle_spread (H : Hyp G) (dt : D t = 6) (du : 6 ≤ D u) (tu : t ≠ u)
    (ntu : ¬ A t u) (dx : D x = 4) (tx : A t x) (ux : A u x) (mx : 2 ≤ (L x).card) :
    ∀ y, A x y → D y = 4 → A t y ∧ A u y := by
  obtain ⟨y,p,xy,xp,dy,dp,yp⟩ := getTwo mx
  have rx := full4 dx tx.symm ux.symm xy xp (by logic)
  have nyp : ¬ A y p := by
    intro e
    obtain ⟨P,hP,sub⟩ := H.nr x
    by_cases ay : A t y
    · by_cases ap : A t p
      · exact H.noLowSix dt dx dy dp tx.symm ay.symm ap.symm xy xp e
      have oa := hP.peel t y (by logic)
      obtain ⟨ty,_,tp⟩ := hP.tri (a:=u) (b:=y) (c:=p) (by grind)
      have := H.frame dx dy dp xy xp e ux.symm ty.symm tp.symm tx.symm
        (by logic) (by logic) tu
      obtain ⟨_,_,_,_,ta,_⟩ := this
      exact ntu ta.symm
    have oa := hP.peel t p (by logic)
    obtain ⟨ty,_,tp⟩ := hP.tri (a:=u) (b:=y) (c:=p) (by grind)
    obtain ⟨_,_,_,_,ta,_⟩ := H.frame dx dy dp xy xp e ux.symm ty.symm tp.symm tx.symm
      (by logic) (by logic) tu
    exact ntu ta.symm
  obtain ⟨ty,uy⟩ := H.wings dx tx ux xp tu (by logic) (by logic)
    ntu (by logic) xy (by logic) (by logic) yp
  obtain ⟨tp,up⟩ := H.wings dx tx ux xy tu (by logic) (by logic)
    ntu nyp xp (by logic) (by logic) yp.symm
  logic

lemma Hyp.spreadStep (H : Hyp G) (dt : D t = 6) (_du : 6 ≤ D u) (tu : t ≠ u)
    (ntu : ¬ A t u) (dx : D x = 4) (tx : A t x) (ux : A u x)
    (dy : D y = 4) (xy : A x y) (ty : A t y) (uy : A u y)
    (xw : A x w) (wt : w ≠ t) (wu : w ≠ u) (wy : w ≠ y) : A t w ∧ A u w := by
  have nyw : ¬ A y w := by
    intro yw
    have rx := full4 dx tx.symm ux.symm xy xw (by logic)
    have ry := full4 dy ty.symm uy.symm xy.symm yw (by logic)
    apply H.sep {x,y} t u w (by simp) (by small)
    close_cut
  exact H.wings dx tx ux xy tu ty.ne uy.ne ntu nyw xw wt wu wy

theorem path_savings (H : Hyp G) (dt : D t = 6) (du : 6 ≤ D u) (tu : t ≠ u)
    (ntu : ¬ A t u) (dx : D x = 4) (tx : A t x) (ux : A u x)
    (dy : D y = 4) (xy : A x y) (ty : A t y) (uy : A u y) :
    ∃ a b, A t a ∧ A t b ∧ A u a ∧ A u b ∧ 5 ≤ D a ∧ 5 ≤ D b ∧ a ≠ b := by
  classical
  have next (b : V) : ∃ a, A t a ∧ A u a ∧ 5 ≤ D a ∧ a ≠ b := by
    by_contra! no
    let S := (L t).filter fun i => A u i ∧ ∃ j, A i j ∧ A t j ∧ A u j ∧ D j = 4
    apply H.sep S t u b
    · exact ⟨x,mem_filter.mpr ⟨memLow.mpr ⟨tx,dx⟩,ux,y,xy,ty,uy,dy⟩⟩
    · exact (card_filter_le _ _).trans (H.six dt)
    intro i mi
    obtain ⟨mi,ui,j,ij,tj,uj,dj⟩ := mem_filter.mp mi
    obtain ⟨ti,di⟩ := memLow.mp mi
    obtain ⟨w,iw,wt,wu,wj⟩ := extra3 (by omega : 3 < D i) ti.symm ui.symm ij
    have ri := full4 di ti.symm ui.symm ij iw (by logic)
    obtain ⟨tw,uw⟩ := H.spreadStep dt du tu ntu di ti ui dj ij tj uj iw wt wu wj
    have mj : j ∈ S := mem_filter.mpr ⟨memLow.mpr ⟨tj,dj⟩,uj,i,ij.symm,ti,ui,di⟩
    have mw : w ∈ S ∨ w = b := by
      by_cases dw : D w = 4
      · exact .inl (mem_filter.mpr ⟨memLow.mpr ⟨tw,dw⟩,uw,i,iw.symm,ti,ui,di⟩)
      exact .inr (no w tw uw (by have := H.min w; omega))
    logic
  obtain ⟨a,ta,ua,da,_⟩ := next t
  obtain ⟨b,tb,ub,db,ba⟩ := next a
  exact ⟨a,b,ta,tb,ua,ub,da,db,ba.symm⟩

theorem path_middle (H : Hyp G) (dt : D t = 6) (du : 6 ≤ D u) (tu : t ≠ u)
    (ntu : ¬ A t u) (dx : D x = 4) (tx : A t x) (ux : A u x)
    (mx : 2 ≤ (L x).card) (lt : (L t).card = 4) :
    ∃ y z w, L t = {x,y,z,w} ∧ (L y).card ≤ 1 ∧ (L z).card ≤ 1 ∧
      ∀ i ∈ L t, ¬ A w i := by
  obtain ⟨y,z,xy,xz,dy,dz,yz⟩ := getTwo mx
  have spread := middle_spread H dt du tu ntu dx tx ux mx
  obtain ⟨ty,uy⟩ := spread y xy dy
  obtain ⟨tz,uz⟩ := spread z xz dz
  have nyz := H.noLowSix dt dx dy dz tx.symm ty.symm tz.symm xy xz
  obtain ⟨a,b,ta,tb,ua,ub,da,db,ab⟩ := path_savings H dt du tu ntu dx tx ux dy xy ty uy
  obtain ⟨w,mw,nw⟩ := more lt.ge {x,y,z} (by small)
  obtain ⟨tw,dw⟩ := memLow.mp mw
  simp only [mem_insert,mem_singleton,not_or] at nw
  have rt := full6 dt tx ty tz tw ta tb (by logic)
  have rx := full4 dx tx.symm ux.symm xy xz (by logic)
  have eq : L t = {x,y,z,w} := by
    ext i
    simp only [memLow,mem_insert,mem_singleton]
    logic
  have cover (i : V) (di : D i = 4) (ti : A t i) (ui : A u i) (xi : A x i) :
      ∀ j, A i j → j = t ∨ j = u ∨ A t j := by
    intro j e
    by_cases jt : j = t
    · exact .inl jt
    by_cases ju : j = u
    · exact .inr (.inl ju)
    by_cases jx : j = x
    · exact .inr (.inr (jx.symm ▸ tx))
    exact .inr (.inr (H.spreadStep dt du tu ntu di ti ui dx xi.symm tx ux e jt ju jx).1)
  have ry := cover y dy ty uy xy
  have rz := cover z dz tz uz xz
  have free : ¬ A w y ∧ ¬ A w z := by
    by_contra bad
    have rw' : ∀ j, A w j → j = t ∨ j = u ∨ A t j := by
      have uw : A u w := by
        by_cases wy : A w y
        · exact (H.spreadStep dt du tu ntu dy ty uy dx xy.symm tx ux wy.symm (by logic) (by logic) nw.1).2
        exact (H.spreadStep dt du tu ntu dz tz uz dx xz.symm tx ux (by logic : A z w) (by logic) (by logic) nw.1).2
      intro j e
      by_cases jt : j = t
      · exact .inl jt
      by_cases ju : j = u
      · exact .inr (.inl ju)
      by_cases jy : j = y
      · exact .inr (.inr (jy.symm ▸ ty))
      by_cases jz : j = z
      · exact .inr (.inr (jz.symm ▸ tz))
      by_cases wy : A w y
      · exact .inr (.inr (H.spreadStep dt du tu ntu dw tw uw dy wy ty uy e jt ju jy).1)
      exact .inr (.inr (H.spreadStep dt du tu ntu dw tw uw dz (by logic) tz uz e jt ju jz).1)
    apply H.sep {t,x,y,z,w} u a b (by simp) (by small)
    close_cut
  refine ⟨y,z,w,eq,(fewLow xy.symm dx (by logic)).le,(fewLow xz.symm dx (by logic)).le,?_⟩
  rw [eq]
  simp only [mem_insert,mem_singleton]
  logic

theorem missed_hubs (H : Hyp G) (dt : D t = 6) (_du : 6 ≤ D u) (tu : t ≠ u)
    (ntu : ¬ A t u) (dx : D x = 4) (tx : A t x) (ux : A u x)
    (six : D u = 6) (dh : D h = 5) (hx : A h x) (lh : 3 ≤ (L h).card)
    (dy : D y = 4) (xy : A x y) : A t y ∧ A u y := by
  have rx := full4 dx tx.symm ux.symm hx.symm xy (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  constructor
  · by_contra no
    have ot := hP.peel t h (by logic)
    obtain ⟨hu,uy,hy⟩ := hP.tri (a:=h) (b:=u) (c:=y) (by grind)
    have := missed_six H dh six dx dy (by omega : 5 ≤ D t) tu hx hy hu xy ux.symm uy.symm tx.symm (by logic)
    omega
  by_contra no
  have ou := hP.peel u h (by logic)
  obtain ⟨ht,ty,hy⟩ := hP.tri (a:=h) (b:=t) (c:=y) (by grind)
  have := missed_six H dh dt dx dy (by omega : 5 ≤ D u) tu.symm hx hy ht xy tx.symm ty.symm ux.symm ntu
  omega

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
noncomputable section
open Classical
variable (G)

def Grouped (x : Fin n) : Prop := ∃ S, Octa G S ∧ x ∈ S

def HasExit (x : Fin n) : Prop :=
  ¬ Grouped G x ∧ ∃ b, G.Adj b x ∧ Grouped G b

def Across (t x : Fin n) : Prop :=
  ∃ u y, 6 ≤ G.degree u ∧ t ≠ u ∧ ¬ G.Adj t u ∧ G.Adj u x ∧
    G.degree y = 4 ∧ G.Adj x y ∧ G.Adj t y ∧ G.Adj u y

def Beside (t x : Fin n) : Prop :=
  ∃ u, 6 ≤ G.degree u ∧ G.degree u ≤ 7 ∧ G.Adj t u ∧ G.Adj u x

def Extra (t x : Fin n) : Prop :=
  (Across G t x ∧ 2 ≤ (lows G x).card) ∨
  ((2 ≤ (lows G x).card ∨ (0 < (lows G x).card ∧ HasExit G x)) ∧
    ∃ u, G.degree u = 6 ∧ G.Adj t u ∧ G.Adj u x)

def sixRate (t x : Fin n) : ℕ :=
  if Extra G t x then 120 else if Across G t x ∨ Beside G t x then 105
  else if (lows G t).card ≤ 3 then 100 else 90

def largeRate (t x : Fin n) : ℕ :=
  if 8 ≤ G.degree t then 150 else if G.degree t = 7 then
    if ∃ u, G.Adj t u ∧ Exceptional G u then 144
    else if 0 < (large G t).card then 135 else 120
  else if Exceptional G t then 96 else sixRate G t x

def grant (t h : Fin n) : ℕ :=
  if 8 ≤ G.degree t then 150 else if G.degree t = 7 then 120
  else if Exceptional G t then 0 else if 2 ≤ (large G h).card then 30 else 60

def spent (t : Fin n) : ℕ :=
  (∑ x ∈ lows G t, largeRate G t x) + ∑ h ∈ fives G t, grant G t h

end
open Classical

local notation "F" => fives G

lemma sumCap {s : Finset V} {f : V → ℕ} {k : ℕ} (bound : ∀ i ∈ s, f i ≤ k) :
    ∑ i ∈ s, f i ≤ s.card * k := by
  simpa using (Finset.sum_le_sum bound)

lemma memFive : x ∈ F h ↔ A h x ∧ D x = 5 := by simp [fives,mem_neighborFinset]

lemma sixGrant (dt : D t = 6) (h : V) : grant G t h ≤ 60 := by
  unfold grant
  split_ifs <;> omega

lemma sixShared (dt : D t = 6) (du : 6 ≤ D u) (tu : t ≠ u)
    (ta : A t a) (ua : A u a) : grant G t a ≤ 30 := by
  have two : 2 ≤ (B a).card := one_lt_card.mpr
    ⟨t,memBig.mpr ⟨ta.symm,dt.ge⟩,u,memBig.mpr ⟨ua.symm,du⟩,tu⟩
  unfold grant
  split_ifs <;> omega

lemma Hyp.acrossGrant (H : Hyp G) (dt : D t = 6) (tx : A t x) (dx : D x = 4)
    (e : Across G t x) :
    (∑ h ∈ F t, grant G t h) + 60 ≤ ((F t).card + (B t).card) * 60 ∧
    ((B t).card ≤ 1 → (∑ h ∈ F t, grant G t h) + 30 ≤ (F t).card * 60) := by
  obtain ⟨u,y,du,tu,ntu,ux,dy,xy,ty,uy⟩ := e
  obtain ⟨a,b,ta,tb,ua,ub,da,db,ab⟩ := path_savings H dt du tu ntu dx tx ux dy xy ty uy
  have ga := sixShared dt du tu ta ua
  have gb := sixShared dt du tu tb ub
  have save : (∑ h ∈ F t, grant G t h) +
      (if a ∈ F t then 30 else 0) + (if b ∈ F t then 30 else 0) ≤ (F t).card * 60 := by
    have hh : ∑ h ∈ F t, (grant G t h + (if h = a then 30 else 0) +
        (if h = b then 30 else 0)) ≤ (F t).card * 60 := by
      apply sumCap
      intro h mh
      have := sixGrant dt h
      split_ifs <;> grind
    simpa [sum_add_distrib,sum_ite_eq'] using hh
  have aux : (if a ∈ B t then 1 else 0) + (if b ∈ B t then 1 else 0) ≤ (B t).card := by
    have hh : ∑ h ∈ B t, ((if h = a then 1 else 0) + (if h = b then 1 else 0)) ≤ (B t).card * 1 := by
      apply sumCap
      intro h _
      split_ifs <;> grind
    simpa [sum_add_distrib,sum_ite_eq'] using hh
  simp only [memBig,memFive,ta,tb,true_and] at save aux
  split_ifs at save aux <;> omega

lemma rateCap (G : SimpleGraph V) [DecidableRel G.Adj] (t x : V) : sixRate G t x ≤ 120 := by
  unfold sixRate
  split_ifs <;> omega

lemma extraNeeds (e : Extra G t x) : Across G t x ∨ Beside G t x := by
  rcases e with ⟨a,_⟩|⟨_,u,du,tu,ux⟩
  · exact .inl a
  exact .inr ⟨u,du.ge,by omega,tu,ux⟩

lemma Hyp.extraMiddle (H : Hyp G) (dt : D t = 6) (lt : (L t).card = 4)
    (th : A t h) (dh : D h = 5) (mx : x ∈ L t) (e : Extra G t x) :
    2 ≤ (L x).card := by
  obtain ⟨tx,dx⟩ := memLow.mp mx
  rcases e with ⟨_,m⟩|⟨m|⟨pos,out,a,ax,S,oct,as'⟩,u,du,tu,ux⟩
  · exact m
  · exact m
  obtain ⟨y,my⟩ := card_pos.mp pos
  obtain ⟨xy,dy⟩ := memLow.mp my
  exact (no_common_exit H dt du tu lt th dh dx tx ux xy dy S oct
    (fun yes => out ⟨S,oct,yes⟩) as' ax).elim

lemma Hyp.pathCost (H : Hyp G) (dt : D t = 6) (lt : (L t).card = 4)
    (th : A t h) (dh : D h = 5) (mx : x ∈ L t)
    (ac : Across G t x) (mid : 2 ≤ (L x).card) :
    (∑ x ∈ L t, sixRate G t x) ≤ 450 ∧
      ((B t).card = 0 → (∑ x ∈ L t, sixRate G t x) ≤ 420) := by
  obtain ⟨tx,dx⟩ := memLow.mp mx
  obtain ⟨u,_,du,tu,ntu,ux,_⟩ := ac
  obtain ⟨y,z,w,eq,ly,lz,free⟩ := path_middle H dt du tu ntu dx tx ux mid lt
  have low (i : V) (mi : i ∈ L t) (li : (L i).card ≤ 1) : sixRate G t i ≤ 105 := by
    have ne : ¬ Extra G t i := fun e => (by have := H.extraMiddle dt lt th dh mi e; omega)
    unfold sixRate
    split_ifs <;> omega
  have cy := low y (by rw [eq]; simp) ly
  have cz := low z (by rw [eq]; simp) lz
  have cx := rateCap G t x
  have cw := rateCap G t w
  have bound : (∑ x ∈ L t, sixRate G t x) ≤ sixRate G t x + sixRate G t y + sixRate G t z + sixRate G t w := by
    rw [eq]
    have ne : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
      rw [eq] at lt
      simp only [card_insert_eq_ite,card_singleton,mem_insert,mem_singleton] at lt
      split_ifs at lt <;> grind
    simp [ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2.1,ne.2.2.2.2.2,add_assoc]
  refine ⟨by omega,?_⟩
  intro none
  have absent : ¬ (Across G t w ∨ Beside G t w) := by
    rintro (⟨v,i,_,_,_,_,di,wi,ti,_⟩|⟨v,dv,_,tv,_⟩)
    · exact free i (memLow.mpr ⟨ti,di⟩) wi
    have := hasLarge tv dv
    omega
  have ne : ¬ Extra G t w := fun e => absent (extraNeeds e)
  have lw : sixRate G t w ≤ 90 := by simp [sixRate,ne,absent,lt]
  omega

lemma Hyp.sideCost (H : Hyp G) (dt : D t = 6) (lt : (L t).card = 4)
    (th : A t h) (dh : D h = 5) (bt : (B t).card ≤ 1)
    (no : ∀ i ∈ L t, Across G t i → ¬ 2 ≤ (L i).card)
    (du : D u = 6) (tu : A t u) :
    (∑ x ∈ L t, sixRate G t x) ≤ 435 ∧
      ((∀ i ∈ L t, ¬ Across G t i) → (∑ x ∈ L t, sixRate G t x) ≤ 420) := by
  have unique (v : V) (dv : 6 ≤ D v) (tv : A t v) : v = u := by
    by_contra ne
    have e : 1 < (B t).card := one_lt_card.mpr
      ⟨v,memBig.mpr ⟨tv,dv⟩,u,memBig.mpr ⟨tu,du.ge⟩,ne⟩
    omega
  have inc (i : V) (mi : i ∈ L t) (e : Extra G t i) : A u i ∧ 2 ≤ (L i).card := by
    refine ⟨?_,H.extraMiddle dt lt th dh mi e⟩
    rcases e with ⟨ac,m⟩|⟨_,v,dv,tv,vi⟩
    · exact (no i mi ac m).elim
    exact unique v dv.ge tv ▸ vi
  have count := common_middle_limit H dt du tu lt th dh
  have bound := common_limit H dt du tu lt th dh
  constructor
  · have aux : (∑ x ∈ L t, sixRate G t x) ≤ (∑ _ ∈ L t, 105) +
        ((L t).filter fun i => A u i ∧ 2 ≤ (L i).card).card * 15 := by
      rw [indic,sum_mul,← sum_add_distrib]
      apply sum_le_sum
      intro i mi
      have := inc i mi
      unfold sixRate
      split_ifs <;> grind
    simp only [sum_const,smul_eq_mul] at aux
    omega
  intro none
  have aux : (∑ x ∈ L t, sixRate G t x) ≤ (∑ _ ∈ L t, 90) +
      ((L t).filter (A u)).card * 15 +
      ((L t).filter fun i => A u i ∧ 2 ≤ (L i).card).card * 15 := by
    simp only [indic,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i mi
    have := inc i mi
    have see : Across G t i ∨ Beside G t i → A u i := by
      rintro (e|⟨v,dv,_,tv,vi⟩)
      · exact (none i mi e).elim
      exact unique v dv tv ▸ vi
    unfold sixRate
    split_ifs <;> grind
  simp only [sum_const,smul_eq_mul] at aux
  omega
theorem six_budget (H : Hyp G) (dt : D t = 6) : spent G t ≤ 480 := by
  have parts := splitDegree H t
  have cap := H.six dt
  unfold spent
  by_cases ex : Exceptional G t
  · have eq := ex.2
    have cg : ∑ h ∈ F t, grant G t h ≤ (F t).card * 0 :=
      sumCap (fun i _ => by simp [grant,dt,ex])
    have cl : ∑ x ∈ L t, largeRate G t x ≤ (L t).card * 96 :=
      sumCap (fun i _ => by simp [largeRate,dt,ex])
    omega
  have smallT : (L t).card ≤ 4 := by unfold Exceptional at ex; omega
  simp only [largeRate,dt,show ¬ 8 ≤ 6 by decide,show (6:ℕ) ≠ 7 by decide,ex,ite_false]
  have cg : ∑ h ∈ F t, grant G t h ≤ (F t).card * 60 :=
    sumCap (fun i _ => sixGrant dt i)
  have cl : ∑ x ∈ L t, sixRate G t x ≤ (L t).card * 120 :=
    sumCap (fun i _ => rateCap G t i)
  have save (i : V) (mi : i ∈ L t) (e : Across G t i) :=
    H.acrossGrant dt (memLow.mp mi).1 (memLow.mp mi).2 e
  have base (i : V) (na : ¬ Across G t i) (empty : (B t).card = 0) :
      sixRate G t i ≤ if (L t).card ≤ 3 then 100 else 90 := by
    have nb : ¬ Beside G t i := by
      rintro ⟨v,dv,_,tv,_⟩
      have := hasLarge tv dv
      omega
    have ne : ¬ Extra G t i := fun e => by have := extraNeeds e; tauto
    simp [sixRate,na,nb,ne]
  by_cases low : (L t).card ≤ 3
  · by_cases hit : ∃ i ∈ L t, Across G t i
    · obtain ⟨i,mi,e⟩ := hit
      have := (save i mi e).1
      omega
    by_cases empty : (B t).card = 0
    · have bound : ∑ x ∈ L t, sixRate G t x ≤ (L t).card * 100 :=
        sumCap (fun i mi => by simpa [low] using base i (fun e => hit ⟨i,mi,e⟩) empty)
      omega
    omega
  have lt : (L t).card = 4 := by omega
  by_cases bf : (F t).card = 0
  · omega
  have bt : (B t).card ≤ 1 := by omega
  obtain ⟨h,mh⟩ := card_pos.mp (Nat.pos_of_ne_zero bf)
  obtain ⟨th,dh⟩ := memFive.mp mh
  by_cases mid : ∃ i ∈ L t, Across G t i ∧ 2 ≤ (L i).card
  · obtain ⟨i,mi,ac,m⟩ := mid
    obtain ⟨b,c⟩ := H.pathCost dt lt th dh mi ac m
    obtain ⟨d,e⟩ := save i mi ac
    have := e bt
    by_cases none : (B t).card = 0
    · have := c none
      omega
    omega
  have no (i : V) (mi : i ∈ L t) (e : Across G t i) : ¬ 2 ≤ (L i).card :=
    fun m => mid ⟨i,mi,e,m⟩
  by_cases six : ∃ u, A t u ∧ D u = 6
  · obtain ⟨u,tu,du⟩ := six
    have := hasLarge tu du.ge
    obtain ⟨b,c⟩ := H.sideCost dt lt th dh bt no du tu
    by_cases hit : ∃ i ∈ L t, Across G t i
    · obtain ⟨i,mi,e⟩ := hit
      have := (save i mi e).2 bt
      omega
    have := c (fun i mi e => hit ⟨i,mi,e⟩)
    omega
  have bound : ∑ x ∈ L t, sixRate G t x ≤ (L t).card * 105 := by
    apply sumCap
    intro i mi
    have ne : ¬ Extra G t i := by
      rintro (⟨ac,m⟩|⟨_,u,du,tu,_⟩)
      · exact no i mi ac m
      exact six ⟨u,tu,du⟩
    unfold sixRate
    split_ifs <;> omega
  by_cases empty : (B t).card = 0
  · by_cases hit : ∃ i ∈ L t, Across G t i
    · obtain ⟨i,mi,e⟩ := hit
      have := (save i mi e).1
      omega
    have bound' : ∑ x ∈ L t, sixRate G t x ≤ (L t).card * 90 :=
      sumCap (fun i mi => by simpa [lt] using base i (fun e => hit ⟨i,mi,e⟩) empty)
    omega
  omega

theorem large_budget (H : Hyp G) (dt : 6 ≤ D t) :
    1680 + spent G t ≤ 360 * D t := by
  by_cases low : D t = 6
  · have := six_budget H low
    omega
  unfold spent
  have parts := splitDegree H t
  by_cases big : 8 ≤ D t
  · have cg : ∑ h ∈ F t, grant G t h ≤ (F t).card * 150 :=
      sumCap (fun i _ => by simp [grant,big])
    have cl : ∑ x ∈ L t, largeRate G t x ≤ (L t).card * 150 :=
      sumCap (fun i _ => by simp [largeRate,big])
    omega
  have seven : D t = 7 := by omega
  have cg : ∑ h ∈ F t, grant G t h ≤ (F t).card * 120 :=
    sumCap (fun i _ => by simp [grant,seven])
  by_cases ex : ∃ u, A t u ∧ Exceptional G u
  · have cl : ∑ x ∈ L t, largeRate G t x ≤ (L t).card * 144 :=
      sumCap (fun i _ => by simp [largeRate,seven,ex])
    obtain ⟨u,tu,eu⟩ := ex
    have := hasLarge tu eu.1.ge
    have := seven_beside_exception H eu tu.symm seven
    omega
  by_cases pos : 0 < (B t).card
  · have cl : ∑ x ∈ L t, largeRate G t x ≤ (L t).card * 135 :=
      sumCap (fun i _ => by simp [largeRate,seven,ex,pos])
    omega
  have cl : ∑ x ∈ L t, largeRate G t x ≤ (L t).card * 120 :=
    sumCap (fun i _ => by simp [largeRate,seven,ex,pos])
  omega

theorem five_receipt_full (H : Hyp G) (dh : D h = 5) (ht : A h t) (dt : 6 ≤ D t) :
    (if 8 ≤ D t then 150 else if 7 ≤ D t then 120 else 60) ≤
    ∑ i ∈ large G h, grant G i h := by
  have ok (i : V) (mi : i ∈ B h) : ¬ Exceptional G i := by
    intro ex
    have := exceptional_high H ex (memBig.mp mi).1.symm dh.ge
    omega
  have mt := memBig.mpr ⟨ht,dt⟩
  have enough : grant G t h ≤ ∑ i ∈ B h, grant G i h :=
    single_le_sum (f:=fun i => grant G i h) (fun _ _ => Nat.zero_le _) mt
  by_cases many : 2 ≤ (B h).card
  · have total : (B h).card * 30 ≤ ∑ i ∈ B h, grant G i h := by
      have aux : (∑ _ ∈ B h, 30) ≤ ∑ i ∈ B h, grant G i h := by
        apply sum_le_sum
        intro i mi
        have := ok i mi
        unfold grant
        split_ifs <;> omega
      simpa using aux
    rw [grant] at enough
    split_ifs at enough ⊢ <;> omega
  have := ok t mt
  rw [grant] at enough
  split_ifs at enough ⊢ <;> omega

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
noncomputable section
open Classical
variable (G)

def AboveSix (h : Fin n) : Prop := ∃ t, G.Adj h t ∧ 7 ≤ G.degree t

def Reservation (h x : Fin n) : Prop :=
  Pure G x ∧ ¬ Special G x ∧
    ∃ y a b, G.Adj x y ∧ G.degree y = 4 ∧ ¬ G.Adj h y ∧
      G.degree a = 5 ∧ G.degree b = 5 ∧ G.Adj x a ∧ G.Adj x b ∧
      G.Adj a y ∧ G.Adj b y ∧ a ≠ b

def SquareNeed (h x : Fin n) : Prop :=
  ∃ y b t u, G.degree y = 4 ∧ G.degree b = 5 ∧ G.degree t = 6 ∧ G.degree u = 5 ∧
    G.Adj b x ∧ G.Adj t x ∧ G.Adj x y ∧ G.Adj y b ∧ G.Adj t y ∧ G.Adj y u ∧
    G.Adj h b ∧ G.Adj h t ∧ G.Adj b u ∧ G.Adj t u ∧ u ≠ h ∧
    ¬ G.Adj h y ∧ (lows G b).card = 3

def income (x : Fin n) : ℕ := ∑ t ∈ large G x, largeRate G t x

def Whole (h : Fin n) : Prop :=
  (lows G h).card = 2 ∧ 0 < (large G h).card ∧
  ∃ x ∈ lows G h, ∃ y ∈ lows G h, x ≠ y ∧ 100 ≤ income G x ∧ 200 ≤ income G y

def Paired (h x : Fin n) : Prop := ∃ y ∈ lows G h, G.Adj x y

def Favored (x : Fin n) : Prop :=
  2 ≤ (lows G x).card ∨ (HasExit G x ∧ 0 < (large G x).card)

def Joined (h x : Fin n) : Prop :=
  ∃ y ∈ lows G h, G.Adj x y ∧
    ∃ b, G.degree b = 5 ∧ b ≠ h ∧ G.Adj b x ∧ G.Adj b y ∧ (lows G b).card = 3

def Discount (h x : Fin n) : Prop :=
  ∃ y ∈ lows G h, G.Adj x y ∧ 2 ≤ (lows G y).card

def twoFee (h x : Fin n) : ℕ :=
  if Whole G h then if 200 ≤ income G x then 40 else 140
  else if AboveSix G h then 120
  else if 0 < (large G h).card then
    if SquareNeed G h x then 110 else if ∃ y ∈ lows G h, SquareNeed G h y then 70 else 90
  else if Reservation G h x then 90 else if ∃ y ∈ lows G h, Reservation G h y then 30 else 60

def threeFee (h x : Fin n) : ℕ :=
  if AboveSix G h then
    if Favored G x ∧ Paired G h x then 120
    else if Paired G h x ∧ ¬ ∃ y ∈ lows G h, G.Adj x y ∧ Favored G y then 90 else 60
  else if 0 < (large G h).card then
    if Joined G h x then 75 else if ∃ y ∈ lows G h, Joined G h y then 30 else 60
  else 40

def fourFee (h x : Fin n) : ℕ :=
  if 2 ≤ (lows G x).card then 90 else if Discount G h x then 45 else 60

def fee (h x : Fin n) : ℕ :=
  if (lows G h).card ≤ 1 then 120
  else if (lows G h).card = 2 then twoFee G h x
  else if (lows G h).card = 3 then threeFee G h x else fourFee G h x

def gifts (x : Fin n) : ℕ :=
  ∑ h ∈ fives G x, if Grouped G h then 0 else fee G h x

def Covered (x : Fin n) : Prop := 240 ≤ income G x + gifts G x

end
open Classical
local notation "F" => fives G

lemma pairEq {s : Finset V} (size : s.card = 2) (mx : x ∈ s) (my : y ∈ s) (xy : x ≠ y) :
    s = {x,y} := by
  exact (eq_of_subset_of_card_le (show ({x,y} : Finset V) ⊆ s from insert_subset mx (singleton_subset_iff.mpr my))
    (by simp [size,xy])).symm

lemma Hyp.reservedOther (H : Hyp G) (dh : D h = 5) (mx : x ∈ L h)
    (res : Reservation G h x) (mz : z ∈ L h) (zx : z ≠ x) :
    (L z).card < 2 ∧ ¬ Pure G z := by
  obtain ⟨hx,dx⟩ := memLow.mp mx
  obtain ⟨hz,dz⟩ := memLow.mp mz
  obtain ⟨pure,ns,y,a,b,xy,dy,nhy,da,db,xa,xb,ay,by',ab⟩ := res
  exact (private_five H dx pure ns dh hx xy dy nhy da db xa xb ay by' ab).2 z hz dz zx

lemma Hyp.needOther (H : Hyp G) (dh : D h = 5) (lh : (L h).card = 2)
    (mx : x ∈ L h) (req : SquareNeed G h x) (mz : z ∈ L h) (zx : z ≠ x) :
    ¬ SquareNeed G h z ∧ ¬ Pure G z ∧ ¬ Paired G h z := by
  obtain ⟨hx,dx⟩ := memLow.mp mx
  obtain ⟨hz,dz⟩ := memLow.mp mz
  obtain ⟨y,b,t,u,dy,db,dt,du,bx,tx,xy,yb,ty,yu,hb,ht,bu,tu,uh,nhy,lb⟩ := req
  have zy : z ≠ y := by logic
  obtain ⟨_,np,miss,_⟩ := other_low H dx dy dz dh db dt du hx bx tx xy yb ty yu hb ht bu tu uh hz zx zy lh lb
  refine ⟨?_,np,?_⟩
  · rintro ⟨w,g,s,r,dw,dg,ds,_,gz,sz,zw,_,_,_,hg,_⟩
    exact (other_square H dx dy dz dh db dt du hx bx tx xy yb ty yu hb ht bu tu uh hz zx zy lh lb
      dg ds dw gz sz zw hg.ne.symm).1 hg
  rintro ⟨w,mw,zw⟩
  obtain ⟨hw,dw⟩ := memLow.mp mw
  exact miss w zw dw hw

lemma Hyp.costTwo (H : Hyp G) (dh : D h = 5) (lh : (L h).card = 2) :
    (∑ x ∈ L h, twoFee G h x) ≤
      if AboveSix G h then 240 else if 0 < (B h).card then 180 else 120 := by
  by_cases w : Whole G h
  · obtain ⟨_,pos,x,mx,y,my,xy,_,rich⟩ := id w
    rw [pairEq lh mx my xy,sum_pair xy]
    simp only [twoFee,ite_eq_left w,ite_eq_left rich,ite_eq_left pos]
    split_ifs <;> omega
  obtain ⟨x,mx,y,my,xy⟩ := one_lt_card.mp (show 1 < (L h).card by omega)
  have nr : Reservation G h x → ¬ Reservation G h y :=
    fun a b => (H.reservedOther dh mx a my xy.symm).2 b.1
  have ns : SquareNeed G h x → ¬ SquareNeed G h y :=
    fun a => (H.needOther dh lh mx a my xy.symm).1
  rw [pairEq lh mx my xy,sum_pair xy]
  by_cases big : AboveSix G h
  · simp [twoFee,w,big]
  by_cases pos : 0 < (B h).card
  · simp only [twoFee,ite_eq_right w,ite_eq_right big,ite_eq_left pos]
    by_cases req : ∃ z ∈ L h, SquareNeed G h z
    · simp only [ite_eq_left req]
      split_ifs <;> grind
    have a : ¬ SquareNeed G h x := fun e => req ⟨x,mx,e⟩
    have b : ¬ SquareNeed G h y := fun e => req ⟨y,my,e⟩
    simp [a,b,req]
  simp only [twoFee,ite_eq_right w,ite_eq_right big,ite_eq_right pos]
  by_cases req : ∃ z ∈ L h, Reservation G h z
  · simp only [ite_eq_left req]
    split_ifs <;> grind
  have a : ¬ Reservation G h x := fun e => req ⟨x,mx,e⟩
  have b : ¬ Reservation G h y := fun e => req ⟨y,my,e⟩
  simp [a,b,req]

lemma Hyp.noExitPair (H : Hyp G) (dh : D h = 5) (out : ¬ Grouped G h)
    (mx : x ∈ L h) (my : y ∈ L h) (xy : A x y)
    (ex : HasExit G x) (pos : 0 < (B x).card) : ¬ Favored G y := by
  obtain ⟨hx,dx⟩ := memLow.mp mx
  obtain ⟨hy,dy⟩ := memLow.mp my
  obtain ⟨no,b,bx,S,oct,bs⟩ := ex
  obtain ⟨t,mt⟩ := card_pos.mp pos
  obtain ⟨xt,dt⟩ := memBig.mp mt
  have bh : b ≠ h := fun e => out ⟨S,oct,e ▸ bs⟩
  obtain ⟨ht,_,ty,ly,⟨u,yu,hu,tu,du⟩,_⟩ := exit_contact H dx dy xy S oct
    (fun xs => no ⟨S,oct,xs⟩) bs bx dh hx dt xt.symm bh
  have ry := full4 dy xy.symm hy.symm ty.symm yu (by logic)
  rintro (m|⟨⟨ny,a,ay,T,ot,as'⟩,_⟩)
  · omega
  have iso := (H.exitLow ot (fun ys => ny ⟨T,ot,ys⟩) dy as' ay).2.2
  have ax := iso x xy.symm
  have ah := iso h hy.symm
  have at' := iso t ty.symm
  have nt : a ≠ x := fun e => no ⟨T,ot,e ▸ as'⟩
  logic

lemma Hyp.notBoth (H : Hyp G) (dh : D h = 5) (out : ¬ Grouped G h)
    (mx : x ∈ L h) (my : y ∈ L h) (xy : A x y) (fx : Favored G x) : ¬ Favored G y := by
  intro fy
  rcases fx with mx'|⟨ex,pos⟩
  · rcases fy with my'|⟨ey,pos⟩
    · obtain ⟨hx,dx⟩ := memLow.mp mx
      obtain ⟨hy,dy⟩ := memLow.mp my
      obtain ⟨p,mp,np⟩ := more mx' {y} (by simp)
      obtain ⟨xp,dp⟩ := memLow.mp mp
      have := fewLow xy.symm dx (H.pairLow dh dx dy dp hx hy xy xp (by simpa [ne_comm] using np))
      omega
    exact H.noExitPair dh out my mx xy.symm ey pos (.inl mx')
  exact H.noExitPair dh out mx my xy ex pos fy

lemma Hyp.thirdSingle (H : Hyp G) (dh : D h = 5) (lh : (L h).card = 3)
    (mx : x ∈ L h) (my : y ∈ L h) (xy : A x y) :
    ∃ z ∈ L h, z ≠ x ∧ z ≠ y ∧ L h = {x,y,z} ∧ ¬ Paired G h z := by
  obtain ⟨z,mz,nz⟩ := more lh.ge {x,y} (by small)
  simp only [mem_insert,mem_singleton,not_or] at nz
  have eq : L h = {x,y,z} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset mx (insert_subset my (singleton_subset_iff.mpr mz)))
    simp [lh,xy.ne,Ne.symm nz.1,Ne.symm nz.2,card_insert_of_notMem]
  refine ⟨z,mz,nz.1,nz.2,eq,?_⟩
  obtain ⟨hx,dx⟩ := memLow.mp mx
  obtain ⟨hy,dy⟩ := memLow.mp my
  obtain ⟨hz,dz⟩ := memLow.mp mz
  rintro ⟨w,mw,zw⟩
  rw [eq] at mw
  simp only [mem_insert,mem_singleton] at mw
  have nx := H.path dh dy dx dz hy hx hz xy.symm
  have ny := H.path dh dx dy dz hx hy hz xy
  logic

lemma Hyp.costThree (H : Hyp G) (dh : D h = 5) (out : ¬ Grouped G h)
    (lh : (L h).card = 3) :
    (∑ x ∈ L h, threeFee G h x) ≤
      if AboveSix G h then 240 else if 0 < (B h).card then 180 else 120 := by
  by_cases big : AboveSix G h
  · rw [ite_eq_left big]
    by_cases pair : ∃ x ∈ L h, Paired G h x
    · obtain ⟨x,mx,y,my,xy⟩ := pair
      obtain ⟨z,_,zx,zy,eq,np⟩ := H.thirdSingle dh lh mx my xy
      have px : Paired G h x := ⟨y,my,xy⟩
      have py : Paired G h y := ⟨x,mx,xy.symm⟩
      have one := H.notBoth dh out mx my xy
      have yes (e : Favored G x) : ∃ i ∈ L h, A y i ∧ Favored G i := ⟨x,mx,xy.symm,e⟩
      have yes' (e : Favored G y) : ∃ i ∈ L h, A x i ∧ Favored G i := ⟨y,my,xy,e⟩
      rw [eq,sum_insert (by simp [xy.ne,zx.symm]),sum_pair zy.symm]
      simp [threeFee,big,px,py,np]
      split_ifs <;> grind
    have aux : ∑ x ∈ L h, threeFee G h x ≤ (L h).card * 60 := by
      apply sumCap
      intro i mi
      have no : ¬ Paired G h i := fun e => pair ⟨i,mi,e⟩
      simp [threeFee,big,no]
    omega
  rw [ite_eq_right big]
  by_cases pos : 0 < (B h).card
  · rw [ite_eq_left pos]
    by_cases both : ∃ i ∈ L h, Joined G h i
    · obtain ⟨x,mx,y,my,xy,_⟩ := id both
      obtain ⟨z,_,zx,zy,eq,np⟩ := H.thirdSingle dh lh mx my xy
      have nj : ¬ Joined G h z := by
        rintro ⟨i,mi,zi,_⟩
        exact np ⟨i,mi,zi⟩
      rw [eq,sum_insert (by simp [xy.ne,zx.symm]),sum_pair zy.symm]
      simp only [threeFee,ite_eq_right big,ite_eq_left pos,ite_eq_left both,ite_eq_right nj]
      split_ifs <;> omega
    have aux : ∑ x ∈ L h, threeFee G h x ≤ (L h).card * 60 := by
      apply sumCap
      intro i mi
      have no : ¬ Joined G h i := fun e => both ⟨i,mi,e⟩
      simp [threeFee,big,pos,both,no]
    omega
  simp [threeFee,big,pos,lh]

lemma Hyp.costFour (H : Hyp G) (dh : D h = 5) (lh : (L h).card = 4) :
    (∑ x ∈ L h, fourFee G h x) ≤ 120 + ∑ t ∈ B h, grant G t h := by
  let S := (L h).filter fun i => 2 ≤ (L i).card
  let T := (L h).filter fun i => ¬ 2 ≤ (L i).card ∧ Discount G h i
  have sel (x : V) (mx : x ∈ S) : ∃ y ∈ T, A x y := by
    obtain ⟨mx,m⟩ := mem_filter.mp mx
    obtain ⟨hx,dx⟩ := memLow.mp mx
    obtain ⟨y,_,_,hy,xy,_,dy,_,_,ey,_⟩ := H.mPair dh dx hx m (by omega)
    exact ⟨y,mem_filter.mpr ⟨memLow.mpr ⟨hy,dy⟩,by omega,x,mx,xy.symm,m⟩,xy⟩
  let f (x : V) := if hx : x ∈ S then (sel x hx).choose else x
  have ok (x : V) (hx : x ∈ S) : f x ∈ T ∧ A x (f x) := by
    simp only [f,dite_eq_left hx]
    exact (sel x hx).choose_spec
  have c : S.card ≤ T.card := by
    apply card_le_card_of_injOn f (fun x hx => (ok x hx).1)
    intro x hx z hz e
    obtain ⟨hy,xy⟩ := ok x hx
    have zy : A z (f x) := e.symm ▸ (ok z hz).2
    obtain ⟨ax,dx⟩ := memLow.mp (mem_filter.mp (show x ∈ S from hx)).1
    obtain ⟨az,dz⟩ := memLow.mp (mem_filter.mp (show z ∈ S from hz)).1
    obtain ⟨ay,dy⟩ := memLow.mp (mem_filter.mp hy).1
    by_contra ne
    exact H.path dh dx dy dz ax ay az xy zy.symm ne
  have sub : T ⊆ L h \ S := by
    intro i mi
    obtain ⟨mh,no,_⟩ := mem_filter.mp mi
    exact mem_sdiff.mpr ⟨mh,fun e => no (mem_filter.mp e).2⟩
  have ct := card_le_card sub
  rw [card_sdiff_of_subset (show S ⊆ L h from filter_subset _ _)] at ct
  have aux : (∑ x ∈ L h, fourFee G h x) + T.card * 15 ≤
      (∑ _ ∈ L h, 60) + S.card * 30 := by
    simp only [S,T,indic,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold fourFee
    split_ifs <;> grind
  simp only [sum_const,smul_eq_mul] at aux
  by_cases empty : S.card = 0
  · obtain ⟨t,ht,dt⟩ := H.fourSeven dh lh
    have := five_receipt_full H dh ht (by omega)
    split_ifs at this <;> omega
  obtain ⟨i,mi⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
  obtain ⟨mi,m⟩ := mem_filter.mp mi
  obtain ⟨hi,di⟩ := memLow.mp mi
  obtain ⟨t,ht,dt⟩ := four_with_middle H dh lh di hi m
  have := five_receipt_full H dh ht (by omega)
  split_ifs at this
  omega
theorem five_budget (H : Hyp G) (dh : D h = 5) (out : ¬ Grouped G h) :
    (∑ x ∈ L h, fee G h x) ≤ 120 + ∑ t ∈ large G h, grant G t h := by
  have cap := (H.atFive dh).1
  have bound : (if AboveSix G h then 240 else if 0 < (B h).card then 180 else 120)
      ≤ 120 + ∑ t ∈ B h, grant G t h := by
    split
    · rename_i yes
      obtain ⟨t,ht,dt⟩ := yes
      have := five_receipt_full H dh ht (by omega)
      split_ifs at this <;> omega
    split
    · rename_i pos
      obtain ⟨t,mt⟩ := card_pos.mp pos
      obtain ⟨ht,dt⟩ := memBig.mp mt
      have := five_receipt_full H dh ht dt
      split_ifs at this <;> omega
    omega
  by_cases one : (L h).card ≤ 1
  · simp only [fee,ite_eq_left one,sum_const,smul_eq_mul]
    omega
  by_cases two : (L h).card = 2
  · simp only [fee,ite_eq_right one,ite_eq_left two]
    exact (H.costTwo dh two).trans bound
  by_cases three : (L h).card = 3
  · simp only [fee,ite_eq_right one,ite_eq_right two,ite_eq_left three]
    exact (H.costThree dh out three).trans bound
  simp only [fee,ite_eq_right one,ite_eq_right two,ite_eq_right three]
  exact H.costFour dh (by omega)

lemma giftOne (dh : D h = 5) (out : ¬ Grouped G h) (hx : A h x) :
    fee G h x ≤ gifts G x := by
  have mh := memFive.mpr ⟨hx.symm,dh⟩
  simpa [out,gifts] using single_le_sum (f:=fun h => if Grouped G h then 0 else fee G h x)
    (fun _ _ => Nat.zero_le _) mh

theorem whole_covered (dh : D h = 5) (out : ¬ Grouped G h) (whole : Whole G h)
    (dx : D x = 4) (hx : A h x) : Covered G x := by
  obtain ⟨lh,_,i,mi,j,mj,ij,a,b⟩ := id whole
  have mx := memLow.mpr ⟨hx,dx⟩
  rw [pairEq lh mi mj ij] at mx
  have inc : 100 ≤ income G x := by simp only [mem_insert,mem_singleton] at mx; grind
  have := giftOne dh out hx
  simp only [fee,lh,twoFee,ite_eq_left whole,show ¬ (2:ℕ) ≤ 1 by decide,ite_false,ite_true] at this
  unfold Covered
  split_ifs at this <;> omega

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
open Classical
local notation "F" => fives G

lemma incomeOne (dt : 6 ≤ D t) (tx : A t x) : largeRate G t x ≤ income G x :=
  single_le_sum (f:=fun i => largeRate G i x) (fun _ _ => Nat.zero_le _) (memBig.mpr ⟨tx.symm,dt⟩)

lemma incomeTwo (dt : 6 ≤ D t) (du : 6 ≤ D u) (tx : A t x) (ux : A u x) (tu : t ≠ u) :
    largeRate G t x + largeRate G u x ≤ income G x := by
  have sub : ({t,u} : Finset V) ⊆ B x :=
    insert_subset (memBig.mpr ⟨tx.symm,dt⟩) (singleton_subset_iff.mpr (memBig.mpr ⟨ux.symm,du⟩))
  simpa only [income,sum_pair tu] using sum_le_sum_of_subset_of_nonneg (f:=fun i => largeRate G i x)
    sub (fun _ _ _ => Nat.zero_le _)

lemma incomeThree (dt : 6 ≤ D t) (du : 6 ≤ D u) (dv : 6 ≤ D v)
    (tx : A t x) (ux : A u x) (vx : A v x) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v) :
    largeRate G t x + (largeRate G u x + largeRate G v x) ≤ income G x := by
  have sub : ({t,u,v} : Finset V) ⊆ B x := insert_subset (memBig.mpr ⟨tx.symm,dt⟩)
    (insert_subset (memBig.mpr ⟨ux.symm,du⟩) (singleton_subset_iff.mpr (memBig.mpr ⟨vx.symm,dv⟩)))
  simpa [income,tu,tv,uv] using sum_le_sum_of_subset_of_nonneg (f:=fun i => largeRate G i x)
    sub (fun _ _ _ => Nat.zero_le _)

lemma giftTwo (dh : D h = 5) (dg : D g = 5) (oh : ¬ Grouped G h) (og : ¬ Grouped G g)
    (hx : A h x) (gx : A g x) (hg : h ≠ g) :
    fee G h x + fee G g x ≤ gifts G x := by
  have sub : ({h,g} : Finset V) ⊆ F x := insert_subset (memFive.mpr ⟨hx.symm,dh⟩)
    (singleton_subset_iff.mpr (memFive.mpr ⟨gx.symm,dg⟩))
  simpa [gifts,hg,oh,og] using sum_le_sum_of_subset_of_nonneg
    (f:=fun i => if Grouped G i then 0 else fee G i x) sub (fun _ _ _ => Nat.zero_le _)

lemma giftThree (dh : D h = 5) (dg : D g = 5) (db : D b = 5)
    (oh : ¬ Grouped G h) (og : ¬ Grouped G g) (ob : ¬ Grouped G b)
    (hx : A h x) (gx : A g x) (bx : A b x) (hg : h ≠ g) (hb : h ≠ b) (gb : g ≠ b) :
    fee G h x + (fee G g x + fee G b x) ≤ gifts G x := by
  have sub : ({h,g,b} : Finset V) ⊆ F x := insert_subset (memFive.mpr ⟨hx.symm,dh⟩)
    (insert_subset (memFive.mpr ⟨gx.symm,dg⟩)
      (singleton_subset_iff.mpr (memFive.mpr ⟨bx.symm,db⟩)))
  simpa [gifts,hg,hb,gb,oh,og,ob] using sum_le_sum_of_subset_of_nonneg
    (f:=fun i => if Grouped G i then 0 else fee G i x) sub (fun _ _ _ => Nat.zero_le _)

lemma Hyp.freeAt (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x) (hx : A h x)
    (ax : A a x) (ha : A h a) : ¬ Grouped G h := by
  rintro ⟨S,oct,hs⟩
  exact (H.exitLow oct (fun xs => out ⟨S,oct,xs⟩) dx hs hx).2.2 a ax.symm ha

lemma baseRate (G : SimpleGraph V) [DecidableRel G.Adj] (t x : V) : 90 ≤ largeRate G t x := by
  unfold largeRate sixRate
  split_ifs <;> omega

lemma highRate (dt : 7 ≤ D t) (x : V) : 120 ≤ largeRate G t x := by
  unfold largeRate
  split_ifs <;> omega

lemma topRate (dt : 8 ≤ D t) (x : V) : 150 ≤ largeRate G t x := by simp [largeRate,dt]

lemma shortRate (dt : D t = 6) (lt : (L t).card ≤ 3) (x : V) : 100 ≤ largeRate G t x := by
  unfold largeRate sixRate Exceptional
  split_ifs <;> omega

lemma sideRate (dt : D t = 6) (ok : ¬ Exceptional G t)
    (yes : Across G t x ∨ Beside G t x) : 105 ≤ largeRate G t x := by
  unfold largeRate sixRate
  split_ifs <;> omega

lemma extraRate (dt : D t = 6) (ok : ¬ Exceptional G t)
    (yes : Extra G t x) : 120 ≤ largeRate G t x := by simp [largeRate,dt,ok,sixRate,yes]

lemma Hyp.together (H : Hyp G) (dt : D t = 6) (du : 6 ≤ D u) (tu : A t u)
    (tx : A t x) (_ux : A u x) : 100 ≤ largeRate G u x := by
  by_cases six : D u = 6
  · have ok : ¬ Exceptional G u := fun e => by have := exceptional_high H e tu.symm (by omega); omega
    have := sideRate six ok (.inr ⟨t,dt.ge,by omega,tu.symm,tx⟩ : Across G u x ∨ Beside G u x)
    omega
  have := highRate (by omega : 7 ≤ D u) x
  omega

lemma Hyp.wholePair (H : Hyp G) (dx : D x = 4) (dy : D y = 4) (dh : D h = 5)
    (dt : D t = 6) (du : 6 ≤ D u) (out : ¬ Grouped G x)
    (hx : A h x) (hy : A h y) (xy : A x y) (ht : A h t)
    (tx : A t x) (ty : A t y) (uy : A u y) (tu : A t u)
    (lh : (L h).card = 2) (lt : (L t).card ≤ 3) : Covered G x := by
  have oh := H.freeAt dx out hx tx ht
  have inc : 100 ≤ income G x := (shortRate dt lt x).trans (incomeOne dt.ge tx)
  have rich : 200 ≤ income G y := by
    have := H.together dt du tu ty uy
    have := shortRate dt lt y
    have := incomeTwo dt.ge du ty uy tu.ne
    omega
  exact whole_covered dh oh ⟨lh,hasLarge ht dt.ge,x,memLow.mpr ⟨hx,dx⟩,y,
    memLow.mpr ⟨hy,dy⟩,xy.ne,inc,rich⟩ dx hx

lemma adjacentRich (dt : 6 ≤ D t) (du : 6 ≤ D u) (tu : A t u)
    (tx : A t x) (ux : A u x)
    (prem : 2 ≤ (L x).card ∨ (0 < (L x).card ∧ HasExit G x))
    (H : Hyp G) : Covered G x := by
  have part := incomeTwo dt du tx ux tu.ne
  have bound (i j : V) (di : 6 ≤ D i) (dj : 6 ≤ D j) (ij : A i j) (jx : A j x) :
      (Exceptional G i → 96 ≤ largeRate G i x ∧ 144 ≤ largeRate G j x) ∧
      (¬ Exceptional G i → D i = 6 → D j ≤ 7 → 105 ≤ largeRate G i x) ∧
      (¬ Exceptional G i → D i = 6 → D j = 6 → 120 ≤ largeRate G i x) ∧
      (7 ≤ D i → 135 ≤ largeRate G i x) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro e
      have := exceptional_high H e ij (by omega)
      have ex : ∃ u, A j u ∧ Exceptional G u := ⟨i,ij.symm,e⟩
      constructor <;> unfold largeRate <;> split_ifs <;> omega
    · intro ok six cap
      exact sideRate six ok (.inr ⟨j,dj,cap,ij,jx⟩)
    · intro ok six six'
      exact extraRate six ok (.inr ⟨prem,j,six',ij,jx⟩)
    intro high
    have := hasLarge ij dj
    unfold largeRate
    split_ifs <;> omega
  have b := bound t u dt du tu ux
  have c := bound u t du dt tu.symm tx
  have topT (d : 8 ≤ D t) := topRate d x
  have topU (d : 8 ≤ D u) := topRate d x
  have := baseRate G t x
  have := baseRate G u x
  unfold Covered
  by_cases et : Exceptional G t
  · obtain ⟨a,d⟩ := b.1 et
    omega
  by_cases eu : Exceptional G u
  · obtain ⟨a,d⟩ := c.1 eu
    omega
  by_cases ht : 8 ≤ D t
  · have := topT ht
    omega
  by_cases hu : 8 ≤ D u
  · have := topU hu
    omega
  by_cases st : D t = 6
  · by_cases su : D u = 6
    · have := b.2.2.1 et st su
      have := c.2.2.1 eu su st
      omega
    have := b.2.1 et st (by omega)
    have := c.2.2.2 (by omega)
    omega
  have := b.2.2.2 (by omega)
  by_cases su : D u = 6
  · have := c.2.1 eu su (by omega)
    omega
  have := c.2.2.2 (by omega)
  omega

lemma Hyp.middleLarge (H : Hyp G) (dx : D x = 4) (m : 2 ≤ (L x).card)
    (dt : 6 ≤ D t) (du : 6 ≤ D u) (tu : t ≠ u) (tx : A t x) (ux : A u x) : Covered G x := by
  by_cases adj : A t u
  · exact adjacentRich dt du adj tx ux (.inl m) H
  have bound (i j : V) (di : 6 ≤ D i) (dj : 6 ≤ D j) (ij : i ≠ j)
      (no : ¬ A i j) (ix : A i x) (jx : A j x) : 120 ≤ largeRate G i x := by
    by_cases six : D i = 6
    · have ok : ¬ Exceptional G i := fun e => no (H.sixMeet dx m e ix jx (by omega) ij.symm)
      obtain ⟨y,_,xy,_,dy,_⟩ := getTwo m
      obtain ⟨iy,jy⟩ := middle_spread H six dj ij no dx ix jx m y xy dy
      exact extraRate six ok (.inl ⟨⟨j,y,dj,ij,no,jx,dy,xy,iy,jy⟩,m⟩)
    exact highRate (by omega) x
  have := bound t u dt du tu adj tx ux
  have := bound u t du dt tu.symm (by logic) ux tx
  have := incomeTwo dt du tx ux tu
  unfold Covered
  omega

lemma Hyp.middleFive (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (m : 2 ≤ (L x).card) (dh : D h = 5) (hx : A h x) : Covered G x := by
  obtain ⟨t,ht,xt,dt,_⟩ := H.fromM dh dx hx m
  have oh := H.freeAt dx out hx xt.symm ht
  by_cases six : D t = 6
  · obtain ⟨i,j,xi,xj,di,dj,ij⟩ := getTwo m
    have rx := full4 dx hx.symm xt xi xj (by logic)
    have matched (a b : V) (xa : A x a) (xb : A x b) (da : D a = 4) (db : D b = 4)
        (ba : b ≠ a) (ha : A h a) : Covered G x := by
      obtain ⟨_,at',lh,lt,u,au,du,_,tu⟩ :=
        middle_six_pair H dh six dx da db hx ha xa xb ba xt
      exact H.wholePair dx da dh six du out hx ha xa ht xt.symm at'.symm au.symm tu lh lt
    by_cases hi : A h i
    · exact matched i j xi xj di dj ij.symm hi
    by_cases hj : A h j
    · exact matched j i xj xi dj di ij hj
    obtain ⟨P,hP,sP⟩ := H.nr x
    have no := hP.peel h t (by logic)
    obtain ⟨ti,e,tj⟩ := hP.tri (a:=t) (b:=i) (c:=j) (by grind)
    exact (H.noLowSix six dx di dj xt ti.symm tj.symm xi xj e).elim
  by_cases w : Whole G h
  · exact whole_covered dh oh w dx hx
  have big : AboveSix G h := ⟨t,ht,by omega⟩
  have money := giftOne dh oh hx
  have inc := incomeOne dt xt.symm
  have rate := highRate (by omega : 7 ≤ D t) x
  have cap := (H.atFive dh).1
  unfold Covered
  by_cases four : (L h).card = 4
  · obtain ⟨u,hu,du⟩ := four_with_middle H dh four dx hx m
    have ut := highUnique dh four hu (by omega) ht (by omega)
    subst u
    have := topRate du x
    simp [fee,four,fourFee,m] at money
    omega
  by_cases three : (L h).card = 3
  · obtain ⟨y,_,_,hy,xy,_,dy,_⟩ := H.mPair dh dx hx m three.ge
    have pair : Paired G h x := ⟨y,memLow.mpr ⟨hy,dy⟩,xy⟩
    have fav : Favored G x := .inl m
    simp [fee,three,threeFee,big,fav,pair] at money
    omega
  simp only [fee,twoFee,ite_eq_right w,ite_eq_left big] at money
  split_ifs at money <;> omega

theorem middle_covered (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (mx : 2 ≤ (L x).card) : Covered G x := by
  obtain ⟨a,b,xa,xb,da,db,ab⟩ := getTwo mx
  obtain ⟨t,xt,ta,tb⟩ := extra2 (by omega : 2 < D x) xa xb
  obtain ⟨u,xu,ua,ub,ut⟩ := extra3 (by omega : 3 < D x) xa xb xt
  have dt : D t ≠ 4 := fun e => H.three dx da db e xa xb xt ab ta.symm tb.symm
  have du : D u ≠ 4 := fun e => H.three dx da db e xa xb xu ab ua.symm ub.symm
  by_cases ft : D t = 5
  · exact H.middleFive dx out mx ft xt.symm
  by_cases fu : D u = 5
  · exact H.middleFive dx out mx fu xu.symm
  have := H.min t
  have := H.min u
  exact H.middleLarge dx mx (by omega) (by omega) ut.symm xt.symm xu.symm

theorem discount_covered (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (dh : D h = 5) (hx : A h x) (lh : (L h).card = 4) (cut : Discount G h x) :
    Covered G x := by
  obtain ⟨y,my,xy,m⟩ := id cut
  obtain ⟨hy,dy⟩ := memLow.mp my
  obtain ⟨p,mp,np⟩ := more m {x} (by simp)
  obtain ⟨yp,dp⟩ := memLow.mp mp
  have px : p ≠ x := by simpa using np
  obtain ⟨t,ht,yt,xt,dt,_⟩ := H.matchedPays dh dy dx dp hy hx xy.symm yp px.symm
  obtain ⟨v,hv,dv⟩ := four_with_middle H dh lh dy hy m
  have vt := highUnique dh lh hv (by omega) ht (by omega)
  subst v
  obtain ⟨u,xu,uh,ut,uy,pu,_,_,_,tu⟩ :=
    H.exits dh lh dy dx hy hx xy.symm ht yt xt (by omega) yp (by logic) px (by logic)
  have du : D u ≠ 4 := fun e => uy (H.pairLow dh dy dx dp hy hx xy.symm yp px.symm u xu e)
  have ry := full4 dy hy.symm xy.symm yt yp (by logic)
  have rx := full4 dx hx.symm xy xt xu (by logic)
  have oh := H.freeAt dx out hx xt.symm ht
  have ou := H.freeAt dx out xu.symm xt.symm tu.symm
  have fh : 45 ≤ fee G h x := by
    simp only [fee,lh,fourFee]
    split_ifs <;> omega
  have high := topRate dv x
  by_cases five : D u = 5
  · by_cases whole : Whole G u
    · exact whole_covered five ou whole dx xu.symm
    have big : AboveSix G u := ⟨t,tu.symm,by omega⟩
    have nd : ¬ Discount G u x := by
      rintro ⟨i,mi,xi,_⟩
      obtain ⟨ui,di⟩ := memLow.mp mi
      logic
    have fu : 60 ≤ fee G u x := by
      simp only [fee,twoFee,threeFee,fourFee,ite_eq_right whole,ite_eq_left big,ite_eq_right nd]
      split_ifs <;> omega
    have := giftTwo dh five oh ou hx xu.symm uh.symm
    have := incomeOne dt xt.symm
    unfold Covered
    omega
  have := H.min u
  have := incomeTwo dt (by omega) xt.symm xu.symm ut.symm
  have := baseRate G u x
  unfold Covered
  omega

theorem missed_covered (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (dh : D h = 5) (dt : D t = 6) (dy : D y = 4) (db : 5 ≤ D b)
    (hx : A h x) (hy : A h y) (ht : A h t) (xy : A x y) (tx : A t x)
    (ty : A t y) (bx : A b x) (bt : b ≠ t) (ntb : ¬ A t b) : Covered G x := by
  obtain ⟨_,lh,lt,u,_,yu,du,_,tu,_⟩ :=
    isolated_six_pair H dh dt dx dy db bt hx hy ht xy tx.symm ty.symm bx.symm ntb
  exact H.wholePair dx dy dh dt du out hx hy xy ht tx ty yu.symm tu lh lt

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
open Classical
local notation "F" => fives G

structure Short (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Prop where
  hyp : Hyp G
  low : G.degree x = 4
  out : ¬ Grouped G x
  unpaid : ¬ Covered G x

lemma Short.lt (c : Short G x) : income G x + gifts G x < 240 :=
  Nat.lt_of_not_ge c.unpaid

lemma Short.noWhole (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) : ¬ Whole G h := fun w => c.unpaid (whole_covered dh oh w c.low hx)

lemma Short.four (c : Short G x) (dh : D h = 5) (hx : A h x) (lh : (L h).card = 4) :
    60 ≤ fee G h x := by
  have nd : ¬ Discount G h x := fun e => c.unpaid (discount_covered c.hyp c.low c.out dh hx lh e)
  simp [fee,lh,fourFee,nd]
  split <;> omega

lemma feeOne (lh : (L h).card ≤ 1) (x : V) : fee G h x = 120 := by simp [fee,lh]

lemma feeTwo (lh : (L h).card = 2) (x : V) : fee G h x = twoFee G h x := by simp [fee,lh]

lemma feeThree (lh : (L h).card = 3) (x : V) : fee G h x = threeFee G h x := by simp [fee,lh]

lemma feeBase (G : SimpleGraph V) [DecidableRel G.Adj] (h x : V) : 30 ≤ fee G h x := by
  unfold fee
  split
  · decide
  split
  · unfold twoFee
    split_ifs <;> omega
  split
  · unfold threeFee
    split_ifs <;> omega
  unfold fourFee
  split_ifs <;> omega

lemma Short.twoPlus (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) (lh : (L h).card = 2) (big : AboveSix G h) :
    fee G h x = 120 := by simp [fee,lh,twoFee,c.noWhole dh oh hx,big]

lemma Short.twoLarge (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) (lh : (L h).card = 2) (pos : 0 < (B h).card) :
    70 ≤ fee G h x := by
  simp only [feeTwo lh,twoFee,ite_eq_right (c.noWhole dh oh hx),ite_eq_left pos]
  split_ifs <;> omega

lemma Short.twoNinety (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) (lh : (L h).card = 2) (pos : 0 < (B h).card)
    (safe : ∀ i ∈ L h, SquareNeed G h i → i ≠ x → False) :
    90 ≤ fee G h x := by
  by_cases req : SquareNeed G h x
  · simp only [feeTwo lh,twoFee,ite_eq_right (c.noWhole dh oh hx),ite_eq_left pos,ite_eq_left req]
    split <;> omega
  have none : ¬ ∃ i ∈ L h, SquareNeed G h i := by
    rintro ⟨i,mi,e⟩
    exact safe i mi e (by grind)
  simp only [feeTwo lh,twoFee,ite_eq_right (c.noWhole dh oh hx),ite_eq_left pos,ite_eq_right none]
  split_ifs <;> omega

lemma Short.pairedTwo (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) (lh : (L h).card = 2) (pos : 0 < (B h).card)
    (pair : Paired G h x) : 90 ≤ fee G h x := by
  exact c.twoNinety dh oh hx lh pos (fun _ mi req ix =>
    (c.hyp.needOther dh lh mi req (memLow.mpr ⟨hx,c.low⟩) ix.symm).2.2 pair)

lemma Short.twoPlain (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) (lh : (L h).card = 2)
    (safe : ∀ i ∈ L h, Reservation G h i → i ≠ x → False) :
    60 ≤ fee G h x := by
  by_cases res : Reservation G h x
  · simp only [feeTwo lh,twoFee,ite_eq_right (c.noWhole dh oh hx),ite_eq_left res]
    split_ifs <;> omega
  have none : ¬ ∃ i ∈ L h, Reservation G h i := by
    rintro ⟨i,mi,e⟩
    exact safe i mi e (by grind)
  simp only [feeTwo lh,twoFee,ite_eq_right (c.noWhole dh oh hx),ite_eq_right none]
  split_ifs <;> omega

lemma Short.highFee (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) (big : AboveSix G h) : 60 ≤ fee G h x := by
  have := (c.hyp.atFive dh).1
  by_cases four : (L h).card = 4
  · exact c.four dh hx four
  simp only [fee,twoFee,threeFee,ite_eq_right (c.noWhole dh oh hx),ite_eq_left big]
  split_ifs <;> omega

lemma threeMatched (lh : (L h).card = 3) (big : AboveSix G h)
    (pair : Paired G h x) (no : ∀ y ∈ L h, A x y → ¬ Favored G y) :
    90 ≤ fee G h x := by
  have ne : ¬ ∃ y ∈ L h, A x y ∧ Favored G y := by
    rintro ⟨y,my,xy,e⟩
    exact no y my xy e
  simp [fee,lh,threeFee,big,pair,ne]
  split <;> omega

lemma threeBoth (lh : (L h).card = 3) (pos : 0 < (B h).card)
    (pair : Joined G h x) (high : AboveSix G h → 90 ≤ fee G h x) : 75 ≤ fee G h x := by
  by_cases e : AboveSix G h
  · have := high e
    omega
  simp [fee,lh,threeFee,e,pos,pair]

lemma Hyp.pureFree (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (pure : Pure G x) (hx : A h x) : ¬ Grouped G h := by
  rintro ⟨S,oct,hs⟩
  exact (H.exitLow oct (fun xs => out ⟨S,oct,xs⟩) dx hs hx).2.1 pure

lemma Short.pureFew (c : Short G x) (pure : Pure G x) (dh : D h = 5)
    (hx : A h x) (lh : (L h).card ≤ 2) : 60 ≤ fee G h x := by
  have oh := c.hyp.pureFree c.low c.out pure hx
  by_cases one : (L h).card ≤ 1
  · rw [feeOne one]
    decide
  exact c.twoPlain dh oh hx (by omega) (fun _ mi res ix =>
    (c.hyp.reservedOther dh mi res (memLow.mpr ⟨hx,c.low⟩) ix.symm).2 pure)

lemma Hyp.joinedAt (H : Hyp G) (dh : D h = 5) (lh : (L h).card = 3) (mx : x ∈ L h)
    (pair : Paired G h x) (somePair : ∃ i ∈ L h, Joined G h i) : Joined G h x := by
  obtain ⟨i,mi,j,mj,ij,e⟩ := somePair
  obtain ⟨z,_,_,_,eq,np⟩ := H.thirdSingle dh lh mi mj ij
  have two : x = i ∨ x = j := by
    rw [eq] at mx
    simp only [mem_insert,mem_singleton] at mx
    grind
  rcases two with rfl|rfl
  · exact ⟨j,mj,ij,e⟩
  obtain ⟨b,db,bh,bi,bj,lb⟩ := e
  exact ⟨i,mi,ij.symm,b,db,bh,bj,bi,lb⟩

lemma Short.sharedPrice (c : Short G x) (dh : D h = 5) (dg : D g = 5)
    (oh : ¬ Grouped G h) (hx : A h x) (hy : A h y) (gx : A g x) (gy : A g y)
    (hg : h ≠ g) (dy : D y = 4) (xy : A x y) (pos : 0 < (B h).card)
    (cap : (L h).card ≤ 3) (ny : ¬ Favored G y) :
    60 ≤ fee G h x ∧ ((L h).card = 2 → 90 ≤ fee G h x) ∧
      ((L h).card = 3 → (L g).card = 3 → 75 ≤ fee G h x) := by
  have pair : Paired G h x := ⟨y,memLow.mpr ⟨hy,dy⟩,xy⟩
  have two := twoLow hx c.low hy dy xy.ne
  by_cases eq : (L h).card = 2
  · have := c.pairedTwo dh oh hx eq pos pair
    omega
  have lh : (L h).card = 3 := by omega
  have high (big : AboveSix G h) : 90 ≤ fee G h x := by
    apply threeMatched lh big pair
    intro i mi xi
    obtain ⟨hi,di⟩ := memLow.mp mi
    have iy : i = y := by
      by_contra ne
      exact c.hyp.path dh di c.low dy hi hx hy xi.symm xy ne
    exact iy.symm ▸ ny
  refine ⟨?_,by omega,fun _ lg => threeBoth lh pos
    ⟨y,memLow.mpr ⟨hy,dy⟩,xy,g,dg,hg.symm,gx,gy,lg⟩ high⟩
  have allPairs := c.hyp.joinedAt dh lh (memLow.mpr ⟨hx,c.low⟩) pair
  by_cases big : AboveSix G h
  · have := high big
    omega
  simp only [feeThree lh,threeFee,ite_eq_right big,ite_eq_left pos]
  split_ifs <;> grind

lemma notGroupedHigh (dt : 6 ≤ D t) : ¬ Grouped G t := by
  rintro ⟨S,oct,ts⟩
  have := (oct.2.2 t ts).2
  omega

lemma Hyp.pairRegular (H : Hyp G) (dh : D h = 5) (dg : D g = 5)
    (oh : ¬ Grouped G h) (og : ¬ Grouped G g) (dx : D x = 4) (dy : D y = 4)
    (hx : A h x) (hy : A h y) (gx : A g x) (gy : A g y)
    (hg : h ≠ g) (xy : A x y) (yt : A y t) (dt : 6 ≤ D t) : ¬ Favored G y := by
  have ry := full4 dy xy.symm hy.symm gy.symm yt (by logic)
  have ly := fewLow xy.symm dx (by logic)
  rintro (m|⟨⟨out,b,by',ob⟩,_⟩)
  · omega
  have nx : b ≠ x := by
    intro e
    subst b
    obtain ⟨S,oct,xs⟩ := ob
    exact (H.exitLow oct (fun ys => out ⟨S,oct,ys⟩) dy xs xy).2.2 h hy.symm hx.symm
  have ot := notGroupedHigh dt
  logic

theorem pure_covered (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (pure : Pure G x) : Covered G x := by
  by_contra bad
  have c : Short G x := ⟨H,dx,out,bad⟩
  have lt := c.lt
  have ns : ¬ Special G x := fun e => out (H.specialOct dx e)
  obtain ⟨y,xy,dy,rest⟩ := id pure
  by_cases share : ∃ h, A h x ∧ A h y
  · obtain ⟨h,hx,hy⟩ := share
    have dh := rest h hx.symm hy.ne
    obtain ⟨a,xa,ya,ah⟩ := H.common dh dx dy hx hy xy
    have da := rest a xa ya.ne.symm
    obtain ⟨p,xp,ph,pa,py⟩ := extra3 (by omega : 3 < D x) hx.symm xa xy
    obtain ⟨t,yt,th,ta,tx⟩ := extra3 (by omega : 3 < D y) hy.symm ya xy.symm
    have dp := rest p xp py
    have nt := H.thirdHigh dy dx dh da xy.symm hy.symm ya ah.symm yt tx
    obtain ⟨_,pt,hp,ap,ht,at'⟩ := H.corners dh da ah.symm dx dy hx hy xa.symm ya.symm xy
      xp ph pa py yt th ta tx
    have rx := full4 dx hx.symm xa xy xp (by logic)
    have ry := full4 dy hy.symm ya xy.symm yt (by logic)
    have npy : ¬ A p y := by logic
    have dt : 6 ≤ D t := by
      have := H.min t
      by_contra! no
      apply ns
      refine ⟨p,xp,dp,pure,y,xy,dy,⟨x,xy.symm,dx,?_⟩,npy,?_⟩ <;> logic
    have oh := H.pureFree dx out pure hx
    have oa := H.pureFree dx out pure xa.symm
    have op := H.pureFree dx out pure xp.symm
    have ny := H.pairRegular dh da oh oa dx dy hx hy xa.symm ya.symm ah.symm xy yt dt
    have cap (i : V) (di : D i = 5) (ip : A i p) (it : A i t) : (L i).card ≤ 3 := by
      have := (H.atFive di).1
      by_contra! no
      exact pt (highUnique di (by omega) ip (by omega) it (by omega))
    obtain ⟨a1,a2,a3⟩ := c.sharedPrice dh da oh hx hy xa.symm ya.symm ah.symm dy xy
      (hasLarge ht dt) (cap h dh hp ht) ny
    obtain ⟨b1,b2,b3⟩ := c.sharedPrice da dh oa xa.symm ya.symm hx hy ah dy xy
      (hasLarge at' dt) (cap a da ap at') ny
    have high : 90 ≤ fee G p x := by
      have bound := (private_five H dx pure ns dp xp.symm xy dy npy dh da hx.symm xa hy ya.symm ah.symm).1
      have res : Reservation G p x := ⟨pure,ns,y,h,a,xy,dy,npy,dh,da,hx.symm,xa,hy,ya.symm,ah.symm⟩
      have no : ¬ ∃ i ∈ L p, SquareNeed G p i := by
        rintro ⟨i,mi,req⟩
        have ix : i ≠ x := by
          intro e
          subst i
          obtain ⟨_,_,s,_,_,_,ds,_,_,sx,_⟩ := req
          exact pure.small sx.symm ds.ge
        exact (H.needOther dp (by have := twoLow xp.symm dx (memLow.mp mi).1 (memLow.mp mi).2 ix.symm; omega)
          mi req (memLow.mpr ⟨xp.symm,dx⟩) ix.symm).2.1 pure
      simp only [fee,twoFee,ite_eq_right (c.noWhole dp op xp.symm),ite_eq_left res,ite_eq_right no]
      split_ifs <;> omega
    have sum := giftThree dp dh da op oh oa xp.symm hx xa.symm ph pa ah.symm
    have ha := cap h dh hp ht
    have aa := cap a da ap at'
    have := twoLow hx dx hy dy xy.ne
    have := twoLow xa.symm dx ya.symm dy xy.ne
    grind
  have other (i : V) (xi : A x i) (iy : i ≠ y) : D i = 5 ∧ ¬ A y i :=
    ⟨rest i xi iy,fun yi => share ⟨i,xi.symm,yi.symm⟩⟩
  obtain ⟨h,xh,dh,lh⟩ := unshared_endpoint H dx xy dy other
  obtain ⟨a,xa,ay,ah⟩ := extra2 (by omega : 2 < D x) xy xh
  obtain ⟨b,xb,by',bh,ba⟩ := extra3 (by omega : 3 < D x) xy xh xa
  have few (i : V) (xi : A x i) (iy : i ≠ y) : 60 ≤ fee G i x := by
    have di := rest i xi iy
    apply c.pureFew pure di xi.symm
    by_contra! m
    exact share ⟨i,xi.symm,H.force di dx xi.symm pure m xy dy⟩
  have := few a xa ay
  have := few b xb by'
  have := feeOne lh.le x
  have free := H.pureFree dx out pure (h:=h) xh.symm
  have := giftThree dh (rest a xa ay) (rest b xb by') free (H.pureFree dx out pure xa.symm)
    (H.pureFree dx out pure xb.symm) xh.symm xa.symm xb.symm ah.symm bh.symm ba.symm
  omega

lemma groupedExit (out : ¬ Grouped G x) (gb : Grouped G b) (bx : A b x) : D b = 5 := by
  obtain ⟨S,oct,bs⟩ := gb
  obtain ⟨ins,cap⟩ := oct.2.2 b bs
  have aux := card_sdiff_add_card_inter (N b) S
  rw [card_neighborFinset_eq_degree,ins] at aux
  have nx : x ∉ S := fun xs => out ⟨S,oct,xs⟩
  have mx : x ∈ N b \ S := by simp [mem_neighborFinset,bx,nx]
  have := card_pos.mpr ⟨x,mx⟩
  omega

lemma lowOnly (one : (L x).card = 1) (xy : A x y) (dy : D y = 4)
    (xz : A x z) (zy : z ≠ y) : D z ≠ 4 :=
  fun dz => by have := twoLow xz dz xy dy zy; omega

lemma Hyp.exitMixed (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (dy : D y = 4) (xy : A x y) (gb : Grouped G b) (bx : A b x)
    (dh : D h = 5) (hx : A h x) (bh : b ≠ h) (dt : 6 ≤ D t) (tx : A t x) :
    Covered G x := by
  have db := groupedExit out gb bx
  have ex : HasExit G x := ⟨out,b,bx,gb⟩
  obtain ⟨S,oct,bs⟩ := gb
  have nx : x ∉ S := fun xs => out ⟨S,oct,xs⟩
  obtain ⟨ht,hy,ty,_,_,cap,_⟩ := exit_contact H dx dy xy S oct nx bs bx dh hx dt tx bh
  have ntb := (H.exitLow oct nx dx bs bx).2.2 t tx.symm
  by_cases six : D t = 6
  · exact missed_covered H dx out dh six dy db.ge hx hy ht xy tx ty bx (by logic) (by logic)
  by_contra bad
  have c : Short G x := ⟨H,dx,out,bad⟩
  have oh := H.freeAt dx out hx tx ht
  have high : 7 ≤ D t := by omega
  have big : AboveSix G h := ⟨t,ht,high⟩
  have paid : fee G h x = 120 := by
    by_cases lh : (L h).card = 2
    · exact c.twoPlus dh oh hx lh big
    have := twoLow hx dx hy dy xy.ne
    have eq : (L h).card = 3 := by omega
    have pair : Paired G h x := ⟨y,memLow.mpr ⟨hy,dy⟩,xy⟩
    have fav : Favored G x := .inr ⟨ex,hasLarge tx.symm dt⟩
    simp [fee,eq,threeFee,big,pair,fav]
  have := highRate high x
  have := incomeOne dt tx
  have := giftOne dh oh hx
  have := c.lt
  omega

theorem exit_endpoint (H : Hyp G) (dx : D x = 4) (exit : HasExit G x)
    (one : (L x).card = 1) : Covered G x := by
  obtain ⟨out,b,bx,gb⟩ := id exit
  have db := groupedExit out gb bx
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < (L x).card by omega)
  obtain ⟨xy,dy⟩ := memLow.mp my
  obtain ⟨h,xh,hb,hy⟩ := extra2 (by omega : 2 < D x) bx.symm xy
  obtain ⟨t,xt,tb,ty,th⟩ := extra3 (by omega : 3 < D x) bx.symm xy xh
  have dh := lowOnly one xy dy xh hy
  have dt := lowOnly one xy dy xt ty
  have := H.min h
  have := H.min t
  have rx := full4 dx bx.symm xy xh xt (by logic)
  by_cases fh : D h = 5
  · by_cases ft : D t = 5
    · exact pure_covered H dx out ⟨y,xy,dy,by logic⟩
    exact H.exitMixed dx out dy xy gb bx fh xh.symm hb.symm (by omega) xt.symm
  by_cases ft : D t = 5
  · exact H.exitMixed dx out dy xy gb bx ft xt.symm tb.symm (by omega) xh.symm
  obtain ⟨S,oct,bs⟩ := gb
  have iso := (H.exitLow oct (fun xs => out ⟨S,oct,xs⟩) dx bs bx).2.2
  obtain ⟨P,hP,sP⟩ := H.nr x
  have ob := hP.peel b t (fun i pi e => (iso i (sP i pi) e).elim)
  have ht := (hP.tri (a:=h) (b:=t) (c:=y) (by grind)).1
  exact adjacentRich (by omega) (by omega) ht xh.symm xt.symm (.inr ⟨by omega,exit⟩) H

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
open Classical
local notation "F" => fives G

lemma Short.yShape (c : Short G z) (dg : D g = 5) (lg : (L g).card = 3)
    (gz : A g z) (dt : D t = 6) (gt : A g t) (low : fee G g z < 60) :
    ∃ b p q v, D b = 5 ∧ D p = 4 ∧ D q = 4 ∧ 5 ≤ D v ∧ g ≠ b ∧
      A g p ∧ A g q ∧ A b p ∧ A b q ∧ A p q ∧ A t p ∧ A v q ∧ v ≠ g ∧ v ≠ b ∧
      (L b).card = 3 ∧ z ≠ p ∧ z ≠ q ∧ A g v ∧ v ≠ t := by
  have pos := hasLarge gt dt.ge
  have somePair : (∃ i ∈ L g, Joined G g i) ∧ ¬ Joined G g z := by
    simp only [feeThree lg,threeFee,ite_eq_left pos] at low
    split_ifs at low <;> grind
  have np : ¬ Paired G g z := fun pair =>
    somePair.2 (c.hyp.joinedAt dg lg (memLow.mpr ⟨gz,c.low⟩) pair somePair.1)
  obtain ⟨p,mp,q,mq,pq,b,db,bg,bp,bq,lb⟩ := somePair.1
  have zp : z ≠ p := by
    intro e
    subst p
    exact np ⟨q,mq,pq⟩
  have zq : z ≠ q := by
    intro e
    subst q
    exact np ⟨p,mp,pq.symm⟩
  obtain ⟨gp,dp⟩ := memLow.mp mp
  obtain ⟨gq,dq⟩ := memLow.mp mq
  obtain ⟨u,pu,ug,ub,uq⟩ := extra3 (by omega : 3 < D p) gp.symm bp.symm pq
  obtain ⟨v,qv,vg,vb,vp⟩ := extra3 (by omega : 3 < D q) gq.symm bq.symm pq.symm
  have du : 5 ≤ D u := by
    have := c.hyp.thirdHigh dp dq dg db pq gp.symm bp.symm bg.symm pu uq
    have := c.hyp.min u
    omega
  have dv : 5 ≤ D v := by
    have := c.hyp.thirdHigh dq dp dg db pq.symm gq.symm bq.symm bg.symm qv vp
    have := c.hyp.min v
    omega
  obtain ⟨_,uv,gu,_,gv,_⟩ := c.hyp.corners dg db bg.symm dp dq gp gq bp bq pq pu ug ub uq qv vg vb vp
  have dz := c.low
  have rg := full5 dg gp gq gz gu gv (by logic)
  by_cases ut : u = t
  · subst u
    exact ⟨b,p,q,v,db,dp,dq,dv,bg.symm,gp,gq,bp,bq,pq,pu.symm,qv.symm,vg,vb,lb,zp,zq,gv,uv.symm⟩
  have vt : v = t := by logic
  subst v
  exact ⟨b,q,p,u,db,dq,dp,du,bg.symm,gq,gp,bq,bp,pq.symm,qv.symm,pu.symm,ug,ub,lb,zq,zp,gu,uv⟩

lemma Short.squareElse (c : Short G z) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hz : A h z) (lh : (L h).card = 2) (pos : 0 < (B h).card)
    (low : fee G h z < 90) (dg : D g = 5) (ds : D s = 6) (dw : D w = 4)
    (gz : A g z) (sz : A s z) (zw : A z w) (gh : g ≠ h) :
    ¬ A h g ∧ A g w ∧ A s w ∧ A g s ∧ (L g).card ≤ 2 := by
  by_contra no
  apply (Nat.not_le_of_gt low)
  apply c.twoNinety dh oh hz lh pos
  rintro x mx ⟨y,b,t,u,dy,db,dt,du,bx,tx,xy,yb,ty,yu,hb,ht,bu,tu,uh,nhy,lb⟩ xz
  obtain ⟨hx,dx⟩ := memLow.mp mx
  exact no (other_square c.hyp dx dy c.low dh db dt du hx bx tx xy yb ty yu hb ht bu tu uh hz
    xz.symm (by logic) lh lb dg ds dw gz sz zw gh)

lemma Short.pairedThree (c : Short G x) (dh : D h = 5) (hx : A h x)
    (lh : (L h).card = 3) (pair : Paired G h x) (pos : 0 < (B h).card) :
    60 ≤ fee G h x := by
  have both := c.hyp.joinedAt dh lh (memLow.mpr ⟨hx,c.low⟩) pair
  simp only [feeThree lh,threeFee,ite_eq_left pos]
  split_ifs <;> grind

lemma Short.pairedPlain (c : Short G x) (dh : D h = 5) (oh : ¬ Grouped G h)
    (hx : A h x) (lh : (L h).card = 2) (hy : A h y) (dy : D y = 4)
    (xy : A x y) (yt : A y t) (dt : 6 ≤ D t) : 60 ≤ fee G h x := by
  apply c.twoPlain dh oh hx lh
  intro i mi res ix
  rw [pairEq lh (memLow.mpr ⟨hx,c.low⟩) (memLow.mpr ⟨hy,dy⟩) xy.ne] at mi
  have iy : i = y := by simpa [ix] using mi
  subst i
  exact res.1.small yt dt

lemma Short.missedHigh (c : Short G x) (dh : D h = 5) (dg : D g = 5) (dy : D y = 4)
    (hx : A h x) (gx : A g x) (tx : A t x) (xy : A x y)
    (hg : h ≠ g) (oh : ¬ Grouped G h) (og : ¬ Grouped G g)
    (dt : 7 ≤ D t) (ngt : ¬ A g t) : False := by
  have H := c.hyp
  have dx := c.low
  have largeT : 6 ≤ D t := by omega
  obtain ⟨ht,ty,cases⟩ := missed_large H dx dy xy dh dg largeT hg hx gx tx ngt
  have big : AboveSix G h := ⟨t,ht,dt⟩
  have high := c.highFee dh oh hx big
  have bound : fee G h x + fee G g x < 120 := by
    have := highRate dt x
    have := incomeOne largeT tx
    have := giftTwo dh dg oh og hx gx hg
    have := c.lt
    omega
  have many : 3 ≤ (L h).card := by
    by_contra! smallL
    by_cases lh : (L h).card = 2
    · have := c.twoPlus dh oh hx lh big
      omega
    have := feeOne (by omega : (L h).card ≤ 1) x
    omega
  rcases cases with hy|⟨_,gy,_,_,_,_,_,_,_,_,rest⟩
  · obtain ⟨lh,ly⟩ := missed_partner H dx dy xy dh dg largeT hg hx gx tx ngt hy many
    have ny : ¬ Favored G y := by
      rintro (m|⟨⟨out,b,by',S,oct,bs⟩,pos⟩)
      · omega
      have nx : y ∉ S := fun ys => out ⟨S,oct,ys⟩
      have bh : b ≠ h := fun e => oh ⟨S,oct,e ▸ bs⟩
      obtain ⟨_,_,_,_,⟨u,xu,_,tu,du⟩,_⟩ :=
        exit_contact H dy dx xy.symm S oct nx bs by' dh hy largeT ty bh
      have rx := full4 dx hx.symm gx.symm tx.symm xy (by logic)
      logic
    have up : 90 ≤ fee G h x := by
      apply threeMatched lh big ⟨y,memLow.mpr ⟨hy,dy⟩,xy⟩
      intro i mi xi
      obtain ⟨hi,di⟩ := memLow.mp mi
      have iy : i = y := by
        by_contra ne
        exact H.path dh di dx dy hi hx hy xi.symm xy ne
      exact iy.symm ▸ ny
    have := feeBase G g x
    omega
  have := c.pairedPlain dg og gx (rest many).1 gy dy xy ty.symm largeT
  omega

lemma Short.missedOrdinary (c : Short G x) (dh : D h = 5) (dg : D g = 5) (dy : D y = 4)
    (hx : A h x) (gx : A g x) (tx : A t x) (xy : A x y)
    (hg : h ≠ g) (oh : ¬ Grouped G h) (og : ¬ Grouped G g)
    (dt : D t = 6) (ngt : ¬ A g t) : False := by
  have H := c.hyp
  have dx := c.low
  obtain ⟨ht,ty,cases⟩ := missed_large H dx dy xy dh dg dt.ge hg hx gx tx ngt
  have nhy : ¬ A h y := fun hy => c.unpaid
    (missed_covered H dx c.out dh dt dy dg.ge hx hy ht xy tx ty gx (by logic) (by logic))
  obtain ⟨ehg,gy,_,u,yu,du,gu,tu,uh,lg,few⟩ := cases.resolve_left nhy
  have bound : fee G h x + fee G g x < 150 := by
    have := baseRate G t x
    have := incomeOne dt.ge tx
    have := giftTwo dh dg oh og hx gx hg
    have := c.lt
    omega
  have lh : (L h).card = 2 := by
    have no : ¬ 3 ≤ (L h).card := fun m => by have := (few m).2; omega
    by_contra bad
    have := feeOne (by omega : (L h).card ≤ 1) x
    have := feeBase G g x
    omega
  have pos := hasLarge ht dt.ge
  have first : 90 ≤ fee G h x := by
    by_contra! no
    exact (c.squareElse dh oh hx lh pos no dg dt dy gx tx xy hg.symm).1 ehg
  rcases lg with two|three
  · have := c.pairedPlain dg og gx two gy dy xy ty.symm dt.ge
    omega
  have np : ¬ 0 < (B g).card := by
    intro e
    have := c.pairedThree dg gx three ⟨y,memLow.mpr ⟨gy,dy⟩,xy⟩ e
    omega
  have five : D u = 5 := by
    by_contra bad
    exact np (hasLarge gu (by omega))
  have req : SquareNeed G h x :=
    ⟨y,g,t,u,dy,dg,dt,five,gx,tx,xy,gy.symm,ty,yu,ehg,ht,gu,tu,uh,nhy,three⟩
  have need : 110 ≤ fee G h x := by
    simp only [feeTwo lh,twoFee,ite_eq_right (c.noWhole dh oh hx),ite_eq_left pos,ite_eq_left req]
    split <;> omega
  have last : 40 ≤ fee G g x := by
    simp only [feeThree three,threeFee,ite_eq_right np]
    split_ifs <;> omega
  omega

lemma Short.twoAtSix (c : Short G x) (dh : D h = 5) (dg : D g = 5) (dy : D y = 4)
    (hx : A h x) (gx : A g x) (tx : A t x) (xy : A x y)
    (hg : h ≠ g) (oh : ¬ Grouped G h) (og : ¬ Grouped G g)
    (dt : D t = 6) (ht : A h t) (gt : A g t) (lh : (L h).card = 2) : False := by
  have dx := c.low
  have H := c.hyp
  have bound : fee G h x + fee G g x < 150 := by
    have := baseRate G t x
    have := incomeOne dt.ge tx
    have := giftTwo dh dg oh og hx gx hg
    have := c.lt
    omega
  have pos := hasLarge ht dt.ge
  have pos' := hasLarge gt dt.ge
  have first := c.twoLarge dh oh hx lh pos
  have many : 2 ≤ (L g).card := by
    by_contra! no
    have := feeOne (by omega : (L g).card ≤ 1) x
    omega
  have last : 60 ≤ fee G g x := by
    by_contra! low
    have three : (L g).card = 3 := by
      have := (H.atFive dg).1
      have two := c.twoLarge dg og gx
      by_cases l : (L g).card = 2
      · have := two l pos'
        omega
      by_cases k : (L g).card = 4
      · have := c.four dg gx k
        omega
      omega
    obtain ⟨b,p,q,v,db,dp,dq,dv,gb,gp,gq,bp,bq,pq,tp,vq,vg,vb,lb,xp,xq,_⟩ :=
      c.yShape dg three gx dt gt low
    exact y_request H dg db dt dp dq dv gb gp gq bp bq pq tp vq vg vb lb dx gx tx xp xq dh hx hg lh dy xy
  obtain ⟨_,gy,_,_,cap⟩ := c.squareElse dh oh hx lh pos (by omega) dg dt dy gx tx xy hg.symm
  have := c.pairedTwo dg og gx (by omega) pos' ⟨y,memLow.mpr ⟨gy,dy⟩,xy⟩
  omega

lemma Hyp.capSix (H : Hyp G) (dh : D h = 5) (dt : D t = 6) (ht : A h t) :
    (L h).card ≤ 3 := by
  have := (H.atFive dh).1
  by_contra! no
  have four : (L h).card = 4 := by omega
  obtain ⟨u,hu,du⟩ := H.fourSeven dh four
  have := highUnique dh four hu (by omega) ht (by omega)
  logic

theorem two_five_endpoint (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (dh : D h = 5) (dg : D g = 5) (dy : D y = 4) (dt : 6 ≤ D t)
    (hx : A h x) (gx : A g x) (tx : A t x) (xy : A x y)
    (hg : h ≠ g) (oh : ¬ Grouped G h) (og : ¬ Grouped G g) : Covered G x := by
  by_contra unpaid
  have c : Short G x := ⟨H,dx,out,unpaid⟩
  have bound := giftTwo dh dg oh og hx gx hg
  have := incomeOne dt tx
  have := c.lt
  by_cases six : D t = 6
  · by_cases ht : A h t
    · by_cases gt : A g t
      · have high := baseRate G t x
        have nh : ¬ (L h).card ≤ 1 := by
          intro smallH
          have := feeOne smallH x
          have := feeBase G g x
          omega
        have ng : ¬ (L g).card ≤ 1 := by
          intro smallG
          have := feeOne smallG x
          have := feeBase G h x
          omega
        by_cases h2 : (L h).card = 2
        · exact c.twoAtSix dh dg dy hx gx tx xy hg oh og six ht gt h2
        by_cases g2 : (L g).card = 2
        · exact c.twoAtSix dg dh dy gx hx tx xy hg.symm og oh six gt ht g2
        have ch := H.capSix dh six ht
        have cg := H.capSix dg six gt
        have lh : (L h).card = 3 := by omega
        have lg : (L g).card = 3 := by omega
        obtain ⟨_,_,_,hy,gy⟩ := two_crowded H dh dg six dx dy lh lg hg hx gx tx.symm xy
        obtain ⟨u,yu,ux,uh,ug⟩ := extra3 (by omega : 3 < D y) xy.symm hy.symm gy.symm
        have du := H.thirdHigh dy dx dh dg xy.symm hy.symm gy.symm hg yu ux
        have ry := full4 dy xy.symm hy.symm gy.symm yu (by logic)
        have ny : ¬ Favored G y := by
          have ly := fewLow xy.symm dx (by logic)
          rintro (m|⟨ex,pos⟩)
          · omega
          obtain ⟨v,mv⟩ := card_pos.mp pos
          obtain ⟨yv,dv⟩ := memBig.mp mv
          have vu : v = u := by logic
          subst v
          exact H.pairRegular dh dg oh og dx dy hx hy gx gy hg xy yu dv (.inr ⟨ex,pos⟩)
        have a := (c.sharedPrice dh dg oh hx hy gx gy hg dy xy (hasLarge ht dt) ch ny).2.2 lh lg
        have b := (c.sharedPrice dg dh og gx gy hx hy hg.symm dy xy (hasLarge gt dt) cg ny).2.2 lg lh
        omega
      exact c.missedOrdinary dh dg dy hx gx tx xy hg oh og six gt
    exact c.missedOrdinary dg dh dy gx hx tx xy hg.symm og oh six ht
  have high : 7 ≤ D t := by omega
  by_cases ht : A h t
  · by_cases gt : A g t
    · have := highRate high x
      have := c.highFee dh oh hx ⟨t,ht,high⟩
      have := c.highFee dg og gx ⟨t,gt,high⟩
      omega
    exact c.missedHigh dh dg dy hx gx tx xy hg oh og high gt
  exact c.missedHigh dg dh dy gx hx tx xy hg.symm og oh high ht

theorem two_large_endpoint (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (dh : D h = 5) (dt : 6 ≤ D t) (du : 6 ≤ D u) (dy : D y = 4)
    (hx : A h x) (tx : A t x) (ux : A u x) (xy : A x y)
    (tu : t ≠ u) (oh : ¬ Grouped G h) : Covered G x := by
  by_contra unpaid
  have c : Short G x := ⟨H,dx,out,unpaid⟩
  have bound := giftOne dh oh hx
  have := c.lt
  have := feeBase G h x
  have := incomeTwo dt du tx ux tu
  have := baseRate G t x
  have := baseRate G u x
  have st : D t = 6 := by
    by_contra no
    have := highRate (by omega : 7 ≤ D t) x
    omega
  have su : D u = 6 := by
    by_contra no
    have := highRate (by omega : 7 ≤ D u) x
    omega
  have rx := full4 dx hx.symm tx.symm ux.symm xy (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have ok (a b : V) (da : D a = 6) (db : D b = 6) (ax : A a x) (bx : A b x) (ab : a ≠ b) :
      ¬ Exceptional G a := by
    intro e
    have row := full4 dx hx.symm ax.symm bx.symm xy (by logic)
    have nah : ¬ A a h := fun f => by have := exceptional_high H e f dh.ge; omega
    have nab : ¬ A a b := fun f => by have := exceptional_high H e f (by omega); omega
    have oa := hP.peel a y (by logic)
    obtain ⟨hb,by',hy⟩ := hP.tri (a:=h) (b:=b) (c:=y) (by grind)
    exact unpaid (missed_covered H dx out dh db dy (by omega) hx hy hb xy bx by' ax ab (by logic))
  have ot := ok t u st su tx ux tu
  have ou := ok u t su st ux tx tu.symm
  by_cases adj : A t u
  · have := sideRate st ot (.inr ⟨u,du,by omega,adj,ux⟩ : Across G t x ∨ Beside G t x)
    have := sideRate su ou (.inr ⟨t,dt,by omega,adj.symm,tx⟩ : Across G u x ∨ Beside G u x)
    omega
  have lh : 3 ≤ (L h).card := by
    by_contra! no
    by_cases few : (L h).card ≤ 1
    · have := feeOne few x
      omega
    have see : A h t ∨ A h u := by
      by_contra! neither
      have gone := hP.peel h y (by logic)
      exact adj (hP.tri (a:=t) (b:=u) (c:=y) (by grind)).1
    have pos : 0 < (B h).card := see.elim (fun a => hasLarge a dt) (fun a => hasLarge a du)
    have := c.twoLarge dh oh hx (by omega) pos
    omega
  obtain ⟨ty,uy⟩ := missed_hubs H st du tu adj dx tx ux su dh hx lh dy xy
  have := sideRate st ot (.inl ⟨u,y,du,tu,adj,ux,dy,xy,ty,uy⟩ : Across G t x ∨ Beside G t x)
  have := sideRate su ou (.inl ⟨t,y,dt,tu.symm,by logic,tx,dy,xy,uy,ty⟩ : Across G u x ∨ Beside G u x)
  omega

theorem endpoints (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (one : (L x).card = 1) : Covered G x := by
  by_cases exit : HasExit G x
  · exact exit_endpoint H dx exit one
  have free (i : V) (xi : A x i) : ¬ Grouped G i := fun gi => exit ⟨out,i,xi.symm,gi⟩
  obtain ⟨y,my⟩ := card_pos.mp (show 0 < (L x).card by omega)
  obtain ⟨xy,dy⟩ := memLow.mp my
  obtain ⟨a,xa,ay,_⟩ := extra2 (by omega : 2 < D x) xy xy
  obtain ⟨b,xb,by',ba⟩ := extra2 (by omega : 2 < D x) xy xa
  obtain ⟨d,xd,dy',da',db'⟩ := extra3 (by omega : 3 < D x) xy xa xb
  have rx := full4 dx xy xa xb xd (by logic)
  have ha := lowOnly one xy dy xa ay
  have hb := lowOnly one xy dy xb by'
  have hd := lowOnly one xy dy xd dy'
  have := H.min a
  have := H.min b
  have := H.min d
  have a0 := free a xa
  have b0 := free b xb
  have d0 := free d xd
  by_cases fa : D a = 5
  · by_cases fb : D b = 5
    · by_cases fd : D d = 5
      · exact pure_covered H dx out ⟨y,xy,dy,by logic⟩
      exact two_five_endpoint H dx out fa fb dy (by omega) xa.symm xb.symm xd.symm xy ba.symm a0 b0
    by_cases fd : D d = 5
    · exact two_five_endpoint H dx out fa fd dy (by omega) xa.symm xd.symm xb.symm xy da'.symm a0 d0
    exact two_large_endpoint H dx out fa (by omega) (by omega) dy xa.symm xb.symm xd.symm xy db'.symm a0
  by_cases fb : D b = 5
  · by_cases fd : D d = 5
    · exact two_five_endpoint H dx out fb fd dy (by omega) xb.symm xd.symm xa.symm xy db'.symm b0 d0
    exact two_large_endpoint H dx out fb (by omega) (by omega) dy xb.symm xa.symm xd.symm xy da'.symm b0
  by_cases fd : D d = 5
  · exact two_large_endpoint H dx out fd (by omega) (by omega) dy xd.symm xa.symm xb.symm xy ba.symm d0
  have := incomeThree (by omega) (by omega) (by omega) xa.symm xb.symm xd.symm ba.symm da'.symm db'.symm
  have := baseRate G a x
  have := baseRate G b x
  have := baseRate G d x
  unfold Covered
  omega

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
open Classical
local notation "F" => fives G

lemma Hyp.openThird (H : Hyp G) (dx : D x = 4) (high : ∀ i, A x i → 5 ≤ D i) (da : D a = 5) (db : D b = 5) (dc : D c = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (ab : A a b) (ac : A a c) (bc : A b c)
    (ka : 3 ≤ (L a).card) (kb : 3 ≤ (L b).card) :
    ∃ i j, A c i ∧ A c j ∧ D i = 4 ∧ D j = 4 ∧ A i j ∧ i ≠ x ∧ j ≠ x ∧ (A a i ∨ A b i) := by
  obtain ⟨la,ea⟩ := H.slots da ka db dc ab ac bc.ne
  obtain ⟨lb,eb⟩ := H.slots db kb da dc ab.symm bc ac.ne
  obtain ⟨P,hP,sub⟩ := H.ring a b
  have low (i : V) (pi : P i) (ic : i ≠ c) : D i = 4 := by
    obtain ⟨ia,ib,ai|bi⟩ := sub i pi
    · exact la i ai ib ic
    · exact lb i bi ia ic
  have paired (i : V) (pi : P i) (ic : i ≠ c) :
      A c i ∧ ∃ j, P j ∧ j ≠ c ∧ A i j := by
    have di := low i pi ic
    have cap : (L i).card < 2 := by
      rcases (sub _ pi).2.2 with ai|bi
      · exact ea _ ai di
      · exact eb _ bi di
    obtain ⟨u,v,pu,pv,uv,iu,iv⟩ := hP.2 i pi
    by_cases uc : u = c
    · exact ⟨by logic,v,pv,by logic,iv⟩
    by_cases vc : v = c
    · exact ⟨by logic,u,pu,uc,iu⟩
    exact (not_le.mpr cap (twoLow iu (low u pu uc) iv (low v pv vc) uv)).elim
  obtain ⟨i,pi,ic,_⟩ := hP.escape c c
  obtain ⟨ci,j,pj,jc,ij⟩ := paired i pi ic
  have di := low i pi ic
  have dj := low j pj jc
  have ix : i ≠ x := by rintro rfl; have := high _ ij; omega
  have jx : j ≠ x := by rintro rfl; have := high _ ij.symm; omega
  exact ⟨i,j,ci,(paired j pj jc).1,di,dj,ij,ix,jx,(sub _ pi).2.2⟩

lemma Hyp.openTwo (H : Hyp G) (dx : D x = 4) (high : ∀ i, A x i → 5 ≤ D i) (da : D a = 5) (db : D b = 5) (dc : D c = 5)
    (xa : A x a) (xb : A x b) (xc : A x c) (ab : A a b) (ac : A a c) (bc : A b c)
    (ka : 3 ≤ (L a).card) (kb : 3 ≤ (L b).card) : False := by
  obtain ⟨i,j,ci,cj,di,dj,ij,ix,jx,loc⟩ := H.openThird dx high da db dc xa xb xc ab ac bc ka kb
  have kc : 3 ≤ (L c).card := by
    have sub : ({i,j,x} : Finset V) ⊆ L c := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rw [memLow]
      logic
    have aux := card_le_card sub
    simpa [ix,jx,ij.ne] using aux
  have cap := (H.slots dc kc da db ac.symm bc.symm ab.ne).2 i ci di
  have stop (p q : V) (dp : D p = 5) (dq : D q = 5) (xp : A x p) (xq : A x q) (pc : A p c) (qc : A q c)
      (pq : A p q) (kq : 3 ≤ (L q).card) (pi : A p i) : False := by
    have npj := fun pj => H.noAdj dp dc di dj pi pj ci cj ij pc
    obtain ⟨u,v,pu,pv,du,dv,uv,ux,vx,_⟩ := H.openThird dx high dc dq dp xc xq xp qc.symm pc.symm pq.symm kc kq
    have rp := full5 dp xp.symm pc pq pu pv (by logic)
    have only (m : V) (im : A i m) (dm : D m = 4) : m = j := by
      by_contra ne
      exact not_le.mpr cap (twoLow im dm ij dj ne)
    have := rp _ pi
    logic
  rcases loc with ai|bi
  · exact stop a b da db xa xb ac bc ab kb ai
  exact stop b a db da xb xa bc ac ab.symm ka bi

lemma giftFour (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dd : D d = 5)
    (oa : ¬ Grouped G a) (ob : ¬ Grouped G b) (oc : ¬ Grouped G c) (od : ¬ Grouped G d)
    (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    fee G a x + (fee G b x + (fee G c x + fee G d x)) ≤ gifts G x := by
  have sub : ({a,b,c,d} : Finset V) ⊆ F x := insert_subset (memFive.mpr ⟨xa,da⟩)
    (insert_subset (memFive.mpr ⟨xb,db⟩) (insert_subset (memFive.mpr ⟨xc,dc⟩)
      (singleton_subset_iff.mpr (memFive.mpr ⟨xd,dd⟩))))
  rcases ne with ⟨ab,ac,ad,bc,bd,cd⟩
  simpa [gifts,ab,ac,ad,bc,bd,cd,oa,ob,oc,od] using sum_le_sum_of_subset_of_nonneg
    (f:=fun i => if Grouped G i then 0 else fee G i x) sub (fun _ _ _ => Nat.zero_le _)

lemma Short.reserveAway (s : Short G x) (dh : D h = 5) (hx : A h x)
    (da : D a = 5) (db : D b = 5) (ha : A h a) (hb : A h b) (ab : a ≠ b)
    (xa : A x a) (xb : A x b)
    (dk : D i = 5) (dl : D j = 5) (ak : A a i) (bl : A b j) (kh : i ≠ h) (lh : j ≠ h)
    (p : V) (mp : p ∈ L h) (res : Reservation G h p) (px : p ≠ x) : False := by
  have H := s.hyp
  have dx := s.low
  obtain ⟨hp,dp⟩ := memLow.mp mp
  obtain ⟨pure,ns,y,u,v,py,dy,nhy,du,dv,pu,pv,uy,vy,uv⟩ := res
  obtain ⟨t,yt,tp,tu,tv⟩ := extra3 (by omega : 3 < D y) py.symm uy.symm vy.symm
  have uh : u ≠ h := by logic
  have vh : v ≠ h := by logic
  obtain ⟨_,ht,uh',vh',ut,vt⟩ := H.corners du dv uv dp dy pu.symm uy pv.symm vy py hp.symm
    uh.symm vh.symm (by logic) yt tu tv tp
  have nt := H.thirdHigh dy dp du dv py.symm uy.symm vy.symm uv yt tp
  have rp := full4 dp hp.symm py pu pv (by logic)
  have ry := full4 dy py.symm uy.symm vy.symm yt (by logic)
  have dt : 6 ≤ D t := by
    have := H.min t
    by_contra! bad
    apply ns
    refine ⟨h,hp.symm,dh,pure,y,py,dy,⟨p,py.symm,dp,?_⟩,nhy,?_⟩ <;> logic
  have avoid (c d : V) (cd : A c d) (xc : A x c) (dd : D d = 5) (dh' : d ≠ h)
      (cp : A c p) (cy : A c y) (ct : A c t) (ch : A c h) (dc : D c = 5) : False := by
    have := full5 dc xc.symm cp cy ct ch (by logic) d cd
    logic
  have ua : u ≠ a := by
    rintro rfl
    exact avoid u i ak xa dk kh pu.symm uy ut uh' du
  have va : v ≠ a := by
    rintro rfl
    exact avoid v i ak xa dk kh pv.symm vy vt vh' dv
  have ub : u ≠ b := by
    rintro rfl
    exact avoid u j bl xb dl lh pu.symm uy ut uh' du
  have vb : v ≠ b := by
    rintro rfl
    exact avoid v j bl xb dl lh pv.symm vy vt vh' dv
  have := full5 dh hx hp ha hb uh'.symm (by logic) v vh'.symm
  logic

lemma Short.cyclePrice (s : Short G x) (dh : D h = 5) (hx : A h x)
    (da : D a = 5) (db : D b = 5) (ha : A h a) (hb : A h b) (ab : a ≠ b)
    (xa : A x a) (xb : A x b)
    (dk : D i = 5) (dl : D j = 5) (ak : A a i) (bl : A b j) (kh : i ≠ h) (lh : j ≠ h) :
    ¬ Grouped G h ∧ (L h).card ≤ 3 ∧ 40 ≤ fee G h x ∧
      ((L h).card ≤ 2 → 60 ≤ fee G h x) ∧ ((L h).card ≤ 1 → fee G h x = 120) := by
  have oh := s.hyp.freeAt s.low s.out hx xa.symm ha
  have cap : (L h).card ≤ 3 := by
    have := (s.hyp.atFive dh).1
    by_contra! no
    exact ab (highUnique dh (by omega) ha (by omega) hb (by omega))
  have few (l : (L h).card ≤ 2) : 60 ≤ fee G h x := by
    by_cases one : (L h).card ≤ 1
    · rw [feeOne one]
      decide
    exact s.twoPlain dh oh hx (by omega)
      (s.reserveAway dh hx da db ha hb ab xa xb dk dl ak bl kh lh)
  refine ⟨oh,cap,?_,few,fun one => feeOne one x⟩
  by_cases l : (L h).card ≤ 2
  · have := few l
    omega
  have three : (L h).card = 3 := by omega
  have no : ¬ 0 < (B h).card := by
    intro pos
    obtain ⟨u,mu⟩ := card_pos.mp pos
    obtain ⟨hu,du⟩ := memBig.mp mu
    have := twoHighSlots dh three.ge ha hb (by omega) (by omega) ab u hu (by logic) (by logic)
    omega
  simp only [feeThree three,threeFee,ite_eq_right no]
  split_ifs <;> omega

theorem triangle_income (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (da : D a = 5) (db : D b = 5) (dc : D c = 5) (dz : 5 ≤ D z)
    (xa : A x a) (xb : A x b) (xc : A x c) (xz : A x z)
    (ab : A a b) (ac : A a c) (bc : A b c) (za : z ≠ a) (zb : z ≠ b) (zc : z ≠ c) :
    Covered G x := by
  by_contra bad
  have s : Short G x := ⟨H,dx,out,bad⟩
  have rx := full4 dx xa xb xc xz (by logic)
  have high : ∀ i, A x i → 5 ≤ D i := by logic
  obtain ⟨oa,la,a1,a2,a3⟩ := s.cyclePrice da xa.symm db dc ab ac bc.ne xb xc dc db
    bc bc.symm ac.ne.symm ab.ne.symm
  obtain ⟨ob,lb,b1,b2,b3⟩ := s.cyclePrice db xb.symm da dc ab.symm bc ac.ne xa xc dc da
    ac ac.symm bc.ne.symm ab.ne
  obtain ⟨oc,lc,c1,c2,c3⟩ := s.cyclePrice dc xc.symm da db ac.symm bc.symm ab.ne xa xb db da
    ab ab.symm bc.ne ac.ne
  have ab' := H.openTwo dx high da db dc xa xb xc ab ac bc
  have ac' := H.openTwo dx high da dc db xa xc xb ac ab bc.symm
  have bc' := H.openTwo dx high db dc da xb xc xa bc ab.symm ac.symm
  have bound := giftThree da db dc oa ob oc xa.symm xb.symm xc.symm ab.ne ac.ne bc.ne
  have lt := s.lt
  have min : 160 ≤ fee G a x + (fee G b x + fee G c x) := by grind
  by_cases fiveZ : D z = 5
  · have five : ∀ i, A x i → D i = 5 := by logic
    by_cases oz : Grouped G z
    · obtain ⟨S,oct,zs⟩ := oz
      obtain ⟨⟨i,xi,iz,one⟩,few⟩ := exit_fives H dx five S oct (fun xs => out ⟨S,oct,xs⟩) zs xz.symm
      have := a2 (few a xa za.symm)
      have := b2 (few b xb zb.symm)
      have := c2 (few c xc zc.symm)
      have : i = a ∨ i = b ∨ i = c := by grind
      rcases this with rfl|rfl|rfl <;> omega
    have total := giftFour da db dc fiveZ oa ob oc oz xa xb xc xz (by logic)
    have smallZ := feeBase G z x
    have need : 2 ≤ (L a).card ∧ 2 ≤ (L b).card ∧ 2 ≤ (L c).card := by grind
    have noA := triangle_corner H dx da db dc dz xa xb xc xz ab ac bc za zb zc
    have noB := triangle_corner H dx db dc da dz xb xc xa xz bc ab.symm ac.symm zb zc za
    have noC := triangle_corner H dx dc da db dz xc xa xb xz ac.symm bc.symm ab zc za zb
    have allTwo : (L a).card = 2 ∧ (L b).card = 2 ∧ (L c).card = 2 := by grind
    obtain ⟨eza,ezb,ezc⟩ := triangle_spare H dx da db dc fiveZ xa xb xc xz ab ac bc za zb zc
      allTwo.1 allTwo.2.1 allTwo.2.2
    obtain ⟨_,_,_,z2,_⟩ := s.cyclePrice fiveZ xz.symm da db eza ezb ab.ne xa xb dc dc
      ac bc zc.symm zc.symm
    have cap : (L z).card ≤ 2 := by
      by_contra! many
      have := twoHighSlots fiveZ many eza ezb (by omega) (by omega) ab.ne c ezc ac.ne.symm bc.ne.symm
      omega
    have := z2 cap
    omega
  have := incomeOne (by omega : 6 ≤ D z) xz.symm
  have := baseRate G z x
  omega

theorem square_income (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (five : ∀ i, A x i → D i = 5) (xa : A x a) (xb : A x b) (xc : A x c) (xd : A x d)
    (ab : A a b) (ac : A a c) (bd : A b d) (cd : A c d)
    (ad : a ≠ d) (bc : b ≠ c) (nbc : ¬ A b c) (nad : ¬ A a d) : Covered G x := by
  by_contra bad
  have s : Short G x := ⟨H,dx,out,bad⟩
  have da := five a xa
  have db := five b xb
  have dc := five c xc
  have dd := five d xd
  have price (h i j k : V) (xh : A x h) (xi : A x i) (xj : A x j) (xk : A x k)
      (hi : A h i) (hj : A h j) (ik : A i k) (jk : A j k)
      (hk : h ≠ k) (ij : i ≠ j) (nij : ¬ A i j) (nhk : ¬ A h k) :
      ¬ Grouped G h ∧ 60 ≤ fee G h x := by
    obtain ⟨oh,_,_,few,_⟩ := s.cyclePrice (five h xh) xh.symm (five i xi) (five j xj)
      hi hj ij xi xj (five k xk) (five k xk) ik jk hk.symm hk.symm
    refine ⟨oh,few ?_⟩
    by_contra! many
    exact out (square_corner H dx five xh xi xj xk hi hj ik jk hk ij nij nhk many)
  obtain ⟨oa,fa⟩ := price a b c d xa xb xc xd ab ac bd cd ad bc nbc nad
  obtain ⟨ob,fb⟩ := price b a d c xb xa xd xc ab.symm bd ac cd.symm bc ad nad nbc
  obtain ⟨oc,fc⟩ := price c a d b xc xa xd xb ac.symm cd ab bd.symm bc.symm ad nad (by logic)
  obtain ⟨od,fd⟩ := price d b c a xd xb xc xa bd.symm cd.symm ab.symm ac.symm ad.symm bc nbc (by logic)
  have := giftFour da db dc dd oa ob oc od xa xb xc xd (by logic)
  have := s.lt
  omega

lemma Short.starPrice (s : Short G x) (dt : 6 ≤ D t) (dg : D g = 5) (dv : D v = 5)
    (da : D a = 5) (xt : A x t) (xg : A x g) (xv : A x v) (xa : A x a)
    (tg : A t g) (gv : A g v) (ag : a ≠ g) (av : a ≠ v) (side : A v a ∨ A v t) :
    60 ≤ fee G g x := by
  have dx := s.low
  have og := s.hyp.freeAt dx s.out xg.symm xt.symm tg.symm
  by_contra! low
  have six : D t = 6 := by
    by_contra no
    exact Nat.not_le_of_gt low (s.highFee dg og xg.symm ⟨t,tg.symm,by omega⟩)
  have lg : (L g).card = 3 := by
    have cap := s.hyp.capSix dg six tg.symm
    by_cases one : (L g).card ≤ 1
    · have := feeOne one x
      omega
    by_cases two : (L g).card = 2
    · have := s.twoLarge dg og xg.symm two (hasLarge tg.symm dt)
      omega
    omega
  obtain ⟨b,p,q,u,db,dp,dq,du,gb,gp,gq,bp,bq,pq,tp,uq,ug,ub,lb,xp,xq,gu,ut⟩ :=
    s.yShape dg lg xg.symm six tg.symm low
  have uv : u = v := by
    have rg := full5 dg gp gq xg.symm tg.symm gu (by logic)
    logic
  subst u
  exact y_corner s.hyp dg db six dp dq du gb gp gq bp bq pq tp uq ug ub lb dx
    xg.symm xt.symm xp xq dv xv.symm xa.symm da ag av side

lemma Short.exitPrice (s : Short G x) (dt : D t = 6) (dh : D h = 5) (dg : D g = 5)
    (da : D a = 5) (xt : A x t) (xh : A x h) (xg : A x g) (xa : A x a)
    (th : A t h) (tg : A t g) (hg : A h g) (ah : a ≠ h) (ag : a ≠ g) (oa : Grouped G a)
    (two : 2 ≤ (L g).card) (own : 2 ≤ (L h).card) : 90 ≤ fee G h x := by
  have dx := s.low
  have oh := s.hyp.freeAt dx s.out xh.symm xt.symm th.symm
  obtain ⟨S,oct,as'⟩ := oa
  have nx : x ∉ S := fun xs => s.out ⟨S,oct,xs⟩
  have nah := (s.hyp.exitLow oct nx dx as' xa.symm).2.2 h xh
  have lh : (L h).card = 2 := by
    have ch := s.hyp.capSix dh dt th.symm
    have cg := s.hyp.capSix dg dt tg.symm
    by_contra bad
    have three : (L h).card = 3 := by omega
    by_cases lowG : (L g).card = 2
    · exact exit_six s.hyp dx dh dg dt xh.symm xg.symm xt.symm hg.ne S oct nx as'
        xa.symm ah ag three lowG
    exact three_contact s.hyp dh dg dt dx three (by omega) th.symm tg.symm xh.symm xg.symm xt hg
  apply s.twoNinety dh oh xh.symm lh (hasLarge th.symm dt.ge)
  rintro i mi ⟨j,b,r,u,dj,db,dr,du,bi,ri,ij,jb,rj,ju,hb,hr,bu,ru,uh,nhj,lb⟩ ix
  obtain ⟨hi,di⟩ := memLow.mp mi
  exact other_exit s.hyp di dj dx dh db dr du hi bi ri ij jb rj ju hb hr bu ru uh xh.symm
    ix.symm (by logic) lh lb dg dt xg.symm xt.symm hg th.symm tg.symm da xa.symm ah ag nah

theorem beside_large (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (dt : 6 ≤ D t) (da : D a = 5) (db : D b = 5) (dc : D c = 5)
    (xt : A x t) (xa : A x a) (xb : A x b) (xc : A x c) (tb : A t b) (tc : A t c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (links : A b c ∨ (A a b ∧ A a c)) : Covered G x := by
  by_contra bad
  have s : Short G x := ⟨H,dx,out,bad⟩
  have ob := H.freeAt dx out xb.symm xt.symm tb.symm
  have oc := H.freeAt dx out xc.symm xt.symm tc.symm
  have prices : 60 ≤ fee G b x ∧ 60 ≤ fee G c x := by
    rcases links with e|⟨e,f⟩
    · exact ⟨s.starPrice dt db dc da xt xb xc xa tb e ab ac (.inr tc.symm),
        s.starPrice dt dc db da xt xc xb xa tc e.symm ac ab (.inr tb.symm)⟩
    exact ⟨s.starPrice dt db da dc xt xb xa xc tb e.symm bc.symm ac.symm (.inl f),
      s.starPrice dt dc da db xt xc xa xb tc f.symm bc ab.symm (.inl e)⟩
  have := incomeOne dt xt.symm
  have := baseRate G t x
  have := s.lt
  by_cases oa : Grouped G a
  · have := giftTwo db dc ob oc xb.symm xc.symm bc
    have six : D t = 6 := by
      by_contra no
      have := highRate (by omega : 7 ≤ D t) x
      omega
    have eb : 2 ≤ (L b).card := by
      by_contra! no
      have := feeOne (by omega : (L b).card ≤ 1) x
      omega
    have ec : 2 ≤ (L c).card := by
      by_contra! no
      have := feeOne (by omega : (L c).card ≤ 1) x
      omega
    have ebc : A b c := links.resolve_right (fun e => H.freeAt dx out xa.symm xb.symm e.1 oa)
    have := s.exitPrice six db dc da xt xb xc xa tb tc ebc ab ac oa ec eb
    have := s.exitPrice six dc db da xt xc xb xa tc tb ebc.symm ac ab oa eb ec
    omega
  have := giftThree da db dc oa ob oc xa.symm xb.symm xc.symm ab ac bc
  have := feeBase G a x
  omega

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}
open Classical
local notation "F" => fives G

lemma Hyp.twoLargeExit (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (dt : 6 ≤ D t) (du : 6 ≤ D u) (dh : D h = 5)
    (xt : A x t) (xu : A x u) (xh : A x h) (xb : A x b)
    (tu : t ≠ u) (bh : b ≠ h) (ob : Grouped G b) : Covered G x := by
  have db := groupedExit out ob xb.symm
  obtain ⟨S,oct,bs⟩ := ob
  have iso := (H.exitLow oct (fun xs => out ⟨S,oct,xs⟩) dx bs xb.symm).2.2
  have rx := full4 dx xt xu xh xb (by logic)
  obtain ⟨P,hP,sP⟩ := H.nr x
  have gone := hP.peel b t (fun i pi e => (iso i (sP i pi) e).elim)
  obtain ⟨ht,etu,hu⟩ := hP.tri (a:=h) (b:=t) (c:=u) (by grind)
  have oh := H.freeAt dx out xh.symm xt.symm ht
  have := incomeTwo dt du xt.symm xu.symm tu
  have := giftOne dh oh xh.symm
  have := feeBase G h x
  have := baseRate G t x
  have := baseRate G u x
  by_contra bad
  have s : Short G x := ⟨H,dx,out,bad⟩
  have := s.lt
  by_cases st : D t = 6
  · by_cases su : D u = 6
    · have ot : ¬ Exceptional G t := fun e => by have := exceptional_high H e ht.symm dh.ge; omega
      have ou : ¬ Exceptional G u := fun e => by have := exceptional_high H e hu.symm dh.ge; omega
      have := sideRate st ot (.inr ⟨u,du,by omega,etu,xu.symm⟩ : Across G t x ∨ Beside G t x)
      have := sideRate su ou (.inr ⟨t,dt,by omega,etu.symm,xt.symm⟩ : Across G u x ∨ Beside G u x)
      omega
    have := highRate (by omega : 7 ≤ D u) x
    have := s.highFee dh oh xh.symm ⟨u,hu,by omega⟩
    omega
  have := highRate (by omega : 7 ≤ D t) x
  have := s.highFee dh oh xh.symm ⟨t,ht,by omega⟩
  omega

lemma Hyp.twoLargeI (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (high : ∀ i, A x i → 5 ≤ D i) (many : 2 ≤ (B x).card) : Covered G x := by
  obtain ⟨t,mt,u,mu,tu⟩ := one_lt_card.mp many
  obtain ⟨xt,dt⟩ := memBig.mp mt
  obtain ⟨xu,du⟩ := memBig.mp mu
  obtain ⟨a,xa,at',au⟩ := extra2 (by omega : 2 < D x) xt xu
  obtain ⟨b,xb,bt,bu,ba⟩ := extra3 (by omega : 3 < D x) xt xu xa
  have morePay (i : V) (xi : A x i) (it : i ≠ t) (iu : i ≠ u) (di : D i ≠ 5) : Covered G x := by
    have := high i xi
    have := incomeThree dt du (by omega) xt.symm xu.symm xi.symm tu it.symm iu.symm
    have := baseRate G t x
    have := baseRate G u x
    have := baseRate G i x
    unfold Covered
    omega
  by_cases da : D a = 5
  · by_cases db : D b = 5
    · by_cases oa : Grouped G a
      · exact H.twoLargeExit dx out dt du db xt xu xb xa tu ba.symm oa
      by_cases ob : Grouped G b
      · exact H.twoLargeExit dx out dt du da xt xu xa xb tu ba ob
      have := incomeTwo dt du xt.symm xu.symm tu
      have := giftTwo da db oa ob xa.symm xb.symm ba.symm
      have := baseRate G t x
      have := baseRate G u x
      have := feeBase G a x
      have := feeBase G b x
      unfold Covered
      omega
    exact morePay b xb bt bu db
  exact morePay a xa at' au da

lemma Hyp.linkAt (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (xt : A x t) (dt : 5 ≤ D t) (five : ∀ i, A x i → i ≠ t → D i = 5) :
    Covered G x := by
  obtain ⟨P,hP,sP⟩ := H.nr x
  by_cases pt : P t
  · obtain ⟨b,c,pb,pc,bc,tb,tc⟩ := hP.2 t pt
    have xb := sP _ pb
    have xc := sP _ pc
    obtain ⟨a,xa,at',ab,ac⟩ := extra3 (by omega : 3 < D x) xt xb xc
    have rx := full4 dx xt xb xc xa (by logic)
    have da := five a xa at'
    have db := five b xb tb.ne.symm
    have dc := five c xc tc.ne.symm
    have links : A b c ∨ (A a b ∧ A a c) := by
      by_cases e : A b c
      · exact .inl e
      obtain ⟨u,v,pu,pv,uv,bu,bv⟩ := hP.2 b pb
      obtain ⟨i,j,pi,pj,ij,ci,cj⟩ := hP.2 c pc
      logic
    by_cases ft : D t = 5
    · have all : ∀ i, A x i → D i = 5 := by logic
      by_cases ebc : A b c
      · exact triangle_income H dx out ft db dc da.ge xt xb xc xa tb tc ebc at' ab ac
      obtain ⟨eab,eac⟩ := links.resolve_left ebc
      by_cases eat : A a t
      · exact triangle_income H dx out da ft db dc.ge xa xt xb xc eat eab tb ac.symm tc.ne.symm bc.symm
      exact square_income H dx out all xa xb xc xt eab eac tb.symm tc.symm at' bc ebc eat
    exact beside_large H dx out (by omega) da db dc xt xa xb xc tb tc ab ac bc links
  obtain ⟨a,xa,at',_⟩ := extra2 (by omega : 2 < D x) xt xt
  obtain ⟨b,xb,bt,ba⟩ := extra2 (by omega : 2 < D x) xt xa
  obtain ⟨c,xc,ct,ca,cb⟩ := extra3 (by omega : 3 < D x) xt xa xb
  have rx := full4 dx xt xa xb xc (by logic)
  obtain ⟨ab,bc,ac⟩ := hP.tri (a:=a) (b:=b) (c:=c) (by grind)
  exact triangle_income H dx out (five a xa at') (five b xb bt) (five c xc ct)
    dt xa xb xc xt ab ac bc at'.symm bt.symm ct.symm

theorem isolated_income (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x)
    (high : ∀ i, A x i → 5 ≤ D i) : Covered G x := by
  by_cases many : 2 ≤ (B x).card
  · exact H.twoLargeI dx out high many
  by_cases someBig : 0 < (B x).card
  · obtain ⟨t,mt⟩ := card_pos.mp someBig
    obtain ⟨xt,dt⟩ := memBig.mp mt
    apply H.linkAt dx out xt (by omega)
    intro i xi it
    have := high i xi
    by_contra no
    exact many (one_lt_card.mpr ⟨i,memBig.mpr ⟨xi,by omega⟩,t,mt,it⟩)
  obtain ⟨P,hP,sP⟩ := H.nr x
  obtain ⟨t,pt⟩ := hP.1
  apply H.linkAt dx out (sP _ pt) (high _ (sP _ pt))
  intro i xi _
  have := high i xi
  by_contra no
  exact someBig (hasLarge xi (by omega))

theorem external_income (H : Hyp G) (dx : D x = 4) (out : ¬ Grouped G x) :
    240 ≤ income G x + gifts G x := by
  by_cases m : 2 ≤ (L x).card
  · exact middle_covered H dx out m
  by_cases one : (L x).card = 1
  · exact endpoints H dx out one
  apply isolated_income H dx out
  intro i xi
  have := H.min i
  by_contra! no
  have := card_pos.mpr (show (L x).Nonempty from ⟨i,memLow.mpr ⟨xi,by omega⟩⟩)
  omega

end CyclicNeighborhoods

open Finset SimpleGraph
namespace CyclicNeighborhoods
set_option maxHeartbeats 800000
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
local notation "V" => Fin n
local notation "A" => G.Adj
local notation "D" => G.degree
local notation "N" => G.neighborFinset

local macro "logic" : tactic => `(tactic| grind only [→ edge])
local macro "small" : tactic => `(tactic| (simp only [card_insert_eq_ite,card_singleton]; split_ifs <;> omega))
local macro "close_cut" : tactic => `(tactic| (simp only [mem_insert,mem_singleton]; grind only [→ edge]))

variable {v h a b c d x y z t p q r s : Fin n}
local notation "L" => lows G
local notation "B" => large G

variable {w u g i j : Fin n}

open Classical
local notation "F" => fives G

noncomputable def transfer (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) : ℕ :=
  if G.degree a = 5 then
    if G.degree b = 4 then
      if Grouped G a then
        if ∃ S, Octa G S ∧ a ∈ S ∧ b ∈ S then 60 else 0
      else if G.Adj a b then fee G a b else 0
    else 0
  else if 6 ≤ G.degree a ∧ G.Adj a b then
    if G.degree b = 4 then largeRate G a b else if G.degree b = 5 then grant G a b else 0
  else 0

lemma Hyp.poolOut (H : Hyp G) (dh : D h = 5) (inside : Grouped G h) :
    (∑ x, transfer G h x) = 120 := by
  obtain ⟨S,oct,hs⟩ := id inside
  have row (x : V) : transfer G h x = if x ∈ S.filter (fun i => D i = 4) then 60 else 0 := by
    have iff : (∃ T, Octa G T ∧ h ∈ T ∧ x ∈ T) ↔ x ∈ S := by
      constructor
      · rintro ⟨T,ot,ht,xt⟩
        exact H.blocks ot oct ht hs ▸ xt
      intro xs
      exact ⟨S,oct,hs,xs⟩
    simp only [transfer,ite_eq_left dh,ite_eq_left inside,iff,mem_filter]
    split_ifs <;> grind
  simp_rw [row]
  rw [← sum_filter]
  have eq : univ.filter (fun i => i ∈ S.filter (fun j => D j = 4)) = S.filter (fun j => D j = 4) := by
    ext
    simp
  rw [eq,sum_const,oct.2.1]
  decide

lemma Hyp.poolIn (H : Hyp G) (dx : D x = 4) (inside : Grouped G x) :
    240 ≤ ∑ h, transfer G h x := by
  obtain ⟨S,oct,xs⟩ := inside
  let U := S.filter (fun i => D i = 4)
  have size : (S \ U).card = 4 := by
    rw [card_sdiff_of_subset (show U ⊆ S from filter_subset _ _),oct.1]
    exact congrArg (6 - ·) oct.2.1
  have aux : (∑ _ ∈ S \ U, 60) ≤ ∑ h ∈ S \ U, transfer G h x := by
    apply sum_le_sum
    intro h mh
    obtain ⟨hs,no⟩ := mem_sdiff.mp mh
    have dh : D h = 5 := by
      have n4 : D h ≠ 4 := fun e => no (mem_filter.mpr ⟨hs,e⟩)
      have := (oct.2.2 h hs).2
      have := H.min h
      omega
    have gh : Grouped G h := ⟨S,oct,hs⟩
    have pair : ∃ T, Octa G T ∧ h ∈ T ∧ x ∈ T := ⟨S,oct,hs,xs⟩
    simp [transfer,dh,dx,gh,pair]
  simp only [sum_const,smul_eq_mul,size] at aux
  exact aux.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

lemma Hyp.lowIn (H : Hyp G) (dx : D x = 4) : 240 ≤ ∑ h, transfer G h x := by
  by_cases inside : Grouped G x
  · exact H.poolIn dx inside
  apply le_trans (external_income H dx inside)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (N x)) (fun _ _ _ => Nat.zero_le _))
  simp only [income,gifts,large,fives,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro h mh
  have hx := ((G.mem_neighborFinset x h).mp mh).symm
  simp only [transfer,ite_eq_left dx,hx,and_true]
  split_ifs <;> omega

lemma Hyp.fiveOut (H : Hyp G) (dh : D h = 5) :
    (∑ x, transfer G h x) ≤ 120 + ∑ t, transfer G t h := by
  by_cases inside : Grouped G h
  · rw [H.poolOut dh inside]
    omega
  have eq : (∑ x, transfer G h x) = ∑ x ∈ L h, fee G h x := by
    rw [← sum_subset (subset_univ (L h))]
    · apply sum_congr rfl
      intro x mx
      obtain ⟨hx,dx⟩ := memLow.mp mx
      simp [transfer,dh,dx,hx,inside]
    intro x _ no
    rw [memLow] at no
    simp only [transfer,ite_eq_left dh,ite_eq_right inside]
    split_ifs <;> grind
  rw [eq]
  apply le_trans (five_budget H dh inside)
  apply Nat.add_le_add_left
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (B h)) (fun _ _ _ => Nat.zero_le _))
  apply sum_le_sum
  intro t mt
  obtain ⟨ht,dt⟩ := memBig.mp mt
  simp [transfer,show D t ≠ 5 by omega,dt,ht.symm,dh]

lemma largeOut (dt : 6 ≤ D t) : (∑ x, transfer G t x) = spent G t := by
  have ne : D t ≠ 5 := by omega
  rw [← sum_subset (subset_univ (N t))]
  · simp only [spent,lows,fives,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i mi
    have ti := (G.mem_neighborFinset t i).mp mi
    simp only [transfer,ite_eq_right ne,ti,and_true,ite_eq_left dt]
    split_ifs <;> omega
  intro i _ no
  rw [mem_neighborFinset] at no
  simp [transfer,ne,no]

lemma Hyp.localBalance (H : Hyp G) (v : V) :
    1680 + (∑ x, transfer G v x) ≤ 360 * D v + ∑ x, transfer G x v := by
  have := H.min v
  by_cases low : D v = 4
  · have empty : (∑ x, transfer G v x) = 0 := by simp [transfer,low]
    have := H.lowIn low
    omega
  by_cases five : D v = 5
  · have := H.fiveOut five
    omega
  have big : 6 ≤ D v := by omega
  rw [largeOut big]
  have := large_budget H big
  omega

theorem conjecture_five : ∀ (n : ℕ), 9 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    FourConnected G → TwoCyclic G → 3 * G.edgeFinset.card ≥ 7 * n := by
  intro n hn G dec conn cyc
  have H : Hyp G := ⟨hn,conn,cyc⟩
  have swap : (∑ v, ∑ x, transfer G v x) = ∑ v, ∑ x, transfer G x v := sum_comm
  have total := Finset.sum_le_sum (s:=univ) fun v _ => H.localBalance v
  simp only [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← Finset.mul_sum,sum_degrees_eq_twice_card_edges,swap] at total
  omega

end CyclicNeighborhoods

