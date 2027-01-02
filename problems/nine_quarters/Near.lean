import problems.nine_quarters.Six
import problems.nine_quarters.Full
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Seven
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v f x y t a : Fin n}

def SpentSix (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : Prop :=
  ∃ s, G.Adj x s ∧ G.degree s = 3 ∧
    ((∃ u, s ≠ u ∧ G.Adj x u ∧ G.degree u = 3) ∨
      ∃ l m, G.Adj s l ∧ G.Adj s m ∧ G.degree l = 4 ∧ G.degree m = 5)

structure Fu (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v f : Fin n) : Prop where
  adj : G.Adj v f
  low : G.degree f = 4
  nt : ∀ t, G.Adj f t → G.degree t ≠ 3
  two : ∀ p, ∃ x, x ≠ p ∧ G.Adj f x ∧ G.Adj v x
  kind : ∀ x, G.Adj f x → G.Adj v x → G.degree x = 4 ∨
    (G.degree x = 5 ∧ ∃ s, G.Adj x s ∧ G.degree s = 3) ∨ (G.degree x = 6 ∧ SpentSix G x)

structure As (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v a : Fin n) : Prop where
  adj : G.Adj v a
  nt : ∀ t, G.Adj a t → G.degree t ≠ 3
  deg : G.degree a = 4 ∨ G.degree a = 5

theorem Fu.as (k : Fu G v f) : As G v f := ⟨k.adj,k.nt,.inl k.low⟩

theorem Fu.five (k : Fu G v f) (q : As G v x) (d : G.degree x = 5) : ¬ G.Adj f x := by
  intro e
  rcases k.kind x e q.adj with r|⟨_,s,xs,ds⟩|⟨r,_⟩
  · omega
  · exact q.nt s xs ds
  · omega

theorem Fu.big (k : Fu G v f) (vx : G.Adj v x) (d : 7 ≤ G.degree x) : ¬ G.Adj f x := by
  intro e
  rcases k.kind x e vx with r|⟨r,_⟩|⟨r,_⟩ <;> omega

theorem Fu.miss (k : Fu G v f) {l : List (Fin n)} (all : ∀ x, G.Adj v x → x ∈ l)
    (p : Fin n) : ∃ x ∈ l, x ≠ p ∧ G.Adj f x := by
  obtain ⟨x,xp,fx,vx⟩ := k.two p
  exact ⟨x,all x vx,xp,fx⟩

theorem complete {l : List (Fin n)} (dv : G.degree v = l.length) (nd : l.Nodup)
    (sub : ∀ x ∈ l, G.Adj v x) : ∀ x, G.Adj v x → x ∈ l := by
  have s : l.toFinset ⊆ G.neighborFinset v := fun x m =>
    (mem_neighborFinset ..).mpr (sub x (List.mem_toFinset.mp m))
  have e := eq_of_subset_of_card_le s (by
    rw [card_neighborFinset_eq_degree,List.toFinset_card_of_nodup nd,dv])
  intro x vx
  have := (mem_neighborFinset ..).mpr vx
  rw [← e] at this
  exact List.mem_toFinset.mp this

theorem last {l : List (Fin n)} (dv : l.length < G.degree v) : ∃ x, G.Adj v x ∧ x ∉ l := by
  by_contra! no
  have s : G.neighborFinset v ⊆ l.toFinset := fun x m =>
    List.mem_toFinset.mpr (no x ((mem_neighborFinset ..).mp m))
  have := (card_le_card s).trans l.toFinset_card_le
  rw [card_neighborFinset_eq_degree] at this
  omega

theorem full_fu (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G) (cov : Covered G)
    (dv : 7 ≤ G.degree v) (o : ordinary G f) (k : fullPayer G f v) : Fu G v f := by
  have m := full_mem k
  have fv := payer_adj m
  obtain ⟨two,link⟩ := full_link hn c h cov dv o k
  refine ⟨fv.symm,o.1,noT o.2.2.1,fun p => ?_,fun x fx vx => ?_⟩
  · obtain ⟨x,hx,xp⟩ := exists_mem_ne (show 1 < _ from two) p
    rw [mem_inter,mem_neighborFinset,mem_neighborFinset] at hx
    exact ⟨x,xp,hx.1,hx.2⟩
  · rcases link x fx vx with r|⟨r,s,xs,ds⟩|⟨r,s,u,w,su,_,_,xs,xu,_,ds,du,_⟩|
      ⟨r,s,l,m,xs,ds,sl,dl,sm,dm⟩|⟨r,s,_,u,xs,ds,_,_,xu,du,su⟩|⟨S,q,i⟩
    · exact .inl r
    · exact .inr (.inl ⟨r,s,xs,ds⟩)
    · exact .inr (.inr ⟨r,s,xs,ds,.inl ⟨u,su,xu,du⟩⟩)
    · exact .inr (.inr ⟨r,s,xs,ds,.inr ⟨l,m,sl,sm,dl,dm⟩⟩)
    · exact .inr (.inr ⟨r,s,xs,ds,.inl ⟨u,su,xu,du⟩⟩)
    · exact absurd fx.symm (port_isolation hn c h q (outside_large (by omega) S q) i vx fv.symm)

end NineQuarters.Rule.Seven
