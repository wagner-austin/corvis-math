import problems.nine_quarters.CoverH
open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem F3 {v p q : Fin n} (dv : G.degree v = 4)
    (away : ∀ S, Octa G S → v ∉ S) (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (vp : G.Adj v p) (dp : 7 ≤ G.degree p)
    (vq : G.Adj v q) (dq : G.degree q = 5) (nq : ∀ t, G.Adj q t → G.degree t ≠ 3)
    (miss : ¬ G.Adj q p)
    (others : ∀ x, G.Adj v x → x ≠ q → x ≠ p → Nonpayer G x) :
    ∀ x, G.Adj v x → x ≠ q → x ≠ p → G.Adj x p := by
  intro x vx xq xp
  by_contra off
  have qp : q ≠ p := by grind
  have small : ({q,x,p} : Finset _).card = 3 :=
    card_eq_three.mpr ⟨q,x,p,xq.symm,qp,xp,rfl⟩
  have existsY : ∃ y ∈ G.neighborFinset v, y ∉ ({q,x,p} : Finset _) := by
    by_contra! no
    have upper := card_le_card (show G.neighborFinset v ⊆ ({q,x,p} : Finset _) from
      fun _ hy => no _ hy)
    rw [card_neighborFinset_eq_degree,dv,small] at upper
    omega
  obtain ⟨y,vy,hy⟩ := existsY
  rw [mem_neighborFinset] at vy
  simp only [mem_insert,mem_singleton,not_or] at hy
  have e : Star4 G v q x y p :=
    ⟨vq,vx,vy,vp,xq.symm,Ne.symm hy.1,qp,Ne.symm hy.2.1,xp,hy.2.2⟩
  obtain ⟨i,a⟩ := mark_of_nonpayer hn c h dv away vx (others _ vx xq xp)
  obtain ⟨j,b⟩ := mark_of_nonpayer hn c h dv away vy (others _ vy hy.1 hy.2.2)
  exact dispatchH hn c h dv nt dp e dq nq a b miss off
end NineQuarters
