import problems.nine_quarters.Coverage
import problems.nine_quarters.CoverF

open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

private theorem marked_three {v p : Fin n} (dv : G.degree v = 4)
    (away : ∀ S, Octa G S → v ∉ S) (vp : G.Adj v p)
    (others : ∀ x, G.Adj v x → x ≠ p → Nonpayer G x) :
    ∃ x y z i j k, Star4 G v x y z p ∧ Marked G v x i ∧ Marked G v y j ∧ Marked G v z k := by
  obtain ⟨x,y,z,e⟩ := star_exists dv vp
  obtain ⟨i,a⟩ := mark_of_nonpayer hn c h dv away e.vx (others _ e.vx e.xp)
  obtain ⟨j,b⟩ := mark_of_nonpayer hn c h dv away e.vy (others _ e.vy e.yp)
  obtain ⟨k,d⟩ := mark_of_nonpayer hn c h dv away e.vz (others _ e.vz e.zp)
  exact ⟨x,y,z,i,j,k,e,a,b,d⟩

theorem Bprime {v p : Fin n} (dv : G.degree v = 4)
    (away : ∀ S, Octa G S → v ∉ S) (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (vp : G.Adj v p) (others : ∀ x, G.Adj v x → x ≠ p → Nonpayer G x) :
    7 ≤ G.degree p := by
  have reject (q) (vq : G.Adj v q) (dq : G.degree q = 5 ∨ G.degree q = 6)
      (rest : ∀ x, G.Adj v x → x ≠ q → Nonpayer G x) : False := by
    obtain ⟨x,y,z,i,j,k,e,a,b,d⟩ := marked_three hn c h dv away vq rest
    exact dispatchB hn c h dv nt dq e a b d
  by_contra! small
  have lower (x) (vx : G.Adj v x) : 4 ≤ G.degree x := by
    have := at_least_three (by omega) h.one x
    have := nt x vx
    omega
  by_cases dp : G.degree p = 4
  · have all (x) (vx : G.Adj v x) : Nonpayer G x := by
      by_cases xp : x = p
      · subst x
        exact .inl dp
      exact others x vx xp
    have lows (x) (vx : G.Adj v x) : G.degree x = 4 := by
      have := nonpayer_le (all x vx)
      have := lower x vx
      by_contra neq
      exact reject x vx (by omega) (fun t e _ => all t e)
    have eq := filter_true_of_mem (s := G.neighborFinset v) (p := fun x => G.degree x = 4)
      (fun x hx => lows x ((mem_neighborFinset ..).mp hx))
    have le := low_lows hn c h dv
    rw [eq,card_neighborFinset_eq_degree,dv] at le
    omega
  · have := lower p vp
    exact reject p vp (by omega) others

theorem F2 {v p : Fin n} (dv : G.degree v = 4)
    (away : ∀ S, Octa G S → v ∉ S) (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (vp : G.Adj v p) (others : ∀ x, G.Adj v x → x ≠ p → Nonpayer G x) :
    2 ≤ (G.neighborFinset v ∩ G.neighborFinset p).card := by
  have dp := Bprime hn c h dv away nt vp others
  obtain ⟨x,y,z,i,j,k,e,a,b,d⟩ := marked_three hn c h dv away vp others
  by_contra bad
  have miss {u w} (vu : G.Adj v u) (vw : G.Adj v w) (ne : u ≠ w) (up : G.Adj u p) :
      ¬ G.Adj w p := by
    intro wp
    exact bad (one_lt_card.mpr
      ⟨u,mem_inter.mpr ⟨(mem_neighborFinset ..).mpr vu,(mem_neighborFinset ..).mpr up.symm⟩,
       w,mem_inter.mpr ⟨(mem_neighborFinset ..).mpr vw,(mem_neighborFinset ..).mpr wp.symm⟩,ne⟩)
  by_cases xp : G.Adj x p
  · exact dispatchF hn c h dv nt dp e.rot b d a (miss e.vx e.vy e.xy xp) (miss e.vx e.vz e.xz xp)
  by_cases yp : G.Adj y p
  · exact dispatchF hn c h dv nt dp e.rot.rot d a b (miss e.vy e.vz e.yz yp) xp
  exact dispatchF hn c h dv nt dp e a b d xp yp

end NineQuarters
