import problems.nine_quarters.Earlier
import problems.nine_quarters.LocalFacts

open SimpleGraph Finset
namespace NineQuarters
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z p : Fin n}

def Basic (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) :=
  G.degree x = 4 ∨ (G.degree x = 5 ∧ ∃ t, G.Adj x t ∧ G.degree t = 3)

theorem basic_triple (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (dv : G.degree v = 4) (dp : G.degree p = 5 ∨ G.degree p = 6)
    (e : Star4 G v x y z p) (a : Basic G x) (b : Basic G y) (d : Basic G z) : False := by
  have high := low_B0 hn c h dv e.vp (two_lt_card.mpr
    ⟨x,mem_filter.mpr ⟨mem_erase.mpr ⟨e.xp,(mem_neighborFinset ..).mpr e.vx⟩,a⟩,
     y,mem_filter.mpr ⟨mem_erase.mpr ⟨e.yp,(mem_neighborFinset ..).mpr e.vy⟩,b⟩,
     z,mem_filter.mpr ⟨mem_erase.mpr ⟨e.zp,(mem_neighborFinset ..).mpr e.vz⟩,d⟩,
     e.xy,e.xz,e.yz⟩)
  omega

theorem two_ports (hn : 10 ≤ n) (h : TwoCyclic G) (dv : G.degree v = 4)
    (e : Star4 G v x y z p) (a : Marked G v x .O) (b : Marked G v y .O) : False :=
  b.2.1 p e.vp (e.opposite hn h dv a.2.1).1.symm

theorem port_miss (hn : 10 ≤ n) (h : TwoCyclic G) (dv : G.degree v = 4)
    (e : Star4 G v x y z p) (a : Marked G v x .O) (miss : ¬ G.Adj y p) : False :=
  miss (e.opposite hn h dv a.2.1).1.symm

theorem nonpayer_le (a : Nonpayer G x) : G.degree x ≤ 6 := by
  rcases a with d|⟨d,_⟩|⟨d,_⟩|⟨d,_⟩|⟨d,_⟩|⟨S,o,hx⟩
  all_goals first | omega | have := o.2.2.2 _ hx; omega

end NineQuarters
