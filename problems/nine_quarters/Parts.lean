import problems.nine_quarters.cases.CaseLowTwo
import problems.nine_quarters.cases.CaseFiveT
import problems.nine_quarters.cases.CaseSixFour
import problems.nine_quarters.cases.CaseSixPairs
import problems.nine_quarters.cases.CaseTwin3
import problems.nine_quarters.cases.CaseTwin4
import problems.nine_quarters.cases.CaseTwin5

open Finset SimpleGraph
namespace NineQuarters
open Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem ts_separate {t s : Fin n} (dt : G.degree t = 3) (ds : G.degree s = 3) :
    ¬ G.Adj t s := by
  intro e
  have := no_adjacent_three (by omega) c h.one dt e
  omega

theorem at_most_one_low {t : Fin n} (dt : G.degree t = 3) :
    (lows G t).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  simp only [lows,mem_filter,mem_neighborFinset] at ha hb
  by_contra ab
  exact no_two_four (by omega) h dt ha.1 hb.1 ab ha.2 hb.2

theorem low_t_count {a : Fin n} (da : G.degree a = 4) :
    (ts G a).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht s hs
  simp only [ts,mem_filter,mem_neighborFinset] at ht hs
  by_contra ne
  exact excludeLowTwo hn c h a t s da ht.1.ne ht.1 hs.1.ne hs.1 ht.2 ne hs.2

theorem five_at_pair {q t : Fin n} (dq : G.degree q = 5) (dt : G.degree t = 3)
    (qt : G.Adj q t) (low : (lows G t).Nonempty) : ts G q = {t} := by
  obtain ⟨a,ha⟩ := low
  simp only [lows,mem_filter,mem_neighborFinset] at ha
  ext s
  simp only [ts,mem_filter,mem_neighborFinset,mem_singleton]
  constructor
  · rintro ⟨e,ds⟩
    by_contra ne
    exact excludeFiveT hn c h q t s a dq qt.ne qt e.ne e (by grind) dt (Ne.symm ne)
      ha.1.ne ha.1 ds (by grind) ha.2
  · rintro rfl
    exact ⟨qt,dt⟩

theorem six_t_count {y : Fin n} (dy : G.degree y = 6) :
    (ts G y).card ≤ 3 := by
  by_contra! many
  obtain ⟨a,p,b,q,d,r,e,s,ab,ad,ae,bd,be,de⟩ := three_lt_card.mp many
  simp only [ts,mem_filter,mem_neighborFinset] at p q r s
  exact excludeSixFour hn c h y a b d e dy p.1.ne p.1 q.1.ne q.1 r.1.ne r.1 s.1.ne s.1
    p.2 ab ad ae q.2 bd be r.2 de s.2

theorem six_shared {y z : Fin n} (dy : G.degree y = 6) (dz : 5 ≤ G.degree z)
    (ne : y ≠ z) : (common G y z).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht s hs
  by_contra diff
  simp only [common,ts,mem_filter,mem_inter,mem_neighborFinset] at ht hs
  obtain ⟨⟨⟨yt,dt⟩,zt,_⟩,a,ha⟩ := ht
  obtain ⟨⟨⟨ys,ds⟩,zs,_⟩,b,hb⟩ := hs
  simp only [lows,mem_filter,mem_neighborFinset] at ha hb
  have ab : a ≠ b := by
    rintro rfl
    apply diff
    apply card_le_one.mp (low_t_count hn c h ha.2)
    · simp [ts,ha.1.symm,dt]
    · simp [ts,hb.1.symm,ds]
  exact excludeSixPairs hn c h y t a s b z dy yt.ne yt (by grind) ys.ne ys (by grind) ne
    dt ha.1.ne ha.1 diff (by grind) zt.ne' zt.symm ha.2 (by grind) ab (by grind)
    ds hb.1.ne hb.1 zs.ne' zs.symm hb.2 (by grind)

set_option maxHeartbeats 1500000 in
theorem twin_forced {z t a y s b x l : Fin n} (dz : G.degree z = 7)
    (u : arm G z t a y) (w : arm G z s b x) (ne : t ≠ s)
    (zl : G.Adj z l) (la : l ≠ a) (lb : l ≠ b) (lt : l ≠ t) (ls : l ≠ s)
    (small : G.degree l ≤ 5) :
    4 ≤ G.degree l ∧ G.Adj y x ∧ G.Adj x a ∧ G.Adj y b ∧ twin G z := by
  obtain ⟨dt,da,dy,tz,ta,ty⟩ := u
  obtain ⟨ds,db,dx,sz,sb,sx⟩ := w
  have ab : a ≠ b := by
    rintro rfl
    apply ne
    apply card_le_one.mp (low_t_count hn c h da)
    · simp [ts,ta.symm,dt]
    · simp [ts,sb.symm,ds]
  have yx : y ≠ x := by
    rintro rfl
    apply ne
    apply card_le_one.mp (six_shared hn c h dy (show 5 ≤ G.degree z by omega) (by grind))
    · exact mem_filter.mpr ⟨by simp [ts,ty.symm,tz.symm,dt],a,by simp [lows,ta,da]⟩
    · exact mem_filter.mpr ⟨by simp [ts,sx.symm,sz.symm,ds],b,by simp [lows,sb,db]⟩
  have lower := at_least_three (by omega) h.one l
  have goal : 4 ≤ G.degree l ∧ G.Adj y x ∧ G.Adj b y ∧ G.Adj a x := by
    have cases : G.degree l = 3 ∨ G.degree l = 4 ∨ G.degree l = 5 := by omega
    rcases cases with d|d|d
    · exfalso
      apply excludeTwin3 hn c h z a b y x t s l <;> first | assumption | exact tz.symm | exact sz.symm | exact ta.symm | exact sb.symm | exact ty.symm | exact sx.symm | grind
    · refine ⟨by omega,?_⟩
      by_contra miss
      apply excludeTwin4 hn c h z a b y x t s l <;> first | assumption | exact tz.symm | exact sz.symm | exact ta.symm | exact sb.symm | exact ty.symm | exact sx.symm | grind
    · refine ⟨by omega,?_⟩
      by_contra miss
      apply excludeTwin5 hn c h z a b y x t s l <;> first | assumption | exact tz.symm | exact sz.symm | exact ta.symm | exact sb.symm | exact ty.symm | exact sx.symm | grind
  obtain ⟨dl,yxe,by',ax⟩ := goal
  refine ⟨dl,yxe,ax.symm,by'.symm,dz,t,s,a,b,y,x,ne,⟨dt,da,dy,tz,ta,ty⟩,
    ⟨ds,db,dx,sz,sb,sx⟩,yxe,ax.symm,by'.symm,?_⟩
  have za := degree_three_triangle (by omega) h.one dt tz ta (by grind)
  have zy := degree_three_triangle (by omega) h.one dt tz ty (by grind)
  have zb := degree_three_triangle (by omega) h.one ds sz sb (by grind)
  have zx := degree_three_triangle (by omega) h.one ds sz sx (by grind)
  have eq : ({a,b,y,x,t,s,l} : Finset _) = G.neighborFinset z := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,za,zb,zy,zx,tz.symm,sz.symm,zl]
    · rw [card_neighborFinset_eq_degree,dz]
      have nd : [a,b,y,x,t,s,l].Nodup := by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind
      simpa using (List.toFinset_card_of_nodup nd).ge
  rintro r _ _ ⟨dr,_,_,rz,_⟩
  have mem := (mem_neighborFinset ..).mpr rz.symm
  rw [← eq] at mem
  simp only [mem_insert,mem_singleton] at mem
  grind

end NineQuarters
