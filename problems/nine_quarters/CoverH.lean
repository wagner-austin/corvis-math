import problems.nine_quarters.LocalFacts
import problems.nine_quarters.cases.CaseOffHLL
import problems.nine_quarters.cases.CaseOffHLF
import problems.nine_quarters.cases.CaseOffHLA
import problems.nine_quarters.cases.CaseOffHLB
import problems.nine_quarters.cases.CaseOffHLC
import problems.nine_quarters.cases.CaseOffHFL
import problems.nine_quarters.cases.CaseOffHFF
import problems.nine_quarters.cases.CaseOffHFA
import problems.nine_quarters.cases.CaseOffHFB
import problems.nine_quarters.cases.CaseOffHFC
import problems.nine_quarters.cases.CaseOffHAL
import problems.nine_quarters.cases.CaseOffHAF
import problems.nine_quarters.cases.CaseOffHAA
import problems.nine_quarters.cases.CaseOffHAB
import problems.nine_quarters.cases.CaseOffHAC
import problems.nine_quarters.cases.CaseOffHBL
import problems.nine_quarters.cases.CaseOffHBF
import problems.nine_quarters.cases.CaseOffHBA
import problems.nine_quarters.cases.CaseOffHBB
import problems.nine_quarters.cases.CaseOffHBC
import problems.nine_quarters.cases.CaseOffHCL
import problems.nine_quarters.cases.CaseOffHCF
import problems.nine_quarters.cases.CaseOffHCA
import problems.nine_quarters.cases.CaseOffHCB
import problems.nine_quarters.cases.CaseOffHCC
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option linter.unusedVariables false
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

private theorem rejectOffHLL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  have d2 := m2
  have d3 := m3
  exact excludeOffHLL hn c h x0 x1 x2 x3 x4
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    d1 e.xy e.xz
    e.xp d2 e.yz
    e.yp d3 e.zp
    off1 off2 no3

private theorem rejectOffHLF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  have d2 := m2
  obtain ⟨d3,x5,a3_5,d5⟩ := m3
  exact excludeOffHLF hn c h x0 x1 x2 x3 x4 x5
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) a3_5 (payer_ne d5 d4 (by decide)).symm
    d5 off1 off2
    no3

private theorem rejectOffHLA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,n5_6,n5_7,n6_7,a3_5,a3_6,a3_7,d5,d6,d7⟩ := m3
  exact excludeOffHLA hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) a3_5 (unequal_degrees d3 d6 (by decide))
    a3_6 (unequal_degrees d3 d7 (by decide)) a3_7
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    off1 off2 no3

private theorem rejectOffHLB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a5_7,d7⟩ := m3
  exact excludeOffHLB hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (outside_five no3 a5_7.symm d5) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    a3_5 (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7 off1
    off2 no3

private theorem rejectOffHLC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a3_7,d7,n5_7⟩ := m3
  exact excludeOffHLC hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    a3_5 (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    a3_7 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7 off1
    off2 no3

private theorem rejectOffHFL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  have d3 := m3
  exact excludeOffHFL hn c h x0 x1 x2 x3 x4 x5
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (payer_ne d5 d4 (by decide)).symm
    d5 off1 off2
    no3

private theorem rejectOffHFF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,a3_6,d6⟩ := m3
  exact excludeOffHFF hn c h x0 x1 x2 x3 x4 x5 x6
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    a3_6 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    d5 d6 off1
    off2 no3

private theorem rejectOffHFA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,n6_7,n6_8,n7_8,a3_6,a3_7,a3_8,d6,d7,d8⟩ := m3
  exact excludeOffHFA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    a3_6 (unequal_degrees d3 d7 (by decide)) a3_7
    (unequal_degrees d3 d8 (by decide)) a3_8 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    d5 d6 n6_7
    n6_8 d7 n7_8
    d8 off1 off2
    no3

private theorem rejectOffHFB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a6_8,d8⟩ := m3
  exact excludeOffHFB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (outside_five no3 a6_8.symm d6)
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_6
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    d5 (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) a6_7
    (unequal_degrees d6 d8 (by decide)) a6_8 d7
    (unequal_degrees d7 d8 (by decide)) d8 off1
    off2 no3

private theorem rejectOffHFC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a3_8,d8,n6_8⟩ := m3
  exact excludeOffHFC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    a3_6 (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm d5
    (unequal_degrees d5 d7 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    a6_7 n6_8 d7
    (unequal_degrees d7 d8 (by decide)) d8 off1
    off2 no3

private theorem rejectOffHAL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  have d3 := m3
  exact excludeOffHAL hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    a2_7 d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    off1 off2 no3

private theorem rejectOffHAF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,a3_8,d8⟩ := m3
  exact excludeOffHAF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 off1 off2
    no3

private theorem rejectOffHAA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludeOffHAA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    a2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) a3_10
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 n8_9 n8_10
    d9 n9_10 d10
    off1 off2 no3

private theorem rejectOffHAB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludeOffHAB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (outside_five no3 a8_10.symm d8) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    a2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10
    off1 off2 no3

private theorem rejectOffHAC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludeOffHAC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    a2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) a3_10 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10
    off1 off2 no3

private theorem rejectOffHBL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  have d3 := m3
  exact excludeOffHBL hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (outside_five no3 a5_7.symm d5) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7 off1
    off2 no3

private theorem rejectOffHBF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,a3_8,d8⟩ := m3
  exact excludeOffHBF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (outside_five no3 a5_7.symm d5) (unequal_degrees d1 d8 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) d8 off1
    off2 no3

private theorem rejectOffHBA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludeOffHBA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (outside_five no3 a5_7.symm d5) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    (unequal_degrees d3 d9 (by decide)) a3_9 (unequal_degrees d3 d10 (by decide))
    a3_10 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 n8_9 n8_10
    d9 n9_10 d10
    off1 off2 no3

private theorem rejectOffHBB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludeOffHBB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (outside_five no3 a5_7.symm d5) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (outside_five no3 a8_10.symm d8) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10
    off1 off2 no3

private theorem rejectOffHBC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludeOffHBC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (outside_five no3 a5_7.symm d5) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) a3_10
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10
    off1 off2 no3

private theorem rejectOffHCL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  have d3 := m3
  exact excludeOffHCL hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) a2_7
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d7 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7 off1
    off2 no3

private theorem rejectOffHCF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,x8,a3_8,d8⟩ := m3
  exact excludeOffHCF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) a2_7 (unequal_degrees d2 d8 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    d7 d8 off1
    off2 no3

private theorem rejectOffHCA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludeOffHCA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) a3_10 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    d8 n8_9 n8_10
    d9 n9_10 d10
    off1 off2 no3

private theorem rejectOffHCB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludeOffHCB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (outside_five no3 a8_10.symm d8) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10
    off1 off2 no3

private theorem rejectOffHCC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (d1 : G.degree x1 = 5) (no3 : ∀ t, G.Adj x1 t → G.degree t ≠ 3) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m2 m3
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludeOffHCC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) a2_5
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    a3_10 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 off1 off2
    no3

theorem dispatchH {v q x y p : Fin n} {i j : NKind}
    (dv : G.degree v = 4) (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (dp : 7 ≤ G.degree p) (e : Star4 G v q x y p)
    (dq : G.degree q = 5) (nq : ∀ t, G.Adj q t → G.degree t ≠ 3)
    (a : Marked G v x i) (b : Marked G v y j)
    (miss : ¬ G.Adj q p) (off : ¬ G.Adj x p) : False := by
  cases i <;> cases j
  · exact rejectOffHLL hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHLF hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHLA hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHLB hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHLC hn c h dv nt dp e dq nq a b miss off
  · exact miss (e.rot.rot.opposite hn h dv b.2.1).1.symm
  · exact rejectOffHFL hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHFF hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHFA hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHFB hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHFC hn c h dv nt dp e dq nq a b miss off
  · exact miss (e.rot.rot.opposite hn h dv b.2.1).1.symm
  · exact rejectOffHAL hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHAF hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHAA hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHAB hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHAC hn c h dv nt dp e dq nq a b miss off
  · exact miss (e.rot.rot.opposite hn h dv b.2.1).1.symm
  · exact rejectOffHBL hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHBF hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHBA hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHBB hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHBC hn c h dv nt dp e dq nq a b miss off
  · exact miss (e.rot.rot.opposite hn h dv b.2.1).1.symm
  · exact rejectOffHCL hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHCF hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHCA hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHCB hn c h dv nt dp e dq nq a b miss off
  · exact rejectOffHCC hn c h dv nt dp e dq nq a b miss off
  · exact miss (e.rot.rot.opposite hn h dv b.2.1).1.symm
  · exact miss (e.swap.opposite hn h dv a.2.1).1.symm
  · exact miss (e.swap.opposite hn h dv a.2.1).1.symm
  · exact miss (e.swap.opposite hn h dv a.2.1).1.symm
  · exact miss (e.swap.opposite hn h dv a.2.1).1.symm
  · exact miss (e.swap.opposite hn h dv a.2.1).1.symm
  · exact miss (e.swap.opposite hn h dv a.2.1).1.symm

end NineQuarters
