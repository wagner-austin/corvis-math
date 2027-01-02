import problems.nine_quarters.Connect
import problems.nine_quarters.cases.CaseOffLLL
import problems.nine_quarters.cases.CaseOffLLF
import problems.nine_quarters.cases.CaseOffLLA
import problems.nine_quarters.cases.CaseOffLLB
import problems.nine_quarters.cases.CaseOffLLC
import problems.nine_quarters.cases.CaseOffFLL
import problems.nine_quarters.cases.CaseOffFLF
import problems.nine_quarters.cases.CaseOffFLA
import problems.nine_quarters.cases.CaseOffFLB
import problems.nine_quarters.cases.CaseOffFLC
import problems.nine_quarters.cases.CaseOffFFL
import problems.nine_quarters.cases.CaseOffFFF
import problems.nine_quarters.cases.CaseOffFFA
import problems.nine_quarters.cases.CaseOffFFB
import problems.nine_quarters.cases.CaseOffFFC
import problems.nine_quarters.cases.CaseOffALL
import problems.nine_quarters.cases.CaseOffALF
import problems.nine_quarters.cases.CaseOffALA
import problems.nine_quarters.cases.CaseOffALB
import problems.nine_quarters.cases.CaseOffALC
import problems.nine_quarters.cases.CaseOffAFL
import problems.nine_quarters.cases.CaseOffAFF
import problems.nine_quarters.cases.CaseOffAFA
import problems.nine_quarters.cases.CaseOffAFB
import problems.nine_quarters.cases.CaseOffAFC
import problems.nine_quarters.cases.CaseOffAAL
import problems.nine_quarters.cases.CaseOffAAF
import problems.nine_quarters.cases.CaseOffAAA
import problems.nine_quarters.cases.CaseOffAAB
import problems.nine_quarters.cases.CaseOffAAC
import problems.nine_quarters.cases.CaseOffABL
import problems.nine_quarters.cases.CaseOffABF
import problems.nine_quarters.cases.CaseOffABA
import problems.nine_quarters.cases.CaseOffABB
import problems.nine_quarters.cases.CaseOffABC
import problems.nine_quarters.cases.CaseOffACL
import problems.nine_quarters.cases.CaseOffACF
import problems.nine_quarters.cases.CaseOffACA
import problems.nine_quarters.cases.CaseOffACB
import problems.nine_quarters.cases.CaseOffACC
import problems.nine_quarters.cases.CaseOffBLL
import problems.nine_quarters.cases.CaseOffBLF
import problems.nine_quarters.cases.CaseOffBLA
import problems.nine_quarters.cases.CaseOffBLB
import problems.nine_quarters.cases.CaseOffBLC
import problems.nine_quarters.cases.CaseOffBFL
import problems.nine_quarters.cases.CaseOffBFF
import problems.nine_quarters.cases.CaseOffBFA
import problems.nine_quarters.cases.CaseOffBFB
import problems.nine_quarters.cases.CaseOffBFC
import problems.nine_quarters.cases.CaseOffBBL
import problems.nine_quarters.cases.CaseOffBBF
import problems.nine_quarters.cases.CaseOffBBA
import problems.nine_quarters.cases.CaseOffBBB
import problems.nine_quarters.cases.CaseOffBBC
import problems.nine_quarters.cases.CaseOffBCL
import problems.nine_quarters.cases.CaseOffBCF
import problems.nine_quarters.cases.CaseOffBCA
import problems.nine_quarters.cases.CaseOffBCB
import problems.nine_quarters.cases.CaseOffBCC
import problems.nine_quarters.cases.CaseOffCLL
import problems.nine_quarters.cases.CaseOffCLF
import problems.nine_quarters.cases.CaseOffCLA
import problems.nine_quarters.cases.CaseOffCLB
import problems.nine_quarters.cases.CaseOffCLC
import problems.nine_quarters.cases.CaseOffCFL
import problems.nine_quarters.cases.CaseOffCFF
import problems.nine_quarters.cases.CaseOffCFA
import problems.nine_quarters.cases.CaseOffCFB
import problems.nine_quarters.cases.CaseOffCFC
import problems.nine_quarters.cases.CaseOffCCL
import problems.nine_quarters.cases.CaseOffCCF
import problems.nine_quarters.cases.CaseOffCCA
import problems.nine_quarters.cases.CaseOffCCB
import problems.nine_quarters.cases.CaseOffCCC
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option linter.unusedVariables false
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

private theorem rejectOffLLL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  have d3 := m3
  exact excludeOffLLL hn c h x0 x1 x2 x3 x4
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    d1 e.xy e.xz
    e.xp d2 e.yz
    e.yp d3 e.zp
    off1 off2

private theorem rejectOffLLF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,a3_5,d5⟩ := m3
  exact excludeOffLLF hn c h x0 x1 x2 x3 x4 x5
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) a3_5 (payer_ne d5 d4 (by decide)).symm
    d5 off1 off2

private theorem rejectOffLLA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,n5_6,n5_7,n6_7,a3_5,a3_6,a3_7,d5,d6,d7⟩ := m3
  exact excludeOffLLA hn c h x0 x1 x2 x3 x4 x5 x6 x7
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
    off1 off2

private theorem rejectOffLLB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a5_7,d7⟩ := m3
  exact excludeOffLLB hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) a3_5
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 d6 (unequal_degrees d6 d7 (by decide))
    d7 off1 off2

private theorem rejectOffLLC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a3_7,d7,n5_7⟩ := m3
  exact excludeOffLLC hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) a3_5
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_7
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    n5_7 d6 (unequal_degrees d6 d7 (by decide))
    d7 off1 off2

private theorem rejectOffFLL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  have d2 := m2
  have d3 := m3
  exact excludeOffFLL hn c h x0 x1 x2 x3 x4 x5
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (payer_ne d5 d4 (by decide)).symm
    d5 off1 off2

private theorem rejectOffFLF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  have d2 := m2
  obtain ⟨d3,x6,a3_6,d6⟩ := m3
  exact excludeOffFLF hn c h x0 x1 x2 x3 x4 x5 x6
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    a3_6 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    d5 d6 off1
    off2

private theorem rejectOffFLA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  have d2 := m2
  obtain ⟨d3,x6,x7,x8,n6_7,n6_8,n7_8,a3_6,a3_7,a3_8,d6,d7,d8⟩ := m3
  exact excludeOffFLA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    a3_6 (unequal_degrees d3 d7 (by decide)) a3_7
    (unequal_degrees d3 d8 (by decide)) a3_8 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    d5 d6 n6_7
    n6_8 d7 n7_8
    d8 off1 off2

private theorem rejectOffFLB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  have d2 := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a6_8,d8⟩ := m3
  exact excludeOffFLB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) a3_6 (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm d5
    (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) a6_7 (unequal_degrees d6 d8 (by decide))
    a6_8 d7 (unequal_degrees d7 d8 (by decide))
    d8 off1 off2

private theorem rejectOffFLC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  have d2 := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a3_8,d8,n6_8⟩ := m3
  exact excludeOffFLC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_6
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm d5 (unequal_degrees d5 d7 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) a6_7
    n6_8 d7 (unequal_degrees d7 d8 (by decide))
    d8 off1 off2

private theorem rejectOffFFL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  have d3 := m3
  exact excludeOffFFL hn c h x0 x1 x2 x3 x4 x5 x6
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    d5 d6 off1
    off2

private theorem rejectOffFFF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,a3_7,d7⟩ := m3
  exact excludeOffFFF hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_7
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 d6 d7
    off1 off2

private theorem rejectOffFFA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,n7_8,n7_9,n8_9,a3_7,a3_8,a3_9,d7,d8,d9⟩ := m3
  exact excludeOffFFA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_7
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    a3_9 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    d5 d6 d7
    n7_8 n7_9 d8
    n8_9 d9 off1
    off2

private theorem rejectOffFFB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,a3_7,d7,a7_8,d8,a7_9,d9⟩ := m3
  exact excludeOffFFB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (outside_low nt a7_8 d7) (unequal_degrees d0 d9 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    a3_7 (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm d5
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide)) d6
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) a7_8 (unequal_degrees d7 d9 (by decide))
    a7_9 d8 (unequal_degrees d8 d9 (by decide))
    d9 off1 off2

private theorem rejectOffFFC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,a3_7,d7,a7_8,d8,a3_9,d9,n7_9⟩ := m3
  exact excludeOffFFC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (outside_low nt a7_8 d7) (unequal_degrees d0 d9 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) a3_7
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm d5
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d8 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) a7_8
    n7_9 d8 (unequal_degrees d8 d9 (by decide))
    d9 off1 off2

private theorem rejectOffALL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  have d2 := m2
  have d3 := m3
  exact excludeOffALL hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    off1 off2

private theorem rejectOffALF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,a3_8,d8⟩ := m3
  exact excludeOffALF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 off1 off2

private theorem rejectOffALA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludeOffALA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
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
    off1 off2

private theorem rejectOffALB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludeOffALB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    n6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 off1
    off2

private theorem rejectOffALC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludeOffALC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    a3_10 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) d6
    n6_7 (unequal_degrees d6 d9 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 off1
    off2

private theorem rejectOffAFL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  have d3 := m3
  exact excludeOffAFL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 off1 off2

private theorem rejectOffAFF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,a3_9,d9⟩ := m3
  exact excludeOffAFF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    a1_6 (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 d9 off1
    off2

private theorem rejectOffAFA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,n9_10,n9_11,n10_11,a3_9,a3_10,a3_11,d9,d10,d11⟩ := m3
  exact excludeOffAFA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) a3_10
    (unequal_degrees d3 d11 (by decide)) a3_11 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 d9 n9_10
    n9_11 d10 n10_11
    d11 off1 off2

private theorem rejectOffAFB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a9_11,d11⟩ := m3
  exact excludeOffAFB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    d5 n5_6 n5_7
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) d6
    n6_7 (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    d8 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) a9_10
    (unequal_degrees d9 d11 (by decide)) a9_11 d10
    (unequal_degrees d10 d11 (by decide)) d11 off1
    off2

private theorem rejectOffAFC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludeOffAFC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm d5
    n5_6 n5_7 (unequal_degrees d5 d10 (by decide))
    d6 n6_7 (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d10 (by decide)) d8
    (unequal_degrees d8 d10 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    a9_10 n9_11 d10
    (unequal_degrees d10 d11 (by decide)) d11 off1
    off2

private theorem rejectOffAAL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  have d3 := m3
  exact excludeOffAAL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) a2_9 (unequal_degrees d2 d10 (by decide))
    a2_10 d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 n8_9 n8_10
    d9 n9_10 d10
    off1 off2

private theorem rejectOffAAF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,a3_11,d11⟩ := m3
  exact excludeOffAAF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    a2_9 (unequal_degrees d2 d10 (by decide)) a2_10
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 n8_9 n8_10
    d9 n9_10 d10
    d11 off1 off2

private theorem rejectOffAAA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludeOffAAA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) a2_9 (unequal_degrees d2 d10 (by decide))
    a2_10 (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d13 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (unequal_degrees d3 d12 (by decide))
    a3_12 (unequal_degrees d3 d13 (by decide)) a3_13
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm
    d5 n5_6 n5_7
    d6 n6_7 d7
    d8 n8_9 n8_10
    d9 n9_10 d10
    d11 n11_12 n11_13
    d12 n12_13 d13
    off1 off2

private theorem rejectOffAAB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludeOffAAB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) a2_9 (unequal_degrees d2 d10 (by decide))
    a2_10 (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d13 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (unequal_degrees d3 d12 (by decide))
    (unequal_degrees d3 d13 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm
    (payer_ne d13 d4 (by decide)).symm d5 n5_6
    n5_7 (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide))
    d6 n6_7 (unequal_degrees d6 d12 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d13 (by decide)) d8 n8_9
    n8_10 (unequal_degrees d8 d12 (by decide)) (unequal_degrees d8 d13 (by decide))
    d9 n9_10 (unequal_degrees d9 d12 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    (unequal_degrees d10 d13 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 (unequal_degrees d11 d13 (by decide)) a11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffAAC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludeOffAAC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) a2_9 (unequal_degrees d2 d10 (by decide))
    a2_10 (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d13 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (unequal_degrees d3 d12 (by decide))
    (unequal_degrees d3 d13 (by decide)) a3_13 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm d5
    n5_6 n5_7 (unequal_degrees d5 d12 (by decide))
    d6 n6_7 (unequal_degrees d6 d12 (by decide))
    d7 (unequal_degrees d7 d12 (by decide)) d8
    n8_9 n8_10 (unequal_degrees d8 d12 (by decide))
    d9 n9_10 (unequal_degrees d9 d12 (by decide))
    d10 (unequal_degrees d10 d12 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 n11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffABL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  have d3 := m3
  exact excludeOffABL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    n6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 off1
    off2

private theorem rejectOffABF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,a3_11,d11⟩ := m3
  exact excludeOffABF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    n6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) d11 off1
    off2

private theorem rejectOffABA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludeOffABA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (unequal_degrees d3 d12 (by decide)) a3_12 (unequal_degrees d3 d13 (by decide))
    a3_13 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm
    (payer_ne d13 d4 (by decide)).symm d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide))
    d11 n11_12 n11_13
    d12 n12_13 d13
    off1 off2

private theorem rejectOffABB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludeOffABB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d12 (by decide)) (unequal_degrees d6 d13 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 (unequal_degrees d8 d12 (by decide)) (unequal_degrees d8 d13 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d12 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 (unequal_degrees d11 d13 (by decide)) a11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffABC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludeOffABC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide)) a3_13
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d12 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 (unequal_degrees d8 d12 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 n11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffACL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  have d3 := m3
  exact excludeOffACL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) a2_10
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d10 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) d6
    n6_7 (unequal_degrees d6 d9 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 off1
    off2

private theorem rejectOffACF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,a3_11,d11⟩ := m3
  exact excludeOffACF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) a1_6
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) a2_10 (unequal_degrees d2 d11 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    d10 d11 off1
    off2

private theorem rejectOffACA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludeOffACA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) a2_10
    (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (unequal_degrees d3 d12 (by decide)) a3_12
    (unequal_degrees d3 d13 (by decide)) a3_13 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    d11 n11_12 n11_13
    d12 n12_13 d13
    off1 off2

private theorem rejectOffACB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludeOffACB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) a2_10
    (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d12 (by decide)) (unequal_degrees d6 d13 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 (unequal_degrees d8 d12 (by decide)) (unequal_degrees d8 d13 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    (unequal_degrees d10 d13 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 (unequal_degrees d11 d13 (by decide)) a11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffACC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludeOffACC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) a1_6 (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide))
    (unequal_degrees d1 d13 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) a2_10
    (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide))
    a3_13 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm
    (payer_ne d13 d4 (by decide)).symm d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d12 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d12 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d12 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 (unequal_degrees d8 d12 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13 off1 off2

private theorem rejectOffBLL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  have d2 := m2
  have d3 := m3
  exact excludeOffBLL hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d7 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 d6 (unequal_degrees d6 d7 (by decide))
    d7 off1 off2

private theorem rejectOffBLF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,a3_8,d8⟩ := m3
  exact excludeOffBLF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 off1 off2

private theorem rejectOffBLA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludeOffBLA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) a3_10
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) d8
    n8_9 n8_10 d9
    n9_10 d10 off1
    off2

private theorem rejectOffBLB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludeOffBLB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 off1 off2

private theorem rejectOffBLC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludeOffBLC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    a3_10 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 off1 off2

private theorem rejectOffBFL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  have d3 := m3
  exact excludeOffBFL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    d8 off1 off2

private theorem rejectOffBFF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,a3_9,d9⟩ := m3
  exact excludeOffBFF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) d8
    d9 off1 off2

private theorem rejectOffBFA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,n9_10,n9_11,n10_11,a3_9,a3_10,a3_11,d9,d10,d11⟩ := m3
  exact excludeOffBFA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) a3_10
    (unequal_degrees d3 d11 (by decide)) a3_11 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 d9
    n9_10 n9_11 d10
    n10_11 d11 off1
    off2

private theorem rejectOffBFB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a9_11,d11⟩ := m3
  exact excludeOffBFB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d11 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d10 (by decide))
    (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    a9_10 (unequal_degrees d9 d11 (by decide)) a9_11
    d10 (unequal_degrees d10 d11 (by decide)) d11
    off1 off2

private theorem rejectOffBFC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludeOffBFC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d10 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    d8 (unequal_degrees d8 d10 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) a9_10 n9_11
    d10 (unequal_degrees d10 d11 (by decide)) d11
    off1 off2

private theorem rejectOffBBL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  have d3 := m3
  exact excludeOffBBL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 off1 off2

private theorem rejectOffBBF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,a3_11,d11⟩ := m3
  exact excludeOffBBF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) d11
    off1 off2

private theorem rejectOffBBA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludeOffBBA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (unequal_degrees d3 d12 (by decide)) a3_12
    (unequal_degrees d3 d13 (by decide)) a3_13 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d12 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d13 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide))
    d11 n11_12 n11_13
    d12 n12_13 d13
    off1 off2

private theorem rejectOffBBB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludeOffBBB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 (unequal_degrees d8 d12 (by decide)) (unequal_degrees d8 d13 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d12 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 (unequal_degrees d11 d13 (by decide)) a11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffBBC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludeOffBBC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide))
    a3_13 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm
    (payer_ne d13 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 (unequal_degrees d8 d12 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d11 (by decide))
    (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 n11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffBCL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  have d3 := m3
  exact excludeOffBCL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    a2_10 d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d10 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 off1 off2

private theorem rejectOffBCF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,a3_11,d11⟩ := m3
  exact excludeOffBCF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) a2_10
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d9 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide))
    (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) d10 d11
    off1 off2

private theorem rejectOffBCA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludeOffBCA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    a2_10 (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d13 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (unequal_degrees d3 d12 (by decide))
    a3_12 (unequal_degrees d3 d13 (by decide)) a3_13
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d12 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    d11 n11_12 n11_13
    d12 n12_13 d13
    off1 off2

private theorem rejectOffBCB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludeOffBCB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    a2_10 (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d13 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (unequal_degrees d3 d12 (by decide))
    (unequal_degrees d3 d13 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm
    (payer_ne d13 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 (unequal_degrees d8 d12 (by decide)) (unequal_degrees d8 d13 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    (unequal_degrees d10 d13 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 (unequal_degrees d11 d13 (by decide)) a11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

private theorem rejectOffBCC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludeOffBCC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    a2_10 (unequal_degrees d2 d11 (by decide)) (unequal_degrees d2 d12 (by decide))
    (unequal_degrees d2 d13 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) a3_11 (unequal_degrees d3 d12 (by decide))
    (unequal_degrees d3 d13 (by decide)) a3_13 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d12 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d13 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 (unequal_degrees d8 d12 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13 off1 off2

private theorem rejectOffCLL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  have d2 := m2
  have d3 := m3
  exact excludeOffCLL hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    n5_7 d6 (unequal_degrees d6 d7 (by decide))
    d7 off1 off2

private theorem rejectOffCLF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,a3_8,d8⟩ := m3
  exact excludeOffCLF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) d7
    d8 off1 off2

private theorem rejectOffCLA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludeOffCLA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    (unequal_degrees d3 d9 (by decide)) a3_9 (unequal_degrees d3 d10 (by decide))
    a3_10 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 d8
    n8_9 n8_10 d9
    n9_10 d10 off1
    off2

private theorem rejectOffCLB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludeOffCLB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 off1 off2

private theorem rejectOffCLC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  have d2 := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludeOffCLC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) a3_10 (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 off1
    off2

private theorem rejectOffCFL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  have d3 := m3
  exact excludeOffCFL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) d7
    d8 off1 off2

private theorem rejectOffCFF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,a3_9,d9⟩ := m3
  exact excludeOffCFF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) a1_7 (unequal_degrees d1 d8 (by decide))
    (unequal_degrees d1 d9 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) a2_8
    (unequal_degrees d2 d9 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d9 (by decide)) d7 d8
    d9 off1 off2

private theorem rejectOffCFA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,n9_10,n9_11,n10_11,a3_9,a3_10,a3_11,d9,d10,d11⟩ := m3
  exact excludeOffCFA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) a3_10 (unequal_degrees d3 d11 (by decide))
    a3_11 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 d8 d9
    n9_10 n9_11 d10
    n10_11 d11 off1
    off2

private theorem rejectOffCFB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a9_11,d11⟩ := m3
  exact excludeOffCFB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) a3_9 (unequal_degrees d3 d10 (by decide))
    (unequal_degrees d3 d11 (by decide)) (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d10 (by decide))
    (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    a9_10 (unequal_degrees d9 d11 (by decide)) a9_11
    d10 (unequal_degrees d10 d11 (by decide)) d11
    off1 off2

private theorem rejectOffCFC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,a2_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludeOffCFC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 (unequal_degrees d5 d10 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d10 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) a9_10
    n9_11 d10 (unequal_degrees d10 d11 (by decide))
    d11 off1 off2

private theorem rejectOffCCL {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .L) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  have d3 := m3
  exact excludeOffCCL hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) a2_10 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d10 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 off1
    off2

private theorem rejectOffCCF {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .F) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,a3_11,d11⟩ := m3
  exact excludeOffCCF hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    a1_7 (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide))
    (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    a2_10 (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) d10
    d11 off1 off2

private theorem rejectOffCCA {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .A) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludeOffCCA hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (unequal_degrees d0 d12 (by decide)) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) a2_10 (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (unequal_degrees d3 d12 (by decide)) a3_12 (unequal_degrees d3 d13 (by decide))
    a3_13 (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm
    (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm
    (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm
    (payer_ne d13 d4 (by decide)).symm d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d12 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide))
    d10 d11 n11_12
    n11_13 d12 n12_13
    d13 off1 off2

private theorem rejectOffCCB {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .B) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludeOffCCB hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) a2_10 (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide)) (payer_ne d5 d4 (by decide)).symm
    (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm (payer_ne d8 d4 (by decide)).symm
    (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm (payer_ne d11 d4 (by decide)).symm
    (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d13 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 (unequal_degrees d8 d12 (by decide))
    (unequal_degrees d8 d13 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 (unequal_degrees d11 d13 (by decide))
    a11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13 off1 off2

private theorem rejectOffCCC {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : 7 ≤ G.degree x4) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) (off1 : ¬ G.Adj x1 x4) (off2 : ¬ G.Adj x2 x4) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludeOffCCC hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) (outside_low nt a11_12 d11) (unequal_degrees d0 d13 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) a1_5
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide)) a1_7
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) (unequal_degrees d1 d12 (by decide)) (unequal_degrees d1 d13 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) a2_10 (unequal_degrees d2 d11 (by decide))
    (unequal_degrees d2 d12 (by decide)) (unequal_degrees d2 d13 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide)) a3_13
    (payer_ne d5 d4 (by decide)).symm (payer_ne d6 d4 (by decide)).symm (payer_ne d7 d4 (by decide)).symm
    (payer_ne d8 d4 (by decide)).symm (payer_ne d9 d4 (by decide)).symm (payer_ne d10 d4 (by decide)).symm
    (payer_ne d11 d4 (by decide)).symm (payer_ne d12 d4 (by decide)).symm (payer_ne d13 d4 (by decide)).symm
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d12 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d12 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 (unequal_degrees d8 d12 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide))
    d10 (unequal_degrees d10 d12 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 n11_13
    d12 (unequal_degrees d12 d13 (by decide)) d13
    off1 off2

theorem dispatchF {v x y z p : Fin n} {i j k : NKind}
    (dv : G.degree v = 4) (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (dp : 7 ≤ G.degree p) (e : Star4 G v x y z p)
    (m1 : Marked G v x i) (m2 : Marked G v y j) (m3 : Marked G v z k)
    (off1 : ¬ G.Adj x p) (off2 : ¬ G.Adj y p) : False := by
  cases i <;> cases j <;> cases k
  · exact rejectOffLLL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffLLF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffLLA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffLLB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffLLC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffFLL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffFLF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffFLA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffFLB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffFLC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffALL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffALF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffALA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffALB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffALC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffBLL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBLF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBLA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBLB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBLC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffCLL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCLF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCLA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCLB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCLC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact rejectOffFLL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFLF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFLA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFLB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFLC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffFFL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFFF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFFA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFFB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffFFC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffAFL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffAFF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffAFA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffAFB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffAFC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffBFL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBFF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBFA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBFB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBFC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffCFL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCFF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCFA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCFB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffCFC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact rejectOffALL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffALF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffALA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffALB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffALC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffAFL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAFF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAFA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAFB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAFC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffAAL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAAF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAAA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAAB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffAAC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffABL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffABF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffABA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffABB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffABC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffACL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffACF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffACA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffACB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffACC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact rejectOffBLL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBLF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBLA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBLB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBLC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffBFL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBFF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBFA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBFB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBFC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffABL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffABF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffABA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffABB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffABC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffBBL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBBF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBBA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBBB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBBC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffBCL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBCF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBCA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBCB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffBCC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact rejectOffCLL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCLF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCLA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCLB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCLC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffCFL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCFF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCFA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCFB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCFC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffACL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffACF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffACA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffACB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffACC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffBCL hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBCF hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBCA hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBCB hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact rejectOffBCC hn c h dv nt dp e.swap m2 m1 m3 off2 off1
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact rejectOffCCL hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCCF hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCCA hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCCB hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact rejectOffCCC hn c h dv nt dp e m1 m2 m3 off1 off2
  · exact port_miss hn h dv e.rot.rot m3 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e.swap m2 off1
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2
  · exact port_miss hn h dv e m1 off2

end NineQuarters
