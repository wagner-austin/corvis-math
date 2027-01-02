import problems.nine_quarters.Connect
import problems.nine_quarters.cases.CasefamilyAAA5
import problems.nine_quarters.cases.CasefamilyAAA6
import problems.nine_quarters.cases.CasefamilyAAB5
import problems.nine_quarters.cases.CasefamilyAAB6
import problems.nine_quarters.cases.CasefamilyAAC5
import problems.nine_quarters.cases.CasefamilyAAC6
import problems.nine_quarters.cases.CasefamilyAAO5
import problems.nine_quarters.cases.CasefamilyAAO6
import problems.nine_quarters.cases.CasefamilyABB5
import problems.nine_quarters.cases.CasefamilyABB6
import problems.nine_quarters.cases.CasefamilyABC5
import problems.nine_quarters.cases.CasefamilyABC6
import problems.nine_quarters.cases.CasefamilyABO5
import problems.nine_quarters.cases.CasefamilyABO6
import problems.nine_quarters.cases.CasefamilyACC5
import problems.nine_quarters.cases.CasefamilyACC6
import problems.nine_quarters.cases.CasefamilyACO5
import problems.nine_quarters.cases.CasefamilyACO6
import problems.nine_quarters.cases.CasefamilyBBB5
import problems.nine_quarters.cases.CasefamilyBBB6
import problems.nine_quarters.cases.CasefamilyBBC5
import problems.nine_quarters.cases.CasefamilyBBC6
import problems.nine_quarters.cases.CasefamilyBBO5
import problems.nine_quarters.cases.CasefamilyBBO6
import problems.nine_quarters.cases.CasefamilyBCC5
import problems.nine_quarters.cases.CasefamilyBCC6
import problems.nine_quarters.cases.CasefamilyBCO5
import problems.nine_quarters.cases.CasefamilyBCO6
import problems.nine_quarters.cases.CasefamilyCCC5
import problems.nine_quarters.cases.CasefamilyCCC6
import problems.nine_quarters.cases.CasefamilyCCO5
import problems.nine_quarters.cases.CasefamilyCCO6
import problems.nine_quarters.cases.CasefamilyFAA5
import problems.nine_quarters.cases.CasefamilyFAA6
import problems.nine_quarters.cases.CasefamilyFAB5
import problems.nine_quarters.cases.CasefamilyFAB6
import problems.nine_quarters.cases.CasefamilyFAC5
import problems.nine_quarters.cases.CasefamilyFAC6
import problems.nine_quarters.cases.CasefamilyFAO5
import problems.nine_quarters.cases.CasefamilyFAO6
import problems.nine_quarters.cases.CasefamilyFBB5
import problems.nine_quarters.cases.CasefamilyFBB6
import problems.nine_quarters.cases.CasefamilyFBC5
import problems.nine_quarters.cases.CasefamilyFBC6
import problems.nine_quarters.cases.CasefamilyFBO5
import problems.nine_quarters.cases.CasefamilyFBO6
import problems.nine_quarters.cases.CasefamilyFCC5
import problems.nine_quarters.cases.CasefamilyFCC6
import problems.nine_quarters.cases.CasefamilyFCO5
import problems.nine_quarters.cases.CasefamilyFCO6
import problems.nine_quarters.cases.CasefamilyFFA5
import problems.nine_quarters.cases.CasefamilyFFA6
import problems.nine_quarters.cases.CasefamilyFFB5
import problems.nine_quarters.cases.CasefamilyFFB6
import problems.nine_quarters.cases.CasefamilyFFC5
import problems.nine_quarters.cases.CasefamilyFFC6
import problems.nine_quarters.cases.CasefamilyFFO5
import problems.nine_quarters.cases.CasefamilyFFO6
import problems.nine_quarters.cases.CasefamilyLAA5
import problems.nine_quarters.cases.CasefamilyLAA6
import problems.nine_quarters.cases.CasefamilyLAB5
import problems.nine_quarters.cases.CasefamilyLAB6
import problems.nine_quarters.cases.CasefamilyLAC5
import problems.nine_quarters.cases.CasefamilyLAC6
import problems.nine_quarters.cases.CasefamilyLAO5
import problems.nine_quarters.cases.CasefamilyLAO6
import problems.nine_quarters.cases.CasefamilyLBB5
import problems.nine_quarters.cases.CasefamilyLBB6
import problems.nine_quarters.cases.CasefamilyLBC5
import problems.nine_quarters.cases.CasefamilyLBC6
import problems.nine_quarters.cases.CasefamilyLBO5
import problems.nine_quarters.cases.CasefamilyLBO6
import problems.nine_quarters.cases.CasefamilyLCC5
import problems.nine_quarters.cases.CasefamilyLCC6
import problems.nine_quarters.cases.CasefamilyLCO5
import problems.nine_quarters.cases.CasefamilyLCO6
import problems.nine_quarters.cases.CasefamilyLFA5
import problems.nine_quarters.cases.CasefamilyLFA6
import problems.nine_quarters.cases.CasefamilyLFB5
import problems.nine_quarters.cases.CasefamilyLFB6
import problems.nine_quarters.cases.CasefamilyLFC5
import problems.nine_quarters.cases.CasefamilyLFC6
import problems.nine_quarters.cases.CasefamilyLFO5
import problems.nine_quarters.cases.CasefamilyLFO6
import problems.nine_quarters.cases.CasefamilyLLA5
import problems.nine_quarters.cases.CasefamilyLLA6
import problems.nine_quarters.cases.CasefamilyLLB5
import problems.nine_quarters.cases.CasefamilyLLB6
import problems.nine_quarters.cases.CasefamilyLLC5
import problems.nine_quarters.cases.CasefamilyLLC6
import problems.nine_quarters.cases.CasefamilyLLO5
import problems.nine_quarters.cases.CasefamilyLLO6
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option linter.unusedVariables false
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

private theorem rejectfamilyAAA5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludefamilyAAA5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide))
    (unequal_degrees d4 d13 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 d8 n8_9
    n8_10 d9 n9_10
    d10 d11 n11_12
    n11_13 d12 n12_13
    d13

private theorem rejectfamilyAAA6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,n11_12,n11_13,n12_13,a3_11,a3_12,a3_13,d11,d12,d13⟩ := m3
  exact excludefamilyAAA6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide))
    (unequal_degrees d4 d13 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 d8 n8_9
    n8_10 d9 n9_10
    d10 d11 n11_12
    n11_13 d12 n12_13
    d13

private theorem rejectfamilyAAB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludefamilyAAB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d13 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) d5 n5_6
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

private theorem rejectfamilyAAB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludefamilyAAB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d13 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide)) d5
    n5_6 n5_7 (unequal_degrees d5 d12 (by decide))
    (unequal_degrees d5 d13 (by decide)) d6 n6_7
    (unequal_degrees d6 d12 (by decide)) (unequal_degrees d6 d13 (by decide)) d7
    (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide)) d8
    n8_9 n8_10 (unequal_degrees d8 d12 (by decide))
    (unequal_degrees d8 d13 (by decide)) d9 n9_10
    (unequal_degrees d9 d12 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 (unequal_degrees d11 d13 (by decide))
    a11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyAAC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyAAC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d13 (by decide)) a3_13 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide))
    d5 n5_6 n5_7
    (unequal_degrees d5 d12 (by decide)) d6 n6_7
    (unequal_degrees d6 d12 (by decide)) d7 (unequal_degrees d7 d12 (by decide))
    d8 n8_9 n8_10
    (unequal_degrees d8 d12 (by decide)) d9 n9_10
    (unequal_degrees d9 d12 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyAAC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyAAC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d13 (by decide)) a3_13 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide))
    d5 n5_6 n5_7
    (unequal_degrees d5 d12 (by decide)) d6 n6_7
    (unequal_degrees d6 d12 (by decide)) d7 (unequal_degrees d7 d12 (by decide))
    d8 n8_9 n8_10
    (unequal_degrees d8 d12 (by decide)) d9 n9_10
    (unequal_degrees d9 d12 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyAAO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyAAO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 d8 n8_9
    n8_10 d9 n9_10
    d10 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyAAO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,n8_9,n8_10,n9_10,a2_8,a2_9,a2_10,d8,d9,d10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyAAO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 d8 n8_9
    n8_10 d9 n9_10
    d10 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyABB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludefamilyABB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d12 (by decide)) (unequal_degrees d5 d13 (by decide)) d6
    n6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide))
    (unequal_degrees d6 d12 (by decide)) (unequal_degrees d6 d13 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d13 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    (unequal_degrees d8 d12 (by decide)) (unequal_degrees d8 d13 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    (unequal_degrees d11 d13 (by decide)) a11_13 d12
    (unequal_degrees d12 d13 (by decide)) d13

private theorem rejectfamilyABB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludefamilyABB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d12 (by decide)) (unequal_degrees d3 d13 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide))
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide))
    (unequal_degrees d5 d13 (by decide)) d6 n6_7
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d12 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 (unequal_degrees d8 d12 (by decide))
    (unequal_degrees d8 d13 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 (unequal_degrees d11 d13 (by decide))
    a11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyABC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyABC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide))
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

private theorem rejectfamilyABC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyABC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide))
    (unequal_degrees d4 d13 (by decide)) d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 n6_7
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d12 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d12 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    (unequal_degrees d8 d12 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyABO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyABO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (outside_five no3 a8_10.symm d8) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyABO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyABO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (outside_five no3 a8_10.symm d8) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) d6 n6_7
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyACC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyACC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    a3_13 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide)) d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 n6_7
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d12 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d12 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    (unequal_degrees d8 d12 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d12 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 n11_13 d12
    (unequal_degrees d12 d13 (by decide)) d13

private theorem rejectfamilyACC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyACC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    a3_13 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide)) d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 n6_7
    (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d12 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d12 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    (unequal_degrees d8 d12 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d12 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 n11_13 d12
    (unequal_degrees d12 d13 (by decide)) d13

private theorem rejectfamilyACO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyACO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) d6 n6_7
    (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyACO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .A) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,n5_6,n5_7,n6_7,a1_5,a1_6,a1_7,d5,d6,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyACO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) d6 n6_7
    (unequal_degrees d6 d9 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyBBB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludefamilyBBB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide))
    (unequal_degrees d5 d13 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 (unequal_degrees d8 d12 (by decide))
    (unequal_degrees d8 d13 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 (unequal_degrees d11 d13 (by decide))
    a11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyBBB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a11_13,d13⟩ := m3
  exact excludefamilyBBB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide))
    (unequal_degrees d4 d13 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide))
    (unequal_degrees d5 d13 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 (unequal_degrees d8 d12 (by decide))
    (unequal_degrees d8 d13 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide)) d11
    (unequal_degrees d11 d12 (by decide)) a11_12 (unequal_degrees d11 d13 (by decide))
    a11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyBBC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyBBC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    a3_13 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d12 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide))
    (unequal_degrees d6 d11 (by decide)) (unequal_degrees d6 d13 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide))
    (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 (unequal_degrees d8 d12 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide))
    d10 (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide))
    (unequal_degrees d10 d13 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 n11_13 d12
    (unequal_degrees d12 d13 (by decide)) d13

private theorem rejectfamilyBBC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyBBC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    a3_13 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) (unequal_degrees d7 d12 (by decide))
    (unequal_degrees d7 d13 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    (unequal_degrees d8 d12 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d11 (by decide)) (unequal_degrees d10 d12 (by decide)) (unequal_degrees d10 d13 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyBBO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyBBO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d6 (by decide)) (outside_five no3 a5_7.symm d5) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (outside_five no3 a8_10.symm d8) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyBBO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a8_10,d10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyBBO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d6 (by decide)) (outside_five no3 a5_7.symm d5) (unequal_degrees d3 d8 (by decide))
    (unequal_degrees d3 d9 (by decide)) (outside_five no3 a8_10.symm d8) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 (unequal_degrees d8 d10 (by decide))
    a8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyBCC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyBCC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d13 (by decide)) a3_13 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide)) d5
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
    d13

private theorem rejectfamilyBCC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyBCC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    (unequal_degrees d3 d13 (by decide)) a3_13 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide)) (unequal_degrees d4 d13 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    (unequal_degrees d7 d12 (by decide)) (unequal_degrees d7 d13 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    (unequal_degrees d8 d12 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    (unequal_degrees d9 d11 (by decide)) (unequal_degrees d9 d13 (by decide)) d10
    (unequal_degrees d10 d12 (by decide)) d11 (unequal_degrees d11 d12 (by decide))
    a11_12 n11_13 d12
    (unequal_degrees d12 d13 (by decide)) d13

private theorem rejectfamilyBCO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyBCO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (outside_five no3 a5_7.symm d5)
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyBCO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .B) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a5_7,d7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyBCO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (outside_five no3 a5_7.symm d5)
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyCCC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyCCC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide))
    (unequal_degrees d4 d13 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d12 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 (unequal_degrees d8 d12 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyCCC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,x11,x12,x13,a3_11,d11,a11_12,d12,a3_13,d13,n11_13⟩ := m3
  exact excludefamilyCCC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) (unequal_degrees d4 d12 (by decide))
    (unequal_degrees d4 d13 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    (unequal_degrees d5 d12 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    (unequal_degrees d6 d13 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d12 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 (unequal_degrees d8 d12 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) (unequal_degrees d9 d11 (by decide))
    (unequal_degrees d9 d13 (by decide)) d10 (unequal_degrees d10 d12 (by decide))
    d11 (unequal_degrees d11 d12 (by decide)) a11_12
    n11_13 d12 (unequal_degrees d12 d13 (by decide))
    d13

private theorem rejectfamilyCCO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyCCO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyCCO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .C) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,x6,x7,a1_5,d5,a5_6,d6,a1_7,d7,n5_7⟩ := m1
  obtain ⟨d2,x8,x9,x10,a2_8,d8,a8_9,d9,a2_10,d10,n8_10⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyCCO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFAA5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,n9_10,n9_11,n10_11,a3_9,a3_10,a3_11,d9,d10,d11⟩ := m3
  exact excludefamilyFAA5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) a3_10
    (unequal_degrees d3 d11 (by decide)) a3_11 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 d6
    n6_7 n6_8 d7
    n7_8 d8 d9
    n9_10 n9_11 d10
    n10_11 d11

private theorem rejectfamilyFAA6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,n9_10,n9_11,n10_11,a3_9,a3_10,a3_11,d9,d10,d11⟩ := m3
  exact excludefamilyFAA6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (unequal_degrees d0 d10 (by decide))
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) a3_10
    (unequal_degrees d3 d11 (by decide)) a3_11 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 d6
    n6_7 n6_8 d7
    n7_8 d8 d9
    n9_10 n9_11 d10
    n10_11 d11

private theorem rejectfamilyFAB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a9_11,d11⟩ := m3
  exact excludefamilyFAB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) a2_7 (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    d5 (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide))
    d6 n6_7 n6_8
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    n7_8 (unequal_degrees d7 d10 (by decide)) (unequal_degrees d7 d11 (by decide))
    d8 (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) a9_10
    (unequal_degrees d9 d11 (by decide)) a9_11 d10
    (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFAB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a9_11,d11⟩ := m3
  exact excludefamilyFAB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) a2_7 (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d11 (by decide)) d6 n6_7
    n6_8 (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide))
    d7 n7_8 (unequal_degrees d7 d10 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d10 (by decide))
    (unequal_degrees d8 d11 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    a9_10 (unequal_degrees d9 d11 (by decide)) a9_11
    d10 (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFAC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludefamilyFAC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    d5 (unequal_degrees d5 d10 (by decide)) d6
    n6_7 n6_8 (unequal_degrees d6 d10 (by decide))
    d7 n7_8 (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d10 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) a9_10 n9_11
    d10 (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFAC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludefamilyFAC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) a2_8 (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    d5 (unequal_degrees d5 d10 (by decide)) d6
    n6_7 n6_8 (unequal_degrees d6 d10 (by decide))
    d7 n7_8 (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d10 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) a9_10 n9_11
    d10 (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFAO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFAO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) a2_8 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 d6
    n6_7 n6_8 d7
    n7_8 d8 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFAO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,n6_7,n6_8,n7_8,a2_6,a2_7,a2_8,d6,d7,d8⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFAO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) a2_8 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 d6
    n6_7 n6_8 d7
    n7_8 d8 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFBB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a6_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a9_11,d11⟩ := m3
  exact excludefamilyFBB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) d5
    (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide))
    (unequal_degrees d5 d11 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    a6_7 (unequal_degrees d6 d8 (by decide)) a6_8
    (unequal_degrees d6 d10 (by decide)) (unequal_degrees d6 d11 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d10 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) a9_10
    (unequal_degrees d9 d11 (by decide)) a9_11 d10
    (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFBB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a6_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a9_11,d11⟩ := m3
  exact excludefamilyFBB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    (unequal_degrees d2 d6 (by decide)) a2_6 (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    (unequal_degrees d4 d11 (by decide)) d5 (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide)) (unequal_degrees d5 d11 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) a6_7
    (unequal_degrees d6 d8 (by decide)) a6_8 (unequal_degrees d6 d10 (by decide))
    (unequal_degrees d6 d11 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d10 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) a9_10 (unequal_degrees d9 d11 (by decide))
    a9_11 d10 (unequal_degrees d10 d11 (by decide))
    d11

private theorem rejectfamilyFBC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a6_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludefamilyFBC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) d5
    (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) a6_7
    (unequal_degrees d6 d8 (by decide)) a6_8 (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d11 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide)) d9
    (unequal_degrees d9 d10 (by decide)) a9_10 n9_11
    d10 (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFBC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a6_8,d8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludefamilyFBC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide)) (unequal_degrees d1 d11 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) (unequal_degrees d2 d11 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide))
    a3_9 (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide))
    a3_11 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide))
    d5 (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide))
    (unequal_degrees d5 d10 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    a6_7 (unequal_degrees d6 d8 (by decide)) a6_8
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) (unequal_degrees d8 d10 (by decide)) (unequal_degrees d8 d11 (by decide))
    d9 (unequal_degrees d9 d10 (by decide)) a9_10
    n9_11 d10 (unequal_degrees d10 d11 (by decide))
    d11

private theorem rejectfamilyFBO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a6_8,d8⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFBO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (outside_five no3 a6_8.symm d6) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    d5 (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) a6_7
    (unequal_degrees d6 d8 (by decide)) a6_8 d7
    (unequal_degrees d7 d8 (by decide)) d8 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFBO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a6_8,d8⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFBO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) (outside_five no3 a6_8.symm d6) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 (unequal_degrees d5 d7 (by decide))
    (unequal_degrees d5 d8 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    a6_7 (unequal_degrees d6 d8 (by decide)) a6_8
    d7 (unequal_degrees d7 d8 (by decide)) d8
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFCC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a2_8,d8,n6_8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludefamilyFCC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) d5
    (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) a6_7 n6_8
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    (unequal_degrees d8 d10 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    a9_10 n9_11 d10
    (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFCC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a2_8,d8,n6_8⟩ := m2
  obtain ⟨d3,x9,x10,x11,a3_9,d9,a9_10,d10,a3_11,d11,n9_11⟩ := m3
  exact excludefamilyFCC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) (unequal_degrees d0 d9 (by decide)) (outside_low nt a9_10 d9)
    (unequal_degrees d0 d11 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d9 (by decide)) (unequal_degrees d1 d10 (by decide))
    (unequal_degrees d1 d11 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    (unequal_degrees d2 d11 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) (unequal_degrees d3 d9 (by decide)) a3_9
    (unequal_degrees d3 d10 (by decide)) (unequal_degrees d3 d11 (by decide)) a3_11
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) (unequal_degrees d4 d11 (by decide)) d5
    (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) a6_7 n6_8
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d11 (by decide)) d8
    (unequal_degrees d8 d10 (by decide)) d9 (unequal_degrees d9 d10 (by decide))
    a9_10 n9_11 d10
    (unequal_degrees d10 d11 (by decide)) d11

private theorem rejectfamilyFCO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a2_8,d8,n6_8⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFCO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    d5 (unequal_degrees d5 d7 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) a6_7 n6_8
    d7 (unequal_degrees d7 d8 (by decide)) d8
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFCO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,x7,x8,a2_6,d6,a6_7,d7,a2_8,d8,n6_8⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFCO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    a1_5 (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) d2 e.yz
    e.yp (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) (unequal_degrees d2 d8 (by decide))
    a2_8 d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    d5 (unequal_degrees d5 d7 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) a6_7 n6_8
    d7 (unequal_degrees d7 d8 (by decide)) d8
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFFA5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,n7_8,n7_9,n8_9,a3_7,a3_8,a3_9,d7,d8,d9⟩ := m3
  exact excludefamilyFFA5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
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
    a3_9 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) d5 d6
    d7 n7_8 n7_9
    d8 n8_9 d9

private theorem rejectfamilyFFA6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,n7_8,n7_9,n8_9,a3_7,a3_8,a3_9,d7,d8,d9⟩ := m3
  exact excludefamilyFFA6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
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
    a3_9 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) d5 d6
    d7 n7_8 n7_9
    d8 n8_9 d9

private theorem rejectfamilyFFB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,a3_7,d7,a7_8,d8,a7_9,d9⟩ := m3
  exact excludefamilyFFB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide)) d6
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) a7_8 (unequal_degrees d7 d9 (by decide))
    a7_9 d8 (unequal_degrees d8 d9 (by decide))
    d9

private theorem rejectfamilyFFB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,a3_7,d7,a7_8,d8,a7_9,d9⟩ := m3
  exact excludefamilyFFB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    d5 (unequal_degrees d5 d8 (by decide)) (unequal_degrees d5 d9 (by decide))
    d6 (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d9 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) a7_8
    (unequal_degrees d7 d9 (by decide)) a7_9 d8
    (unequal_degrees d8 d9 (by decide)) d9

private theorem rejectfamilyFFC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,a3_7,d7,a7_8,d8,a3_9,d9,n7_9⟩ := m3
  exact excludefamilyFFC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    d5 (unequal_degrees d5 d8 (by decide)) d6
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    a7_8 n7_9 d8
    (unequal_degrees d8 d9 (by decide)) d9

private theorem rejectfamilyFFC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,x7,x8,x9,a3_7,d7,a7_8,d8,a3_9,d9,n7_9⟩ := m3
  exact excludefamilyFFC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    d5 (unequal_degrees d5 d8 (by decide)) d6
    (unequal_degrees d6 d8 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    a7_8 n7_9 d8
    (unequal_degrees d8 d9 (by decide)) d9

private theorem rejectfamilyFFO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFFO5 hn c h x0 x1 x2 x3 x4 x5 x6
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) d5 d6
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyFFO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .F) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  obtain ⟨d1,x5,a1_5,d5⟩ := m1
  obtain ⟨d2,x6,a2_6,d6⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyFFO6 hn c h x0 x1 x2 x3 x4 x5 x6
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) d1
    e.xy e.xz e.xp
    (unequal_degrees d1 d5 (by decide)) a1_5 (unequal_degrees d1 d6 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d6 (by decide)) a2_6
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) d5 d6
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyLAA5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludefamilyLAA5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 d8 n8_9
    n8_10 d9 n9_10
    d10

private theorem rejectfamilyLAA6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,n8_9,n8_10,n9_10,a3_8,a3_9,a3_10,d8,d9,d10⟩ := m3
  exact excludefamilyLAA6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 d8 n8_9
    n8_10 d9 n9_10
    d10

private theorem rejectfamilyLAB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludefamilyLAB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    d5 n5_6 n5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    n6_7 (unequal_degrees d6 d9 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLAB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludefamilyLAB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 n5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLAC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludefamilyLAC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    a3_10 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLAC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludefamilyLAC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d6 (by decide))
    (unequal_degrees d1 d7 (by decide)) (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    a2_6 (unequal_degrees d2 d7 (by decide)) a2_7
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    a3_10 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) d5
    n5_6 n5_7 (unequal_degrees d5 d9 (by decide))
    d6 n6_7 (unequal_degrees d6 d9 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLAO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLAO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyLAO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .A)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,n5_6,n5_7,n6_7,a2_5,a2_6,a2_7,d5,d6,d7⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLAO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyLBB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludefamilyLBB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide))
    (unequal_degrees d6 d10 (by decide)) d7 (unequal_degrees d7 d8 (by decide))
    (unequal_degrees d7 d9 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 (unequal_degrees d8 d10 (by decide)) a8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLBB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a8_10,d10⟩ := m3
  exact excludefamilyLBB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) (unequal_degrees d5 d10 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    (unequal_degrees d8 d10 (by decide)) a8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLBC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludefamilyLBC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    a3_10 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide))
    (unequal_degrees d4 d10 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    (unequal_degrees d5 d9 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide)) d7
    (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide)) (unequal_degrees d7 d10 (by decide))
    d8 (unequal_degrees d8 d9 (by decide)) a8_9
    n8_10 d9 (unequal_degrees d9 d10 (by decide))
    d10

private theorem rejectfamilyLBC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludefamilyLBC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide)) (unequal_degrees d2 d10 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide))
    a3_8 (unequal_degrees d3 d9 (by decide)) (unequal_degrees d3 d10 (by decide))
    a3_10 d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 (unequal_degrees d5 d9 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d8 (by decide)) (unequal_degrees d7 d9 (by decide))
    (unequal_degrees d7 d10 (by decide)) d8 (unequal_degrees d8 d9 (by decide))
    a8_9 n8_10 d9
    (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLBO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLBO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (outside_five no3 a5_7.symm d5)
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyLBO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .B)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a5_7,d7⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLBO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (outside_five no3 a5_7.symm d5)
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 (unequal_degrees d5 d7 (by decide)) a5_7
    d6 (unequal_degrees d6 d7 (by decide)) d7
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyLCC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludefamilyLCC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) a3_10 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLCC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,x8,x9,x10,a3_8,d8,a8_9,d9,a3_10,d10,n8_10⟩ := m3
  exact excludefamilyLCC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    (unequal_degrees d0 d8 (by decide)) (outside_low nt a8_9 d8) (unequal_degrees d0 d10 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    (unequal_degrees d1 d8 (by decide)) (unequal_degrees d1 d10 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    a2_7 (unequal_degrees d2 d8 (by decide)) (unequal_degrees d2 d9 (by decide))
    (unequal_degrees d2 d10 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) a3_8 (unequal_degrees d3 d9 (by decide))
    (unequal_degrees d3 d10 (by decide)) a3_10 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) (unequal_degrees d4 d9 (by decide)) (unequal_degrees d4 d10 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    n5_7 (unequal_degrees d5 d9 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) (unequal_degrees d6 d8 (by decide)) (unequal_degrees d6 d10 (by decide))
    d7 (unequal_degrees d7 d9 (by decide)) d8
    (unequal_degrees d8 d9 (by decide)) a8_9 n8_10
    d9 (unequal_degrees d9 d10 (by decide)) d10

private theorem rejectfamilyLCO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLCO5 hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) a2_7 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    d6 (unequal_degrees d6 d7 (by decide)) d7
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyLCO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .C)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,x6,x7,a2_5,d5,a5_6,d6,a2_7,d7,n5_7⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLCO6 hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 (unequal_degrees d2 d6 (by decide))
    (unequal_degrees d2 d7 (by decide)) a2_7 d3
    e.zp (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide))
    (unequal_degrees d3 d7 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 n5_7
    d6 (unequal_degrees d6 d7 (by decide)) d7
    (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyLFA5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,n6_7,n6_8,n7_8,a3_6,a3_7,a3_8,d6,d7,d8⟩ := m3
  exact excludefamilyLFA5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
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
    (unequal_degrees d3 d8 (by decide)) a3_8 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 d6
    n6_7 n6_8 d7
    n7_8 d8

private theorem rejectfamilyLFA6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,n6_7,n6_8,n7_8,a3_6,a3_7,a3_8,d6,d7,d8⟩ := m3
  exact excludefamilyLFA6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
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
    (unequal_degrees d3 d8 (by decide)) a3_8 d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    (unequal_degrees d4 d8 (by decide)) d5 d6
    n6_7 n6_8 d7
    n7_8 d8

private theorem rejectfamilyLFB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a6_8,d8⟩ := m3
  exact excludefamilyLFB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) a3_6 (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) d5
    (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide)) d6
    (unequal_degrees d6 d7 (by decide)) a6_7 (unequal_degrees d6 d8 (by decide))
    a6_8 d7 (unequal_degrees d7 d8 (by decide))
    d8

private theorem rejectfamilyLFB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a6_8,d8⟩ := m3
  exact excludefamilyLFB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    d3 e.zp (unequal_degrees d3 d5 (by decide))
    (unequal_degrees d3 d6 (by decide)) a3_6 (unequal_degrees d3 d7 (by decide))
    (unequal_degrees d3 d8 (by decide)) d4 (unequal_degrees d4 d5 (by decide))
    (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide))
    d5 (unequal_degrees d5 d7 (by decide)) (unequal_degrees d5 d8 (by decide))
    d6 (unequal_degrees d6 d7 (by decide)) a6_7
    (unequal_degrees d6 d8 (by decide)) a6_8 d7
    (unequal_degrees d7 d8 (by decide)) d8

private theorem rejectfamilyLFC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a3_8,d8,n6_8⟩ := m3
  exact excludefamilyLFC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_6
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d7 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    a6_7 n6_8 d7
    (unequal_degrees d7 d8 (by decide)) d8

private theorem rejectfamilyLFC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,x6,x7,x8,a3_6,d6,a6_7,d7,a3_8,d8,n6_8⟩ := m3
  exact excludefamilyLFC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7 x8
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (unequal_degrees d0 d6 (by decide)) (outside_low nt a6_7 d6)
    (unequal_degrees d0 d8 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    (unequal_degrees d1 d6 (by decide)) (unequal_degrees d1 d8 (by decide)) d2
    e.yz e.yp (unequal_degrees d2 d5 (by decide))
    a2_5 (unequal_degrees d2 d6 (by decide)) (unequal_degrees d2 d7 (by decide))
    (unequal_degrees d2 d8 (by decide)) d3 e.zp
    (unequal_degrees d3 d5 (by decide)) (unequal_degrees d3 d6 (by decide)) a3_6
    (unequal_degrees d3 d7 (by decide)) (unequal_degrees d3 d8 (by decide)) a3_8
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) (unequal_degrees d4 d8 (by decide)) d5
    (unequal_degrees d5 d7 (by decide)) d6 (unequal_degrees d6 d7 (by decide))
    a6_7 n6_8 d7
    (unequal_degrees d7 d8 (by decide)) d8

private theorem rejectfamilyLFO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLFO5 hn c h x0 x1 x2 x3 x4 x5
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 d3
    e.zp (unequal_degrees d3 d5 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) d5 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyLFO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .F)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  obtain ⟨d2,x5,a2_5,d5⟩ := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLFO6 hn c h x0 x1 x2 x3 x4 x5
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) d1 e.xy
    e.xz e.xp (unequal_degrees d1 d5 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) a2_5 d3
    e.zp (unequal_degrees d3 d5 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) d5 (fun a => iso x1 e.vx a.symm)
    (fun a => iso x2 e.vy a.symm) (iso x4 e.vp)

private theorem rejectfamilyLLA5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,n5_6,n5_7,n6_7,a3_5,a3_6,a3_7,d5,d6,d7⟩ := m3
  exact excludefamilyLLA5 hn c h x0 x1 x2 x3 x4 x5 x6 x7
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7

private theorem rejectfamilyLLA6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .A) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,n5_6,n5_7,n6_7,a3_5,a3_6,a3_7,d5,d6,d7⟩ := m3
  exact excludefamilyLLA6 hn c h x0 x1 x2 x3 x4 x5 x6 x7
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) d5 n5_6
    n5_7 d6 n6_7
    d7

private theorem rejectfamilyLLB5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a5_7,d7⟩ := m3
  exact excludefamilyLLB5 hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) a3_5
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) d5
    (unequal_degrees d5 d6 (by decide)) a5_6 (unequal_degrees d5 d7 (by decide))
    a5_7 d6 (unequal_degrees d6 d7 (by decide))
    d7

private theorem rejectfamilyLLB6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .B) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a5_7,d7⟩ := m3
  exact excludefamilyLLB6 hn c h x0 x1 x2 x3 x4 x5 x6 x7
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    (unequal_degrees d0 d5 (by decide)) (outside_low nt a5_6 d5) (unequal_degrees d0 d7 (by decide))
    d1 e.xy e.xz
    e.xp (unequal_degrees d1 d5 (by decide)) (unequal_degrees d1 d7 (by decide))
    d2 e.yz e.yp
    (unequal_degrees d2 d5 (by decide)) (unequal_degrees d2 d7 (by decide)) d3
    e.zp (unequal_degrees d3 d5 (by decide)) a3_5
    (unequal_degrees d3 d6 (by decide)) (unequal_degrees d3 d7 (by decide)) d4
    (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide)) (unequal_degrees d4 d7 (by decide))
    d5 (unequal_degrees d5 d6 (by decide)) a5_6
    (unequal_degrees d5 d7 (by decide)) a5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7

private theorem rejectfamilyLLC5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a3_7,d7,n5_7⟩ := m3
  exact excludefamilyLLC5 hn c h x0 x1 x2 x3 x4 x5 x6 x7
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7

private theorem rejectfamilyLLC6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .C) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,x5,x6,x7,a3_5,d5,a5_6,d6,a3_7,d7,n5_7⟩ := m3
  exact excludefamilyLLC6 hn c h x0 x1 x2 x3 x4 x5 x6 x7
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
    d4 (unequal_degrees d4 d5 (by decide)) (unequal_degrees d4 d6 (by decide))
    (unequal_degrees d4 d7 (by decide)) d5 (unequal_degrees d5 d6 (by decide))
    a5_6 n5_7 d6
    (unequal_degrees d6 d7 (by decide)) d7

private theorem rejectfamilyLLO5 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 5) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLLO5 hn c h x0 x1 x2 x3 x4
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    d1 e.xy e.xz
    e.xp d2 e.yz
    e.yp d3 e.zp
    d4 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

private theorem rejectfamilyLLO6 {x0 x1 x2 x3 x4 : Fin n}
    (d0 : G.degree x0 = 4) (nt : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (d4 : G.degree x4 = 6) (e : Star4 G x0 x1 x2 x3 x4)
    (m1 : Marked G x0 x1 .L) (m2 : Marked G x0 x2 .L)
    (m3 : Marked G x0 x3 .O) : False := by
  simp only [Marked] at m1 m2 m3
  have d1 := m1
  have d2 := m2
  obtain ⟨d3,iso,no3⟩ := m3
  exact excludefamilyLLO6 hn c h x0 x1 x2 x3 x4
    d0 e.vx.ne e.vx
    e.vy.ne e.vy e.vz.ne
    e.vz e.vp.ne e.vp
    d1 e.xy e.xz
    e.xp d2 e.yz
    e.yp d3 e.zp
    d4 (fun a => iso x1 e.vx a.symm) (fun a => iso x2 e.vy a.symm)
    (iso x4 e.vp)

theorem dispatchB {v x y z p : Fin n} {i j k : NKind}
    (dv : G.degree v = 4) (nt : ∀ t, G.Adj v t → G.degree t ≠ 3)
    (dp : G.degree p = 5 ∨ G.degree p = 6) (e : Star4 G v x y z p)
    (m1 : Marked G v x i) (m2 : Marked G v y j) (m3 : Marked G v z k) : False := by
  cases i <;> cases j <;> cases k
  · exact basic_triple hn c h dv dp e (Or.inl m1) (Or.inl m2) (Or.inl m3)
  · exact basic_triple hn c h dv dp e (Or.inl m1) (Or.inl m2) (Or.inr m3)
  · exact dp.elim (fun a => rejectfamilyLLA5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLLA6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLLB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLLB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLLC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLLC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLLO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLLO6 hn c h dv nt a e m1 m2 m3)
  · exact basic_triple hn c h dv dp e (Or.inl m1) (Or.inr m2) (Or.inl m3)
  · exact basic_triple hn c h dv dp e (Or.inl m1) (Or.inr m2) (Or.inr m3)
  · exact dp.elim (fun a => rejectfamilyLFA5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLFA6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLFB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLFB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLFC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLFC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLFO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLFO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLLA5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLLA6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLFA5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLFA6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLAA5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLAA6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLAB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLAB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLAC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLAC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLAO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLAO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLLB5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLLB6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLFB5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLFB6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLAB5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLAB6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLBB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLBB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLBC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLBC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLBO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLBO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLLC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLLC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLFC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLFC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLAC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLAC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLBC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLBC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLCC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLCC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLCO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyLCO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLLO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLLO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLFO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLFO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLAO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLAO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLBO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLBO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyLCO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyLCO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact two_ports hn h dv e.rot.swap m3 m2
  · exact basic_triple hn c h dv dp e (Or.inr m1) (Or.inl m2) (Or.inl m3)
  · exact basic_triple hn c h dv dp e (Or.inr m1) (Or.inl m2) (Or.inr m3)
  · exact dp.elim (fun a => rejectfamilyLFA5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLFA6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLFB5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLFB6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLFC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLFC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLFO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLFO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact basic_triple hn c h dv dp e (Or.inr m1) (Or.inr m2) (Or.inl m3)
  · exact basic_triple hn c h dv dp e (Or.inr m1) (Or.inr m2) (Or.inr m3)
  · exact dp.elim (fun a => rejectfamilyFFA5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFFA6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFFB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFFB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFFC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFFC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFFO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFFO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLFA5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLFA6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFFA5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFFA6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFAA5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFAA6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFAB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFAB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFAC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFAC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFAO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFAO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLFB5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLFB6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFFB5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFFB6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFAB5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFAB6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFBB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFBB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFBC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFBC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFBO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFBO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLFC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLFC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFFC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFFC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFAC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFAC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFBC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFBC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFCC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFCC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyFCO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyFCO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLFO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLFO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFFO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFFO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFAO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFAO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFBO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFBO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyFCO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyFCO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact two_ports hn h dv e.rot.swap m3 m2
  · exact dp.elim (fun a => rejectfamilyLLA5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLLA6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLFA5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLFA6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLAA5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLAA6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLAB5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLAB6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLAC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLAC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLAO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLAO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLFA5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLFA6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFFA5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFFA6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFAA5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFAA6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyFAB5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFAB6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyFAC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFAC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyFAO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFAO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLAA5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLAA6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFAA5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFAA6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyAAA5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyAAA6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyAAB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyAAB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyAAC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyAAC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyAAO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyAAO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLAB5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLAB6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFAB5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFAB6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyAAB5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyAAB6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyABB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyABB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyABC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyABC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyABO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyABO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLAC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLAC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFAC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFAC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyAAC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyAAC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyABC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyABC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyACC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyACC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyACO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyACO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLAO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLAO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFAO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFAO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyAAO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyAAO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyABO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyABO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyACO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyACO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact two_ports hn h dv e.rot.swap m3 m2
  · exact dp.elim (fun a => rejectfamilyLLB5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLLB6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLFB5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLFB6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLAB5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLAB6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLBB5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLBB6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLBC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLBC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLBO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLBO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLFB5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLFB6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFFB5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFFB6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFAB5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFAB6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFBB5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFBB6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyFBC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFBC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyFBO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFBO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLAB5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLAB6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFAB5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyFAB6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyAAB5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyAAB6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyABB5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyABB6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyABC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyABC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyABO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyABO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLBB5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLBB6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFBB5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFBB6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyABB5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyABB6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyBBB5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyBBB6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyBBC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyBBC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyBBO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyBBO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLBC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLBC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFBC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFBC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyABC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyABC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyBBC5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyBBC6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyBCC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyBCC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyBCO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyBCO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLBO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLBO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFBO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFBO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyABO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyABO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyBBO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyBBO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact dp.elim (fun a => rejectfamilyBCO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyBCO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact two_ports hn h dv e.rot.swap m3 m2
  · exact dp.elim (fun a => rejectfamilyLLC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLLC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLFC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLFC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLAC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLAC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLBC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLBC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLCC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLCC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLCO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyLCO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLFC5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLFC6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFFC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFFC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFAC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFAC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFBC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFBC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFCC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFCC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyFCO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyFCO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLAC5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLAC6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFAC5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyFAC6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyAAC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyAAC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyABC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyABC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyACC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyACC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyACO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyACO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLBC5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLBC6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFBC5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyFBC6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyABC5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyABC6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyBBC5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyBBC6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyBCC5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyBCC6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyBCO5 hn c h dv nt a e.swap m2 m1 m3)
      (fun a => rejectfamilyBCO6 hn c h dv nt a e.swap m2 m1 m3)
  · exact dp.elim (fun a => rejectfamilyLCC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLCC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFCC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFCC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyACC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyACC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyBCC5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyBCC6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyCCC5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyCCC6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyCCO5 hn c h dv nt a e m1 m2 m3)
      (fun a => rejectfamilyCCO6 hn c h dv nt a e m1 m2 m3)
  · exact dp.elim (fun a => rejectfamilyLCO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyLCO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyFCO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyFCO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyACO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyACO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyBCO5 hn c h dv nt a e.rot.rot m3 m1 m2)
      (fun a => rejectfamilyBCO6 hn c h dv nt a e.rot.rot m3 m1 m2)
  · exact dp.elim (fun a => rejectfamilyCCO5 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
      (fun a => rejectfamilyCCO6 hn c h dv nt a e.rot.rot.swap m1 m3 m2)
  · exact two_ports hn h dv e.rot.swap m3 m2
  · exact dp.elim (fun a => rejectfamilyLLO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLLO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLFO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLFO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLAO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLAO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLBO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLBO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyLCO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyLCO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact two_ports hn h dv e.rot.rot m3 m1
  · exact dp.elim (fun a => rejectfamilyLFO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLFO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFFO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFFO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFAO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFAO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFBO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFBO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyFCO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyFCO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact two_ports hn h dv e.rot.rot m3 m1
  · exact dp.elim (fun a => rejectfamilyLAO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLAO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFAO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyFAO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyAAO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyAAO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyABO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyABO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyACO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyACO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact two_ports hn h dv e.rot.rot m3 m1
  · exact dp.elim (fun a => rejectfamilyLBO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLBO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFBO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyFBO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyABO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyABO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyBBO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyBBO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact dp.elim (fun a => rejectfamilyBCO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyBCO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact two_ports hn h dv e.rot.rot m3 m1
  · exact dp.elim (fun a => rejectfamilyLCO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyLCO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyFCO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyFCO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyACO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyACO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyBCO5 hn c h dv nt a e.rot.swap m3 m2 m1)
      (fun a => rejectfamilyBCO6 hn c h dv nt a e.rot.swap m3 m2 m1)
  · exact dp.elim (fun a => rejectfamilyCCO5 hn c h dv nt a e.rot m2 m3 m1)
      (fun a => rejectfamilyCCO6 hn c h dv nt a e.rot m2 m3 m1)
  · exact two_ports hn h dv e.rot.rot m3 m1
  · exact two_ports hn h dv e.swap m2 m1
  · exact two_ports hn h dv e.swap m2 m1
  · exact two_ports hn h dv e.swap m2 m1
  · exact two_ports hn h dv e.swap m2 m1
  · exact two_ports hn h dv e.swap m2 m1
  · exact two_ports hn h dv e.rot.swap m3 m2

end NineQuarters
