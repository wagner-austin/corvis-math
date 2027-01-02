import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatAskZero (include_str "CaseAskZero.cnf") (include_str "CaseAskZero.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeAskZero (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Fin n)
    (d0 : G.degree x0 = 6)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (a0_2 : G.Adj x0 x2)
    (n0_3 : x0 ≠ x3)
    (a0_3 : G.Adj x0 x3)
    (n0_4 : x0 ≠ x4)
    (a0_4 : G.Adj x0 x4)
    (n0_5 : x0 ≠ x5)
    (a0_5 : G.Adj x0 x5)
    (n0_6 : x0 ≠ x6)
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (n0_10 : x0 ≠ x10)
    (n0_11 : x0 ≠ x11)
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (a1_3 : G.Adj x1 x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (n2_11 : x2 ≠ x11)
    (d3 : G.degree x3 = 6)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (n3_10 : x3 ≠ x10)
    (n3_11 : x3 ≠ x11)
    (d4 : G.degree x4 = 5)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (a4_6 : G.Adj x4 x6)
    (n4_7 : x4 ≠ x7)
    (a4_7 : G.Adj x4 x7)
    (n4_8 : x4 ≠ x8)
    (a4_8 : G.Adj x4 x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (n4_11 : x4 ≠ x11)
    (d5 : G.degree x5 = 5)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (n5_9 : x5 ≠ x9)
    (a5_9 : G.Adj x5 x9)
    (n5_10 : x5 ≠ x10)
    (a5_10 : G.Adj x5 x10)
    (n5_11 : x5 ≠ x11)
    (a5_11 : G.Adj x5 x11)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (n6_11 : x6 ≠ x11)
    (d7 : G.degree x7 = 4)
    (n7_8 : x7 ≠ x8)
    (n7_9 : x7 ≠ x9)
    (n7_10 : x7 ≠ x10)
    (n7_11 : x7 ≠ x11)
    (d8 : G.degree x8 = 4)
    (n8_9 : x8 ≠ x9)
    (n8_10 : x8 ≠ x10)
    (n8_11 : x8 ≠ x11)
    (d9 : G.degree x9 = 4)
    (n9_10 : x9 ≠ x10)
    (n9_11 : x9 ≠ x11)
    (d10 : G.degree x10 = 4)
    (n10_11 : x10 ≠ x11)
    (d11 : G.degree x11 = 4)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    (nt7 : ∀ t, G.Adj x7 t → G.degree t ≠ 3)
    (nt8 : ∀ t, G.Adj x8 t → G.degree t ≠ 3)
    (nt9 : ∀ t, G.Adj x9 t → G.degree t ≠ 3)
    (nt10 : ∀ t, G.Adj x10 t → G.degree t ≠ 3)
    (nt11 : ∀ t, G.Adj x11 t → G.degree t ≠ 3)
    : False := by
  have a2_3 := degree_three_triangle (by omega) h.one d1 a1_2 a1_3 n2_3
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [x6,x7,x8,x9,x10,x11] 1 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp [n6_7,n6_8,n6_9,n6_10,n6_11,n7_8,n7_9,n7_10,n7_11,n8_9,n8_10,n8_11,n9_10,n9_11,n10_11]) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain ⟨x12,l0t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x0 [x1,x2,x3,x4,x5,x12] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x3] [x4,x5,x6,x7,x8,x9,x10,x11] 0 d1 (by simp [n0_2,n0_3,n0_2.symm,n2_3,n0_3.symm,n2_3.symm]) (by simp [n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n6_7,n6_8,n6_9,n6_10,n6_11,n7_8,n7_9,n7_10,n7_11,n8_9,n8_10,n8_11,n9_10,n9_11,n10_11]) (by simp [a0_1.symm,a1_2,a1_3])
  obtain rfl := len0 len0x
  change Row G x1 [x0,x2,x3] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x3] [x4,x5,x6,x7,x8,x9,x10,x11] 1 d2 (by simp [n0_1,n0_3,n0_1.symm,n1_3,n0_3.symm,n1_3.symm]) (by simp [n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n6_7,n6_8,n6_9,n6_10,n6_11,n7_8,n7_9,n7_10,n7_11,n8_9,n8_10,n8_11,n9_10,n9_11,n10_11]) (by simp [a0_2.symm,a1_2.symm,a2_3])
  obtain ⟨x13,l2t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x2 [x0,x1,x3,x13] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x2] [x4,x5,x6,x7,x8,x9,x10,x11] 3 d3 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n4_5,n4_6,n4_7,n4_8,n4_9,n4_10,n4_11,n5_6,n5_7,n5_8,n5_9,n5_10,n5_11,n6_7,n6_8,n6_9,n6_10,n6_11,n7_8,n7_9,n7_10,n7_11,n8_9,n8_10,n8_11,n9_10,n9_11,n10_11]) (by simp [a0_3.symm,a1_3.symm,a2_3.symm])
  obtain ⟨x14,l3t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x15,l3t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x16,l3t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x3 [x0,x1,x2,x14,x15,x16] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x6,x7,x8] [x1,x2,x3,x5,x9,x10,x11] 1 d4 (by simp [n0_6,n0_7,n0_8,n0_6.symm,n6_7,n6_8,n0_7.symm,n6_7.symm,n7_8,n0_8.symm,n6_8.symm,n7_8.symm]) (by simp [n1_2,n1_3,n1_5,n1_9,n1_10,n1_11,n2_3,n2_5,n2_9,n2_10,n2_11,n3_5,n3_9,n3_10,n3_11,n5_9,n5_10,n5_11,n9_10,n9_11,n10_11]) (by simp [a0_4.symm,a4_6,a4_7,a4_8])
  obtain ⟨x17,l4t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x4 [x0,x6,x7,x8,x17] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x9,x10,x11] [x1,x2,x3,x4,x6,x7,x8] 1 d5 (by simp [n0_9,n0_10,n0_11,n0_9.symm,n9_10,n9_11,n0_10.symm,n9_10.symm,n10_11,n0_11.symm,n9_11.symm,n10_11.symm]) (by simp [n1_2,n1_3,n1_4,n1_6,n1_7,n1_8,n2_3,n2_4,n2_6,n2_7,n2_8,n3_4,n3_6,n3_7,n3_8,n4_6,n4_7,n4_8,n6_7,n6_8,n7_8]) (by simp [a0_5.symm,a5_9,a5_10,a5_11])
  obtain ⟨x18,l5t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x5 [x0,x9,x10,x11,x18] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x4] [x0,x1,x2,x3,x5,x7,x8,x9,x10,x11] 3 d6 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_5,n0_7,n0_8,n0_9,n0_10,n0_11,n1_2,n1_3,n1_5,n1_7,n1_8,n1_9,n1_10,n1_11,n2_3,n2_5,n2_7,n2_8,n2_9,n2_10,n2_11,n3_5,n3_7,n3_8,n3_9,n3_10,n3_11,n5_7,n5_8,n5_9,n5_10,n5_11,n7_8,n7_9,n7_10,n7_11,n8_9,n8_10,n8_11,n9_10,n9_11,n10_11]) (by simp [a4_6.symm])
  obtain ⟨x19,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x20,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x21,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x4,x19,x20,x21] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x4] [x0,x1,x2,x3,x5,x6,x8,x9,x10,x11] 3 d7 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_5,n0_6,n0_8,n0_9,n0_10,n0_11,n1_2,n1_3,n1_5,n1_6,n1_8,n1_9,n1_10,n1_11,n2_3,n2_5,n2_6,n2_8,n2_9,n2_10,n2_11,n3_5,n3_6,n3_8,n3_9,n3_10,n3_11,n5_6,n5_8,n5_9,n5_10,n5_11,n6_8,n6_9,n6_10,n6_11,n8_9,n8_10,n8_11,n9_10,n9_11,n10_11]) (by simp [a4_7.symm])
  obtain ⟨x22,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x23,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x24,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x4,x22,x23,x24] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x4] [x0,x1,x2,x3,x5,x6,x7,x9,x10,x11] 3 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_5,n0_6,n0_7,n0_9,n0_10,n0_11,n1_2,n1_3,n1_5,n1_6,n1_7,n1_9,n1_10,n1_11,n2_3,n2_5,n2_6,n2_7,n2_9,n2_10,n2_11,n3_5,n3_6,n3_7,n3_9,n3_10,n3_11,n5_6,n5_7,n5_9,n5_10,n5_11,n6_7,n6_9,n6_10,n6_11,n7_9,n7_10,n7_11,n9_10,n9_11,n10_11]) (by simp [a4_8.symm])
  obtain ⟨x25,l8t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x26,l8t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x27,l8t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x8 [x4,x25,x26,x27] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x5] [x0,x1,x2,x3,x4,x6,x7,x8,x10,x11] 3 d9 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_6,n0_7,n0_8,n0_10,n0_11,n1_2,n1_3,n1_4,n1_6,n1_7,n1_8,n1_10,n1_11,n2_3,n2_4,n2_6,n2_7,n2_8,n2_10,n2_11,n3_4,n3_6,n3_7,n3_8,n3_10,n3_11,n4_6,n4_7,n4_8,n4_10,n4_11,n6_7,n6_8,n6_10,n6_11,n7_8,n7_10,n7_11,n8_10,n8_11,n10_11]) (by simp [a5_9.symm])
  obtain ⟨x28,l9t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x29,l9t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x30,l9t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x9 [x5,x28,x29,x30] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x5] [x0,x1,x2,x3,x4,x6,x7,x8,x9,x11] 3 d10 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_6,n0_7,n0_8,n0_9,n0_11,n1_2,n1_3,n1_4,n1_6,n1_7,n1_8,n1_9,n1_11,n2_3,n2_4,n2_6,n2_7,n2_8,n2_9,n2_11,n3_4,n3_6,n3_7,n3_8,n3_9,n3_11,n4_6,n4_7,n4_8,n4_9,n4_11,n6_7,n6_8,n6_9,n6_11,n7_8,n7_9,n7_11,n8_9,n8_11,n9_11]) (by simp [a5_10.symm])
  obtain ⟨x31,l10t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x32,l10t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x33,l10t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x10 [x5,x31,x32,x33] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x5] [x0,x1,x2,x3,x4,x6,x7,x8,x9,x10] 3 d11 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_6,n0_7,n0_8,n0_9,n0_10,n1_2,n1_3,n1_4,n1_6,n1_7,n1_8,n1_9,n1_10,n2_3,n2_4,n2_6,n2_7,n2_8,n2_9,n2_10,n3_4,n3_6,n3_7,n3_8,n3_9,n3_10,n4_6,n4_7,n4_8,n4_9,n4_10,n6_7,n6_8,n6_9,n6_10,n7_8,n7_9,n7_10,n8_9,n8_10,n9_10]) (by simp [a5_11.symm])
  obtain ⟨x34,l11t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x35,l11t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x36,l11t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x11 [x5,x34,x35,x36] at r11
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr4_6,gr4_6⟩ := r4.ringPair r6 hn c h (by omega)
  obtain ⟨Pr4_7,gr4_7⟩ := r4.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_8,gr4_8⟩ := r4.ringPair r8 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr5_9,gr5_9⟩ := r5.ringPair r9 hn c h (by omega)
  obtain ⟨Pr5_10,gr5_10⟩ := r5.ringPair r10 hn c h (by omega)
  obtain ⟨Pr5_11,gr5_11⟩ := r5.ringPair r11 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  have bad := unsatAskZero (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (x0 = x9) (x0 = x10) (x0 = x11) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x5) (x1 = x12) (x2 = x3) (x2 = x4) (x2 = x5) (x2 = x12) (x3 = x4) (x3 = x5) (x3 = x12) (x4 = x5) (x4 = x12) (x5 = x12) (G.Adj x0 x12) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (x8 = x12) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x11 = x12) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (x12 = x13) (G.Adj x1 x1) (G.Adj x1 x4) (G.Adj x1 x5) (G.Adj x1 x6) (x2 = x6) (x3 = x6) (G.Adj x1 x7) (x2 = x7) (x3 = x7) (G.Adj x1 x8) (G.Adj x1 x9) (x2 = x9) (x3 = x9) (G.Adj x1 x10) (x2 = x10) (x3 = x10) (G.Adj x1 x11) (G.Adj x1 x12) (x0 = x12) (G.Adj x1 x13) (x0 = x13) (G.Adj x1 x14) (x0 = x14) (x2 = x14) (x3 = x14) (G.Adj x1 x15) (x0 = x15) (x2 = x15) (x3 = x15) (G.Adj x1 x16) (x0 = x16) (x2 = x16) (x3 = x16) (G.Adj x2 x3) (G.Adj x2 x13) (G.Adj x2 x4) (G.Adj x2 x5) (G.Adj x2 x8) (x8 = x13) (G.Adj x2 x14) (x1 = x14) (x13 = x14) (G.Adj x2 x15) (x1 = x15) (x13 = x15) (G.Adj x2 x16) (x1 = x16) (x13 = x16) (G.Adj x3 x14) (x14 = x15) (x14 = x16) (G.Adj x3 x15) (x15 = x16) (G.Adj x3 x16) (G.Adj x3 x4) (x4 = x14) (x4 = x15) (x4 = x16) (G.Adj x3 x5) (x5 = x14) (x5 = x15) (x5 = x16) (G.Adj x3 x8) (x8 = x14) (x8 = x15) (x8 = x16) (G.Adj x3 x12) (x12 = x14) (x12 = x15) (x12 = x16) (G.Adj x3 x27) (x0 = x27) (x1 = x27) (x2 = x27) (x14 = x27) (x15 = x27) (x16 = x27) (x4 = x6) (x4 = x7) (x4 = x9) (x4 = x10) (x0 = x17) (x6 = x8) (G.Adj x4 x17) (x2 = x17) (x3 = x17) (G.Adj x4 x5) (x5 = x6) (x5 = x7) (x5 = x17) (G.Adj x4 x12) (x6 = x12) (x7 = x12) (x12 = x17) (G.Adj x4 x13) (x6 = x13) (x7 = x13) (x13 = x17) (G.Adj x4 x15) (x6 = x15) (x7 = x15) (x15 = x17) (G.Adj x4 x16) (x6 = x16) (x7 = x16) (x16 = x17) (x0 = x18) (G.Adj x5 x18) (x2 = x18) (x3 = x18) (x4 = x18) (G.Adj x5 x6) (x6 = x9) (x6 = x10) (x6 = x11) (x6 = x18) (G.Adj x5 x7) (x7 = x9) (x7 = x10) (x7 = x11) (x7 = x18) (G.Adj x5 x8) (x8 = x9) (x8 = x10) (x8 = x11) (x8 = x18) (G.Adj x5 x12) (x9 = x12) (x10 = x12) (x12 = x18) (G.Adj x5 x16) (x9 = x16) (x10 = x16) (x11 = x16) (x16 = x18) (G.Adj x6 x20) (G.Adj x0 x6) (x0 = x19) (x0 = x20) (x0 = x21) (G.Adj x2 x6) (x2 = x19) (x2 = x20) (x2 = x21) (G.Adj x3 x6) (x3 = x19) (x3 = x20) (x3 = x21) (x5 = x19) (x5 = x20) (x5 = x21) (G.Adj x6 x8) (x8 = x19) (x8 = x20) (x8 = x21) (G.Adj x6 x16) (x16 = x19) (x16 = x20) (x16 = x21) (G.Adj x6 x17) (x4 = x17) (x17 = x19) (x17 = x20) (x17 = x21) (G.Adj x7 x23) (G.Adj x0 x7) (x0 = x22) (x0 = x23) (x0 = x24) (G.Adj x2 x7) (x2 = x22) (x2 = x23) (x2 = x24) (G.Adj x3 x7) (x3 = x22) (x3 = x23) (x3 = x24) (x5 = x22) (x5 = x23) (x5 = x24) (G.Adj x7 x15) (x15 = x22) (x15 = x23) (x15 = x24) (G.Adj x7 x16) (x16 = x22) (x16 = x23) (x16 = x24) (x4 = x27) (G.Adj x8 x25) (G.Adj x8 x26) (G.Adj x8 x27) (x0 = x25) (x0 = x26) (x2 = x25) (x2 = x26) (x3 = x25) (x3 = x26) (x3 = x27) (x5 = x25) (x5 = x26) (x5 = x27) (G.Adj x8 x15) (x15 = x25) (x15 = x26) (G.Adj x8 x16) (x16 = x25) (x16 = x26) (G.Adj x9 x29) (G.Adj x0 x9) (x0 = x28) (x0 = x29) (x0 = x30) (G.Adj x2 x9) (x2 = x28) (x2 = x29) (x2 = x30) (G.Adj x3 x9) (x3 = x28) (x3 = x29) (x3 = x30) (G.Adj x9 x15) (x15 = x28) (x15 = x29) (x15 = x30) (G.Adj x9 x16) (x16 = x28) (x16 = x29) (x16 = x30) (G.Adj x10 x32) (G.Adj x0 x10) (x0 = x31) (x0 = x32) (x0 = x33) (G.Adj x2 x10) (x2 = x31) (x2 = x32) (x2 = x33) (G.Adj x3 x10) (x3 = x31) (x3 = x32) (x3 = x33) (G.Adj x10 x15) (x15 = x31) (x15 = x32) (x15 = x33) (G.Adj x10 x16) (x16 = x31) (x16 = x32) (x16 = x33) (G.Adj x11 x34) (G.Adj x11 x35) (x0 = x34) (x0 = x35) (x0 = x36) (G.Adj x2 x11) (x2 = x34) (x2 = x35) (x2 = x36) (G.Adj x11 x15) (x15 = x34) (x15 = x35) (x15 = x36) (G.Adj x11 x18) (x5 = x18) (x18 = x34) (x18 = x35) (x18 = x36) (x0 = x0) (G.Adj x0 x0) (G.Adj x0 x15) (G.Adj x0 x16) (x9 = x15) (x10 = x15) (x1 = x1) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x17) (G.Adj x2 x18) (G.Adj x2 x12) (x11 = x13) (x3 = x3) (G.Adj x3 x3) (G.Adj x3 x13) (x15 = x18) (x3 = x35) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x14) (G.Adj x4 x26) (x5 = x5) (G.Adj x5 x5) (G.Adj x5 x13) (G.Adj x5 x14) (G.Adj x5 x15) (G.Adj x5 x25) (x1 = x20) (x1 = x23) (G.Adj x8 x12) (G.Adj x8 x14) (x11 = x15) (x8 = x27) (G.Adj x8 x20) (x1 = x25) (x1 = x26) (x1 = x29) (x1 = x32) (x1 = x34) (x1 = x35) (x12 = x12) (G.Adj x12 x15) (G.Adj x12 x16) (G.Adj x12 x12) (G.Adj x12 x13) (G.Adj x12 x14) (x13 = x13) (G.Adj x13 x13) (x14 = x14) (G.Adj x14 x14) (G.Adj x14 x15) (x15 = x15) (G.Adj x15 x17) (G.Adj x15 x16) (G.Adj x15 x15) (x16 = x16) (G.Adj x16 x18) (G.Adj x14 x16) (G.Adj x16 x16) (G.Adj x17 x20) (G.Adj x18 x35) (G.Adj x20 x21) (x25 = x25) (G.Adj x25 x25) (G.Adj x25 x26) (x26 = x26) (G.Adj x26 x26) (x27 = x27) (G.Adj x25 x27) (G.Adj x27 x27) (Pr0_2 x1) (Pr0_2 x2) (Pr0_2 x3) (Pr0_2 x4) (Pr0_2 x5) (Pr0_2 x12) (Pr0_2 x0) (Pr0_2 x13) ((Pr0_2 x1 ∧ G.Adj x1 x1)) ((Pr0_2 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x2 ∧ G.Adj x1 x2)) ((Pr0_2 x4 ∧ G.Adj x1 x4)) ((Pr0_2 x5 ∧ G.Adj x1 x5)) ((Pr0_2 x12 ∧ G.Adj x1 x12)) ((Pr0_2 x0 ∧ G.Adj x1 x0)) ((Pr0_2 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x13 ∧ G.Adj x1 x13)) ((Pr0_2 x13 ∧ G.Adj x1 x13 ∧ x13 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x1 ∧ G.Adj x3 x1)) ((Pr0_2 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x2 ∧ G.Adj x3 x2)) ((Pr0_2 x3 ∧ G.Adj x3 x3)) ((Pr0_2 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x4 ∧ G.Adj x3 x4)) ((Pr0_2 x5 ∧ G.Adj x3 x5)) ((Pr0_2 x12 ∧ G.Adj x3 x12)) ((Pr0_2 x0 ∧ G.Adj x3 x0)) ((Pr0_2 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x13 ∧ G.Adj x3 x13 ∧ x13 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x1 ∧ G.Adj x4 x1)) ((Pr0_2 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x2 ∧ G.Adj x4 x2)) ((Pr0_2 x3 ∧ G.Adj x4 x3)) ((Pr0_2 x3 ∧ G.Adj x4 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x4 ∧ G.Adj x4 x4)) ((Pr0_2 x5 ∧ G.Adj x4 x5)) ((Pr0_2 x12 ∧ G.Adj x4 x12)) ((Pr0_2 x0 ∧ G.Adj x4 x0)) ((Pr0_2 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x13 ∧ G.Adj x4 x13 ∧ x13 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x1 ∧ G.Adj x5 x1)) ((Pr0_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x2 ∧ G.Adj x5 x2)) ((Pr0_2 x3 ∧ G.Adj x5 x3)) ((Pr0_2 x3 ∧ G.Adj x5 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x4 ∧ G.Adj x5 x4)) ((Pr0_2 x5 ∧ G.Adj x5 x5)) ((Pr0_2 x12 ∧ G.Adj x5 x12)) ((Pr0_2 x0 ∧ G.Adj x5 x0)) ((Pr0_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x13 ∧ G.Adj x5 x13 ∧ x13 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x1 ∧ G.Adj x12 x1)) ((Pr0_2 x1 ∧ G.Adj x12 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x2 ∧ G.Adj x12 x2)) ((Pr0_2 x3 ∧ G.Adj x12 x3)) ((Pr0_2 x3 ∧ G.Adj x12 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x4 ∧ G.Adj x12 x4)) ((Pr0_2 x5 ∧ G.Adj x12 x5)) ((Pr0_2 x12 ∧ G.Adj x12 x12)) ((Pr0_2 x0 ∧ G.Adj x12 x0)) ((Pr0_2 x0 ∧ G.Adj x12 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x13 ∧ G.Adj x12 x13 ∧ x13 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x1 ∧ G.Adj x13 x1)) ((Pr0_2 x1 ∧ G.Adj x13 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x2 ∧ G.Adj x13 x2)) ((Pr0_2 x3 ∧ G.Adj x13 x3)) ((Pr0_2 x3 ∧ G.Adj x13 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x4 ∧ G.Adj x13 x4)) ((Pr0_2 x5 ∧ G.Adj x13 x5)) ((Pr0_2 x12 ∧ G.Adj x13 x12)) ((Pr0_2 x0 ∧ G.Adj x13 x0)) ((Pr0_2 x0 ∧ G.Adj x13 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_2 x13 ∧ G.Adj x13 x13)) ((Pr0_2 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x1,x2,x3,x4,x5,x12])) (Pr0_3 x1) (Pr0_3 x2) (Pr0_3 x3) (Pr0_3 x4) (Pr0_3 x5) (Pr0_3 x12) (Pr0_3 x0) (Pr0_3 x14) (Pr0_3 x15) (Pr0_3 x16) ((Pr0_3 x1 ∧ G.Adj x1 x1)) ((Pr0_3 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x1 x3)) ((Pr0_3 x4 ∧ G.Adj x1 x4)) ((Pr0_3 x5 ∧ G.Adj x1 x5)) ((Pr0_3 x12 ∧ G.Adj x1 x12)) ((Pr0_3 x0 ∧ G.Adj x1 x0)) ((Pr0_3 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x1 x14)) ((Pr0_3 x14 ∧ G.Adj x1 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x1 x15)) ((Pr0_3 x15 ∧ G.Adj x1 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x1 x16)) ((Pr0_3 x16 ∧ G.Adj x1 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x1 ∧ G.Adj x2 x1)) ((Pr0_3 x1 ∧ G.Adj x2 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x2 ∧ G.Adj x2 x2)) ((Pr0_3 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x2 x3)) ((Pr0_3 x4 ∧ G.Adj x2 x4)) ((Pr0_3 x5 ∧ G.Adj x2 x5)) ((Pr0_3 x0 ∧ G.Adj x2 x0)) ((Pr0_3 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x2 x14)) ((Pr0_3 x14 ∧ G.Adj x2 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x2 x15)) ((Pr0_3 x15 ∧ G.Adj x2 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x2 x16)) ((Pr0_3 x16 ∧ G.Adj x2 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x1 ∧ G.Adj x4 x1)) ((Pr0_3 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x2 ∧ G.Adj x4 x2)) ((Pr0_3 x2 ∧ G.Adj x4 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x4 x3)) ((Pr0_3 x4 ∧ G.Adj x4 x4)) ((Pr0_3 x5 ∧ G.Adj x4 x5)) ((Pr0_3 x12 ∧ G.Adj x4 x12)) ((Pr0_3 x0 ∧ G.Adj x4 x0)) ((Pr0_3 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x4 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x4 x15)) ((Pr0_3 x15 ∧ G.Adj x4 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x4 x16)) ((Pr0_3 x16 ∧ G.Adj x4 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x1 ∧ G.Adj x5 x1)) ((Pr0_3 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x2 ∧ G.Adj x5 x2)) ((Pr0_3 x2 ∧ G.Adj x5 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x5 x3)) ((Pr0_3 x4 ∧ G.Adj x5 x4)) ((Pr0_3 x5 ∧ G.Adj x5 x5)) ((Pr0_3 x12 ∧ G.Adj x5 x12)) ((Pr0_3 x0 ∧ G.Adj x5 x0)) ((Pr0_3 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x5 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x5 x15)) ((Pr0_3 x15 ∧ G.Adj x5 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x5 x16)) ((Pr0_3 x16 ∧ G.Adj x5 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x1 ∧ G.Adj x12 x1)) ((Pr0_3 x1 ∧ G.Adj x12 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x2 ∧ G.Adj x12 x2)) ((Pr0_3 x2 ∧ G.Adj x12 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x12 x3)) ((Pr0_3 x4 ∧ G.Adj x12 x4)) ((Pr0_3 x5 ∧ G.Adj x12 x5)) ((Pr0_3 x12 ∧ G.Adj x12 x12)) ((Pr0_3 x0 ∧ G.Adj x12 x0)) ((Pr0_3 x0 ∧ G.Adj x12 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x12 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x12 x15)) ((Pr0_3 x15 ∧ G.Adj x12 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x12 x16)) ((Pr0_3 x16 ∧ G.Adj x12 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x1 ∧ G.Adj x14 x1)) ((Pr0_3 x1 ∧ G.Adj x14 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x2 ∧ G.Adj x14 x2)) ((Pr0_3 x2 ∧ G.Adj x14 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x14 x3)) ((Pr0_3 x4 ∧ G.Adj x14 x4)) ((Pr0_3 x5 ∧ G.Adj x14 x5)) ((Pr0_3 x12 ∧ G.Adj x14 x12)) ((Pr0_3 x0 ∧ G.Adj x14 x0)) ((Pr0_3 x0 ∧ G.Adj x14 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x14 x14)) ((Pr0_3 x14 ∧ G.Adj x14 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x14 x15)) ((Pr0_3 x15 ∧ G.Adj x14 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x14 x16)) ((Pr0_3 x16 ∧ G.Adj x14 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x1 ∧ G.Adj x15 x1)) ((Pr0_3 x1 ∧ G.Adj x15 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x2 ∧ G.Adj x15 x2)) ((Pr0_3 x2 ∧ G.Adj x15 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x15 x3)) ((Pr0_3 x4 ∧ G.Adj x15 x4)) ((Pr0_3 x5 ∧ G.Adj x15 x5)) ((Pr0_3 x12 ∧ G.Adj x15 x12)) ((Pr0_3 x0 ∧ G.Adj x15 x0)) ((Pr0_3 x0 ∧ G.Adj x15 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x15 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x15 x15)) ((Pr0_3 x15 ∧ G.Adj x15 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x15 x16)) ((Pr0_3 x16 ∧ G.Adj x15 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x1 ∧ G.Adj x16 x1)) ((Pr0_3 x1 ∧ G.Adj x16 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x2 ∧ G.Adj x16 x2)) ((Pr0_3 x2 ∧ G.Adj x16 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x3 ∧ G.Adj x16 x3)) ((Pr0_3 x4 ∧ G.Adj x16 x4)) ((Pr0_3 x5 ∧ G.Adj x16 x5)) ((Pr0_3 x12 ∧ G.Adj x16 x12)) ((Pr0_3 x0 ∧ G.Adj x16 x0)) ((Pr0_3 x0 ∧ G.Adj x16 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x14 ∧ G.Adj x16 x14 ∧ x14 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x15 ∧ G.Adj x16 x15)) ((Pr0_3 x15 ∧ G.Adj x16 x15 ∧ x15 ∉ [x1,x2,x3,x4,x5,x12])) ((Pr0_3 x16 ∧ G.Adj x16 x16)) ((Pr0_3 x16 ∧ G.Adj x16 x16 ∧ x16 ∉ [x1,x2,x3,x4,x5,x12])) (Pr1_2 x0) (Pr1_2 x2) (Pr1_2 x3) (Pr1_2 x1) (Pr1_2 x13) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x2,x3])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x3 ∧ G.Adj x0 x3)) ((Pr1_2 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x2,x3])) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x2,x3])) ((Pr1_2 x13 ∧ G.Adj x0 x13)) ((Pr1_2 x13 ∧ G.Adj x0 x13 ∧ x13 ∉ [x0,x2,x3])) ((Pr1_2 x2 ∧ G.Adj x3 x2)) ((Pr1_2 x3 ∧ G.Adj x3 x3)) ((Pr1_2 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x0,x2,x3])) ((Pr1_2 x1 ∧ G.Adj x3 x1)) ((Pr1_2 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x0,x2,x3])) ((Pr1_2 x13 ∧ G.Adj x3 x13)) ((Pr1_2 x13 ∧ G.Adj x3 x13 ∧ x13 ∉ [x0,x2,x3])) ((Pr1_2 x0 ∧ G.Adj x13 x0)) ((Pr1_2 x0 ∧ G.Adj x13 x0 ∧ x0 ∉ [x0,x2,x3])) ((Pr1_2 x2 ∧ G.Adj x13 x2)) ((Pr1_2 x3 ∧ G.Adj x13 x3)) ((Pr1_2 x3 ∧ G.Adj x13 x3 ∧ x3 ∉ [x0,x2,x3])) ((Pr1_2 x1 ∧ G.Adj x13 x1)) ((Pr1_2 x1 ∧ G.Adj x13 x1 ∧ x1 ∉ [x0,x2,x3])) ((Pr1_2 x13 ∧ G.Adj x13 x13)) ((Pr1_2 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x0,x2,x3])) (Pr8_8 x4) (Pr8_8 x25) (Pr8_8 x26) (Pr8_8 x27) ((Pr8_8 x4 ∧ G.Adj x4 x4)) ((Pr8_8 x25 ∧ G.Adj x4 x25)) ((Pr8_8 x26 ∧ G.Adj x4 x26)) ((Pr8_8 x25 ∧ G.Adj x25 x25)) ((Pr8_8 x26 ∧ G.Adj x25 x26)) ((Pr8_8 x27 ∧ G.Adj x25 x27)) ((Pr8_8 x4 ∧ G.Adj x26 x4)) ((Pr8_8 x25 ∧ G.Adj x26 x25)) ((Pr8_8 x26 ∧ G.Adj x26 x26)) ((Pr8_8 x25 ∧ G.Adj x27 x25)) ((Pr8_8 x26 ∧ G.Adj x27 x26)) ((Pr8_8 x27 ∧ G.Adj x27 x27))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => n0_1 z)
(combine
(fun z => n0_2 z)
(fun z => n0_3 z)))
(combine
(fun z => n0_4 z)
(combine
(fun z => n0_5 z)
(fun z => n0_6 z))))
(combine
(combine
(fun z => n0_7 z)
(combine
(fun z => n0_8 z)
(fun z => n0_9 z)))
(combine
(combine
(fun z => n0_10 z)
(fun z => n0_11 z))
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => z (r0.edge 5 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => n1_8 z)
(fun z => n1_11 z))))
(combine
(combine
(fun z => noMem ((r1.adj x1).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r1.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r1.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r1.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r1.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r1.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r1.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => n2_6 z)
(fun z => n2_7 z)))
(combine
(combine
(fun z => n2_8 z)
(fun z => n2_9 z))
(combine
(fun z => n2_10 z)
(fun z => n2_11 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r2.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r2.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r2.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r2.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r2.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => n3_6 z)
(fun z => n3_7 z)))))
(combine
(combine
(combine
(fun z => n3_8 z)
(combine
(fun z => n3_9 z)
(fun z => n3_10 z)))
(combine
(fun z => n3_11 z)
(combine
(fun z => r3.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r3.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r3.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r3.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => z (r3.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r3.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r3.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => r3.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 5 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r3.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => n4_6 z)
(fun z => n4_7 z)))))
(combine
(combine
(combine
(fun z => n4_8 z)
(combine
(fun z => n4_9 z)
(fun z => n4_10 z)))
(combine
(fun z => n4_11 z)
(combine
(fun z => r4.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r4.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r4.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r4.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r4.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r4.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r4.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => n5_6 z)
(fun z => n5_7 z)))
(combine
(fun z => n5_8 z)
(combine
(fun z => n5_11 z)
(fun z => r5.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r5.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r5.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r5.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r5.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r5.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r5.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r5.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem ((r5.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r5.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(fun z => n6_9 z)))
(combine
(fun z => n6_10 z)
(combine
(fun z => n6_11 z)
(fun z => z (r6.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r6.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => n7_9 z)
(combine
(fun z => n7_10 z)
(fun z => n7_11 z)))
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r7.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r7.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r7.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => n8_9 z))
(combine
(fun z => n8_10 z)
(fun z => n8_11 z)))))
(combine
(combine
(combine
(fun z => r8.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r8.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r8.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => z (r8.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r8.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r8.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r8.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r8.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => z (r9.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r9.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r9.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r9.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r9.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => z (r10.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r10.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r10.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r10.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => z (r11.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r11.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r11.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r11.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r11.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r11.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o3 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o3 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o3 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o3 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o3 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o3 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o3 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem (o3 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o3 1 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => noMem (o6 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o6 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o6 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o8 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o8 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))))
(combine
(combine
(combine
(fun z => noMem (o8 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o8 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o8 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(fun z => noMem (o8 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem (o9 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o9 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o9 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o10 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o10 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o10 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o11 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o11 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o11 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o11 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => deny gr0_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr0_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr0_2.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr0_2.block x3 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => gr0_2.block x4 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_2.block x4 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr0_2.block x4 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr0_2.block x5 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr0_2.block x5 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_2.block x5 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr0_2.block x12 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_2.block x12 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr0_2.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_2.block x13 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_2.block x13 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr0_2.block x13 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => deny gr0_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2) allZ)))))))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr0_3.block x1 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.2 z.1.2)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr0_3.block x2 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => gr0_3.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr0_3.block x4 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr0_3.block x4 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr0_3.block x4 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => gr0_3.block x4 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_3.block x5 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr0_3.block x5 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr0_3.block x5 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr0_3.block x12 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr0_3.block x12 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr0_3.block x12 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(fun z => gr0_3.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr0_3.block x14 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_3.block x14 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr0_3.block x14 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr0_3.block x15 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => gr0_3.block x15 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr0_3.block x15 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr0_3.block x15 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr0_3.block x16 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(fun z => gr0_3.block x16 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_3.block x16 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr1_2.block x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr1_2.block x13 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(fun z => deny gr8_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr8_8.blockOne x4 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => gr8_8.blockOne x25 z.1 x4 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr8_8.blockOne x26 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr8_8.blockOne x27 z.1 x4 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))))))))))
end NineQuarters
