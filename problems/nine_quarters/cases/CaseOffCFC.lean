import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOffCFC (include_str "CaseOffCFC.cnf") (include_str "CaseOffCFC.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOffCFC (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Fin n)
    (d0 : G.degree x0 = 4)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (a0_2 : G.Adj x0 x2)
    (n0_3 : x0 ≠ x3)
    (a0_3 : G.Adj x0 x3)
    (n0_4 : x0 ≠ x4)
    (a0_4 : G.Adj x0 x4)
    (n0_5 : x0 ≠ x5)
    (n0_6 : x0 ≠ x6)
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (n0_10 : x0 ≠ x10)
    (n0_11 : x0 ≠ x11)
    (d1 : G.degree x1 = 6)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (a1_7 : G.Adj x1 x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (d2 : G.degree x2 = 5)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (a2_8 : G.Adj x2 x8)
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
    (a3_9 : G.Adj x3 x9)
    (n3_10 : x3 ≠ x10)
    (n3_11 : x3 ≠ x11)
    (a3_11 : G.Adj x3 x11)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (n4_11 : x4 ≠ x11)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (a5_6 : G.Adj x5 x6)
    (n5_7 : x5 ≠ x7)
    (n5_10 : x5 ≠ x10)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (n6_9 : x6 ≠ x9)
    (n6_11 : x6 ≠ x11)
    (d7 : G.degree x7 = 3)
    (n7_10 : x7 ≠ x10)
    (d8 : G.degree x8 = 3)
    (n8_10 : x8 ≠ x10)
    (d9 : G.degree x9 = 3)
    (n9_10 : x9 ≠ x10)
    (a9_10 : G.Adj x9 x10)
    (n9_11 : x9 ≠ x11)
    (d10 : G.degree x10 = 4)
    (n10_11 : x10 ≠ x11)
    (d11 : G.degree x11 = 3)
    (off1 : ¬ G.Adj x1 x4)
    (off2 : ¬ G.Adj x2 x4)
    : False := by
  have a1_6 := degree_three_triangle (by omega) h.one d5 a1_5.symm a5_6 n1_6
  have a3_10 := degree_three_triangle (by omega) h.one d9 a3_9.symm a9_10 n3_10
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5,x7,x6] [x2,x3,x4] 2 d1 (by simp [n0_5,n0_7,n0_6,n0_5.symm,n5_7,n5_6,n0_7.symm,n5_7.symm,n6_7.symm,n0_6.symm,n5_6.symm,n6_7]) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm,a1_5,a1_7,a1_6])
  obtain ⟨x12,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x13,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x5,x7,x6,x12,x13] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x8] [x1,x3,x4] 3 d2 (by simp [n0_8,n0_8.symm]) (by simp [n1_3,n1_4,n3_4]) (by simp [a0_2.symm,a2_8])
  obtain ⟨x14,l2t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x15,l2t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x16,l2t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x2 [x0,x8,x14,x15,x16] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x9,x11,x10] [x1,x2,x4] 2 d3 (by simp [n0_9,n0_11,n0_10,n0_9.symm,n9_11,n9_10,n0_11.symm,n9_11.symm,n10_11.symm,n0_10.symm,n9_10.symm,n10_11]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_9,a3_11,a3_10])
  obtain ⟨x17,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x18,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x9,x11,x10,x17,x18] at r3
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x1,x6] [x0,x2,x3,x4] 1 d5 (by simp [n1_6,n1_6.symm]) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_5.symm,a5_6])
  obtain ⟨x19,l5t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x5 [x1,x6,x19] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x5,x1] [x0,x2,x3,x4] 2 d6 (by simp [n1_5.symm,n1_5]) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a5_6.symm,a1_6.symm])
  obtain ⟨x20,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x21,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x5,x1,x20,x21] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x1] [x0,x2,x3,x4] 2 d7 (by simp []) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_7.symm])
  obtain ⟨x22,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x23,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x1,x22,x23] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x2] [x0,x1,x3,x4] 2 d8 (by simp []) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_8.symm])
  obtain ⟨x24,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x25,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x2,x24,x25] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x3,x10] [x0,x1,x2,x4] 1 d9 (by simp [n3_10,n3_10.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_9.symm,a9_10])
  obtain ⟨x26,l9t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x9 [x3,x10,x26] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x9,x3] [x0,x1,x2,x4] 2 d10 (by simp [n3_9.symm,n3_9]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a9_10.symm,a3_10.symm])
  obtain ⟨x27,l10t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x28,l10t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x10 [x9,x3,x27,x28] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x3] [x0,x1,x2,x4] 2 d11 (by simp []) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_11.symm])
  obtain ⟨x29,l11t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x30,l11t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x11 [x3,x29,x30] at r11
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_8,gr2_8⟩ := r2.ringPair r8 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_9,gr3_9⟩ := r3.ringPair r9 hn c h (by omega)
  obtain ⟨Pr3_10,gr3_10⟩ := r3.ringPair r10 hn c h (by omega)
  obtain ⟨Pr3_11,gr3_11⟩ := r3.ringPair r11 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_8,gr1_8⟩ := r1.ringPair r8 hn c h (by omega)
  obtain ⟨Pr1_9,gr1_9⟩ := r1.ringPair r9 hn c h (by omega)
  obtain ⟨Pr1_10,gr1_10⟩ := r1.ringPair r10 hn c h (by omega)
  obtain ⟨Pr1_11,gr1_11⟩ := r1.ringPair r11 hn c h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_6,gr2_6⟩ := r2.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_10,gr2_10⟩ := r2.ringPair r10 hn c h (by omega)
  obtain ⟨Pr2_11,gr2_11⟩ := r2.ringPair r11 hn c h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr3_8,gr3_8⟩ := r3.ringPair r8 hn c h (by omega)
  obtain ⟨Pr5_10,gr5_10⟩ := r5.ringPair r10 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  have bad := unsatOffCFC (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x9) (x0 = x10) (x0 = x11) (x1 = x2) (x1 = x3) (G.Adj x0 x2) (x2 = x3) (G.Adj x0 x3) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x1 = x5) (x1 = x6) (x1 = x8) (G.Adj x1 x5) (x5 = x7) (G.Adj x1 x7) (G.Adj x1 x6) (G.Adj x1 x2) (x2 = x5) (x2 = x6) (x2 = x12) (x2 = x13) (G.Adj x1 x3) (x3 = x5) (x3 = x6) (x3 = x12) (x3 = x13) (G.Adj x1 x9) (x5 = x9) (x7 = x9) (x6 = x9) (x9 = x12) (x9 = x13) (G.Adj x1 x10) (x5 = x10) (x7 = x10) (x6 = x10) (x10 = x12) (x10 = x13) (G.Adj x1 x11) (x5 = x11) (x7 = x11) (x6 = x11) (x11 = x12) (x11 = x13) (G.Adj x1 x23) (x0 = x23) (x5 = x23) (x7 = x23) (x6 = x23) (x12 = x23) (x13 = x23) (x1 = x14) (x1 = x15) (x1 = x16) (G.Adj x2 x3) (x3 = x8) (x3 = x14) (x3 = x15) (x3 = x16) (G.Adj x2 x7) (x7 = x8) (x7 = x14) (x7 = x15) (x7 = x16) (G.Adj x2 x9) (x8 = x9) (x9 = x14) (x9 = x15) (x9 = x16) (G.Adj x2 x10) (x8 = x10) (x10 = x14) (x10 = x15) (x10 = x16) (G.Adj x2 x11) (x8 = x11) (x11 = x14) (x11 = x15) (x11 = x16) (G.Adj x3 x9) (x9 = x11) (x9 = x10) (G.Adj x3 x11) (x10 = x11) (x1 = x17) (x1 = x18) (x2 = x17) (x2 = x18) (G.Adj x3 x5) (x5 = x17) (x5 = x18) (G.Adj x3 x6) (x6 = x17) (x6 = x18) (G.Adj x3 x7) (x7 = x17) (x7 = x18) (G.Adj x3 x23) (x9 = x23) (x11 = x23) (x10 = x23) (x17 = x23) (x18 = x23) (G.Adj x3 x26) (x0 = x26) (x9 = x26) (x11 = x26) (x10 = x26) (x17 = x26) (x18 = x26) (G.Adj x3 x27) (x0 = x27) (x9 = x27) (x11 = x27) (x10 = x27) (x17 = x27) (x18 = x27) (G.Adj x3 x28) (x0 = x28) (x9 = x28) (x11 = x28) (x10 = x28) (x17 = x28) (x18 = x28) (G.Adj x3 x29) (x0 = x29) (x9 = x29) (x11 = x29) (x10 = x29) (x17 = x29) (x18 = x29) (G.Adj x3 x30) (x0 = x30) (x9 = x30) (x11 = x30) (x10 = x30) (x17 = x30) (x18 = x30) (G.Adj x5 x6) (x3 = x19) (x1 = x23) (G.Adj x7 x22) (G.Adj x7 x23) (x3 = x22) (x3 = x23) (G.Adj x7 x9) (x9 = x22) (G.Adj x7 x10) (x10 = x22) (G.Adj x7 x30) (x1 = x30) (x22 = x30) (x23 = x30) (x3 = x26) (G.Adj x9 x10) (G.Adj x9 x26) (x1 = x26) (x7 = x26) (G.Adj x9 x23) (x23 = x26) (G.Adj x9 x27) (x3 = x27) (x26 = x27) (G.Adj x9 x28) (x3 = x28) (x26 = x28) (G.Adj x10 x27) (x27 = x28) (G.Adj x10 x28) (x1 = x27) (x1 = x28) (G.Adj x5 x10) (x5 = x27) (x5 = x28) (x7 = x27) (x7 = x28) (G.Adj x10 x11) (G.Adj x10 x23) (x23 = x27) (x23 = x28) (G.Adj x10 x26) (G.Adj x11 x29) (x29 = x30) (G.Adj x11 x30) (x1 = x29) (G.Adj x6 x11) (x6 = x29) (x6 = x30) (G.Adj x7 x11) (x7 = x29) (x7 = x30) (G.Adj x9 x11) (G.Adj x11 x23) (x23 = x29) (G.Adj x11 x27) (x27 = x29) (x27 = x30) (G.Adj x1 x4) (G.Adj x2 x4) (x0 = x0) (G.Adj x0 x12) (x1 = x1) (G.Adj x1 x1) (G.Adj x1 x26) (x5 = x26) (G.Adj x1 x30) (x2 = x2) (G.Adj x2 x2) (x2 = x23) (x12 = x30) (x2 = x30) (x2 = x26) (x2 = x28) (x2 = x29) (x2 = x22) (x3 = x3) (G.Adj x3 x3) (x4 = x4) (G.Adj x4 x4) (x5 = x5) (G.Adj x6 x9) (x7 = x7) (x0 = x22) (x9 = x9) (G.Adj x9 x9) (x10 = x10) (G.Adj x10 x10) (x11 = x11) (x12 = x12) (x12 = x18) (x12 = x27) (x22 = x22) (G.Adj x22 x22) (x23 = x23) (G.Adj x23 x23) (x26 = x26) (G.Adj x26 x27) (G.Adj x26 x26) (G.Adj x26 x28) (x27 = x27) (G.Adj x27 x27) (G.Adj x27 x28) (G.Adj x27 x30) (x28 = x28) (G.Adj x28 x28) (x29 = x29) (G.Adj x29 x29) (x30 = x30) (G.Adj x29 x30) (G.Adj x30 x30) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x3 ∧ G.Adj x1 x3)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x3 ∧ G.Adj x2 x3)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x1 ∧ G.Adj x3 x1)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x4 ∧ G.Adj x3 x4)) ((Pr0_0 x1 ∧ G.Adj x4 x1)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x4 ∧ G.Adj x4 x4)) (Pr7_7 x1) (Pr7_7 x22) (Pr7_7 x23) ((Pr7_7 x1 ∧ G.Adj x1 x1)) ((Pr7_7 x23 ∧ G.Adj x1 x23)) ((Pr7_7 x1 ∧ G.Adj x22 x1)) ((Pr7_7 x22 ∧ G.Adj x22 x22)) ((Pr7_7 x1 ∧ G.Adj x23 x1)) ((Pr7_7 x23 ∧ G.Adj x23 x23)) (Pr9_9 x3) (Pr9_9 x10) (Pr9_9 x26) ((Pr9_9 x3 ∧ G.Adj x3 x3)) ((Pr9_9 x10 ∧ G.Adj x3 x10)) ((Pr9_9 x26 ∧ G.Adj x3 x26)) ((Pr9_9 x10 ∧ G.Adj x10 x10)) ((Pr9_9 x26 ∧ G.Adj x10 x26)) ((Pr9_9 x3 ∧ G.Adj x26 x3)) ((Pr9_9 x10 ∧ G.Adj x26 x10)) ((Pr9_9 x26 ∧ G.Adj x26 x26)) (Pr9_10 x3) (Pr9_10 x10) (Pr9_10 x26) (Pr9_10 x9) (Pr9_10 x27) (Pr9_10 x28) ((Pr9_10 x3 ∧ G.Adj x3 x3)) ((Pr9_10 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x3,x10,x26])) ((Pr9_10 x10 ∧ G.Adj x3 x10)) ((Pr9_10 x26 ∧ G.Adj x3 x26)) ((Pr9_10 x9 ∧ G.Adj x3 x9)) ((Pr9_10 x9 ∧ G.Adj x3 x9 ∧ x9 ∉ [x3,x10,x26])) ((Pr9_10 x27 ∧ G.Adj x3 x27)) ((Pr9_10 x27 ∧ G.Adj x3 x27 ∧ x27 ∉ [x3,x10,x26])) ((Pr9_10 x28 ∧ G.Adj x3 x28)) ((Pr9_10 x28 ∧ G.Adj x3 x28 ∧ x28 ∉ [x3,x10,x26])) ((Pr9_10 x3 ∧ G.Adj x26 x3)) ((Pr9_10 x3 ∧ G.Adj x26 x3 ∧ x3 ∉ [x3,x10,x26])) ((Pr9_10 x10 ∧ G.Adj x26 x10)) ((Pr9_10 x26 ∧ G.Adj x26 x26)) ((Pr9_10 x9 ∧ G.Adj x26 x9)) ((Pr9_10 x9 ∧ G.Adj x26 x9 ∧ x9 ∉ [x3,x10,x26])) ((Pr9_10 x27 ∧ G.Adj x26 x27)) ((Pr9_10 x27 ∧ G.Adj x26 x27 ∧ x27 ∉ [x3,x10,x26])) ((Pr9_10 x28 ∧ G.Adj x26 x28 ∧ x28 ∉ [x3,x10,x26])) ((Pr9_10 x3 ∧ G.Adj x27 x3)) ((Pr9_10 x3 ∧ G.Adj x27 x3 ∧ x3 ∉ [x3,x10,x26])) ((Pr9_10 x10 ∧ G.Adj x27 x10)) ((Pr9_10 x26 ∧ G.Adj x27 x26)) ((Pr9_10 x9 ∧ G.Adj x27 x9)) ((Pr9_10 x9 ∧ G.Adj x27 x9 ∧ x9 ∉ [x3,x10,x26])) ((Pr9_10 x27 ∧ G.Adj x27 x27)) ((Pr9_10 x27 ∧ G.Adj x27 x27 ∧ x27 ∉ [x3,x10,x26])) ((Pr9_10 x28 ∧ G.Adj x27 x28 ∧ x28 ∉ [x3,x10,x26])) ((Pr9_10 x3 ∧ G.Adj x28 x3)) ((Pr9_10 x3 ∧ G.Adj x28 x3 ∧ x3 ∉ [x3,x10,x26])) ((Pr9_10 x10 ∧ G.Adj x28 x10)) ((Pr9_10 x26 ∧ G.Adj x28 x26)) ((Pr9_10 x9 ∧ G.Adj x28 x9)) ((Pr9_10 x9 ∧ G.Adj x28 x9 ∧ x9 ∉ [x3,x10,x26])) ((Pr9_10 x27 ∧ G.Adj x28 x27)) ((Pr9_10 x27 ∧ G.Adj x28 x27 ∧ x27 ∉ [x3,x10,x26])) ((Pr9_10 x28 ∧ G.Adj x28 x28)) ((Pr9_10 x28 ∧ G.Adj x28 x28 ∧ x28 ∉ [x3,x10,x26])) (Pr10_10 x9) (Pr10_10 x3) (Pr10_10 x27) (Pr10_10 x28) ((Pr10_10 x9 ∧ G.Adj x9 x9)) ((Pr10_10 x27 ∧ G.Adj x9 x27)) ((Pr10_10 x28 ∧ G.Adj x9 x28)) ((Pr10_10 x3 ∧ G.Adj x3 x3)) ((Pr10_10 x27 ∧ G.Adj x3 x27)) ((Pr10_10 x28 ∧ G.Adj x3 x28)) ((Pr10_10 x9 ∧ G.Adj x27 x9)) ((Pr10_10 x27 ∧ G.Adj x27 x27)) ((Pr10_10 x28 ∧ G.Adj x27 x28)) ((Pr10_10 x9 ∧ G.Adj x28 x9)) ((Pr10_10 x3 ∧ G.Adj x28 x3)) ((Pr10_10 x28 ∧ G.Adj x28 x28)) (Pr11_11 x3) (Pr11_11 x29) (Pr11_11 x30) ((Pr11_11 x3 ∧ G.Adj x3 x3)) ((Pr11_11 x29 ∧ G.Adj x3 x29)) ((Pr11_11 x30 ∧ G.Adj x3 x30)) ((Pr11_11 x29 ∧ G.Adj x29 x29)) ((Pr11_11 x30 ∧ G.Adj x29 x30)) ((Pr11_11 x3 ∧ G.Adj x30 x3)) ((Pr11_11 x29 ∧ G.Adj x30 x29)) ((Pr11_11 x30 ∧ G.Adj x30 x30)) ((x0 ∉ [x1,x3,x5,x7,x10] ∧ x0 ≠ x0 ∧ x0 ≠ x12)) ((x5 ∉ [x1,x3,x5,x7,x10] ∧ x5 ≠ x0 ∧ x5 ≠ x12)) ((x7 ∉ [x1,x3,x5,x7,x10] ∧ x7 ≠ x0 ∧ x7 ≠ x12)) ((x6 ∉ [x1,x3,x5,x7,x10] ∧ x6 ≠ x0 ∧ x6 ≠ x12)) ((x12 ∉ [x1,x3,x5,x7,x10] ∧ x12 ≠ x0 ∧ x12 ≠ x12)) ((x13 ∉ [x1,x3,x5,x7,x10] ∧ x13 ≠ x0 ∧ x13 ≠ x12)) ((x9 ∉ [x1,x3,x5,x7,x10] ∧ x9 ≠ x0 ∧ x9 ≠ x12)) ((x11 ∉ [x1,x3,x5,x7,x10] ∧ x11 ≠ x0 ∧ x11 ≠ x12)) ((x10 ∉ [x1,x3,x5,x7,x10] ∧ x10 ≠ x0 ∧ x10 ≠ x12)) ((x17 ∉ [x1,x3,x5,x7,x10] ∧ x17 ≠ x0 ∧ x17 ≠ x12)) ((x18 ∉ [x1,x3,x5,x7,x10] ∧ x18 ≠ x0 ∧ x18 ≠ x12)) ((x1 ∉ [x1,x3,x5,x7,x10] ∧ x1 ≠ x0 ∧ x1 ≠ x12)) ((x19 ∉ [x1,x3,x5,x7,x10] ∧ x19 ≠ x0 ∧ x19 ≠ x12)) ((x22 ∉ [x1,x3,x5,x7,x10] ∧ x22 ≠ x0 ∧ x22 ≠ x12)) ((x23 ∉ [x1,x3,x5,x7,x10] ∧ x23 ≠ x0 ∧ x23 ≠ x12)) ((x3 ∉ [x1,x3,x5,x7,x10] ∧ x3 ≠ x0 ∧ x3 ≠ x12)) ((x27 ∉ [x1,x3,x5,x7,x10] ∧ x27 ≠ x0 ∧ x27 ≠ x12)) ((x28 ∉ [x1,x3,x5,x7,x10] ∧ x28 ≠ x0 ∧ x28 ≠ x12)) ((x1 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x1 ≠ x2 ∧ x1 ≠ x4)) ((x2 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x2 ≠ x2 ∧ x2 ≠ x4)) ((x3 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x3 ≠ x2 ∧ x3 ≠ x4)) ((x4 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x4 ≠ x2 ∧ x4 ≠ x4)) ((x0 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x0 ≠ x2 ∧ x0 ≠ x4)) ((x5 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x5 ≠ x2 ∧ x5 ≠ x4)) ((x7 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x7 ≠ x2 ∧ x7 ≠ x4)) ((x6 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x6 ≠ x2 ∧ x6 ≠ x4)) ((x12 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x12 ≠ x2 ∧ x12 ≠ x4)) ((x13 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x13 ≠ x2 ∧ x13 ≠ x4)) ((x9 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x9 ≠ x2 ∧ x9 ≠ x4)) ((x11 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x11 ≠ x2 ∧ x11 ≠ x4)) ((x10 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x10 ≠ x2 ∧ x10 ≠ x4)) ((x17 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x17 ≠ x2 ∧ x17 ≠ x4)) ((x18 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x18 ≠ x2 ∧ x18 ≠ x4)) ((x22 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x22 ≠ x2 ∧ x22 ≠ x4)) ((x23 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x23 ≠ x2 ∧ x23 ≠ x4)) ((x26 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x26 ≠ x2 ∧ x26 ≠ x4)) ((x27 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x27 ≠ x2 ∧ x27 ≠ x4)) ((x28 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x28 ≠ x2 ∧ x28 ≠ x4)) ((x29 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x29 ≠ x2 ∧ x29 ≠ x4)) ((x30 ∉ [x0,x1,x3,x7,x9,x10,x11] ∧ x30 ≠ x2 ∧ x30 ≠ x4)) ((x1 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x1 ≠ x1 ∧ x1 ≠ x4)) ((x2 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x2 ≠ x1 ∧ x2 ≠ x4)) ((x3 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x3 ≠ x1 ∧ x3 ≠ x4)) ((x4 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x4 ≠ x1 ∧ x4 ≠ x4)) ((x0 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x0 ≠ x1 ∧ x0 ≠ x4)) ((x8 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x8 ≠ x1 ∧ x8 ≠ x4)) ((x14 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x14 ≠ x1 ∧ x14 ≠ x4)) ((x15 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x15 ≠ x1 ∧ x15 ≠ x4)) ((x16 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x16 ≠ x1 ∧ x16 ≠ x4)) ((x9 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x9 ≠ x1 ∧ x9 ≠ x4)) ((x11 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x11 ≠ x1 ∧ x11 ≠ x4)) ((x10 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x10 ≠ x1 ∧ x10 ≠ x4)) ((x17 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x17 ≠ x1 ∧ x17 ≠ x4)) ((x18 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x18 ≠ x1 ∧ x18 ≠ x4)) ((x22 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x22 ≠ x1 ∧ x22 ≠ x4)) ((x23 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x23 ≠ x1 ∧ x23 ≠ x4)) ((x26 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x26 ≠ x1 ∧ x26 ≠ x4)) ((x27 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x27 ≠ x1 ∧ x27 ≠ x4)) ((x28 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x28 ≠ x1 ∧ x28 ≠ x4)) ((x29 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x29 ≠ x1 ∧ x29 ≠ x4)) ((x30 ∉ [x0,x2,x3,x7,x9,x10,x11] ∧ x30 ≠ x1 ∧ x30 ≠ x4))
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
(fun z => n0_2 z))
(combine
(fun z => n0_3 z)
(fun z => n0_5 z)))
(combine
(combine
(fun z => n0_6 z)
(fun z => n0_7 z))
(combine
(fun z => n0_9 z)
(fun z => n0_10 z))))
(combine
(combine
(combine
(fun z => n0_11 z)
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => n1_5 z)
(fun z => n1_6 z)))
(combine
(combine
(fun z => n1_7 z)
(fun z => n1_8 z))
(combine
(fun z => n1_9 z)
(fun z => n1_10 z))))
(combine
(combine
(combine
(fun z => n1_11 z)
(fun z => z (r1.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r1.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r1.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r1.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r1.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => n2_5 z)
(fun z => n2_6 z)))
(combine
(combine
(fun z => n2_7 z)
(fun z => n2_9 z))
(combine
(fun z => n2_10 z)
(fun z => n2_11 z))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r2.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r2.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r2.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r2.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => n3_5 z)
(fun z => n3_6 z)))))
(combine
(combine
(combine
(combine
(fun z => n3_7 z)
(fun z => n3_8 z))
(combine
(fun z => n3_9 z)
(fun z => n3_10 z)))
(combine
(combine
(fun z => n3_11 z)
(fun z => z (r3.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => z (r3.edge 2 (of_decide_eq_true rfl)))
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm))
(combine
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r3.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r3.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r3.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r3.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r3.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r3.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => n4_7 z)
(fun z => n4_9 z))
(combine
(fun z => n4_10 z)
(fun z => n4_11 z))))
(combine
(combine
(combine
(fun z => n5_10 z)
(fun z => z (r5.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r5.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => n6_9 z)))
(combine
(combine
(fun z => n6_11 z)
(fun z => n7_10 z))
(combine
(fun z => r7.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 1 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r7.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r7.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r7.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n8_10 z))
(combine
(fun z => r9.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r9.edge 1 (of_decide_eq_true rfl))))))
(combine
(combine
(combine
(fun z => r9.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r9.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r9.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r9.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r9.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => r10.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r10.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => r10.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r10.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r10.edge 2 (of_decide_eq_true rfl)))
(fun z => r10.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => z (r10.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r10.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r10.adj x5).mp (z.1).symm) (allC (z.2.1) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x7).mp (z.1).symm) (allC (z.2.1) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r10.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r10.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => z (r11.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r11.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r11.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r11.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r11.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r11.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r11.adj x9).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r11.adj x10).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r11.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r11.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => off1 z)
(fun z => off2 z))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o1 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))))
(combine
(combine
(combine
(combine
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o2 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o2 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(combine
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o10 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))
(combine
(combine
(combine
(fun z => noMem (o10 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o11 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o11 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_0.blockOne x1 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x1 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr0_0.blockOne x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => gr0_0.blockOne x2 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x2 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => gr0_0.blockOne x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => gr0_0.blockOne x3 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr0_0.blockOne x4 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => deny gr7_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => gr7_7.blockOne x1 z.1 x22 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr7_7.blockOne x22 z.1 x23 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr7_7.blockOne x23 z.1 x22 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr9_9.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => gr9_9.blockOne x3 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr9_9.blockOne x3 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr9_9.blockOne x10 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr9_9.blockOne x26 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => gr9_9.blockOne x26 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr9_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr9_10.block x3 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr9_10.block x3 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr9_10.outside x10 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => gr9_10.block x26 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(fun z => gr9_10.block x26 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(combine
(fun z => gr9_10.outside x9 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr9_10.block x27 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr9_10.block x27 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr9_10.block x27 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr9_10.block x28 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(fun z => gr9_10.block x28 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr10_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => gr10_10.blockOne x9 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr10_10.blockOne x3 z.1 x9 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr10_10.blockOne x27 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => gr10_10.blockOne x28 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr11_11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr11_11.blockOne x3 z.1 x29 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr11_11.blockOne x3 z.1 x30 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr11_11.blockOne x29 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr11_11.blockOne x30 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr11_11.blockOne x30 z.1 x29 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny ((r1.add (r3.add (r5.add (r7.add r10.span)))).exit c (by simp) (by change 5 + 2 < n; omega) x0 x12) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))))))
(combine
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => deny ((r0.add (r1.add (r3.add (r7.add (r9.add (r10.add r11.span)))))).exit c (by simp) (by change 7 + 2 < n; omega) x2 x4) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(combine
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(fun z => deny ((r0.add (r2.add (r3.add (r7.add (r9.add (r10.add r11.span)))))).exit c (by simp) (by change 7 + 2 < n; omega) x1 x4) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))))))))))
(fun z => z.1.2.1 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.2.2 z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
end NineQuarters
