import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatfamilyFAB6 (include_str "CasefamilyFAB6.cnf") (include_str "CasefamilyFAB6.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludefamilyFAB6 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (d1 : G.degree x1 = 5)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (a2_6 : G.Adj x2 x6)
    (n2_7 : x2 ≠ x7)
    (a2_7 : G.Adj x2 x7)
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
    (d4 : G.degree x4 = 6)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (n4_11 : x4 ≠ x11)
    (d5 : G.degree x5 = 3)
    (n5_10 : x5 ≠ x10)
    (n5_11 : x5 ≠ x11)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (n6_10 : x6 ≠ x10)
    (n6_11 : x6 ≠ x11)
    (d7 : G.degree x7 = 3)
    (n7_8 : x7 ≠ x8)
    (n7_10 : x7 ≠ x10)
    (n7_11 : x7 ≠ x11)
    (d8 : G.degree x8 = 3)
    (n8_10 : x8 ≠ x10)
    (n8_11 : x8 ≠ x11)
    (d9 : G.degree x9 = 3)
    (n9_10 : x9 ≠ x10)
    (a9_10 : G.Adj x9 x10)
    (n9_11 : x9 ≠ x11)
    (a9_11 : G.Adj x9 x11)
    (d10 : G.degree x10 = 4)
    (n10_11 : x10 ≠ x11)
    (d11 : G.degree x11 = 5)
    : False := by
  have a3_10 := degree_three_triangle (by omega) h.one d9 a3_9.symm a9_10 n3_10
  have a3_11 := degree_three_triangle (by omega) h.one d9 a3_9.symm a9_11 n3_11
  have a10_11 := degree_three_triangle (by omega) h.one d9 a9_10 a9_11 n10_11
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5] [x2,x3,x4] 3 d1 (by simp [n0_5,n0_5.symm]) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm,a1_5])
  obtain ⟨x12,l1t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x13,l1t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x14,l1t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x1 [x0,x5,x12,x13,x14] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x6,x7,x8] [x1,x3,x4] 2 d2 (by simp [n0_6,n0_7,n0_8,n0_6.symm,n6_7,n6_8,n0_7.symm,n6_7.symm,n7_8,n0_8.symm,n6_8.symm,n7_8.symm]) (by simp [n1_3,n1_4,n3_4]) (by simp [a0_2.symm,a2_6,a2_7,a2_8])
  obtain ⟨x15,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x16,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x6,x7,x8,x15,x16] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x9,x10,x11] [x1,x2,x4] 2 d3 (by simp [n0_9,n0_10,n0_11,n0_9.symm,n9_10,n9_11,n0_10.symm,n9_10.symm,n10_11,n0_11.symm,n9_11.symm,n10_11.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_9,a3_10,a3_11])
  obtain ⟨x17,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x18,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x9,x10,x11,x17,x18] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3] 5 d4 (by simp []) (by simp [n1_2,n1_3,n2_3]) (by simp [a0_4.symm])
  obtain ⟨x19,l4t0,rfl,len1x⟩ := lenS (k := 4) len0x
  obtain ⟨x20,l4t1,rfl,len2x⟩ := lenS (k := 3) len1x
  obtain ⟨x21,l4t2,rfl,len3x⟩ := lenS (k := 2) len2x
  obtain ⟨x22,l4t3,rfl,len4x⟩ := lenS (k := 1) len3x
  obtain ⟨x23,l4t4,rfl,len5x⟩ := lenS (k := 0) len4x
  obtain rfl := len0 len5x
  change Row G x4 [x0,x19,x20,x21,x22,x23] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x1] [x0,x2,x3,x4] 2 d5 (by simp []) (by simp [n0_2,n0_3,n0_4,n2_3,n2_4,n3_4]) (by simp [a1_5.symm])
  obtain ⟨x24,l5t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x25,l5t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x5 [x1,x24,x25] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x2] [x0,x1,x3,x4] 2 d6 (by simp []) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_6.symm])
  obtain ⟨x26,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x27,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x2,x26,x27] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x2] [x0,x1,x3,x4] 2 d7 (by simp []) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_7.symm])
  obtain ⟨x28,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x29,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x2,x28,x29] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x2] [x0,x1,x3,x4] 2 d8 (by simp []) (by simp [n0_1,n0_3,n0_4,n1_3,n1_4,n3_4]) (by simp [a2_8.symm])
  obtain ⟨x30,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x31,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x2,x30,x31] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x3,x10,x11] [x0,x1,x2,x4] 0 d9 (by simp [n3_10,n3_11,n3_10.symm,n10_11,n3_11.symm,n10_11.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_9.symm,a9_10,a9_11])
  obtain rfl := len0 len0x
  change Row G x9 [x3,x10,x11] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x9,x3,x11] [x0,x1,x2,x4] 1 d10 (by simp [n3_9.symm,n9_11,n3_9,n3_11,n9_11.symm,n3_11.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a9_10.symm,a3_10.symm,a10_11])
  obtain ⟨x32,l10t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x10 [x9,x3,x11,x32] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x9,x3,x10] [x0,x1,x2,x4] 2 d11 (by simp [n3_9.symm,n9_10,n3_9,n3_10,n9_10.symm,n3_10.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a9_11.symm,a3_11.symm,a10_11.symm])
  obtain ⟨x33,l11t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x34,l11t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x11 [x9,x3,x10,x33,x34] at r11
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_6,gr2_6⟩ := r2.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_8,gr2_8⟩ := r2.ringPair r8 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_9,gr3_9⟩ := r3.ringPair r9 hn c h (by omega)
  obtain ⟨Pr3_10,gr3_10⟩ := r3.ringPair r10 hn c h (by omega)
  obtain ⟨Pr3_11,gr3_11⟩ := r3.ringPair r11 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  obtain ⟨Pr9_11,gr9_11⟩ := r9.ringPair r11 hn c h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr10_11,gr10_11⟩ := r10.ringPair r11 hn c h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  obtain ⟨Pr0_11,gr0_11⟩ := r0.ringPair r11 hn c h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_9,gr1_9⟩ := r1.ringPair r9 hn c h (by omega)
  obtain ⟨Pr1_10,gr1_10⟩ := r1.ringPair r10 hn c h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_4,gr3_4⟩ := r3.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_10,gr4_10⟩ := r4.ringPair r10 hn c h (by omega)
  obtain ⟨Pr4_11,gr4_11⟩ := r4.ringPair r11 hn c h (by omega)
  obtain ⟨Pr5_10,gr5_10⟩ := r5.ringPair r10 hn c h (by omega)
  obtain ⟨Pr5_11,gr5_11⟩ := r5.ringPair r11 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  have bad := unsatfamilyFAB6 (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x9) (x0 = x10) (x0 = x11) (G.Adj x0 x1) (x1 = x2) (x1 = x3) (x1 = x4) (G.Adj x0 x2) (x2 = x3) (x2 = x4) (x3 = x4) (G.Adj x0 x0) (G.Adj x0 x5) (x1 = x5) (x2 = x5) (x3 = x5) (x4 = x5) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (G.Adj x0 x17) (x1 = x17) (x2 = x17) (x3 = x17) (x4 = x17) (G.Adj x0 x18) (x1 = x18) (x2 = x18) (x3 = x18) (x4 = x18) (G.Adj x0 x32) (x1 = x32) (x2 = x32) (x3 = x32) (x4 = x32) (G.Adj x0 x34) (x1 = x34) (x2 = x34) (x3 = x34) (x4 = x34) (x1 = x6) (x1 = x7) (x1 = x8) (G.Adj x1 x5) (G.Adj x1 x2) (x2 = x12) (x2 = x13) (x2 = x14) (G.Adj x1 x3) (x3 = x12) (x3 = x13) (x3 = x14) (G.Adj x1 x4) (x4 = x12) (x4 = x13) (x4 = x14) (G.Adj x1 x11) (x5 = x11) (x11 = x12) (x11 = x13) (x11 = x14) (G.Adj x1 x18) (x0 = x18) (x5 = x18) (x12 = x18) (x13 = x18) (x14 = x18) (G.Adj x1 x25) (x0 = x25) (x5 = x25) (x12 = x25) (x13 = x25) (x14 = x25) (x1 = x15) (x1 = x16) (G.Adj x2 x3) (x3 = x6) (x3 = x7) (x3 = x8) (x3 = x15) (x3 = x16) (G.Adj x2 x4) (x4 = x6) (x4 = x7) (x4 = x8) (x4 = x15) (x4 = x16) (G.Adj x2 x11) (x6 = x11) (x7 = x11) (x8 = x11) (x11 = x15) (x11 = x16) (x0 = x17) (G.Adj x3 x9) (x9 = x10) (x9 = x11) (x9 = x17) (x9 = x18) (x10 = x17) (x10 = x18) (x11 = x17) (x11 = x18) (G.Adj x3 x17) (x17 = x18) (G.Adj x3 x18) (G.Adj x3 x4) (G.Adj x3 x5) (x5 = x9) (x5 = x10) (x5 = x17) (G.Adj x3 x32) (x0 = x32) (x9 = x32) (x10 = x32) (x11 = x32) (x17 = x32) (x18 = x32) (G.Adj x3 x33) (x0 = x33) (x9 = x33) (x10 = x33) (x11 = x33) (x17 = x33) (x18 = x33) (G.Adj x3 x34) (x0 = x34) (x9 = x34) (x10 = x34) (x11 = x34) (x17 = x34) (x18 = x34) (G.Adj x4 x20) (x1 = x19) (x1 = x20) (x1 = x21) (x1 = x22) (x1 = x23) (x2 = x19) (x2 = x20) (x2 = x21) (x2 = x22) (x2 = x23) (G.Adj x5 x24) (G.Adj x5 x25) (x3 = x24) (x3 = x25) (G.Adj x5 x10) (x10 = x24) (x10 = x25) (G.Adj x9 x10) (G.Adj x1 x9) (G.Adj x9 x9) (G.Adj x9 x17) (G.Adj x9 x18) (G.Adj x9 x32) (G.Adj x9 x33) (x3 = x33) (G.Adj x9 x34) (G.Adj x10 x32) (G.Adj x1 x10) (x5 = x32) (G.Adj x10 x17) (G.Adj x10 x18) (G.Adj x10 x33) (x32 = x33) (G.Adj x10 x34) (x32 = x34) (G.Adj x11 x33) (x33 = x34) (G.Adj x11 x34) (x2 = x33) (G.Adj x4 x11) (x4 = x33) (G.Adj x5 x11) (x5 = x33) (x5 = x34) (G.Adj x11 x17) (G.Adj x11 x18) (G.Adj x11 x32) (x0 = x0) (G.Adj x0 x33) (x1 = x1) (G.Adj x1 x1) (G.Adj x1 x17) (G.Adj x1 x16) (G.Adj x1 x33) (G.Adj x1 x24) (x2 = x24) (x1 = x33) (x2 = x2) (G.Adj x2 x2) (x2 = x25) (x3 = x3) (G.Adj x3 x3) (x4 = x4) (G.Adj x4 x16) (G.Adj x4 x4) (x4 = x25) (G.Adj x4 x17) (x18 = x25) (x0 = x24) (x11 = x25) (x9 = x9) (x10 = x10) (G.Adj x10 x10) (x11 = x11) (G.Adj x11 x11) (G.Adj x11 x24) (x17 = x24) (G.Adj x15 x16) (x17 = x17) (G.Adj x17 x18) (G.Adj x17 x17) (G.Adj x17 x32) (G.Adj x17 x33) (G.Adj x17 x34) (x18 = x18) (G.Adj x18 x18) (G.Adj x18 x32) (G.Adj x18 x33) (G.Adj x18 x34) (x24 = x24) (G.Adj x24 x24) (x25 = x25) (G.Adj x25 x25) (x32 = x32) (G.Adj x32 x32) (G.Adj x32 x33) (x33 = x33) (G.Adj x33 x33) (x34 = x34) (G.Adj x34 x34) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x4 ∧ G.Adj x3 x4)) ((Pr0_0 x1 ∧ G.Adj x4 x1)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x3 ∧ G.Adj x4 x3)) ((Pr0_0 x4 ∧ G.Adj x4 x4)) (Pr3_10 x0) (Pr3_10 x9) (Pr3_10 x10) (Pr3_10 x11) (Pr3_10 x17) (Pr3_10 x18) (Pr3_10 x3) (Pr3_10 x32) ((Pr3_10 x0 ∧ G.Adj x0 x0)) ((Pr3_10 x9 ∧ G.Adj x0 x9)) ((Pr3_10 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x10 ∧ G.Adj x0 x10)) ((Pr3_10 x11 ∧ G.Adj x0 x11)) ((Pr3_10 x11 ∧ G.Adj x0 x11 ∧ x11 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x17 ∧ G.Adj x0 x17)) ((Pr3_10 x18 ∧ G.Adj x0 x18)) ((Pr3_10 x3 ∧ G.Adj x0 x3)) ((Pr3_10 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x32 ∧ G.Adj x0 x32 ∧ x32 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x0 ∧ G.Adj x9 x0)) ((Pr3_10 x9 ∧ G.Adj x9 x9)) ((Pr3_10 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x10 ∧ G.Adj x9 x10)) ((Pr3_10 x17 ∧ G.Adj x9 x17)) ((Pr3_10 x18 ∧ G.Adj x9 x18)) ((Pr3_10 x3 ∧ G.Adj x9 x3)) ((Pr3_10 x3 ∧ G.Adj x9 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x32 ∧ G.Adj x9 x32)) ((Pr3_10 x32 ∧ G.Adj x9 x32 ∧ x32 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x0 ∧ G.Adj x11 x0)) ((Pr3_10 x9 ∧ G.Adj x11 x9)) ((Pr3_10 x9 ∧ G.Adj x11 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x10 ∧ G.Adj x11 x10)) ((Pr3_10 x11 ∧ G.Adj x11 x11)) ((Pr3_10 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x18 ∧ G.Adj x11 x18)) ((Pr3_10 x3 ∧ G.Adj x11 x3)) ((Pr3_10 x3 ∧ G.Adj x11 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x32 ∧ G.Adj x11 x32 ∧ x32 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x0 ∧ G.Adj x17 x0)) ((Pr3_10 x9 ∧ G.Adj x17 x9)) ((Pr3_10 x9 ∧ G.Adj x17 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x10 ∧ G.Adj x17 x10)) ((Pr3_10 x11 ∧ G.Adj x17 x11)) ((Pr3_10 x11 ∧ G.Adj x17 x11 ∧ x11 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x17 ∧ G.Adj x17 x17)) ((Pr3_10 x18 ∧ G.Adj x17 x18)) ((Pr3_10 x3 ∧ G.Adj x17 x3)) ((Pr3_10 x3 ∧ G.Adj x17 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x32 ∧ G.Adj x17 x32 ∧ x32 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x0 ∧ G.Adj x18 x0)) ((Pr3_10 x9 ∧ G.Adj x18 x9)) ((Pr3_10 x9 ∧ G.Adj x18 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x10 ∧ G.Adj x18 x10)) ((Pr3_10 x11 ∧ G.Adj x18 x11)) ((Pr3_10 x11 ∧ G.Adj x18 x11 ∧ x11 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x17 ∧ G.Adj x18 x17)) ((Pr3_10 x18 ∧ G.Adj x18 x18)) ((Pr3_10 x3 ∧ G.Adj x18 x3)) ((Pr3_10 x3 ∧ G.Adj x18 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x32 ∧ G.Adj x18 x32 ∧ x32 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x0 ∧ G.Adj x32 x0)) ((Pr3_10 x9 ∧ G.Adj x32 x9)) ((Pr3_10 x9 ∧ G.Adj x32 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x10 ∧ G.Adj x32 x10)) ((Pr3_10 x11 ∧ G.Adj x32 x11)) ((Pr3_10 x11 ∧ G.Adj x32 x11 ∧ x11 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x17 ∧ G.Adj x32 x17)) ((Pr3_10 x18 ∧ G.Adj x32 x18)) ((Pr3_10 x3 ∧ G.Adj x32 x3)) ((Pr3_10 x3 ∧ G.Adj x32 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_10 x32 ∧ G.Adj x32 x32)) ((Pr3_10 x32 ∧ G.Adj x32 x32 ∧ x32 ∉ [x0,x9,x10,x11,x17,x18])) (Pr3_11 x0) (Pr3_11 x9) (Pr3_11 x10) (Pr3_11 x11) (Pr3_11 x17) (Pr3_11 x18) (Pr3_11 x3) (Pr3_11 x33) (Pr3_11 x34) ((Pr3_11 x0 ∧ G.Adj x0 x0)) ((Pr3_11 x9 ∧ G.Adj x0 x9)) ((Pr3_11 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x10 ∧ G.Adj x0 x10)) ((Pr3_11 x10 ∧ G.Adj x0 x10 ∧ x10 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x11 ∧ G.Adj x0 x11)) ((Pr3_11 x17 ∧ G.Adj x0 x17)) ((Pr3_11 x18 ∧ G.Adj x0 x18)) ((Pr3_11 x3 ∧ G.Adj x0 x3)) ((Pr3_11 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x33 ∧ G.Adj x0 x33 ∧ x33 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x34 ∧ G.Adj x0 x34)) ((Pr3_11 x34 ∧ G.Adj x0 x34 ∧ x34 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x0 ∧ G.Adj x9 x0)) ((Pr3_11 x9 ∧ G.Adj x9 x9)) ((Pr3_11 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x11 ∧ G.Adj x9 x11)) ((Pr3_11 x17 ∧ G.Adj x9 x17)) ((Pr3_11 x18 ∧ G.Adj x9 x18)) ((Pr3_11 x3 ∧ G.Adj x9 x3)) ((Pr3_11 x3 ∧ G.Adj x9 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x33 ∧ G.Adj x9 x33)) ((Pr3_11 x33 ∧ G.Adj x9 x33 ∧ x33 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x34 ∧ G.Adj x9 x34)) ((Pr3_11 x34 ∧ G.Adj x9 x34 ∧ x34 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x0 ∧ G.Adj x10 x0)) ((Pr3_11 x9 ∧ G.Adj x10 x9)) ((Pr3_11 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x10 ∧ G.Adj x10 x10)) ((Pr3_11 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x11 ∧ G.Adj x10 x11)) ((Pr3_11 x17 ∧ G.Adj x10 x17)) ((Pr3_11 x18 ∧ G.Adj x10 x18)) ((Pr3_11 x3 ∧ G.Adj x10 x3)) ((Pr3_11 x3 ∧ G.Adj x10 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x33 ∧ G.Adj x10 x33)) ((Pr3_11 x33 ∧ G.Adj x10 x33 ∧ x33 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x34 ∧ G.Adj x10 x34)) ((Pr3_11 x34 ∧ G.Adj x10 x34 ∧ x34 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x0 ∧ G.Adj x17 x0)) ((Pr3_11 x9 ∧ G.Adj x17 x9)) ((Pr3_11 x9 ∧ G.Adj x17 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x10 ∧ G.Adj x17 x10)) ((Pr3_11 x10 ∧ G.Adj x17 x10 ∧ x10 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x11 ∧ G.Adj x17 x11)) ((Pr3_11 x17 ∧ G.Adj x17 x17)) ((Pr3_11 x18 ∧ G.Adj x17 x18)) ((Pr3_11 x3 ∧ G.Adj x17 x3)) ((Pr3_11 x3 ∧ G.Adj x17 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x33 ∧ G.Adj x17 x33)) ((Pr3_11 x33 ∧ G.Adj x17 x33 ∧ x33 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x34 ∧ G.Adj x17 x34)) ((Pr3_11 x34 ∧ G.Adj x17 x34 ∧ x34 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x0 ∧ G.Adj x18 x0)) ((Pr3_11 x9 ∧ G.Adj x18 x9)) ((Pr3_11 x9 ∧ G.Adj x18 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x10 ∧ G.Adj x18 x10)) ((Pr3_11 x10 ∧ G.Adj x18 x10 ∧ x10 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x11 ∧ G.Adj x18 x11)) ((Pr3_11 x17 ∧ G.Adj x18 x17)) ((Pr3_11 x18 ∧ G.Adj x18 x18)) ((Pr3_11 x3 ∧ G.Adj x18 x3)) ((Pr3_11 x3 ∧ G.Adj x18 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x33 ∧ G.Adj x18 x33 ∧ x33 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x34 ∧ G.Adj x18 x34 ∧ x34 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x0 ∧ G.Adj x33 x0)) ((Pr3_11 x9 ∧ G.Adj x33 x9)) ((Pr3_11 x9 ∧ G.Adj x33 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x10 ∧ G.Adj x33 x10)) ((Pr3_11 x10 ∧ G.Adj x33 x10 ∧ x10 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x11 ∧ G.Adj x33 x11)) ((Pr3_11 x17 ∧ G.Adj x33 x17)) ((Pr3_11 x18 ∧ G.Adj x33 x18)) ((Pr3_11 x3 ∧ G.Adj x33 x3)) ((Pr3_11 x3 ∧ G.Adj x33 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x33 ∧ G.Adj x33 x33)) ((Pr3_11 x33 ∧ G.Adj x33 x33 ∧ x33 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x34 ∧ G.Adj x33 x34)) ((Pr3_11 x34 ∧ G.Adj x33 x34 ∧ x34 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x0 ∧ G.Adj x34 x0)) ((Pr3_11 x9 ∧ G.Adj x34 x9)) ((Pr3_11 x9 ∧ G.Adj x34 x9 ∧ x9 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x10 ∧ G.Adj x34 x10)) ((Pr3_11 x10 ∧ G.Adj x34 x10 ∧ x10 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x11 ∧ G.Adj x34 x11)) ((Pr3_11 x17 ∧ G.Adj x34 x17)) ((Pr3_11 x18 ∧ G.Adj x34 x18)) ((Pr3_11 x3 ∧ G.Adj x34 x3)) ((Pr3_11 x3 ∧ G.Adj x34 x3 ∧ x3 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x33 ∧ G.Adj x34 x33 ∧ x33 ∉ [x0,x9,x10,x11,x17,x18])) ((Pr3_11 x34 ∧ G.Adj x34 x34)) ((Pr3_11 x34 ∧ G.Adj x34 x34 ∧ x34 ∉ [x0,x9,x10,x11,x17,x18])) (Pr5_5 x1) (Pr5_5 x24) (Pr5_5 x25) ((Pr5_5 x1 ∧ G.Adj x1 x1)) ((Pr5_5 x25 ∧ G.Adj x1 x25)) ((Pr5_5 x1 ∧ G.Adj x24 x1)) ((Pr5_5 x24 ∧ G.Adj x24 x24)) ((Pr5_5 x25 ∧ G.Adj x24 x25)) ((Pr5_5 x1 ∧ G.Adj x25 x1)) ((Pr5_5 x24 ∧ G.Adj x25 x24)) ((Pr5_5 x25 ∧ G.Adj x25 x25)) (Pr9_10 x3) (Pr9_10 x10) (Pr9_10 x11) (Pr9_10 x9) (Pr9_10 x32) ((Pr9_10 x3 ∧ G.Adj x3 x3)) ((Pr9_10 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x3,x10,x11])) ((Pr9_10 x10 ∧ G.Adj x3 x10)) ((Pr9_10 x11 ∧ G.Adj x3 x11)) ((Pr9_10 x11 ∧ G.Adj x3 x11 ∧ x11 ∉ [x3,x10,x11])) ((Pr9_10 x9 ∧ G.Adj x3 x9)) ((Pr9_10 x9 ∧ G.Adj x3 x9 ∧ x9 ∉ [x3,x10,x11])) ((Pr9_10 x32 ∧ G.Adj x3 x32)) ((Pr9_10 x32 ∧ G.Adj x3 x32 ∧ x32 ∉ [x3,x10,x11])) ((Pr9_10 x10 ∧ G.Adj x11 x10)) ((Pr9_10 x11 ∧ G.Adj x11 x11)) ((Pr9_10 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x3,x10,x11])) ((Pr9_10 x9 ∧ G.Adj x11 x9)) ((Pr9_10 x9 ∧ G.Adj x11 x9 ∧ x9 ∉ [x3,x10,x11])) ((Pr9_10 x32 ∧ G.Adj x11 x32)) ((Pr9_10 x32 ∧ G.Adj x11 x32 ∧ x32 ∉ [x3,x10,x11])) ((Pr9_10 x3 ∧ G.Adj x32 x3)) ((Pr9_10 x3 ∧ G.Adj x32 x3 ∧ x3 ∉ [x3,x10,x11])) ((Pr9_10 x10 ∧ G.Adj x32 x10)) ((Pr9_10 x11 ∧ G.Adj x32 x11)) ((Pr9_10 x11 ∧ G.Adj x32 x11 ∧ x11 ∉ [x3,x10,x11])) ((Pr9_10 x9 ∧ G.Adj x32 x9)) ((Pr9_10 x9 ∧ G.Adj x32 x9 ∧ x9 ∉ [x3,x10,x11])) ((Pr9_10 x32 ∧ G.Adj x32 x32)) ((Pr9_10 x32 ∧ G.Adj x32 x32 ∧ x32 ∉ [x3,x10,x11])) (Pr10_11 x9) (Pr10_11 x3) (Pr10_11 x11) (Pr10_11 x32) (Pr10_11 x10) (Pr10_11 x33) (Pr10_11 x34) ((Pr10_11 x9 ∧ G.Adj x9 x9)) ((Pr10_11 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x9,x3,x11,x32])) ((Pr10_11 x11 ∧ G.Adj x9 x11)) ((Pr10_11 x32 ∧ G.Adj x9 x32)) ((Pr10_11 x10 ∧ G.Adj x9 x10)) ((Pr10_11 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x9,x3,x11,x32])) ((Pr10_11 x33 ∧ G.Adj x9 x33)) ((Pr10_11 x33 ∧ G.Adj x9 x33 ∧ x33 ∉ [x9,x3,x11,x32])) ((Pr10_11 x34 ∧ G.Adj x9 x34)) ((Pr10_11 x34 ∧ G.Adj x9 x34 ∧ x34 ∉ [x9,x3,x11,x32])) ((Pr10_11 x9 ∧ G.Adj x3 x9)) ((Pr10_11 x9 ∧ G.Adj x3 x9 ∧ x9 ∉ [x9,x3,x11,x32])) ((Pr10_11 x3 ∧ G.Adj x3 x3)) ((Pr10_11 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x9,x3,x11,x32])) ((Pr10_11 x11 ∧ G.Adj x3 x11)) ((Pr10_11 x10 ∧ G.Adj x3 x10)) ((Pr10_11 x10 ∧ G.Adj x3 x10 ∧ x10 ∉ [x9,x3,x11,x32])) ((Pr10_11 x33 ∧ G.Adj x3 x33)) ((Pr10_11 x33 ∧ G.Adj x3 x33 ∧ x33 ∉ [x9,x3,x11,x32])) ((Pr10_11 x34 ∧ G.Adj x3 x34)) ((Pr10_11 x34 ∧ G.Adj x3 x34 ∧ x34 ∉ [x9,x3,x11,x32])) ((Pr10_11 x3 ∧ G.Adj x32 x3)) ((Pr10_11 x3 ∧ G.Adj x32 x3 ∧ x3 ∉ [x9,x3,x11,x32])) ((Pr10_11 x11 ∧ G.Adj x32 x11)) ((Pr10_11 x32 ∧ G.Adj x32 x32)) ((Pr10_11 x10 ∧ G.Adj x32 x10)) ((Pr10_11 x10 ∧ G.Adj x32 x10 ∧ x10 ∉ [x9,x3,x11,x32])) ((Pr10_11 x33 ∧ G.Adj x32 x33)) ((Pr10_11 x33 ∧ G.Adj x32 x33 ∧ x33 ∉ [x9,x3,x11,x32])) ((Pr10_11 x34 ∧ G.Adj x32 x34)) ((Pr10_11 x34 ∧ G.Adj x32 x34 ∧ x34 ∉ [x9,x3,x11,x32])) ((Pr10_11 x9 ∧ G.Adj x33 x9)) ((Pr10_11 x9 ∧ G.Adj x33 x9 ∧ x9 ∉ [x9,x3,x11,x32])) ((Pr10_11 x3 ∧ G.Adj x33 x3)) ((Pr10_11 x3 ∧ G.Adj x33 x3 ∧ x3 ∉ [x9,x3,x11,x32])) ((Pr10_11 x11 ∧ G.Adj x33 x11)) ((Pr10_11 x32 ∧ G.Adj x33 x32)) ((Pr10_11 x10 ∧ G.Adj x33 x10)) ((Pr10_11 x10 ∧ G.Adj x33 x10 ∧ x10 ∉ [x9,x3,x11,x32])) ((Pr10_11 x33 ∧ G.Adj x33 x33)) ((Pr10_11 x33 ∧ G.Adj x33 x33 ∧ x33 ∉ [x9,x3,x11,x32])) ((Pr10_11 x34 ∧ G.Adj x33 x34)) ((Pr10_11 x34 ∧ G.Adj x33 x34 ∧ x34 ∉ [x9,x3,x11,x32])) ((Pr10_11 x9 ∧ G.Adj x34 x9)) ((Pr10_11 x9 ∧ G.Adj x34 x9 ∧ x9 ∉ [x9,x3,x11,x32])) ((Pr10_11 x3 ∧ G.Adj x34 x3)) ((Pr10_11 x3 ∧ G.Adj x34 x3 ∧ x3 ∉ [x9,x3,x11,x32])) ((Pr10_11 x11 ∧ G.Adj x34 x11)) ((Pr10_11 x10 ∧ G.Adj x34 x10)) ((Pr10_11 x10 ∧ G.Adj x34 x10 ∧ x10 ∉ [x9,x3,x11,x32])) ((Pr10_11 x33 ∧ G.Adj x34 x33)) ((Pr10_11 x33 ∧ G.Adj x34 x33 ∧ x33 ∉ [x9,x3,x11,x32])) ((Pr10_11 x34 ∧ G.Adj x34 x34)) ((Pr10_11 x34 ∧ G.Adj x34 x34 ∧ x34 ∉ [x9,x3,x11,x32])) ((x1 ∉ [x0,x3,x9,x10,x11] ∧ x1 ≠ x2 ∧ x1 ≠ x4)) ((x2 ∉ [x0,x3,x9,x10,x11] ∧ x2 ≠ x2 ∧ x2 ≠ x4)) ((x3 ∉ [x0,x3,x9,x10,x11] ∧ x3 ≠ x2 ∧ x3 ≠ x4)) ((x4 ∉ [x0,x3,x9,x10,x11] ∧ x4 ≠ x2 ∧ x4 ≠ x4)) ((x0 ∉ [x0,x3,x9,x10,x11] ∧ x0 ≠ x2 ∧ x0 ≠ x4)) ((x9 ∉ [x0,x3,x9,x10,x11] ∧ x9 ≠ x2 ∧ x9 ≠ x4)) ((x10 ∉ [x0,x3,x9,x10,x11] ∧ x10 ≠ x2 ∧ x10 ≠ x4)) ((x11 ∉ [x0,x3,x9,x10,x11] ∧ x11 ≠ x2 ∧ x11 ≠ x4)) ((x17 ∉ [x0,x3,x9,x10,x11] ∧ x17 ≠ x2 ∧ x17 ≠ x4)) ((x18 ∉ [x0,x3,x9,x10,x11] ∧ x18 ≠ x2 ∧ x18 ≠ x4)) ((x32 ∉ [x0,x3,x9,x10,x11] ∧ x32 ≠ x2 ∧ x32 ≠ x4)) ((x33 ∉ [x0,x3,x9,x10,x11] ∧ x33 ≠ x2 ∧ x33 ≠ x4)) ((x34 ∉ [x0,x3,x9,x10,x11] ∧ x34 ≠ x2 ∧ x34 ≠ x4)) ((x1 ∉ [x0,x3,x5,x9,x10,x11] ∧ x1 ≠ x2 ∧ x1 ≠ x4)) ((x2 ∉ [x0,x3,x5,x9,x10,x11] ∧ x2 ≠ x2 ∧ x2 ≠ x4)) ((x3 ∉ [x0,x3,x5,x9,x10,x11] ∧ x3 ≠ x2 ∧ x3 ≠ x4)) ((x4 ∉ [x0,x3,x5,x9,x10,x11] ∧ x4 ≠ x2 ∧ x4 ≠ x4)) ((x0 ∉ [x0,x3,x5,x9,x10,x11] ∧ x0 ≠ x2 ∧ x0 ≠ x4)) ((x9 ∉ [x0,x3,x5,x9,x10,x11] ∧ x9 ≠ x2 ∧ x9 ≠ x4)) ((x10 ∉ [x0,x3,x5,x9,x10,x11] ∧ x10 ≠ x2 ∧ x10 ≠ x4)) ((x11 ∉ [x0,x3,x5,x9,x10,x11] ∧ x11 ≠ x2 ∧ x11 ≠ x4)) ((x17 ∉ [x0,x3,x5,x9,x10,x11] ∧ x17 ≠ x2 ∧ x17 ≠ x4)) ((x18 ∉ [x0,x3,x5,x9,x10,x11] ∧ x18 ≠ x2 ∧ x18 ≠ x4)) ((x24 ∉ [x0,x3,x5,x9,x10,x11] ∧ x24 ≠ x2 ∧ x24 ≠ x4)) ((x25 ∉ [x0,x3,x5,x9,x10,x11] ∧ x25 ≠ x2 ∧ x25 ≠ x4)) ((x32 ∉ [x0,x3,x5,x9,x10,x11] ∧ x32 ≠ x2 ∧ x32 ≠ x4)) ((x33 ∉ [x0,x3,x5,x9,x10,x11] ∧ x33 ≠ x2 ∧ x33 ≠ x4)) ((x34 ∉ [x0,x3,x5,x9,x10,x11] ∧ x34 ≠ x2 ∧ x34 ≠ x4))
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
(combine
(fun z => n0_4 z)
(fun z => n0_5 z))))
(combine
(combine
(fun z => n0_9 z)
(combine
(fun z => n0_10 z)
(fun z => n0_11 z)))
(combine
(fun z => z (r0.edge 0 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r0.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r0.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x34).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => n1_5 z)
(combine
(fun z => n1_6 z)
(fun z => n1_7 z))))
(combine
(combine
(fun z => n1_8 z)
(combine
(fun z => n1_9 z)
(fun z => n1_10 z)))
(combine
(fun z => z (r1.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r1.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r1.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r1.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r1.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => n2_5 z)
(fun z => n2_9 z))))
(combine
(combine
(fun z => n2_10 z)
(combine
(fun z => n2_11 z)
(fun z => noMem ((r2.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r2.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n3_5 z)
(fun z => n3_6 z))
(combine
(fun z => n3_7 z)
(combine
(fun z => n3_8 z)
(fun z => n3_9 z))))
(combine
(combine
(fun z => n3_10 z)
(combine
(fun z => n3_11 z)
(fun z => r3.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r3.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r3.edge 1 (of_decide_eq_true rfl)))
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r3.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r3.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r3.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r3.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r3.edge 4 (of_decide_eq_true rfl)))
(fun z => r3.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r3.edge 5 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r3.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r3.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r3.adj x34).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => n4_5 z))))
(combine
(combine
(fun z => n4_6 z)
(combine
(fun z => n4_7 z)
(fun z => n4_8 z)))
(combine
(fun z => n4_9 z)
(combine
(fun z => n4_10 z)
(fun z => n4_11 z)))))
(combine
(combine
(combine
(fun z => z (r4.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r4.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r4.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => n5_10 z)
(combine
(fun z => n5_11 z)
(fun z => z (r5.edge 1 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r5.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r5.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(fun z => n6_11 z)
(combine
(fun z => n7_11 z)
(fun z => n8_11 z))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z (r9.edge 1 (of_decide_eq_true rfl)))
(fun z => noMem ((r9.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r9.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r9.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r9.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r9.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r9.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r9.adj x34).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(fun z => r10.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r10.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r10.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r10.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r10.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x5).mp (z.1).symm) (allC (z.2.1) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r10.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r10.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r10.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem ((r10.adj x34).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => r11.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r11.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r11.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r11.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r11.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r11.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r11.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => r11.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r11.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r11.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r11.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r11.adj x4).mp (z.1).symm) (allC (z.2.1) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x5).mp (z.1).symm) (allC (z.2.1) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r11.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r11.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => noMem (o1 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o1 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(fun z => noMem (o1 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o1 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o2 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o3 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(fun z => noMem (o3 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o4 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o4 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o4 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o4 2 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o4 2 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o4 3 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o4 3 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))
(combine
(combine
(fun z => noMem (o5 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o5 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o5 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(fun z => noMem (o11 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o11 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o11 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))
(combine
(combine
(combine
(fun z => noMem (o11 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => gr0_0.blockOne x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr0_0.blockOne x2 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr0_0.blockOne x4 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x4 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(fun z => deny gr3_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => gr3_10.block x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_10.block x0 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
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
(fun z => gr3_10.block x9 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr3_10.outside x10 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(fun z => gr3_10.block x11 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr3_10.block x17 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr3_10.block x17 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(fun z => gr3_10.block x18 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr3_10.block x18 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_10.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_10.block x32 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_10.block x32 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => deny gr3_11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr3_11.block x0 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr3_11.block x0 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_11.block x0 z.1 x33 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr3_11.block x9 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => gr3_11.block x10 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_11.block x10 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => gr3_11.outside x11 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(fun z => gr3_11.block x17 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_11.block x17 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_11.block x17 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))
(combine
(combine
(combine
(fun z => gr3_11.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_11.block x18 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_11.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr3_11.block x33 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => gr3_11.block x33 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_11.block x33 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_11.block x33 z.1 x34 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_11.block x34 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_11.block x34 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => gr3_11.block x34 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr5_5.blockOne x1 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr5_5.blockOne x24 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))
(combine
(fun z => gr5_5.blockOne x24 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x25 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr5_5.blockOne x25 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr9_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr9_10.block x3 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr9_10.block x3 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(fun z => gr9_10.outside x10 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr9_10.block x11 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => gr9_10.outside x9 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr9_10.block x32 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr9_10.block x32 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => deny gr10_11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr10_11.block x9 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(fun z => gr10_11.block x3 z.1 x32 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr10_11.outside x11 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr10_11.block x32 z.1 x9 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr10_11.outside x10 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr10_11.block x33 z.1 x32 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr10_11.block x33 z.1 x34 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr10_11.block x34 z.1 x32 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => deny ((r0.add (r3.add (r9.add (r10.add r11.span)))).exit c (by simp) (by change 5 + 2 < n; omega) x2 x4) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.2.1 z.2)))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.2.1 (z.2).symm))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => deny ((r0.add (r3.add (r5.add (r9.add (r10.add r11.span))))).exit c (by simp) (by change 6 + 2 < n; omega) x2 x4) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(fun z => z.1.2.1 (z.2).symm))))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (z.2).symm)))))))))))
end NineQuarters
