import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSpent8AAACC (include_str "CaseSpent8AAACC.cnf") (include_str "CaseSpent8AAACC.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSpent8AAACC (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Fin n)
    (d0 : G.degree x0 = 8)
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
    (a0_6 : G.Adj x0 x6)
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (n0_10 : x0 ≠ x10)
    (n0_11 : x0 ≠ x11)
    (n0_12 : x0 ≠ x12)
    (n0_13 : x0 ≠ x13)
    (n0_14 : x0 ≠ x14)
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (n1_12 : x1 ≠ x12)
    (n1_13 : x1 ≠ x13)
    (n1_14 : x1 ≠ x14)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_9 : x2 ≠ x9)
    (n2_11 : x2 ≠ x11)
    (n2_13 : x2 ≠ x13)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_9 : x3 ≠ x9)
    (n3_11 : x3 ≠ x11)
    (n3_13 : x3 ≠ x13)
    (d4 : G.degree x4 = 3)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_9 : x4 ≠ x9)
    (n4_11 : x4 ≠ x11)
    (n4_13 : x4 ≠ x13)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (a5_7 : G.Adj x5 x7)
    (n5_8 : x5 ≠ x8)
    (n5_9 : x5 ≠ x9)
    (a5_9 : G.Adj x5 x9)
    (n5_10 : x5 ≠ x10)
    (n5_11 : x5 ≠ x11)
    (n5_13 : x5 ≠ x13)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (n6_9 : x6 ≠ x9)
    (n6_11 : x6 ≠ x11)
    (a6_11 : G.Adj x6 x11)
    (n6_12 : x6 ≠ x12)
    (n6_13 : x6 ≠ x13)
    (a6_13 : G.Adj x6 x13)
    (n6_14 : x6 ≠ x14)
    (d7 : G.degree x7 = 5)
    (n7_8 : x7 ≠ x8)
    (a7_8 : G.Adj x7 x8)
    (n7_9 : x7 ≠ x9)
    (n7_10 : x7 ≠ x10)
    (n7_12 : x7 ≠ x12)
    (n7_14 : x7 ≠ x14)
    (d8 : G.degree x8 = 3)
    (n8_9 : x8 ≠ x9)
    (n8_11 : x8 ≠ x11)
    (n8_13 : x8 ≠ x13)
    (d9 : G.degree x9 = 5)
    (n9_10 : x9 ≠ x10)
    (a9_10 : G.Adj x9 x10)
    (n9_12 : x9 ≠ x12)
    (n9_14 : x9 ≠ x14)
    (d10 : G.degree x10 = 3)
    (n10_11 : x10 ≠ x11)
    (n10_13 : x10 ≠ x13)
    (d11 : G.degree x11 = 5)
    (n11_12 : x11 ≠ x12)
    (a11_12 : G.Adj x11 x12)
    (n11_13 : x11 ≠ x13)
    (n11_14 : x11 ≠ x14)
    (d12 : G.degree x12 = 3)
    (n12_13 : x12 ≠ x13)
    (d13 : G.degree x13 = 5)
    (n13_14 : x13 ≠ x14)
    (a13_14 : G.Adj x13 x14)
    (d14 : G.degree x14 = 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6] [] 2 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6])
  obtain ⟨x15,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x16,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x15,x16] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0] [x2,x3,x4,x5,x6] 3 d1 (by simp []) (by simp [n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_1.symm])
  obtain ⟨x17,l1t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x18,l1t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x19,l1t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x1 [x0,x17,x18,x19] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4,x5,x6] 2 d2 (by simp []) (by simp [n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_2.symm])
  obtain ⟨x20,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x21,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x20,x21] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0] [x1,x2,x4,x5,x6] 2 d3 (by simp []) (by simp [n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a0_3.symm])
  obtain ⟨x22,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x23,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x22,x23] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 2 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x24,l4t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x25,l4t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x4 [x0,x24,x25] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x7,x9] [x1,x2,x3,x4,x6] 0 d5 (by simp [n0_7,n0_9,n0_7.symm,n7_9,n0_9.symm,n7_9.symm]) (by simp [n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a0_5.symm,a5_7,a5_9])
  obtain rfl := len0 len0x
  change Row G x5 [x0,x7,x9] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0,x11,x13] [x1,x2,x3,x4,x5] 0 d6 (by simp [n0_11,n0_13,n0_11.symm,n11_13,n0_13.symm,n11_13.symm]) (by simp [n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a0_6.symm,a6_11,a6_13])
  obtain rfl := len0 len0x
  change Row G x6 [x0,x11,x13] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x5,x8] [x0,x1,x2,x3,x4,x6] 3 d7 (by simp [n5_8,n5_8.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_6,n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a5_7.symm,a7_8])
  obtain ⟨x26,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x27,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x28,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x5,x8,x26,x27,x28] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x7] [x0,x1,x2,x3,x4,x5,x6] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a7_8.symm])
  obtain ⟨x29,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x30,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x7,x29,x30] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x5,x10] [x0,x1,x2,x3,x4,x6] 3 d9 (by simp [n5_10,n5_10.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_6,n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a5_9.symm,a9_10])
  obtain ⟨x31,l9t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x32,l9t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x33,l9t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x9 [x5,x10,x31,x32,x33] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x9] [x0,x1,x2,x3,x4,x5,x6] 2 d10 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a9_10.symm])
  obtain ⟨x34,l10t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x35,l10t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x10 [x9,x34,x35] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x6,x12] [x0,x1,x2,x3,x4,x5] 3 d11 (by simp [n6_12,n6_12.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_11.symm,a11_12])
  obtain ⟨x36,l11t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x37,l11t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x38,l11t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x11 [x6,x12,x36,x37,x38] at r11
  obtain ⟨l12,len0x,r12,o12⟩ := sortedRow x12 [x11] [x0,x1,x2,x3,x4,x5,x6] 2 d12 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a11_12.symm])
  obtain ⟨x39,l12t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x40,l12t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x12 [x11,x39,x40] at r12
  obtain ⟨l13,len0x,r13,o13⟩ := sortedRow x13 [x6,x14] [x0,x1,x2,x3,x4,x5] 3 d13 (by simp [n6_14,n6_14.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_13.symm,a13_14])
  obtain ⟨x41,l13t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x42,l13t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x43,l13t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x13 [x6,x14,x41,x42,x43] at r13
  obtain ⟨l14,len0x,r14,o14⟩ := sortedRow x14 [x13] [x0,x1,x2,x3,x4,x5,x6] 2 d14 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a13_14.symm])
  obtain ⟨x44,l14t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x45,l14t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x14 [x13,x44,x45] at r14
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr5_7,gr5_7⟩ := r5.ringPair r7 hn c h (by omega)
  obtain ⟨Pr5_9,gr5_9⟩ := r5.ringPair r9 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_11,gr6_11⟩ := r6.ringPair r11 hn c h (by omega)
  obtain ⟨Pr6_13,gr6_13⟩ := r6.ringPair r13 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  obtain ⟨Pr11_12,gr11_12⟩ := r11.ringPair r12 hn c h (by omega)
  obtain ⟨Pr12_12,gr12_12⟩ := r12.ring hn h (by omega)
  obtain ⟨Pr13_13,gr13_13⟩ := r13.ring hn h (by omega)
  obtain ⟨Pr13_14,gr13_14⟩ := r13.ringPair r14 hn c h (by omega)
  obtain ⟨Pr14_14,gr14_14⟩ := r14.ring hn h (by omega)
  obtain ⟨Pr0_8,gr0_8⟩ := r0.ringPair r8 hn c h (by omega)
  obtain ⟨Pr0_10,gr0_10⟩ := r0.ringPair r10 hn c h (by omega)
  obtain ⟨Pr0_12,gr0_12⟩ := r0.ringPair r12 hn c h (by omega)
  obtain ⟨Pr0_14,gr0_14⟩ := r0.ringPair r14 hn c h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr1_9,gr1_9⟩ := r1.ringPair r9 hn c h (by omega)
  obtain ⟨Pr1_11,gr1_11⟩ := r1.ringPair r11 hn c h (by omega)
  obtain ⟨Pr1_13,gr1_13⟩ := r1.ringPair r13 hn c h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_4,gr3_4⟩ := r3.ringPair r4 hn c h (by omega)
  obtain ⟨Pr5_11,gr5_11⟩ := r5.ringPair r11 hn c h (by omega)
  obtain ⟨Pr5_13,gr5_13⟩ := r5.ringPair r13 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  obtain ⟨Pr7_9,gr7_9⟩ := r7.ringPair r9 hn c h (by omega)
  obtain ⟨Pr7_10,gr7_10⟩ := r7.ringPair r10 hn c h (by omega)
  obtain ⟨Pr7_12,gr7_12⟩ := r7.ringPair r12 hn c h (by omega)
  obtain ⟨Pr7_13,gr7_13⟩ := r7.ringPair r13 hn c h (by omega)
  obtain ⟨Pr7_14,gr7_14⟩ := r7.ringPair r14 hn c h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  obtain ⟨Pr8_11,gr8_11⟩ := r8.ringPair r11 hn c h (by omega)
  obtain ⟨Pr8_13,gr8_13⟩ := r8.ringPair r13 hn c h (by omega)
  obtain ⟨Pr9_11,gr9_11⟩ := r9.ringPair r11 hn c h (by omega)
  obtain ⟨Pr9_12,gr9_12⟩ := r9.ringPair r12 hn c h (by omega)
  obtain ⟨Pr9_14,gr9_14⟩ := r9.ringPair r14 hn c h (by omega)
  obtain ⟨Pr10_11,gr10_11⟩ := r10.ringPair r11 hn c h (by omega)
  obtain ⟨Pr10_13,gr10_13⟩ := r10.ringPair r13 hn c h (by omega)
  obtain ⟨Pr11_13,gr11_13⟩ := r11.ringPair r13 hn c h (by omega)
  obtain ⟨Pr11_14,gr11_14⟩ := r11.ringPair r14 hn c h (by omega)
  obtain ⟨Pr12_13,gr12_13⟩ := r12.ringPair r13 hn c h (by omega)
  have bad := unsatSpent8AAACC (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (x0 = x9) (x0 = x10) (x1 = x6) (x2 = x6) (x3 = x4) (x3 = x6) (G.Adj x0 x4) (x4 = x5) (x4 = x6) (x4 = x16) (x5 = x6) (G.Adj x0 x6) (x6 = x16) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (x6 = x7) (x7 = x15) (x7 = x16) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (x6 = x9) (x9 = x15) (x9 = x16) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x6 = x11) (x11 = x15) (x11 = x16) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (x6 = x13) (x13 = x15) (x13 = x16) (G.Adj x0 x25) (x1 = x25) (x2 = x25) (x3 = x25) (x4 = x25) (x5 = x25) (x6 = x25) (x15 = x25) (x16 = x25) (G.Adj x0 x28) (x1 = x28) (x2 = x28) (x3 = x28) (x4 = x28) (x5 = x28) (x6 = x28) (x15 = x28) (x16 = x28) (G.Adj x0 x32) (x1 = x32) (x2 = x32) (x3 = x32) (x4 = x32) (x5 = x32) (x6 = x32) (x15 = x32) (x16 = x32) (G.Adj x0 x33) (x1 = x33) (x2 = x33) (x3 = x33) (x4 = x33) (x5 = x33) (x6 = x33) (x15 = x33) (x16 = x33) (G.Adj x0 x35) (x1 = x35) (x2 = x35) (x3 = x35) (x4 = x35) (x5 = x35) (x6 = x35) (x15 = x35) (x16 = x35) (G.Adj x2 x20) (G.Adj x2 x3) (x3 = x20) (x3 = x21) (G.Adj x2 x4) (x4 = x20) (x4 = x21) (G.Adj x2 x25) (x0 = x25) (x20 = x25) (x21 = x25) (x0 = x24) (G.Adj x4 x24) (G.Adj x4 x25) (G.Adj x4 x9) (x9 = x24) (x9 = x25) (x5 = x8) (x5 = x10) (x7 = x9) (G.Adj x4 x5) (G.Adj x5 x5) (G.Adj x5 x8) (x7 = x8) (x8 = x9) (G.Adj x5 x10) (x7 = x10) (x9 = x10) (G.Adj x5 x27) (x0 = x27) (x7 = x27) (x9 = x27) (G.Adj x5 x33) (x0 = x33) (x7 = x33) (x9 = x33) (G.Adj x6 x11) (x11 = x13) (G.Adj x6 x13) (G.Adj x2 x6) (G.Adj x3 x6) (G.Adj x4 x6) (G.Adj x6 x8) (x8 = x11) (x8 = x13) (G.Adj x6 x10) (x10 = x11) (x10 = x13) (G.Adj x6 x33) (x11 = x33) (x13 = x33) (x5 = x27) (G.Adj x7 x26) (x26 = x27) (G.Adj x7 x27) (x27 = x28) (G.Adj x7 x28) (x0 = x26) (x0 = x28) (G.Adj x4 x7) (x4 = x8) (x4 = x26) (x4 = x27) (G.Adj x6 x7) (x6 = x8) (x6 = x26) (x6 = x27) (G.Adj x7 x9) (x9 = x26) (x9 = x28) (G.Adj x7 x10) (x8 = x10) (x10 = x26) (x10 = x27) (x10 = x28) (G.Adj x7 x24) (x5 = x24) (x8 = x24) (x24 = x26) (x24 = x27) (x24 = x28) (G.Adj x7 x29) (x5 = x29) (x8 = x29) (x26 = x29) (x27 = x29) (x28 = x29) (G.Adj x7 x30) (x5 = x30) (x8 = x30) (x26 = x30) (x27 = x30) (x28 = x30) (G.Adj x7 x32) (x8 = x32) (x26 = x32) (x27 = x32) (x28 = x32) (G.Adj x7 x33) (x8 = x33) (x26 = x33) (x27 = x33) (x28 = x33) (G.Adj x7 x35) (x8 = x35) (x26 = x35) (x27 = x35) (x28 = x35) (x7 = x30) (G.Adj x8 x29) (G.Adj x8 x30) (G.Adj x0 x8) (x0 = x29) (x0 = x30) (G.Adj x8 x26) (x7 = x26) (G.Adj x8 x27) (G.Adj x8 x32) (x7 = x32) (x29 = x32) (x30 = x32) (G.Adj x8 x33) (x29 = x33) (x30 = x33) (x10 = x32) (G.Adj x9 x32) (x32 = x33) (G.Adj x9 x33) (x0 = x31) (x0 = x32) (x4 = x10) (x4 = x31) (G.Adj x6 x9) (x6 = x10) (x6 = x31) (x7 = x31) (G.Adj x8 x9) (x8 = x31) (G.Adj x9 x24) (x10 = x24) (x24 = x31) (x24 = x32) (x24 = x33) (G.Adj x9 x25) (x10 = x25) (x25 = x31) (x25 = x32) (x25 = x33) (G.Adj x9 x27) (x27 = x31) (G.Adj x9 x30) (x10 = x30) (x30 = x31) (G.Adj x9 x34) (x5 = x34) (x10 = x34) (x31 = x34) (x32 = x34) (x33 = x34) (G.Adj x9 x35) (x10 = x35) (x31 = x35) (x32 = x35) (x33 = x35) (x9 = x35) (G.Adj x10 x34) (x34 = x35) (G.Adj x10 x35) (G.Adj x0 x10) (x0 = x34) (x0 = x35) (x7 = x34) (x7 = x35) (G.Adj x8 x10) (x8 = x34) (G.Adj x10 x27) (x27 = x34) (G.Adj x10 x33) (G.Adj x1 x2) (G.Adj x1 x4) (G.Adj x1 x10) (x0 = x0) (G.Adj x0 x0) (G.Adj x0 x26) (x1 = x27) (G.Adj x2 x10) (x1 = x20) (x2 = x27) (G.Adj x3 x10) (G.Adj x3 x24) (x2 = x24) (x3 = x27) (G.Adj x4 x10) (x4 = x24) (x1 = x24) (x6 = x24) (x7 = x24) (x7 = x25) (G.Adj x4 x28) (G.Adj x4 x30) (x5 = x5) (x6 = x30) (x7 = x11) (x9 = x11) (x7 = x13) (x9 = x13) (G.Adj x6 x27) (x6 = x34) (G.Adj x6 x35) (x7 = x7) (G.Adj x7 x7) (x7 = x28) (x8 = x8) (G.Adj x8 x8) (x10 = x29) (x9 = x30) (x9 = x9) (G.Adj x9 x16) (G.Adj x9 x9) (x9 = x32) (x9 = x29) (x10 = x10) (G.Adj x10 x10) (G.Adj x10 x31) (x11 = x11) (G.Adj x11 x32) (G.Adj x11 x11) (x13 = x13) (G.Adj x13 x32) (G.Adj x13 x13) (G.Adj x15 x16) (G.Adj x16 x32) (x20 = x20) (x24 = x24) (G.Adj x24 x27) (G.Adj x24 x32) (G.Adj x24 x24) (G.Adj x24 x25) (x25 = x25) (G.Adj x25 x27) (G.Adj x25 x32) (G.Adj x25 x25) (x26 = x26) (x26 = x31) (G.Adj x26 x26) (G.Adj x26 x31) (x27 = x27) (G.Adj x27 x28) (G.Adj x27 x27) (G.Adj x28 x31) (x29 = x29) (G.Adj x29 x32) (G.Adj x29 x29) (x30 = x30) (G.Adj x30 x32) (G.Adj x29 x30) (G.Adj x30 x30) (x31 = x31) (G.Adj x31 x31) (G.Adj x32 x33) (x33 = x33) (G.Adj x26 x33) (G.Adj x31 x33) (G.Adj x33 x33) (x34 = x34) (G.Adj x34 x34) (x35 = x35) (G.Adj x34 x35) (G.Adj x35 x35) (Pr4_4 x0) (Pr4_4 x24) (Pr4_4 x25) ((Pr4_4 x0 ∧ G.Adj x0 x0)) ((Pr4_4 x24 ∧ G.Adj x0 x24)) ((Pr4_4 x25 ∧ G.Adj x0 x25)) ((Pr4_4 x0 ∧ G.Adj x24 x0)) ((Pr4_4 x24 ∧ G.Adj x24 x24)) ((Pr4_4 x25 ∧ G.Adj x24 x25)) ((Pr4_4 x0 ∧ G.Adj x25 x0)) ((Pr4_4 x24 ∧ G.Adj x25 x24)) ((Pr4_4 x25 ∧ G.Adj x25 x25)) (Pr5_5 x0) (Pr5_5 x7) (Pr5_5 x9) ((Pr5_5 x0 ∧ G.Adj x0 x0)) ((Pr5_5 x7 ∧ G.Adj x0 x7)) ((Pr5_5 x9 ∧ G.Adj x0 x9)) ((Pr5_5 x0 ∧ G.Adj x7 x0)) ((Pr5_5 x7 ∧ G.Adj x7 x7)) ((Pr5_5 x9 ∧ G.Adj x7 x9)) ((Pr5_5 x0 ∧ G.Adj x9 x0)) ((Pr5_5 x7 ∧ G.Adj x9 x7)) ((Pr5_5 x9 ∧ G.Adj x9 x9)) (Pr6_6 x0) (Pr6_6 x11) (Pr6_6 x13) ((Pr6_6 x0 ∧ G.Adj x0 x0)) ((Pr6_6 x11 ∧ G.Adj x0 x11)) ((Pr6_6 x13 ∧ G.Adj x0 x13)) ((Pr6_6 x0 ∧ G.Adj x11 x0)) ((Pr6_6 x11 ∧ G.Adj x11 x11)) ((Pr6_6 x0 ∧ G.Adj x13 x0)) ((Pr6_6 x13 ∧ G.Adj x13 x13)) (Pr8_8 x7) (Pr8_8 x29) (Pr8_8 x30) ((Pr8_8 x7 ∧ G.Adj x7 x7)) ((Pr8_8 x29 ∧ G.Adj x7 x29)) ((Pr8_8 x30 ∧ G.Adj x7 x30)) ((Pr8_8 x7 ∧ G.Adj x29 x7)) ((Pr8_8 x29 ∧ G.Adj x29 x29)) ((Pr8_8 x30 ∧ G.Adj x29 x30)) ((Pr8_8 x7 ∧ G.Adj x30 x7)) ((Pr8_8 x29 ∧ G.Adj x30 x29)) ((Pr8_8 x30 ∧ G.Adj x30 x30)) (Pr10_10 x9) (Pr10_10 x34) (Pr10_10 x35) ((Pr10_10 x9 ∧ G.Adj x9 x9)) ((Pr10_10 x34 ∧ G.Adj x9 x34)) ((Pr10_10 x35 ∧ G.Adj x9 x35)) ((Pr10_10 x9 ∧ G.Adj x34 x9)) ((Pr10_10 x34 ∧ G.Adj x34 x34)) ((Pr10_10 x35 ∧ G.Adj x34 x35)) ((Pr10_10 x9 ∧ G.Adj x35 x9)) ((Pr10_10 x34 ∧ G.Adj x35 x34)) ((Pr10_10 x35 ∧ G.Adj x35 x35)) (Pr7_9 x5) (Pr7_9 x8) (Pr7_9 x26) (Pr7_9 x27) (Pr7_9 x28) (Pr7_9 x10) (Pr7_9 x31) (Pr7_9 x32) (Pr7_9 x33) ((Pr7_9 x5 ∧ G.Adj x5 x5)) ((Pr7_9 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x8 ∧ G.Adj x5 x8)) ((Pr7_9 x27 ∧ G.Adj x5 x27)) ((Pr7_9 x28 ∧ G.Adj x5 x28)) ((Pr7_9 x10 ∧ G.Adj x5 x10)) ((Pr7_9 x10 ∧ G.Adj x5 x10 ∧ x10 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x31 ∧ G.Adj x5 x31 ∧ x31 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x32 ∧ G.Adj x5 x32)) ((Pr7_9 x32 ∧ G.Adj x5 x32 ∧ x32 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x33 ∧ G.Adj x5 x33)) ((Pr7_9 x33 ∧ G.Adj x5 x33 ∧ x33 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x5 ∧ G.Adj x8 x5)) ((Pr7_9 x5 ∧ G.Adj x8 x5 ∧ x5 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x8 ∧ G.Adj x8 x8)) ((Pr7_9 x26 ∧ G.Adj x8 x26)) ((Pr7_9 x27 ∧ G.Adj x8 x27)) ((Pr7_9 x28 ∧ G.Adj x8 x28)) ((Pr7_9 x10 ∧ G.Adj x8 x10)) ((Pr7_9 x10 ∧ G.Adj x8 x10 ∧ x10 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x31 ∧ G.Adj x8 x31 ∧ x31 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x32 ∧ G.Adj x8 x32)) ((Pr7_9 x32 ∧ G.Adj x8 x32 ∧ x32 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x33 ∧ G.Adj x8 x33)) ((Pr7_9 x33 ∧ G.Adj x8 x33 ∧ x33 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x5 ∧ G.Adj x26 x5)) ((Pr7_9 x5 ∧ G.Adj x26 x5 ∧ x5 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x8 ∧ G.Adj x26 x8)) ((Pr7_9 x26 ∧ G.Adj x26 x26)) ((Pr7_9 x28 ∧ G.Adj x26 x28)) ((Pr7_9 x10 ∧ G.Adj x26 x10)) ((Pr7_9 x10 ∧ G.Adj x26 x10 ∧ x10 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x31 ∧ G.Adj x26 x31 ∧ x31 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x32 ∧ G.Adj x26 x32)) ((Pr7_9 x32 ∧ G.Adj x26 x32 ∧ x32 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x33 ∧ G.Adj x26 x33)) ((Pr7_9 x33 ∧ G.Adj x26 x33 ∧ x33 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x5 ∧ G.Adj x27 x5)) ((Pr7_9 x5 ∧ G.Adj x27 x5 ∧ x5 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x8 ∧ G.Adj x27 x8)) ((Pr7_9 x27 ∧ G.Adj x27 x27)) ((Pr7_9 x28 ∧ G.Adj x27 x28)) ((Pr7_9 x10 ∧ G.Adj x27 x10)) ((Pr7_9 x10 ∧ G.Adj x27 x10 ∧ x10 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x31 ∧ G.Adj x27 x31 ∧ x31 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x32 ∧ G.Adj x27 x32)) ((Pr7_9 x32 ∧ G.Adj x27 x32 ∧ x32 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x33 ∧ G.Adj x27 x33)) ((Pr7_9 x33 ∧ G.Adj x27 x33 ∧ x33 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x5 ∧ G.Adj x10 x5)) ((Pr7_9 x5 ∧ G.Adj x10 x5 ∧ x5 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x8 ∧ G.Adj x10 x8)) ((Pr7_9 x27 ∧ G.Adj x10 x27)) ((Pr7_9 x28 ∧ G.Adj x10 x28)) ((Pr7_9 x10 ∧ G.Adj x10 x10)) ((Pr7_9 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x31 ∧ G.Adj x10 x31 ∧ x31 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x32 ∧ G.Adj x10 x32)) ((Pr7_9 x32 ∧ G.Adj x10 x32 ∧ x32 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x33 ∧ G.Adj x10 x33)) ((Pr7_9 x33 ∧ G.Adj x10 x33 ∧ x33 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x5 ∧ G.Adj x31 x5)) ((Pr7_9 x5 ∧ G.Adj x31 x5 ∧ x5 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x8 ∧ G.Adj x31 x8)) ((Pr7_9 x26 ∧ G.Adj x31 x26)) ((Pr7_9 x28 ∧ G.Adj x31 x28)) ((Pr7_9 x10 ∧ G.Adj x31 x10)) ((Pr7_9 x10 ∧ G.Adj x31 x10 ∧ x10 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x31 ∧ G.Adj x31 x31)) ((Pr7_9 x31 ∧ G.Adj x31 x31 ∧ x31 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x32 ∧ G.Adj x31 x32)) ((Pr7_9 x32 ∧ G.Adj x31 x32 ∧ x32 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x33 ∧ G.Adj x31 x33)) ((Pr7_9 x33 ∧ G.Adj x31 x33 ∧ x33 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x5 ∧ G.Adj x33 x5)) ((Pr7_9 x5 ∧ G.Adj x33 x5 ∧ x5 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x8 ∧ G.Adj x33 x8)) ((Pr7_9 x26 ∧ G.Adj x33 x26)) ((Pr7_9 x28 ∧ G.Adj x33 x28)) ((Pr7_9 x10 ∧ G.Adj x33 x10)) ((Pr7_9 x10 ∧ G.Adj x33 x10 ∧ x10 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x31 ∧ G.Adj x33 x31 ∧ x31 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x32 ∧ G.Adj x33 x32)) ((Pr7_9 x32 ∧ G.Adj x33 x32 ∧ x32 ∉ [x5,x8,x26,x27,x28])) ((Pr7_9 x33 ∧ G.Adj x33 x33)) ((Pr7_9 x33 ∧ G.Adj x33 x33 ∧ x33 ∉ [x5,x8,x26,x27,x28])) ((x0 ∉ [x2,x4] ∧ x0 ≠ x0 ∧ x0 ≠ x20)) ((x20 ∉ [x2,x4] ∧ x20 ≠ x0 ∧ x20 ≠ x20)) ((x21 ∉ [x2,x4] ∧ x21 ≠ x0 ∧ x21 ≠ x20)) ((x24 ∉ [x2,x4] ∧ x24 ≠ x0 ∧ x24 ≠ x20)) ((x25 ∉ [x2,x4] ∧ x25 ≠ x0 ∧ x25 ≠ x20)) ((x0 ∉ [x5,x7,x8,x9] ∧ x0 ≠ x0 ∧ x0 ≠ x27)) ((x7 ∉ [x5,x7,x8,x9] ∧ x7 ≠ x0 ∧ x7 ≠ x27)) ((x9 ∉ [x5,x7,x8,x9] ∧ x9 ≠ x0 ∧ x9 ≠ x27)) ((x5 ∉ [x5,x7,x8,x9] ∧ x5 ≠ x0 ∧ x5 ≠ x27)) ((x8 ∉ [x5,x7,x8,x9] ∧ x8 ≠ x0 ∧ x8 ≠ x27)) ((x26 ∉ [x5,x7,x8,x9] ∧ x26 ≠ x0 ∧ x26 ≠ x27)) ((x27 ∉ [x5,x7,x8,x9] ∧ x27 ≠ x0 ∧ x27 ≠ x27)) ((x28 ∉ [x5,x7,x8,x9] ∧ x28 ≠ x0 ∧ x28 ≠ x27)) ((x29 ∉ [x5,x7,x8,x9] ∧ x29 ≠ x0 ∧ x29 ≠ x27)) ((x30 ∉ [x5,x7,x8,x9] ∧ x30 ≠ x0 ∧ x30 ≠ x27)) ((x10 ∉ [x5,x7,x8,x9] ∧ x10 ≠ x0 ∧ x10 ≠ x27)) ((x31 ∉ [x5,x7,x8,x9] ∧ x31 ≠ x0 ∧ x31 ≠ x27)) ((x32 ∉ [x5,x7,x8,x9] ∧ x32 ≠ x0 ∧ x32 ≠ x27)) ((x33 ∉ [x5,x7,x8,x9] ∧ x33 ≠ x0 ∧ x33 ≠ x27)) ((x0 ∉ [x5,x7,x9,x10] ∧ x0 ≠ x0 ∧ x0 ≠ x27)) ((x7 ∉ [x5,x7,x9,x10] ∧ x7 ≠ x0 ∧ x7 ≠ x27)) ((x9 ∉ [x5,x7,x9,x10] ∧ x9 ≠ x0 ∧ x9 ≠ x27)) ((x5 ∉ [x5,x7,x9,x10] ∧ x5 ≠ x0 ∧ x5 ≠ x27)) ((x8 ∉ [x5,x7,x9,x10] ∧ x8 ≠ x0 ∧ x8 ≠ x27)) ((x26 ∉ [x5,x7,x9,x10] ∧ x26 ≠ x0 ∧ x26 ≠ x27)) ((x27 ∉ [x5,x7,x9,x10] ∧ x27 ≠ x0 ∧ x27 ≠ x27)) ((x28 ∉ [x5,x7,x9,x10] ∧ x28 ≠ x0 ∧ x28 ≠ x27)) ((x10 ∉ [x5,x7,x9,x10] ∧ x10 ≠ x0 ∧ x10 ≠ x27)) ((x31 ∉ [x5,x7,x9,x10] ∧ x31 ≠ x0 ∧ x31 ≠ x27)) ((x32 ∉ [x5,x7,x9,x10] ∧ x32 ≠ x0 ∧ x32 ≠ x27)) ((x33 ∉ [x5,x7,x9,x10] ∧ x33 ≠ x0 ∧ x33 ≠ x27)) ((x34 ∉ [x5,x7,x9,x10] ∧ x34 ≠ x0 ∧ x34 ≠ x27)) ((x35 ∉ [x5,x7,x9,x10] ∧ x35 ≠ x0 ∧ x35 ≠ x27)) ((x0 ∉ [x5,x7,x8,x9,x10] ∧ x0 ≠ x0 ∧ x0 ≠ x27)) ((x7 ∉ [x5,x7,x8,x9,x10] ∧ x7 ≠ x0 ∧ x7 ≠ x27)) ((x9 ∉ [x5,x7,x8,x9,x10] ∧ x9 ≠ x0 ∧ x9 ≠ x27)) ((x5 ∉ [x5,x7,x8,x9,x10] ∧ x5 ≠ x0 ∧ x5 ≠ x27)) ((x8 ∉ [x5,x7,x8,x9,x10] ∧ x8 ≠ x0 ∧ x8 ≠ x27)) ((x26 ∉ [x5,x7,x8,x9,x10] ∧ x26 ≠ x0 ∧ x26 ≠ x27)) ((x27 ∉ [x5,x7,x8,x9,x10] ∧ x27 ≠ x0 ∧ x27 ≠ x27)) ((x28 ∉ [x5,x7,x8,x9,x10] ∧ x28 ≠ x0 ∧ x28 ≠ x27)) ((x29 ∉ [x5,x7,x8,x9,x10] ∧ x29 ≠ x0 ∧ x29 ≠ x27)) ((x30 ∉ [x5,x7,x8,x9,x10] ∧ x30 ≠ x0 ∧ x30 ≠ x27)) ((x10 ∉ [x5,x7,x8,x9,x10] ∧ x10 ≠ x0 ∧ x10 ≠ x27)) ((x31 ∉ [x5,x7,x8,x9,x10] ∧ x31 ≠ x0 ∧ x31 ≠ x27)) ((x32 ∉ [x5,x7,x8,x9,x10] ∧ x32 ≠ x0 ∧ x32 ≠ x27)) ((x33 ∉ [x5,x7,x8,x9,x10] ∧ x33 ≠ x0 ∧ x33 ≠ x27)) ((x34 ∉ [x5,x7,x8,x9,x10] ∧ x34 ≠ x0 ∧ x34 ≠ x27)) ((x35 ∉ [x5,x7,x8,x9,x10] ∧ x35 ≠ x0 ∧ x35 ≠ x27))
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
(fun z => n0_2 z)
(fun z => n0_3 z))
(combine
(fun z => n0_4 z)
(combine
(fun z => n0_5 z)
(fun z => n0_6 z))))
(combine
(combine
(fun z => n0_7 z)
(fun z => n0_8 z))
(combine
(fun z => n0_9 z)
(combine
(fun z => n0_10 z)
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 3 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r0.edge 5 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 5 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x35).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => n1_7 z)
(fun z => n1_9 z)))))
(combine
(combine
(combine
(fun z => n1_11 z)
(fun z => n1_13 z))
(combine
(fun z => n2_7 z)
(combine
(fun z => n2_9 z)
(fun z => n2_11 z))))
(combine
(combine
(fun z => n2_13 z)
(combine
(fun z => z (r2.edge 1 (of_decide_eq_true rfl)))
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r2.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n3_7 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n3_9 z)
(fun z => n3_11 z))
(combine
(fun z => n3_13 z)
(combine
(fun z => n4_7 z)
(fun z => n4_9 z))))
(combine
(combine
(fun z => n4_11 z)
(fun z => n4_13 z))
(combine
(fun z => r4.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r4.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r4.edge 1 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => z (r4.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r4.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => n5_7 z)
(combine
(fun z => n5_8 z)
(fun z => n5_9 z))))
(combine
(combine
(fun z => n5_10 z)
(combine
(fun z => n5_11 z)
(fun z => n5_13 z)))
(combine
(fun z => r5.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => noMem ((r5.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r5.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r5.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r5.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r5.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r5.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n6_7 z))))
(combine
(combine
(fun z => n6_9 z)
(fun z => n6_11 z))
(combine
(fun z => n6_13 z)
(combine
(fun z => z (r6.edge 1 (of_decide_eq_true rfl)))
(fun z => r6.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r6.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r6.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r6.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r6.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n7_8 z)))
(combine
(fun z => n7_10 z)
(combine
(fun z => r7.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(fun z => r7.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r7.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 4 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r7.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r7.adj x4).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r7.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r7.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r7.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r7.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r7.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r7.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r7.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => noMem ((r7.adj x35).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => n8_9 z)
(fun z => n8_11 z)))
(combine
(fun z => n8_13 z)
(combine
(fun z => r8.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r8.edge 1 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => z (r8.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r8.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r8.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r8.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r8.adj x32).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r8.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n9_10 z))
(combine
(fun z => r9.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r9.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r9.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r9.edge 3 (of_decide_eq_true rfl)))
(fun z => r9.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r9.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r9.adj x4).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r9.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r9.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r9.adj x8).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r9.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r9.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r9.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r9.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r9.adj x34).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r9.adj x35).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => n10_11 z)
(fun z => n10_13 z))))
(combine
(combine
(fun z => r10.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r10.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => r10.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r10.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r10.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r10.adj x7).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r10.adj x8).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r10.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r10.adj x33).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => nt1 x2 z d2))))
(combine
(combine
(fun z => nt1 x4 z d4)
(combine
(fun z => nt1 x10 z d10)
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z rfl)
(fun z => z rfl))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => noMem (o2 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o4 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o4 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))))
(combine
(combine
(fun z => noMem (o7 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o7 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o7 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o8 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o9 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))))
(combine
(combine
(combine
(fun z => noMem (o9 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o9 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o9 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o9 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o9 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem (o9 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o10 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => deny gr4_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => gr4_4.blockOne x0 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr4_4.blockOne x0 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr4_4.blockOne x24 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr4_4.blockOne x24 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => gr4_4.blockOne x25 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr4_4.blockOne x25 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr5_5.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr5_5.blockOne x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr5_5.blockOne x7 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr5_5.blockOne x7 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr5_5.blockOne x9 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => gr6_6.blockOne x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr6_6.blockOne x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x11 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => gr6_6.blockOne x13 z.1 x11 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr8_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr8_8.blockOne x7 z.1 x29 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr8_8.blockOne x7 z.1 x30 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => gr8_8.blockOne x29 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr8_8.blockOne x29 z.1 x30 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr8_8.blockOne x30 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr8_8.blockOne x30 z.1 x29 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr10_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr10_10.blockOne x9 z.1 x34 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr10_10.blockOne x9 z.1 x35 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr10_10.blockOne x34 z.1 x9 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr10_10.blockOne x34 z.1 x35 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr10_10.blockOne x35 z.1 x9 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr10_10.blockOne x35 z.1 x34 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr7_9.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => gr7_9.block x5 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr7_9.block x8 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_9.block x8 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_9.block x26 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr7_9.block x27 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_9.outside x28 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr7_9.block x10 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr7_9.block x31 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr7_9.outside x32 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => gr7_9.outside x33 z.1 (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_9.block x33 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => deny ((r2.add r4.span).exit c (by simp) (by change 2 + 2 < n; omega) x0 x20) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.2.2 z.2)))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => deny ((r5.add (r7.add (r8.add r9.span))).exit c (by simp) (by change 4 + 2 < n; omega) x0 x27) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))
(fun z => z.1.2.1 z.2))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.2.1 (z.2).symm))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => deny ((r5.add (r7.add (r9.add r10.span))).exit c (by simp) (by change 4 + 2 < n; omega) x0 x27) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 z.2))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.2.1 (z.2).symm)))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.1 (z.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => deny ((r5.add (r7.add (r8.add (r9.add r10.span)))).exit c (by simp) (by change 5 + 2 < n; omega) x0 x27) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))
(combine
(fun z => z.1.2.1 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.2.1 (z.2).symm)))
(combine
(fun z => z.1.2.2 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.1 (z.2).symm)))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (z.2).symm)))
(combine
(fun z => z.1.2.1 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (z.2).symm)))))))))))
end NineQuarters
