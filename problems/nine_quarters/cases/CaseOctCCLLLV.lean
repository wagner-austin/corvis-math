import problems.nine_quarters.RingEight
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOctCCLLLV (include_str "CaseOctCCLLLV.cnf") (include_str "CaseOctCCLLLV.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOctCCLLLV (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (a1_7 : G.Adj x1 x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (a1_9 : G.Adj x1 x9)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (n1_13 : x1 ≠ x13)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_9 : x2 ≠ x9)
    (n2_11 : x2 ≠ x11)
    (a2_11 : G.Adj x2 x11)
    (n2_12 : x2 ≠ x12)
    (n2_13 : x2 ≠ x13)
    (a2_13 : G.Adj x2 x13)
    (n2_14 : x2 ≠ x14)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (n3_10 : x3 ≠ x10)
    (n3_11 : x3 ≠ x11)
    (n3_12 : x3 ≠ x12)
    (n3_13 : x3 ≠ x13)
    (n3_14 : x3 ≠ x14)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (n4_11 : x4 ≠ x11)
    (n4_12 : x4 ≠ x12)
    (n4_13 : x4 ≠ x13)
    (n4_14 : x4 ≠ x14)
    (d5 : G.degree x5 = 4)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (n5_9 : x5 ≠ x9)
    (n5_10 : x5 ≠ x10)
    (n5_11 : x5 ≠ x11)
    (n5_12 : x5 ≠ x12)
    (n5_13 : x5 ≠ x13)
    (n5_14 : x5 ≠ x14)
    (d6 : G.degree x6 = 5)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (n6_11 : x6 ≠ x11)
    (n6_12 : x6 ≠ x12)
    (n6_13 : x6 ≠ x13)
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
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6] [] 2 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6])
  obtain ⟨x15,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x16,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x15,x16] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x7,x9] [x2,x3,x4,x5,x6] 0 d1 (by simp [n0_7,n0_9,n0_7.symm,n7_9,n0_9.symm,n7_9.symm]) (by simp [n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_1.symm,a1_7,a1_9])
  obtain rfl := len0 len0x
  change Row G x1 [x0,x7,x9] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x11,x13] [x1,x3,x4,x5,x6] 0 d2 (by simp [n0_11,n0_13,n0_11.symm,n11_13,n0_13.symm,n11_13.symm]) (by simp [n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_2.symm,a2_11,a2_13])
  obtain rfl := len0 len0x
  change Row G x2 [x0,x11,x13] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0] [x1,x2,x4,x5,x6] 3 d3 (by simp []) (by simp [n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a0_3.symm])
  obtain ⟨x17,l3t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x18,l3t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x19,l3t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x3 [x0,x17,x18,x19] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x20,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x21,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x22,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x20,x21,x22] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0] [x1,x2,x3,x4,x6] 3 d5 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a0_5.symm])
  obtain ⟨x23,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x24,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x25,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x0,x23,x24,x25] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0] [x1,x2,x3,x4,x5] 4 d6 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a0_6.symm])
  obtain ⟨x26,l6t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x27,l6t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x28,l6t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x29,l6t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x6 [x0,x26,x27,x28,x29] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x1,x8] [x0,x2,x3,x4,x5,x6] 3 d7 (by simp [n1_8,n1_8.symm]) (by simp [n0_2,n0_3,n0_4,n0_5,n0_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a1_7.symm,a7_8])
  obtain ⟨x30,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x31,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x32,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x1,x8,x30,x31,x32] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x7] [x0,x1,x2,x3,x4,x5,x6] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a7_8.symm])
  obtain ⟨x33,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x34,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x7,x33,x34] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x1,x10] [x0,x2,x3,x4,x5,x6] 3 d9 (by simp [n1_10,n1_10.symm]) (by simp [n0_2,n0_3,n0_4,n0_5,n0_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a1_9.symm,a9_10])
  obtain ⟨x35,l9t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x36,l9t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x37,l9t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x9 [x1,x10,x35,x36,x37] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x9] [x0,x1,x2,x3,x4,x5,x6] 2 d10 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a9_10.symm])
  obtain ⟨x38,l10t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x39,l10t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x10 [x9,x38,x39] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x2,x12] [x0,x1,x3,x4,x5,x6] 3 d11 (by simp [n2_12,n2_12.symm]) (by simp [n0_1,n0_3,n0_4,n0_5,n0_6,n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a2_11.symm,a11_12])
  obtain ⟨x40,l11t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x41,l11t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x42,l11t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x11 [x2,x12,x40,x41,x42] at r11
  obtain ⟨l12,len0x,r12,o12⟩ := sortedRow x12 [x11] [x0,x1,x2,x3,x4,x5,x6] 2 d12 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a11_12.symm])
  obtain ⟨x43,l12t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x44,l12t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x12 [x11,x43,x44] at r12
  obtain ⟨l13,len0x,r13,o13⟩ := sortedRow x13 [x2,x14] [x0,x1,x3,x4,x5,x6] 3 d13 (by simp [n2_14,n2_14.symm]) (by simp [n0_1,n0_3,n0_4,n0_5,n0_6,n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a2_13.symm,a13_14])
  obtain ⟨x45,l13t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x46,l13t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x47,l13t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x13 [x2,x14,x45,x46,x47] at r13
  obtain ⟨l14,len0x,r14,o14⟩ := sortedRow x14 [x13] [x0,x1,x2,x3,x4,x5,x6] 2 d14 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a13_14.symm])
  obtain ⟨x48,l14t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x49,l14t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x14 [x13,x48,x49] at r14
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringEight hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringEight hn h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr1_9,gr1_9⟩ := r1.ringPair r9 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringEight hn h (by omega)
  obtain ⟨Pr2_11,gr2_11⟩ := r2.ringPair r11 hn c h (by omega)
  obtain ⟨Pr2_13,gr2_13⟩ := r2.ringPair r13 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ringEight hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ringEight hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ringEight hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ringEight hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ringEight hn h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ringEight hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ringEight hn h (by omega)
  obtain ⟨Pr9_10,gr9_10⟩ := r9.ringPair r10 hn c h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ringEight hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ringEight hn h (by omega)
  obtain ⟨Pr11_12,gr11_12⟩ := r11.ringPair r12 hn c h (by omega)
  obtain ⟨Pr12_12,gr12_12⟩ := r12.ringEight hn h (by omega)
  obtain ⟨Pr13_13,gr13_13⟩ := r13.ringEight hn h (by omega)
  obtain ⟨Pr13_14,gr13_14⟩ := r13.ringPair r14 hn c h (by omega)
  obtain ⟨Pr14_14,gr14_14⟩ := r14.ringEight hn h (by omega)
  obtain ⟨Pr0_8,gr0_8⟩ := r0.ringPair r8 hn c h (by omega)
  obtain ⟨Pr0_10,gr0_10⟩ := r0.ringPair r10 hn c h (by omega)
  obtain ⟨Pr0_12,gr0_12⟩ := r0.ringPair r12 hn c h (by omega)
  obtain ⟨Pr0_14,gr0_14⟩ := r0.ringPair r14 hn c h (by omega)
  obtain ⟨Pr1_11,gr1_11⟩ := r1.ringPair r11 hn c h (by omega)
  obtain ⟨Pr1_13,gr1_13⟩ := r1.ringPair r13 hn c h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_9,gr2_9⟩ := r2.ringPair r9 hn c h (by omega)
  obtain ⟨Pr3_4,gr3_4⟩ := r3.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr4_5,gr4_5⟩ := r4.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_6,gr4_6⟩ := r4.ringPair r6 hn c h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_11,gr6_11⟩ := r6.ringPair r11 hn c h (by omega)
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
  have bad := unsatOctCCLLLV (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x9) (x0 = x11) (x0 = x12) (x0 = x13) (x0 = x14) (G.Adj x0 x1) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x5) (x1 = x6) (x1 = x15) (x1 = x16) (x2 = x3) (x2 = x4) (x2 = x5) (x2 = x6) (x2 = x15) (x2 = x16) (x3 = x4) (x3 = x5) (x3 = x6) (x3 = x15) (x3 = x16) (G.Adj x0 x4) (x4 = x5) (x4 = x6) (x4 = x15) (x4 = x16) (x5 = x6) (x5 = x15) (x5 = x16) (G.Adj x0 x6) (x6 = x15) (x6 = x16) (G.Adj x0 x15) (x15 = x16) (G.Adj x0 x16) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (x6 = x7) (x7 = x15) (x7 = x16) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (x6 = x9) (x9 = x15) (x9 = x16) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x6 = x11) (x11 = x15) (x11 = x16) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (x6 = x13) (x13 = x15) (x13 = x16) (G.Adj x0 x14) (x1 = x14) (x2 = x14) (x3 = x14) (x4 = x14) (x5 = x14) (x6 = x14) (x14 = x15) (x14 = x16) (G.Adj x0 x18) (x1 = x18) (x2 = x18) (x3 = x18) (x4 = x18) (x5 = x18) (x6 = x18) (x15 = x18) (x16 = x18) (G.Adj x0 x19) (x1 = x19) (x2 = x19) (x3 = x19) (x4 = x19) (x5 = x19) (x6 = x19) (x15 = x19) (x16 = x19) (G.Adj x0 x21) (x1 = x21) (x2 = x21) (x3 = x21) (x4 = x21) (x5 = x21) (x6 = x21) (x15 = x21) (x16 = x21) (G.Adj x0 x22) (x1 = x22) (x2 = x22) (x3 = x22) (x4 = x22) (x5 = x22) (x6 = x22) (x15 = x22) (x16 = x22) (G.Adj x0 x24) (x1 = x24) (x2 = x24) (x3 = x24) (x4 = x24) (x5 = x24) (x6 = x24) (x15 = x24) (x16 = x24) (G.Adj x0 x25) (x1 = x25) (x2 = x25) (x3 = x25) (x4 = x25) (x5 = x25) (x6 = x25) (x15 = x25) (x16 = x25) (G.Adj x0 x26) (x1 = x26) (x2 = x26) (x3 = x26) (x4 = x26) (x5 = x26) (x6 = x26) (x15 = x26) (x16 = x26) (G.Adj x0 x27) (x1 = x27) (x2 = x27) (x3 = x27) (x4 = x27) (x5 = x27) (x6 = x27) (x15 = x27) (x16 = x27) (G.Adj x0 x28) (x1 = x28) (x2 = x28) (x3 = x28) (x4 = x28) (x5 = x28) (x6 = x28) (x15 = x28) (x16 = x28) (G.Adj x0 x29) (x1 = x29) (x2 = x29) (x3 = x29) (x4 = x29) (x5 = x29) (x6 = x29) (x15 = x29) (x16 = x29) (G.Adj x0 x41) (x1 = x41) (x2 = x41) (x3 = x41) (x4 = x41) (x5 = x41) (x6 = x41) (x15 = x41) (x16 = x41) (G.Adj x0 x42) (x1 = x42) (x2 = x42) (x3 = x42) (x4 = x42) (x5 = x42) (x6 = x42) (x15 = x42) (x16 = x42) (G.Adj x0 x46) (x1 = x46) (x2 = x46) (x3 = x46) (x4 = x46) (x5 = x46) (x6 = x46) (x15 = x46) (x16 = x46) (G.Adj x0 x47) (x1 = x47) (x2 = x47) (x3 = x47) (x4 = x47) (x5 = x47) (x6 = x47) (x15 = x47) (x16 = x47) (G.Adj x0 x49) (x1 = x49) (x2 = x49) (x3 = x49) (x4 = x49) (x5 = x49) (x6 = x49) (x15 = x49) (x16 = x49) (G.Adj x1 x7) (x7 = x9) (G.Adj x1 x9) (G.Adj x1 x3) (G.Adj x1 x4) (G.Adj x1 x5) (G.Adj x1 x6) (G.Adj x1 x12) (x7 = x12) (x9 = x12) (G.Adj x1 x13) (x7 = x13) (x9 = x13) (G.Adj x1 x14) (x7 = x14) (x9 = x14) (G.Adj x1 x41) (x0 = x41) (x7 = x41) (x9 = x41) (G.Adj x1 x42) (x0 = x42) (x7 = x42) (x9 = x42) (G.Adj x1 x44) (x0 = x44) (x7 = x44) (x9 = x44) (G.Adj x1 x46) (x0 = x46) (x7 = x46) (x9 = x46) (G.Adj x1 x47) (x0 = x47) (x7 = x47) (x9 = x47) (x2 = x12) (x11 = x13) (G.Adj x2 x2) (G.Adj x2 x3) (G.Adj x2 x4) (G.Adj x2 x5) (G.Adj x2 x6) (G.Adj x2 x12) (x11 = x12) (x12 = x13) (G.Adj x2 x14) (x11 = x14) (x13 = x14) (G.Adj x2 x41) (x11 = x41) (x13 = x41) (G.Adj x2 x42) (x11 = x42) (x13 = x42) (G.Adj x2 x46) (x11 = x46) (x13 = x46) (G.Adj x2 x47) (x11 = x47) (x13 = x47) (x3 = x12) (x0 = x17) (x0 = x18) (x0 = x19) (G.Adj x3 x17) (x17 = x18) (x17 = x19) (G.Adj x3 x18) (x18 = x19) (G.Adj x3 x19) (G.Adj x3 x4) (x4 = x17) (G.Adj x3 x5) (x5 = x17) (G.Adj x3 x6) (x6 = x17) (G.Adj x3 x11) (x11 = x17) (x11 = x18) (x11 = x19) (G.Adj x3 x13) (x13 = x17) (x13 = x18) (x13 = x19) (G.Adj x3 x16) (x0 = x16) (x16 = x17) (G.Adj x3 x21) (x0 = x21) (x17 = x21) (x18 = x21) (x19 = x21) (G.Adj x3 x22) (x0 = x22) (x17 = x22) (x18 = x22) (x19 = x22) (G.Adj x3 x24) (x0 = x24) (x17 = x24) (x18 = x24) (x19 = x24) (G.Adj x3 x25) (x0 = x25) (x17 = x25) (x18 = x25) (x19 = x25) (G.Adj x3 x27) (x0 = x27) (x17 = x27) (x18 = x27) (x19 = x27) (G.Adj x3 x28) (x0 = x28) (x17 = x28) (x18 = x28) (x19 = x28) (G.Adj x3 x29) (x0 = x29) (x17 = x29) (x18 = x29) (x19 = x29) (G.Adj x3 x41) (x17 = x41) (x18 = x41) (x19 = x41) (G.Adj x3 x42) (x17 = x42) (x18 = x42) (x19 = x42) (G.Adj x3 x46) (x17 = x46) (x18 = x46) (x19 = x46) (G.Adj x3 x47) (x17 = x47) (x18 = x47) (x19 = x47) (x4 = x12) (x0 = x20) (G.Adj x4 x20) (x20 = x21) (G.Adj x4 x21) (x21 = x22) (G.Adj x4 x22) (x3 = x20) (G.Adj x4 x5) (x5 = x20) (G.Adj x4 x6) (x6 = x20) (G.Adj x4 x11) (x11 = x20) (x11 = x21) (x11 = x22) (G.Adj x4 x13) (x13 = x20) (x13 = x21) (x13 = x22) (G.Adj x4 x15) (x0 = x15) (x15 = x20) (G.Adj x4 x16) (x16 = x20) (G.Adj x4 x18) (x18 = x20) (G.Adj x4 x19) (x19 = x20) (G.Adj x4 x24) (x20 = x24) (x21 = x24) (x22 = x24) (G.Adj x4 x25) (x20 = x25) (x21 = x25) (x22 = x25) (G.Adj x4 x26) (x0 = x26) (x20 = x26) (x21 = x26) (x22 = x26) (G.Adj x4 x27) (x20 = x27) (x21 = x27) (x22 = x27) (G.Adj x4 x28) (x20 = x28) (x21 = x28) (x22 = x28) (G.Adj x4 x29) (x20 = x29) (x21 = x29) (x22 = x29) (G.Adj x4 x41) (x20 = x41) (x21 = x41) (x22 = x41) (G.Adj x4 x42) (x20 = x42) (x21 = x42) (x22 = x42) (G.Adj x4 x44) (x20 = x44) (x21 = x44) (x22 = x44) (G.Adj x4 x46) (x20 = x46) (x21 = x46) (x22 = x46) (G.Adj x4 x47) (x20 = x47) (x21 = x47) (x22 = x47) (G.Adj x4 x49) (x0 = x49) (x20 = x49) (x21 = x49) (x22 = x49) (x5 = x12) (x0 = x23) (G.Adj x5 x23) (x23 = x24) (G.Adj x5 x24) (x24 = x25) (G.Adj x5 x25) (x3 = x23) (x4 = x23) (G.Adj x5 x6) (x6 = x23) (G.Adj x5 x11) (x11 = x23) (x11 = x24) (x11 = x25) (G.Adj x5 x13) (x13 = x23) (x13 = x24) (x13 = x25) (G.Adj x5 x15) (x15 = x23) (G.Adj x5 x16) (x16 = x23) (G.Adj x5 x17) (x17 = x23) (G.Adj x5 x18) (x18 = x23) (G.Adj x5 x19) (x19 = x23) (G.Adj x5 x20) (x20 = x23) (G.Adj x5 x21) (x21 = x23) (G.Adj x5 x22) (x22 = x23) (G.Adj x5 x26) (x23 = x26) (x24 = x26) (x25 = x26) (G.Adj x5 x27) (x23 = x27) (x24 = x27) (x25 = x27) (G.Adj x5 x28) (x23 = x28) (x24 = x28) (x25 = x28) (G.Adj x5 x29) (x23 = x29) (x24 = x29) (x25 = x29) (G.Adj x5 x41) (x23 = x41) (x24 = x41) (x25 = x41) (G.Adj x5 x42) (x23 = x42) (x24 = x42) (x25 = x42) (G.Adj x5 x46) (x23 = x46) (x24 = x46) (x25 = x46) (G.Adj x5 x47) (x23 = x47) (x24 = x47) (x25 = x47) (G.Adj x5 x49) (x23 = x49) (x24 = x49) (x25 = x49) (x6 = x12) (G.Adj x6 x26) (x26 = x27) (x26 = x29) (G.Adj x6 x27) (x27 = x28) (x27 = x29) (G.Adj x6 x28) (x28 = x29) (G.Adj x6 x29) (G.Adj x6 x11) (x11 = x26) (x11 = x27) (x11 = x28) (x11 = x29) (G.Adj x6 x13) (x13 = x26) (x13 = x27) (x13 = x28) (x13 = x29) (G.Adj x6 x15) (G.Adj x6 x17) (x17 = x26) (G.Adj x6 x18) (x18 = x26) (G.Adj x6 x19) (x19 = x26) (G.Adj x6 x20) (G.Adj x6 x21) (G.Adj x6 x22) (G.Adj x6 x23) (G.Adj x6 x24) (G.Adj x6 x25) (G.Adj x6 x41) (x26 = x41) (x27 = x41) (x28 = x41) (x29 = x41) (G.Adj x6 x42) (x26 = x42) (x27 = x42) (x28 = x42) (x29 = x42) (G.Adj x6 x46) (x26 = x46) (x27 = x46) (x28 = x46) (x29 = x46) (G.Adj x6 x47) (x26 = x47) (x27 = x47) (x28 = x47) (x29 = x47) (G.Adj x6 x49) (x26 = x49) (x27 = x49) (x28 = x49) (x29 = x49) (G.Adj x11 x12) (G.Adj x11 x41) (x41 = x42) (G.Adj x11 x42) (x0 = x40) (G.Adj x1 x11) (x1 = x12) (x1 = x40) (x3 = x40) (x4 = x40) (x5 = x40) (x6 = x40) (G.Adj x7 x11) (x7 = x40) (G.Adj x9 x11) (x9 = x40) (G.Adj x11 x13) (x13 = x40) (G.Adj x11 x14) (x12 = x14) (x14 = x40) (x14 = x41) (x14 = x42) (G.Adj x11 x15) (x12 = x15) (x15 = x40) (G.Adj x11 x17) (x2 = x17) (x12 = x17) (x17 = x40) (G.Adj x11 x18) (x12 = x18) (x18 = x40) (G.Adj x11 x19) (x12 = x19) (x19 = x40) (G.Adj x11 x20) (x2 = x20) (x12 = x20) (x20 = x40) (G.Adj x11 x21) (x12 = x21) (x21 = x40) (G.Adj x11 x22) (x12 = x22) (x22 = x40) (G.Adj x11 x23) (x2 = x23) (x12 = x23) (x23 = x40) (G.Adj x11 x24) (x12 = x24) (x24 = x40) (G.Adj x11 x25) (x12 = x25) (x25 = x40) (G.Adj x11 x26) (x12 = x26) (x26 = x40) (G.Adj x11 x27) (x12 = x27) (x27 = x40) (G.Adj x11 x28) (x12 = x28) (x28 = x40) (G.Adj x11 x29) (x12 = x29) (x29 = x40) (G.Adj x11 x46) (x12 = x46) (x40 = x46) (x41 = x46) (x42 = x46) (x11 = x44) (G.Adj x12 x43) (G.Adj x12 x44) (G.Adj x0 x12) (x0 = x43) (G.Adj x12 x13) (x13 = x43) (x13 = x44) (G.Adj x12 x41) (x41 = x43) (x41 = x44) (G.Adj x12 x46) (x43 = x46) (x44 = x46) (G.Adj x12 x47) (x43 = x47) (x44 = x47) (G.Adj x13 x14) (x14 = x46) (G.Adj x13 x46) (x46 = x47) (G.Adj x13 x47) (x0 = x45) (x1 = x45) (x3 = x45) (x4 = x45) (x5 = x45) (x6 = x45) (G.Adj x7 x13) (x7 = x45) (G.Adj x9 x13) (x9 = x45) (x11 = x45) (x12 = x45) (x12 = x47) (G.Adj x13 x15) (x15 = x45) (G.Adj x13 x16) (x16 = x45) (G.Adj x13 x17) (x14 = x17) (x17 = x45) (G.Adj x13 x18) (x14 = x18) (x18 = x45) (G.Adj x13 x19) (x14 = x19) (x19 = x45) (G.Adj x13 x20) (x14 = x20) (x20 = x45) (G.Adj x13 x21) (x14 = x21) (x21 = x45) (G.Adj x13 x22) (x14 = x22) (x22 = x45) (G.Adj x13 x23) (x14 = x23) (x23 = x45) (G.Adj x13 x24) (x14 = x24) (x24 = x45) (G.Adj x13 x25) (x14 = x25) (x25 = x45) (G.Adj x13 x26) (x14 = x26) (x26 = x45) (G.Adj x13 x27) (x14 = x27) (x27 = x45) (G.Adj x13 x28) (x14 = x28) (x28 = x45) (G.Adj x13 x29) (x14 = x29) (x29 = x45) (G.Adj x13 x41) (x41 = x45) (x41 = x47) (G.Adj x13 x42) (x42 = x45) (x42 = x47) (G.Adj x13 x48) (x2 = x48) (x14 = x48) (x45 = x48) (x46 = x48) (x47 = x48) (G.Adj x13 x49) (x14 = x49) (x45 = x49) (x46 = x49) (x47 = x49) (x13 = x48) (x13 = x49) (G.Adj x14 x48) (x48 = x49) (G.Adj x14 x49) (x0 = x48) (x11 = x48) (x11 = x49) (G.Adj x14 x41) (x41 = x48) (x41 = x49) (G.Adj x14 x42) (x42 = x48) (x42 = x49) (G.Adj x14 x44) (x44 = x48) (x44 = x49) (G.Adj x14 x46) (G.Adj x14 x47) (G.Adj x3 x12) (G.Adj x3 x14) (G.Adj x4 x12) (G.Adj x4 x14) (G.Adj x5 x12) (G.Adj x5 x14) (G.Adj x6 x12) (G.Adj x6 x14) (x0 = x0) (G.Adj x0 x0) (G.Adj x0 x17) (G.Adj x0 x23) (G.Adj x0 x40) (x7 = x11) (x9 = x11) (G.Adj x1 x23) (x1 = x23) (x1 = x48) (x2 = x2) (G.Adj x3 x7) (G.Adj x3 x9) (G.Adj x3 x15) (x3 = x17) (x1 = x17) (G.Adj x3 x20) (x17 = x20) (x3 = x44) (G.Adj x3 x23) (G.Adj x3 x26) (G.Adj x4 x17) (x4 = x20) (x1 = x20) (G.Adj x4 x23) (x5 = x23) (x5 = x44) (G.Adj x6 x9) (G.Adj x6 x16) (x6 = x44) (x6 = x43) (x7 = x7) (G.Adj x7 x14) (G.Adj x7 x41) (G.Adj x7 x7) (G.Adj x7 x9) (G.Adj x7 x15) (x9 = x9) (G.Adj x9 x14) (G.Adj x9 x41) (G.Adj x9 x15) (G.Adj x9 x16) (G.Adj x9 x9) (G.Adj x9 x49) (G.Adj x9 x42) (x11 = x11) (G.Adj x11 x11) (G.Adj x11 x16) (G.Adj x11 x47) (x12 = x12) (G.Adj x12 x15) (G.Adj x12 x12) (G.Adj x12 x14) (x13 = x13) (G.Adj x13 x13) (x15 = x48) (x16 = x48) (x14 = x14) (G.Adj x14 x15) (G.Adj x14 x14) (G.Adj x14 x18) (G.Adj x15 x46) (G.Adj x15 x16) (G.Adj x15 x42) (G.Adj x15 x18) (G.Adj x15 x21) (G.Adj x15 x24) (G.Adj x15 x25) (G.Adj x15 x28) (G.Adj x15 x20) (G.Adj x15 x41) (G.Adj x15 x48) (G.Adj x15 x49) (G.Adj x16 x46) (G.Adj x16 x18) (G.Adj x16 x21) (G.Adj x16 x22) (G.Adj x16 x25) (G.Adj x16 x28) (G.Adj x16 x42) (G.Adj x16 x20) (G.Adj x16 x41) (G.Adj x16 x47) (G.Adj x16 x48) (G.Adj x16 x49) (x17 = x17) (G.Adj x17 x26) (G.Adj x17 x41) (G.Adj x17 x18) (G.Adj x15 x17) (G.Adj x17 x17) (G.Adj x17 x42) (G.Adj x17 x19) (G.Adj x17 x21) (G.Adj x17 x22) (G.Adj x17 x24) (G.Adj x17 x25) (G.Adj x17 x27) (G.Adj x17 x46) (G.Adj x17 x28) (G.Adj x17 x47) (G.Adj x17 x29) (G.Adj x17 x49) (x18 = x18) (G.Adj x18 x20) (G.Adj x18 x41) (G.Adj x18 x22) (G.Adj x18 x42) (G.Adj x18 x18) (G.Adj x18 x19) (G.Adj x18 x21) (G.Adj x18 x47) (G.Adj x18 x24) (G.Adj x18 x23) (G.Adj x18 x25) (G.Adj x18 x27) (G.Adj x18 x28) (G.Adj x18 x29) (G.Adj x18 x49) (G.Adj x18 x46) (x19 = x19) (G.Adj x19 x20) (G.Adj x19 x23) (G.Adj x19 x26) (G.Adj x19 x41) (G.Adj x15 x19) (G.Adj x16 x19) (G.Adj x19 x42) (G.Adj x19 x19) (G.Adj x19 x21) (G.Adj x19 x22) (G.Adj x19 x24) (G.Adj x19 x47) (G.Adj x19 x25) (G.Adj x19 x27) (G.Adj x19 x28) (G.Adj x19 x29) (G.Adj x19 x40) (x20 = x20) (G.Adj x20 x26) (G.Adj x20 x41) (G.Adj x20 x21) (G.Adj x20 x20) (G.Adj x20 x29) (G.Adj x20 x22) (G.Adj x20 x42) (G.Adj x20 x47) (G.Adj x20 x23) (G.Adj x20 x24) (G.Adj x20 x25) (G.Adj x20 x28) (x21 = x21) (G.Adj x21 x24) (G.Adj x21 x41) (G.Adj x21 x46) (G.Adj x21 x21) (G.Adj x21 x22) (G.Adj x21 x29) (G.Adj x21 x42) (G.Adj x21 x47) (G.Adj x21 x25) (G.Adj x21 x27) (G.Adj x21 x28) (x22 = x22) (G.Adj x22 x23) (G.Adj x22 x24) (G.Adj x22 x41) (G.Adj x15 x22) (G.Adj x22 x27) (G.Adj x22 x22) (G.Adj x22 x25) (G.Adj x22 x49) (G.Adj x22 x26) (G.Adj x22 x29) (G.Adj x22 x40) (x23 = x23) (G.Adj x23 x26) (G.Adj x23 x27) (G.Adj x23 x41) (G.Adj x23 x46) (G.Adj x15 x23) (G.Adj x16 x23) (G.Adj x23 x29) (G.Adj x23 x25) (G.Adj x23 x23) (G.Adj x23 x24) (G.Adj x23 x42) (x24 = x24) (G.Adj x24 x41) (G.Adj x24 x46) (G.Adj x16 x24) (G.Adj x24 x24) (G.Adj x24 x25) (G.Adj x24 x42) (G.Adj x24 x26) (G.Adj x24 x27) (G.Adj x24 x29) (x25 = x25) (G.Adj x25 x41) (G.Adj x25 x46) (G.Adj x25 x25) (G.Adj x25 x28) (G.Adj x25 x29) (x26 = x26) (G.Adj x26 x41) (G.Adj x26 x47) (G.Adj x15 x26) (G.Adj x26 x29) (G.Adj x21 x26) (G.Adj x26 x26) (G.Adj x26 x27) (G.Adj x26 x46) (G.Adj x26 x28) (x27 = x27) (G.Adj x27 x41) (G.Adj x27 x46) (G.Adj x20 x27) (G.Adj x27 x27) (G.Adj x27 x28) (G.Adj x27 x47) (G.Adj x27 x29) (G.Adj x27 x49) (x28 = x28) (G.Adj x28 x41) (G.Adj x28 x46) (G.Adj x22 x28) (G.Adj x23 x28) (G.Adj x24 x28) (G.Adj x28 x28) (G.Adj x28 x29) (G.Adj x28 x49) (x29 = x29) (G.Adj x15 x29) (G.Adj x29 x47) (G.Adj x29 x29) (G.Adj x29 x40) (G.Adj x29 x46) (x40 = x40) (x40 = x45) (G.Adj x24 x40) (G.Adj x40 x40) (G.Adj x40 x41) (G.Adj x40 x45) (G.Adj x40 x46) (x41 = x41) (G.Adj x41 x42) (G.Adj x41 x46) (G.Adj x41 x47) (G.Adj x41 x49) (G.Adj x41 x41) (G.Adj x41 x45) (G.Adj x41 x48) (x42 = x42) (G.Adj x12 x42) (G.Adj x40 x42) (G.Adj x42 x42) (G.Adj x42 x45) (G.Adj x42 x46) (G.Adj x42 x48) (G.Adj x42 x49) (G.Adj x44 x46) (x45 = x45) (G.Adj x45 x45) (x46 = x46) (G.Adj x9 x46) (G.Adj x46 x47) (G.Adj x46 x46) (x47 = x47) (G.Adj x40 x47) (G.Adj x45 x47) (G.Adj x47 x47) (G.Adj x47 x49) (x48 = x48) (G.Adj x48 x48) (x49 = x49) (G.Adj x48 x49) (G.Adj x49 x49) (Pr1_1 x0) (Pr1_1 x7) (Pr1_1 x9) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x7 ∧ G.Adj x0 x7)) ((Pr1_1 x9 ∧ G.Adj x0 x9)) ((Pr1_1 x0 ∧ G.Adj x7 x0)) ((Pr1_1 x7 ∧ G.Adj x7 x7)) ((Pr1_1 x9 ∧ G.Adj x7 x9)) ((Pr1_1 x0 ∧ G.Adj x9 x0)) ((Pr1_1 x7 ∧ G.Adj x9 x7)) ((Pr1_1 x9 ∧ G.Adj x9 x9)) (Pr2_2 x0) (Pr2_2 x11) (Pr2_2 x13) ((Pr2_2 x0 ∧ G.Adj x0 x0)) ((Pr2_2 x11 ∧ G.Adj x0 x11)) ((Pr2_2 x13 ∧ G.Adj x0 x13)) ((Pr2_2 x0 ∧ G.Adj x11 x0)) ((Pr2_2 x11 ∧ G.Adj x11 x11)) ((Pr2_2 x13 ∧ G.Adj x11 x13)) ((Pr2_2 x0 ∧ G.Adj x13 x0)) ((Pr2_2 x11 ∧ G.Adj x13 x11)) ((Pr2_2 x13 ∧ G.Adj x13 x13)) (Pr3_3 x0) (Pr3_3 x17) (Pr3_3 x18) (Pr3_3 x19) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x17 ∧ G.Adj x0 x17)) ((Pr3_3 x18 ∧ G.Adj x0 x18)) ((Pr3_3 x19 ∧ G.Adj x0 x19)) ((Pr3_3 x0 ∧ G.Adj x17 x0)) ((Pr3_3 x17 ∧ G.Adj x17 x17)) ((Pr3_3 x18 ∧ G.Adj x17 x18)) ((Pr3_3 x19 ∧ G.Adj x17 x19)) ((Pr3_3 x0 ∧ G.Adj x18 x0)) ((Pr3_3 x17 ∧ G.Adj x18 x17)) ((Pr3_3 x18 ∧ G.Adj x18 x18)) ((Pr3_3 x19 ∧ G.Adj x18 x19)) ((Pr3_3 x0 ∧ G.Adj x19 x0)) ((Pr3_3 x17 ∧ G.Adj x19 x17)) ((Pr3_3 x18 ∧ G.Adj x19 x18)) ((Pr3_3 x19 ∧ G.Adj x19 x19)) (Pr4_4 x0) (Pr4_4 x20) (Pr4_4 x21) (Pr4_4 x22) ((Pr4_4 x0 ∧ G.Adj x0 x0)) ((Pr4_4 x20 ∧ G.Adj x0 x20)) ((Pr4_4 x21 ∧ G.Adj x0 x21)) ((Pr4_4 x22 ∧ G.Adj x0 x22)) ((Pr4_4 x0 ∧ G.Adj x20 x0)) ((Pr4_4 x20 ∧ G.Adj x20 x20)) ((Pr4_4 x21 ∧ G.Adj x20 x21)) ((Pr4_4 x22 ∧ G.Adj x20 x22)) ((Pr4_4 x0 ∧ G.Adj x21 x0)) ((Pr4_4 x20 ∧ G.Adj x21 x20)) ((Pr4_4 x21 ∧ G.Adj x21 x21)) ((Pr4_4 x22 ∧ G.Adj x21 x22)) ((Pr4_4 x0 ∧ G.Adj x22 x0)) ((Pr4_4 x20 ∧ G.Adj x22 x20)) ((Pr4_4 x21 ∧ G.Adj x22 x21)) ((Pr4_4 x22 ∧ G.Adj x22 x22)) (Pr5_5 x0) (Pr5_5 x23) (Pr5_5 x24) (Pr5_5 x25) ((Pr5_5 x0 ∧ G.Adj x0 x0)) ((Pr5_5 x23 ∧ G.Adj x0 x23)) ((Pr5_5 x24 ∧ G.Adj x0 x24)) ((Pr5_5 x25 ∧ G.Adj x0 x25)) ((Pr5_5 x0 ∧ G.Adj x23 x0)) ((Pr5_5 x23 ∧ G.Adj x23 x23)) ((Pr5_5 x24 ∧ G.Adj x23 x24)) ((Pr5_5 x25 ∧ G.Adj x23 x25)) ((Pr5_5 x0 ∧ G.Adj x24 x0)) ((Pr5_5 x23 ∧ G.Adj x24 x23)) ((Pr5_5 x24 ∧ G.Adj x24 x24)) ((Pr5_5 x25 ∧ G.Adj x24 x25)) ((Pr5_5 x0 ∧ G.Adj x25 x0)) ((Pr5_5 x23 ∧ G.Adj x25 x23)) ((Pr5_5 x24 ∧ G.Adj x25 x24)) ((Pr5_5 x25 ∧ G.Adj x25 x25)) (Pr6_6 x0) (Pr6_6 x26) (Pr6_6 x27) (Pr6_6 x28) (Pr6_6 x29) ((Pr6_6 x0 ∧ G.Adj x0 x0)) ((Pr6_6 x26 ∧ G.Adj x0 x26)) ((Pr6_6 x27 ∧ G.Adj x0 x27)) ((Pr6_6 x28 ∧ G.Adj x0 x28)) ((Pr6_6 x29 ∧ G.Adj x0 x29)) ((Pr6_6 x0 ∧ G.Adj x26 x0)) ((Pr6_6 x26 ∧ G.Adj x26 x26)) ((Pr6_6 x27 ∧ G.Adj x26 x27)) ((Pr6_6 x28 ∧ G.Adj x26 x28)) ((Pr6_6 x29 ∧ G.Adj x26 x29)) ((Pr6_6 x0 ∧ G.Adj x27 x0)) ((Pr6_6 x26 ∧ G.Adj x27 x26)) ((Pr6_6 x27 ∧ G.Adj x27 x27)) ((Pr6_6 x28 ∧ G.Adj x27 x28)) ((Pr6_6 x29 ∧ G.Adj x27 x29)) ((Pr6_6 x0 ∧ G.Adj x28 x0)) ((Pr6_6 x26 ∧ G.Adj x28 x26)) ((Pr6_6 x27 ∧ G.Adj x28 x27)) ((Pr6_6 x28 ∧ G.Adj x28 x28)) ((Pr6_6 x29 ∧ G.Adj x28 x29)) ((Pr6_6 x0 ∧ G.Adj x29 x0)) ((Pr6_6 x26 ∧ G.Adj x29 x26)) ((Pr6_6 x27 ∧ G.Adj x29 x27)) ((Pr6_6 x28 ∧ G.Adj x29 x28)) ((Pr6_6 x29 ∧ G.Adj x29 x29)) (Pr14_14 x13) (Pr14_14 x48) (Pr14_14 x49) ((Pr14_14 x13 ∧ G.Adj x13 x13)) ((Pr14_14 x49 ∧ G.Adj x13 x49)) ((Pr14_14 x13 ∧ G.Adj x48 x13)) ((Pr14_14 x48 ∧ G.Adj x48 x48)) ((Pr14_14 x49 ∧ G.Adj x48 x49)) ((Pr14_14 x13 ∧ G.Adj x49 x13)) ((Pr14_14 x48 ∧ G.Adj x49 x48)) ((Pr14_14 x49 ∧ G.Adj x49 x49)) (Pr3_4 x0) (Pr3_4 x17) (Pr3_4 x18) (Pr3_4 x19) (Pr3_4 x20) (Pr3_4 x21) (Pr3_4 x22) ((Pr3_4 x0 ∧ G.Adj x0 x0)) ((Pr3_4 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_4 x17 ∧ G.Adj x0 x17)) ((Pr3_4 x18 ∧ G.Adj x0 x18)) ((Pr3_4 x19 ∧ G.Adj x0 x19)) ((Pr3_4 x20 ∧ G.Adj x0 x20)) ((Pr3_4 x20 ∧ G.Adj x0 x20 ∧ x20 ∉ [x0,x17,x18,x19])) ((Pr3_4 x21 ∧ G.Adj x0 x21)) ((Pr3_4 x21 ∧ G.Adj x0 x21 ∧ x21 ∉ [x0,x17,x18,x19])) ((Pr3_4 x22 ∧ G.Adj x0 x22)) ((Pr3_4 x22 ∧ G.Adj x0 x22 ∧ x22 ∉ [x0,x17,x18,x19])) ((Pr3_4 x0 ∧ G.Adj x18 x0)) ((Pr3_4 x0 ∧ G.Adj x18 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_4 x17 ∧ G.Adj x18 x17)) ((Pr3_4 x18 ∧ G.Adj x18 x18)) ((Pr3_4 x19 ∧ G.Adj x18 x19)) ((Pr3_4 x20 ∧ G.Adj x18 x20)) ((Pr3_4 x20 ∧ G.Adj x18 x20 ∧ x20 ∉ [x0,x17,x18,x19])) ((Pr3_4 x21 ∧ G.Adj x18 x21)) ((Pr3_4 x21 ∧ G.Adj x18 x21 ∧ x21 ∉ [x0,x17,x18,x19])) ((Pr3_4 x22 ∧ G.Adj x18 x22)) ((Pr3_4 x22 ∧ G.Adj x18 x22 ∧ x22 ∉ [x0,x17,x18,x19])) ((Pr3_4 x0 ∧ G.Adj x19 x0)) ((Pr3_4 x0 ∧ G.Adj x19 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_4 x17 ∧ G.Adj x19 x17)) ((Pr3_4 x18 ∧ G.Adj x19 x18)) ((Pr3_4 x19 ∧ G.Adj x19 x19)) ((Pr3_4 x20 ∧ G.Adj x19 x20)) ((Pr3_4 x20 ∧ G.Adj x19 x20 ∧ x20 ∉ [x0,x17,x18,x19])) ((Pr3_4 x21 ∧ G.Adj x19 x21)) ((Pr3_4 x21 ∧ G.Adj x19 x21 ∧ x21 ∉ [x0,x17,x18,x19])) ((Pr3_4 x22 ∧ G.Adj x19 x22)) ((Pr3_4 x22 ∧ G.Adj x19 x22 ∧ x22 ∉ [x0,x17,x18,x19])) ((Pr3_4 x0 ∧ G.Adj x20 x0)) ((Pr3_4 x0 ∧ G.Adj x20 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_4 x17 ∧ G.Adj x20 x17)) ((Pr3_4 x19 ∧ G.Adj x20 x19)) ((Pr3_4 x20 ∧ G.Adj x20 x20)) ((Pr3_4 x20 ∧ G.Adj x20 x20 ∧ x20 ∉ [x0,x17,x18,x19])) ((Pr3_4 x21 ∧ G.Adj x20 x21 ∧ x21 ∉ [x0,x17,x18,x19])) ((Pr3_4 x22 ∧ G.Adj x20 x22)) ((Pr3_4 x22 ∧ G.Adj x20 x22 ∧ x22 ∉ [x0,x17,x18,x19])) ((Pr3_4 x0 ∧ G.Adj x21 x0)) ((Pr3_4 x0 ∧ G.Adj x21 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_4 x17 ∧ G.Adj x21 x17)) ((Pr3_4 x18 ∧ G.Adj x21 x18)) ((Pr3_4 x19 ∧ G.Adj x21 x19)) ((Pr3_4 x20 ∧ G.Adj x21 x20)) ((Pr3_4 x20 ∧ G.Adj x21 x20 ∧ x20 ∉ [x0,x17,x18,x19])) ((Pr3_4 x21 ∧ G.Adj x21 x21)) ((Pr3_4 x21 ∧ G.Adj x21 x21 ∧ x21 ∉ [x0,x17,x18,x19])) ((Pr3_4 x22 ∧ G.Adj x21 x22)) ((Pr3_4 x22 ∧ G.Adj x21 x22 ∧ x22 ∉ [x0,x17,x18,x19])) ((Pr3_4 x0 ∧ G.Adj x22 x0)) ((Pr3_4 x0 ∧ G.Adj x22 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_4 x17 ∧ G.Adj x22 x17)) ((Pr3_4 x18 ∧ G.Adj x22 x18)) ((Pr3_4 x19 ∧ G.Adj x22 x19)) ((Pr3_4 x20 ∧ G.Adj x22 x20)) ((Pr3_4 x20 ∧ G.Adj x22 x20 ∧ x20 ∉ [x0,x17,x18,x19])) ((Pr3_4 x21 ∧ G.Adj x22 x21)) ((Pr3_4 x21 ∧ G.Adj x22 x21 ∧ x21 ∉ [x0,x17,x18,x19])) ((Pr3_4 x22 ∧ G.Adj x22 x22)) ((Pr3_4 x22 ∧ G.Adj x22 x22 ∧ x22 ∉ [x0,x17,x18,x19])) (Pr3_5 x0) (Pr3_5 x17) (Pr3_5 x18) (Pr3_5 x19) (Pr3_5 x23) (Pr3_5 x24) (Pr3_5 x25) ((Pr3_5 x0 ∧ G.Adj x0 x0)) ((Pr3_5 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_5 x17 ∧ G.Adj x0 x17)) ((Pr3_5 x18 ∧ G.Adj x0 x18)) ((Pr3_5 x19 ∧ G.Adj x0 x19)) ((Pr3_5 x23 ∧ G.Adj x0 x23)) ((Pr3_5 x23 ∧ G.Adj x0 x23 ∧ x23 ∉ [x0,x17,x18,x19])) ((Pr3_5 x24 ∧ G.Adj x0 x24)) ((Pr3_5 x24 ∧ G.Adj x0 x24 ∧ x24 ∉ [x0,x17,x18,x19])) ((Pr3_5 x25 ∧ G.Adj x0 x25)) ((Pr3_5 x25 ∧ G.Adj x0 x25 ∧ x25 ∉ [x0,x17,x18,x19])) ((Pr3_5 x17 ∧ G.Adj x17 x17)) ((Pr3_5 x18 ∧ G.Adj x17 x18)) ((Pr3_5 x19 ∧ G.Adj x17 x19)) ((Pr3_5 x23 ∧ G.Adj x17 x23)) ((Pr3_5 x23 ∧ G.Adj x17 x23 ∧ x23 ∉ [x0,x17,x18,x19])) ((Pr3_5 x24 ∧ G.Adj x17 x24 ∧ x24 ∉ [x0,x17,x18,x19])) ((Pr3_5 x25 ∧ G.Adj x17 x25)) ((Pr3_5 x25 ∧ G.Adj x17 x25 ∧ x25 ∉ [x0,x17,x18,x19])) ((Pr3_5 x17 ∧ G.Adj x18 x17)) ((Pr3_5 x18 ∧ G.Adj x18 x18)) ((Pr3_5 x19 ∧ G.Adj x18 x19)) ((Pr3_5 x23 ∧ G.Adj x18 x23)) ((Pr3_5 x23 ∧ G.Adj x18 x23 ∧ x23 ∉ [x0,x17,x18,x19])) ((Pr3_5 x24 ∧ G.Adj x18 x24)) ((Pr3_5 x24 ∧ G.Adj x18 x24 ∧ x24 ∉ [x0,x17,x18,x19])) ((Pr3_5 x25 ∧ G.Adj x18 x25)) ((Pr3_5 x25 ∧ G.Adj x18 x25 ∧ x25 ∉ [x0,x17,x18,x19])) ((Pr3_5 x0 ∧ G.Adj x19 x0)) ((Pr3_5 x0 ∧ G.Adj x19 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_5 x17 ∧ G.Adj x19 x17)) ((Pr3_5 x18 ∧ G.Adj x19 x18)) ((Pr3_5 x19 ∧ G.Adj x19 x19)) ((Pr3_5 x23 ∧ G.Adj x19 x23)) ((Pr3_5 x23 ∧ G.Adj x19 x23 ∧ x23 ∉ [x0,x17,x18,x19])) ((Pr3_5 x24 ∧ G.Adj x19 x24)) ((Pr3_5 x24 ∧ G.Adj x19 x24 ∧ x24 ∉ [x0,x17,x18,x19])) ((Pr3_5 x25 ∧ G.Adj x19 x25)) ((Pr3_5 x25 ∧ G.Adj x19 x25 ∧ x25 ∉ [x0,x17,x18,x19])) ((Pr3_5 x0 ∧ G.Adj x24 x0)) ((Pr3_5 x0 ∧ G.Adj x24 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_5 x17 ∧ G.Adj x24 x17)) ((Pr3_5 x18 ∧ G.Adj x24 x18)) ((Pr3_5 x19 ∧ G.Adj x24 x19)) ((Pr3_5 x23 ∧ G.Adj x24 x23)) ((Pr3_5 x23 ∧ G.Adj x24 x23 ∧ x23 ∉ [x0,x17,x18,x19])) ((Pr3_5 x24 ∧ G.Adj x24 x24)) ((Pr3_5 x24 ∧ G.Adj x24 x24 ∧ x24 ∉ [x0,x17,x18,x19])) ((Pr3_5 x25 ∧ G.Adj x24 x25)) ((Pr3_5 x25 ∧ G.Adj x24 x25 ∧ x25 ∉ [x0,x17,x18,x19])) ((Pr3_5 x0 ∧ G.Adj x25 x0)) ((Pr3_5 x0 ∧ G.Adj x25 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_5 x17 ∧ G.Adj x25 x17)) ((Pr3_5 x18 ∧ G.Adj x25 x18)) ((Pr3_5 x19 ∧ G.Adj x25 x19)) ((Pr3_5 x23 ∧ G.Adj x25 x23)) ((Pr3_5 x23 ∧ G.Adj x25 x23 ∧ x23 ∉ [x0,x17,x18,x19])) ((Pr3_5 x24 ∧ G.Adj x25 x24)) ((Pr3_5 x24 ∧ G.Adj x25 x24 ∧ x24 ∉ [x0,x17,x18,x19])) ((Pr3_5 x25 ∧ G.Adj x25 x25)) ((Pr3_5 x25 ∧ G.Adj x25 x25 ∧ x25 ∉ [x0,x17,x18,x19])) (Pr3_6 x0) (Pr3_6 x17) (Pr3_6 x18) (Pr3_6 x19) (Pr3_6 x26) (Pr3_6 x27) (Pr3_6 x28) (Pr3_6 x29) ((Pr3_6 x0 ∧ G.Adj x0 x0)) ((Pr3_6 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_6 x17 ∧ G.Adj x0 x17)) ((Pr3_6 x18 ∧ G.Adj x0 x18)) ((Pr3_6 x19 ∧ G.Adj x0 x19)) ((Pr3_6 x26 ∧ G.Adj x0 x26)) ((Pr3_6 x26 ∧ G.Adj x0 x26 ∧ x26 ∉ [x0,x17,x18,x19])) ((Pr3_6 x27 ∧ G.Adj x0 x27)) ((Pr3_6 x27 ∧ G.Adj x0 x27 ∧ x27 ∉ [x0,x17,x18,x19])) ((Pr3_6 x28 ∧ G.Adj x0 x28)) ((Pr3_6 x28 ∧ G.Adj x0 x28 ∧ x28 ∉ [x0,x17,x18,x19])) ((Pr3_6 x29 ∧ G.Adj x0 x29)) ((Pr3_6 x29 ∧ G.Adj x0 x29 ∧ x29 ∉ [x0,x17,x18,x19])) ((Pr3_6 x0 ∧ G.Adj x17 x0)) ((Pr3_6 x0 ∧ G.Adj x17 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_6 x17 ∧ G.Adj x17 x17)) ((Pr3_6 x18 ∧ G.Adj x17 x18)) ((Pr3_6 x19 ∧ G.Adj x17 x19)) ((Pr3_6 x26 ∧ G.Adj x17 x26)) ((Pr3_6 x26 ∧ G.Adj x17 x26 ∧ x26 ∉ [x0,x17,x18,x19])) ((Pr3_6 x27 ∧ G.Adj x17 x27)) ((Pr3_6 x27 ∧ G.Adj x17 x27 ∧ x27 ∉ [x0,x17,x18,x19])) ((Pr3_6 x28 ∧ G.Adj x17 x28)) ((Pr3_6 x28 ∧ G.Adj x17 x28 ∧ x28 ∉ [x0,x17,x18,x19])) ((Pr3_6 x29 ∧ G.Adj x17 x29)) ((Pr3_6 x29 ∧ G.Adj x17 x29 ∧ x29 ∉ [x0,x17,x18,x19])) ((Pr3_6 x17 ∧ G.Adj x18 x17)) ((Pr3_6 x18 ∧ G.Adj x18 x18)) ((Pr3_6 x19 ∧ G.Adj x18 x19)) ((Pr3_6 x26 ∧ G.Adj x18 x26)) ((Pr3_6 x26 ∧ G.Adj x18 x26 ∧ x26 ∉ [x0,x17,x18,x19])) ((Pr3_6 x27 ∧ G.Adj x18 x27)) ((Pr3_6 x27 ∧ G.Adj x18 x27 ∧ x27 ∉ [x0,x17,x18,x19])) ((Pr3_6 x28 ∧ G.Adj x18 x28)) ((Pr3_6 x28 ∧ G.Adj x18 x28 ∧ x28 ∉ [x0,x17,x18,x19])) ((Pr3_6 x29 ∧ G.Adj x18 x29)) ((Pr3_6 x29 ∧ G.Adj x18 x29 ∧ x29 ∉ [x0,x17,x18,x19])) ((Pr3_6 x0 ∧ G.Adj x19 x0)) ((Pr3_6 x0 ∧ G.Adj x19 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_6 x17 ∧ G.Adj x19 x17)) ((Pr3_6 x18 ∧ G.Adj x19 x18)) ((Pr3_6 x19 ∧ G.Adj x19 x19)) ((Pr3_6 x26 ∧ G.Adj x19 x26)) ((Pr3_6 x26 ∧ G.Adj x19 x26 ∧ x26 ∉ [x0,x17,x18,x19])) ((Pr3_6 x27 ∧ G.Adj x19 x27)) ((Pr3_6 x27 ∧ G.Adj x19 x27 ∧ x27 ∉ [x0,x17,x18,x19])) ((Pr3_6 x28 ∧ G.Adj x19 x28)) ((Pr3_6 x28 ∧ G.Adj x19 x28 ∧ x28 ∉ [x0,x17,x18,x19])) ((Pr3_6 x29 ∧ G.Adj x19 x29)) ((Pr3_6 x29 ∧ G.Adj x19 x29 ∧ x29 ∉ [x0,x17,x18,x19])) ((Pr3_6 x0 ∧ G.Adj x27 x0)) ((Pr3_6 x0 ∧ G.Adj x27 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_6 x17 ∧ G.Adj x27 x17)) ((Pr3_6 x18 ∧ G.Adj x27 x18)) ((Pr3_6 x19 ∧ G.Adj x27 x19)) ((Pr3_6 x26 ∧ G.Adj x27 x26)) ((Pr3_6 x26 ∧ G.Adj x27 x26 ∧ x26 ∉ [x0,x17,x18,x19])) ((Pr3_6 x27 ∧ G.Adj x27 x27)) ((Pr3_6 x27 ∧ G.Adj x27 x27 ∧ x27 ∉ [x0,x17,x18,x19])) ((Pr3_6 x28 ∧ G.Adj x27 x28)) ((Pr3_6 x28 ∧ G.Adj x27 x28 ∧ x28 ∉ [x0,x17,x18,x19])) ((Pr3_6 x29 ∧ G.Adj x27 x29)) ((Pr3_6 x29 ∧ G.Adj x27 x29 ∧ x29 ∉ [x0,x17,x18,x19])) ((Pr3_6 x0 ∧ G.Adj x28 x0)) ((Pr3_6 x0 ∧ G.Adj x28 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_6 x17 ∧ G.Adj x28 x17)) ((Pr3_6 x18 ∧ G.Adj x28 x18)) ((Pr3_6 x19 ∧ G.Adj x28 x19)) ((Pr3_6 x26 ∧ G.Adj x28 x26)) ((Pr3_6 x26 ∧ G.Adj x28 x26 ∧ x26 ∉ [x0,x17,x18,x19])) ((Pr3_6 x27 ∧ G.Adj x28 x27)) ((Pr3_6 x27 ∧ G.Adj x28 x27 ∧ x27 ∉ [x0,x17,x18,x19])) ((Pr3_6 x28 ∧ G.Adj x28 x28)) ((Pr3_6 x28 ∧ G.Adj x28 x28 ∧ x28 ∉ [x0,x17,x18,x19])) ((Pr3_6 x29 ∧ G.Adj x28 x29)) ((Pr3_6 x29 ∧ G.Adj x28 x29 ∧ x29 ∉ [x0,x17,x18,x19])) ((Pr3_6 x0 ∧ G.Adj x29 x0)) ((Pr3_6 x0 ∧ G.Adj x29 x0 ∧ x0 ∉ [x0,x17,x18,x19])) ((Pr3_6 x17 ∧ G.Adj x29 x17)) ((Pr3_6 x18 ∧ G.Adj x29 x18)) ((Pr3_6 x19 ∧ G.Adj x29 x19)) ((Pr3_6 x26 ∧ G.Adj x29 x26)) ((Pr3_6 x26 ∧ G.Adj x29 x26 ∧ x26 ∉ [x0,x17,x18,x19])) ((Pr3_6 x27 ∧ G.Adj x29 x27)) ((Pr3_6 x27 ∧ G.Adj x29 x27 ∧ x27 ∉ [x0,x17,x18,x19])) ((Pr3_6 x28 ∧ G.Adj x29 x28)) ((Pr3_6 x28 ∧ G.Adj x29 x28 ∧ x28 ∉ [x0,x17,x18,x19])) ((Pr3_6 x29 ∧ G.Adj x29 x29)) ((Pr3_6 x29 ∧ G.Adj x29 x29 ∧ x29 ∉ [x0,x17,x18,x19])) (Pr4_5 x0) (Pr4_5 x20) (Pr4_5 x21) (Pr4_5 x22) (Pr4_5 x23) (Pr4_5 x24) (Pr4_5 x25) ((Pr4_5 x0 ∧ G.Adj x0 x0)) ((Pr4_5 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_5 x20 ∧ G.Adj x0 x20)) ((Pr4_5 x21 ∧ G.Adj x0 x21)) ((Pr4_5 x22 ∧ G.Adj x0 x22)) ((Pr4_5 x23 ∧ G.Adj x0 x23)) ((Pr4_5 x23 ∧ G.Adj x0 x23 ∧ x23 ∉ [x0,x20,x21,x22])) ((Pr4_5 x24 ∧ G.Adj x0 x24)) ((Pr4_5 x24 ∧ G.Adj x0 x24 ∧ x24 ∉ [x0,x20,x21,x22])) ((Pr4_5 x25 ∧ G.Adj x0 x25)) ((Pr4_5 x25 ∧ G.Adj x0 x25 ∧ x25 ∉ [x0,x20,x21,x22])) ((Pr4_5 x20 ∧ G.Adj x20 x20)) ((Pr4_5 x21 ∧ G.Adj x20 x21)) ((Pr4_5 x22 ∧ G.Adj x20 x22)) ((Pr4_5 x23 ∧ G.Adj x20 x23 ∧ x23 ∉ [x0,x20,x21,x22])) ((Pr4_5 x24 ∧ G.Adj x20 x24)) ((Pr4_5 x24 ∧ G.Adj x20 x24 ∧ x24 ∉ [x0,x20,x21,x22])) ((Pr4_5 x25 ∧ G.Adj x20 x25)) ((Pr4_5 x25 ∧ G.Adj x20 x25 ∧ x25 ∉ [x0,x20,x21,x22])) ((Pr4_5 x0 ∧ G.Adj x21 x0)) ((Pr4_5 x0 ∧ G.Adj x21 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_5 x20 ∧ G.Adj x21 x20)) ((Pr4_5 x21 ∧ G.Adj x21 x21)) ((Pr4_5 x22 ∧ G.Adj x21 x22)) ((Pr4_5 x23 ∧ G.Adj x21 x23)) ((Pr4_5 x23 ∧ G.Adj x21 x23 ∧ x23 ∉ [x0,x20,x21,x22])) ((Pr4_5 x24 ∧ G.Adj x21 x24 ∧ x24 ∉ [x0,x20,x21,x22])) ((Pr4_5 x25 ∧ G.Adj x21 x25)) ((Pr4_5 x25 ∧ G.Adj x21 x25 ∧ x25 ∉ [x0,x20,x21,x22])) ((Pr4_5 x0 ∧ G.Adj x22 x0)) ((Pr4_5 x0 ∧ G.Adj x22 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_5 x20 ∧ G.Adj x22 x20)) ((Pr4_5 x21 ∧ G.Adj x22 x21)) ((Pr4_5 x22 ∧ G.Adj x22 x22)) ((Pr4_5 x23 ∧ G.Adj x22 x23)) ((Pr4_5 x23 ∧ G.Adj x22 x23 ∧ x23 ∉ [x0,x20,x21,x22])) ((Pr4_5 x24 ∧ G.Adj x22 x24)) ((Pr4_5 x24 ∧ G.Adj x22 x24 ∧ x24 ∉ [x0,x20,x21,x22])) ((Pr4_5 x25 ∧ G.Adj x22 x25)) ((Pr4_5 x25 ∧ G.Adj x22 x25 ∧ x25 ∉ [x0,x20,x21,x22])) ((Pr4_5 x20 ∧ G.Adj x23 x20)) ((Pr4_5 x21 ∧ G.Adj x23 x21)) ((Pr4_5 x22 ∧ G.Adj x23 x22)) ((Pr4_5 x23 ∧ G.Adj x23 x23)) ((Pr4_5 x23 ∧ G.Adj x23 x23 ∧ x23 ∉ [x0,x20,x21,x22])) ((Pr4_5 x24 ∧ G.Adj x23 x24)) ((Pr4_5 x24 ∧ G.Adj x23 x24 ∧ x24 ∉ [x0,x20,x21,x22])) ((Pr4_5 x25 ∧ G.Adj x23 x25)) ((Pr4_5 x25 ∧ G.Adj x23 x25 ∧ x25 ∉ [x0,x20,x21,x22])) ((Pr4_5 x0 ∧ G.Adj x24 x0)) ((Pr4_5 x0 ∧ G.Adj x24 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_5 x20 ∧ G.Adj x24 x20)) ((Pr4_5 x21 ∧ G.Adj x24 x21)) ((Pr4_5 x22 ∧ G.Adj x24 x22)) ((Pr4_5 x23 ∧ G.Adj x24 x23)) ((Pr4_5 x23 ∧ G.Adj x24 x23 ∧ x23 ∉ [x0,x20,x21,x22])) ((Pr4_5 x24 ∧ G.Adj x24 x24)) ((Pr4_5 x24 ∧ G.Adj x24 x24 ∧ x24 ∉ [x0,x20,x21,x22])) ((Pr4_5 x25 ∧ G.Adj x24 x25)) ((Pr4_5 x25 ∧ G.Adj x24 x25 ∧ x25 ∉ [x0,x20,x21,x22])) ((Pr4_5 x0 ∧ G.Adj x25 x0)) ((Pr4_5 x0 ∧ G.Adj x25 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_5 x20 ∧ G.Adj x25 x20)) ((Pr4_5 x21 ∧ G.Adj x25 x21)) ((Pr4_5 x22 ∧ G.Adj x25 x22)) ((Pr4_5 x23 ∧ G.Adj x25 x23)) ((Pr4_5 x23 ∧ G.Adj x25 x23 ∧ x23 ∉ [x0,x20,x21,x22])) ((Pr4_5 x24 ∧ G.Adj x25 x24)) ((Pr4_5 x24 ∧ G.Adj x25 x24 ∧ x24 ∉ [x0,x20,x21,x22])) ((Pr4_5 x25 ∧ G.Adj x25 x25)) ((Pr4_5 x25 ∧ G.Adj x25 x25 ∧ x25 ∉ [x0,x20,x21,x22])) (Pr4_6 x0) (Pr4_6 x20) (Pr4_6 x21) (Pr4_6 x22) (Pr4_6 x26) (Pr4_6 x27) (Pr4_6 x28) (Pr4_6 x29) ((Pr4_6 x0 ∧ G.Adj x0 x0)) ((Pr4_6 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x0 x20)) ((Pr4_6 x21 ∧ G.Adj x0 x21)) ((Pr4_6 x22 ∧ G.Adj x0 x22)) ((Pr4_6 x26 ∧ G.Adj x0 x26)) ((Pr4_6 x26 ∧ G.Adj x0 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x0 x27)) ((Pr4_6 x27 ∧ G.Adj x0 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x0 x28)) ((Pr4_6 x28 ∧ G.Adj x0 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x0 x29)) ((Pr4_6 x29 ∧ G.Adj x0 x29 ∧ x29 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x20 x20)) ((Pr4_6 x21 ∧ G.Adj x20 x21)) ((Pr4_6 x22 ∧ G.Adj x20 x22)) ((Pr4_6 x26 ∧ G.Adj x20 x26)) ((Pr4_6 x26 ∧ G.Adj x20 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x20 x27)) ((Pr4_6 x27 ∧ G.Adj x20 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x20 x28)) ((Pr4_6 x28 ∧ G.Adj x20 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x20 x29)) ((Pr4_6 x29 ∧ G.Adj x20 x29 ∧ x29 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x21 x20)) ((Pr4_6 x21 ∧ G.Adj x21 x21)) ((Pr4_6 x22 ∧ G.Adj x21 x22)) ((Pr4_6 x26 ∧ G.Adj x21 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x21 x27)) ((Pr4_6 x27 ∧ G.Adj x21 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x21 x28)) ((Pr4_6 x28 ∧ G.Adj x21 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x21 x29)) ((Pr4_6 x29 ∧ G.Adj x21 x29 ∧ x29 ∉ [x0,x20,x21,x22])) ((Pr4_6 x0 ∧ G.Adj x22 x0)) ((Pr4_6 x0 ∧ G.Adj x22 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x22 x20)) ((Pr4_6 x21 ∧ G.Adj x22 x21)) ((Pr4_6 x22 ∧ G.Adj x22 x22)) ((Pr4_6 x26 ∧ G.Adj x22 x26)) ((Pr4_6 x26 ∧ G.Adj x22 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x22 x27)) ((Pr4_6 x27 ∧ G.Adj x22 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x22 x28)) ((Pr4_6 x28 ∧ G.Adj x22 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x22 x29)) ((Pr4_6 x29 ∧ G.Adj x22 x29 ∧ x29 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x26 x20)) ((Pr4_6 x21 ∧ G.Adj x26 x21)) ((Pr4_6 x22 ∧ G.Adj x26 x22)) ((Pr4_6 x26 ∧ G.Adj x26 x26)) ((Pr4_6 x26 ∧ G.Adj x26 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x26 x27)) ((Pr4_6 x27 ∧ G.Adj x26 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x26 x28)) ((Pr4_6 x28 ∧ G.Adj x26 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x26 x29)) ((Pr4_6 x29 ∧ G.Adj x26 x29 ∧ x29 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x27 x20)) ((Pr4_6 x21 ∧ G.Adj x27 x21)) ((Pr4_6 x22 ∧ G.Adj x27 x22)) ((Pr4_6 x26 ∧ G.Adj x27 x26)) ((Pr4_6 x26 ∧ G.Adj x27 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x27 x27)) ((Pr4_6 x27 ∧ G.Adj x27 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x27 x28)) ((Pr4_6 x28 ∧ G.Adj x27 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x27 x29)) ((Pr4_6 x29 ∧ G.Adj x27 x29 ∧ x29 ∉ [x0,x20,x21,x22])) ((Pr4_6 x0 ∧ G.Adj x28 x0)) ((Pr4_6 x0 ∧ G.Adj x28 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x28 x20)) ((Pr4_6 x21 ∧ G.Adj x28 x21)) ((Pr4_6 x22 ∧ G.Adj x28 x22)) ((Pr4_6 x26 ∧ G.Adj x28 x26)) ((Pr4_6 x26 ∧ G.Adj x28 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x28 x27)) ((Pr4_6 x27 ∧ G.Adj x28 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x28 x28)) ((Pr4_6 x28 ∧ G.Adj x28 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x28 x29)) ((Pr4_6 x29 ∧ G.Adj x28 x29 ∧ x29 ∉ [x0,x20,x21,x22])) ((Pr4_6 x0 ∧ G.Adj x29 x0)) ((Pr4_6 x0 ∧ G.Adj x29 x0 ∧ x0 ∉ [x0,x20,x21,x22])) ((Pr4_6 x20 ∧ G.Adj x29 x20)) ((Pr4_6 x21 ∧ G.Adj x29 x21)) ((Pr4_6 x22 ∧ G.Adj x29 x22)) ((Pr4_6 x26 ∧ G.Adj x29 x26)) ((Pr4_6 x26 ∧ G.Adj x29 x26 ∧ x26 ∉ [x0,x20,x21,x22])) ((Pr4_6 x27 ∧ G.Adj x29 x27)) ((Pr4_6 x27 ∧ G.Adj x29 x27 ∧ x27 ∉ [x0,x20,x21,x22])) ((Pr4_6 x28 ∧ G.Adj x29 x28)) ((Pr4_6 x28 ∧ G.Adj x29 x28 ∧ x28 ∉ [x0,x20,x21,x22])) ((Pr4_6 x29 ∧ G.Adj x29 x29)) ((Pr4_6 x29 ∧ G.Adj x29 x29 ∧ x29 ∉ [x0,x20,x21,x22])) (Pr5_6 x0) (Pr5_6 x23) (Pr5_6 x24) (Pr5_6 x25) (Pr5_6 x26) (Pr5_6 x27) (Pr5_6 x28) (Pr5_6 x29) ((Pr5_6 x0 ∧ G.Adj x0 x0)) ((Pr5_6 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x0 x23)) ((Pr5_6 x24 ∧ G.Adj x0 x24)) ((Pr5_6 x25 ∧ G.Adj x0 x25)) ((Pr5_6 x26 ∧ G.Adj x0 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x0 x27)) ((Pr5_6 x27 ∧ G.Adj x0 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x0 x28)) ((Pr5_6 x28 ∧ G.Adj x0 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x0 x29)) ((Pr5_6 x29 ∧ G.Adj x0 x29 ∧ x29 ∉ [x0,x23,x24,x25])) ((Pr5_6 x0 ∧ G.Adj x23 x0)) ((Pr5_6 x0 ∧ G.Adj x23 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x23 x23)) ((Pr5_6 x24 ∧ G.Adj x23 x24)) ((Pr5_6 x25 ∧ G.Adj x23 x25)) ((Pr5_6 x26 ∧ G.Adj x23 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x23 x27)) ((Pr5_6 x27 ∧ G.Adj x23 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x23 x28)) ((Pr5_6 x28 ∧ G.Adj x23 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x23 x29)) ((Pr5_6 x29 ∧ G.Adj x23 x29 ∧ x29 ∉ [x0,x23,x24,x25])) ((Pr5_6 x0 ∧ G.Adj x24 x0)) ((Pr5_6 x0 ∧ G.Adj x24 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x24 x23)) ((Pr5_6 x24 ∧ G.Adj x24 x24)) ((Pr5_6 x25 ∧ G.Adj x24 x25)) ((Pr5_6 x26 ∧ G.Adj x24 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x24 x27)) ((Pr5_6 x27 ∧ G.Adj x24 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x24 x28)) ((Pr5_6 x28 ∧ G.Adj x24 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x24 x29)) ((Pr5_6 x29 ∧ G.Adj x24 x29 ∧ x29 ∉ [x0,x23,x24,x25])) ((Pr5_6 x0 ∧ G.Adj x25 x0)) ((Pr5_6 x0 ∧ G.Adj x25 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x25 x23)) ((Pr5_6 x24 ∧ G.Adj x25 x24)) ((Pr5_6 x25 ∧ G.Adj x25 x25)) ((Pr5_6 x26 ∧ G.Adj x25 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x25 x27)) ((Pr5_6 x27 ∧ G.Adj x25 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x25 x28)) ((Pr5_6 x28 ∧ G.Adj x25 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x25 x29)) ((Pr5_6 x29 ∧ G.Adj x25 x29 ∧ x29 ∉ [x0,x23,x24,x25])) ((Pr5_6 x0 ∧ G.Adj x26 x0)) ((Pr5_6 x0 ∧ G.Adj x26 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x26 x23)) ((Pr5_6 x24 ∧ G.Adj x26 x24)) ((Pr5_6 x25 ∧ G.Adj x26 x25)) ((Pr5_6 x26 ∧ G.Adj x26 x26)) ((Pr5_6 x26 ∧ G.Adj x26 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x26 x27)) ((Pr5_6 x27 ∧ G.Adj x26 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x26 x28)) ((Pr5_6 x28 ∧ G.Adj x26 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x26 x29)) ((Pr5_6 x29 ∧ G.Adj x26 x29 ∧ x29 ∉ [x0,x23,x24,x25])) ((Pr5_6 x0 ∧ G.Adj x27 x0)) ((Pr5_6 x0 ∧ G.Adj x27 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x27 x23)) ((Pr5_6 x24 ∧ G.Adj x27 x24)) ((Pr5_6 x25 ∧ G.Adj x27 x25)) ((Pr5_6 x26 ∧ G.Adj x27 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x27 x27)) ((Pr5_6 x27 ∧ G.Adj x27 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x27 x28)) ((Pr5_6 x28 ∧ G.Adj x27 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x27 x29)) ((Pr5_6 x29 ∧ G.Adj x27 x29 ∧ x29 ∉ [x0,x23,x24,x25])) ((Pr5_6 x0 ∧ G.Adj x28 x0)) ((Pr5_6 x0 ∧ G.Adj x28 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x28 x23)) ((Pr5_6 x24 ∧ G.Adj x28 x24)) ((Pr5_6 x25 ∧ G.Adj x28 x25)) ((Pr5_6 x26 ∧ G.Adj x28 x26)) ((Pr5_6 x26 ∧ G.Adj x28 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x28 x27)) ((Pr5_6 x27 ∧ G.Adj x28 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x28 x28)) ((Pr5_6 x28 ∧ G.Adj x28 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x28 x29)) ((Pr5_6 x29 ∧ G.Adj x28 x29 ∧ x29 ∉ [x0,x23,x24,x25])) ((Pr5_6 x0 ∧ G.Adj x29 x0)) ((Pr5_6 x0 ∧ G.Adj x29 x0 ∧ x0 ∉ [x0,x23,x24,x25])) ((Pr5_6 x23 ∧ G.Adj x29 x23)) ((Pr5_6 x24 ∧ G.Adj x29 x24)) ((Pr5_6 x25 ∧ G.Adj x29 x25)) ((Pr5_6 x26 ∧ G.Adj x29 x26)) ((Pr5_6 x26 ∧ G.Adj x29 x26 ∧ x26 ∉ [x0,x23,x24,x25])) ((Pr5_6 x27 ∧ G.Adj x29 x27)) ((Pr5_6 x27 ∧ G.Adj x29 x27 ∧ x27 ∉ [x0,x23,x24,x25])) ((Pr5_6 x28 ∧ G.Adj x29 x28)) ((Pr5_6 x28 ∧ G.Adj x29 x28 ∧ x28 ∉ [x0,x23,x24,x25])) ((Pr5_6 x29 ∧ G.Adj x29 x29)) ((Pr5_6 x29 ∧ G.Adj x29 x29 ∧ x29 ∉ [x0,x23,x24,x25])) (Pr11_13 x2) (Pr11_13 x12) (Pr11_13 x40) (Pr11_13 x41) (Pr11_13 x42) (Pr11_13 x14) (Pr11_13 x45) (Pr11_13 x46) (Pr11_13 x47) ((Pr11_13 x2 ∧ G.Adj x2 x2)) ((Pr11_13 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x2 x12)) ((Pr11_13 x41 ∧ G.Adj x2 x41)) ((Pr11_13 x42 ∧ G.Adj x2 x42)) ((Pr11_13 x14 ∧ G.Adj x2 x14)) ((Pr11_13 x14 ∧ G.Adj x2 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x2 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x2 x46)) ((Pr11_13 x46 ∧ G.Adj x2 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x2 x47)) ((Pr11_13 x47 ∧ G.Adj x2 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x12 x2)) ((Pr11_13 x2 ∧ G.Adj x12 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x12 x12)) ((Pr11_13 x41 ∧ G.Adj x12 x41)) ((Pr11_13 x42 ∧ G.Adj x12 x42)) ((Pr11_13 x14 ∧ G.Adj x12 x14)) ((Pr11_13 x14 ∧ G.Adj x12 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x12 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x12 x46)) ((Pr11_13 x46 ∧ G.Adj x12 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x12 x47)) ((Pr11_13 x47 ∧ G.Adj x12 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x40 x2)) ((Pr11_13 x2 ∧ G.Adj x40 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x40 x12)) ((Pr11_13 x40 ∧ G.Adj x40 x40)) ((Pr11_13 x41 ∧ G.Adj x40 x41)) ((Pr11_13 x42 ∧ G.Adj x40 x42)) ((Pr11_13 x14 ∧ G.Adj x40 x14)) ((Pr11_13 x14 ∧ G.Adj x40 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x40 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x40 x46)) ((Pr11_13 x46 ∧ G.Adj x40 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x40 x47)) ((Pr11_13 x47 ∧ G.Adj x40 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x41 x2)) ((Pr11_13 x2 ∧ G.Adj x41 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x41 x12)) ((Pr11_13 x40 ∧ G.Adj x41 x40)) ((Pr11_13 x41 ∧ G.Adj x41 x41)) ((Pr11_13 x42 ∧ G.Adj x41 x42)) ((Pr11_13 x14 ∧ G.Adj x41 x14)) ((Pr11_13 x14 ∧ G.Adj x41 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x41 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x41 x46)) ((Pr11_13 x46 ∧ G.Adj x41 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x41 x47)) ((Pr11_13 x47 ∧ G.Adj x41 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x42 x2)) ((Pr11_13 x2 ∧ G.Adj x42 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x42 x12)) ((Pr11_13 x40 ∧ G.Adj x42 x40)) ((Pr11_13 x41 ∧ G.Adj x42 x41)) ((Pr11_13 x42 ∧ G.Adj x42 x42)) ((Pr11_13 x14 ∧ G.Adj x42 x14)) ((Pr11_13 x14 ∧ G.Adj x42 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x42 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x42 x46)) ((Pr11_13 x46 ∧ G.Adj x42 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x42 x47)) ((Pr11_13 x47 ∧ G.Adj x42 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x14 x2)) ((Pr11_13 x2 ∧ G.Adj x14 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x14 x12)) ((Pr11_13 x41 ∧ G.Adj x14 x41)) ((Pr11_13 x42 ∧ G.Adj x14 x42)) ((Pr11_13 x14 ∧ G.Adj x14 x14)) ((Pr11_13 x14 ∧ G.Adj x14 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x14 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x14 x46)) ((Pr11_13 x46 ∧ G.Adj x14 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x14 x47)) ((Pr11_13 x47 ∧ G.Adj x14 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x45 x2)) ((Pr11_13 x2 ∧ G.Adj x45 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x45 x12)) ((Pr11_13 x40 ∧ G.Adj x45 x40)) ((Pr11_13 x41 ∧ G.Adj x45 x41)) ((Pr11_13 x42 ∧ G.Adj x45 x42)) ((Pr11_13 x14 ∧ G.Adj x45 x14)) ((Pr11_13 x14 ∧ G.Adj x45 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x45 x45)) ((Pr11_13 x45 ∧ G.Adj x45 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x45 x46)) ((Pr11_13 x46 ∧ G.Adj x45 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x45 x47)) ((Pr11_13 x47 ∧ G.Adj x45 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x46 x2)) ((Pr11_13 x2 ∧ G.Adj x46 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x46 x12)) ((Pr11_13 x40 ∧ G.Adj x46 x40)) ((Pr11_13 x41 ∧ G.Adj x46 x41)) ((Pr11_13 x42 ∧ G.Adj x46 x42)) ((Pr11_13 x14 ∧ G.Adj x46 x14)) ((Pr11_13 x14 ∧ G.Adj x46 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x46 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x46 x46)) ((Pr11_13 x46 ∧ G.Adj x46 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x46 x47)) ((Pr11_13 x47 ∧ G.Adj x46 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x2 ∧ G.Adj x47 x2)) ((Pr11_13 x2 ∧ G.Adj x47 x2 ∧ x2 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x12 ∧ G.Adj x47 x12)) ((Pr11_13 x40 ∧ G.Adj x47 x40)) ((Pr11_13 x41 ∧ G.Adj x47 x41)) ((Pr11_13 x42 ∧ G.Adj x47 x42)) ((Pr11_13 x14 ∧ G.Adj x47 x14)) ((Pr11_13 x14 ∧ G.Adj x47 x14 ∧ x14 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x45 ∧ G.Adj x47 x45 ∧ x45 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x46 ∧ G.Adj x47 x46)) ((Pr11_13 x46 ∧ G.Adj x47 x46 ∧ x46 ∉ [x2,x12,x40,x41,x42])) ((Pr11_13 x47 ∧ G.Adj x47 x47)) ((Pr11_13 x47 ∧ G.Adj x47 x47 ∧ x47 ∉ [x2,x12,x40,x41,x42])) ((x0 ∉ [x3,x4,x5,x6] ∧ x0 ≠ x0 ∧ x0 ≠ x29)) ((x17 ∉ [x3,x4,x5,x6] ∧ x17 ≠ x0 ∧ x17 ≠ x29)) ((x18 ∉ [x3,x4,x5,x6] ∧ x18 ≠ x0 ∧ x18 ≠ x29)) ((x19 ∉ [x3,x4,x5,x6] ∧ x19 ≠ x0 ∧ x19 ≠ x29)) ((x20 ∉ [x3,x4,x5,x6] ∧ x20 ≠ x0 ∧ x20 ≠ x29)) ((x21 ∉ [x3,x4,x5,x6] ∧ x21 ≠ x0 ∧ x21 ≠ x29)) ((x22 ∉ [x3,x4,x5,x6] ∧ x22 ≠ x0 ∧ x22 ≠ x29)) ((x23 ∉ [x3,x4,x5,x6] ∧ x23 ≠ x0 ∧ x23 ≠ x29)) ((x24 ∉ [x3,x4,x5,x6] ∧ x24 ≠ x0 ∧ x24 ≠ x29)) ((x25 ∉ [x3,x4,x5,x6] ∧ x25 ≠ x0 ∧ x25 ≠ x29)) ((x26 ∉ [x3,x4,x5,x6] ∧ x26 ≠ x0 ∧ x26 ≠ x29)) ((x27 ∉ [x3,x4,x5,x6] ∧ x27 ≠ x0 ∧ x27 ≠ x29)) ((x28 ∉ [x3,x4,x5,x6] ∧ x28 ≠ x0 ∧ x28 ≠ x29)) ((x29 ∉ [x3,x4,x5,x6] ∧ x29 ≠ x0 ∧ x29 ≠ x29))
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
(combine
(combine
(fun z => n0_1 z)
(combine
(fun z => n0_2 z)
(fun z => n0_3 z)))
(combine
(combine
(fun z => n0_4 z)
(fun z => n0_5 z))
(combine
(fun z => n0_6 z)
(fun z => n0_7 z))))
(combine
(combine
(fun z => n0_9 z)
(combine
(fun z => n0_11 z)
(fun z => n0_12 z)))
(combine
(combine
(fun z => n0_13 z)
(fun z => n0_14 z))
(combine
(fun z => z (r0.edge 0 (of_decide_eq_true rfl)))
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r0.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 3 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 3 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 4 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 4 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 5 (of_decide_eq_true rfl))))
(combine
(fun z => r0.ne 5 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 5 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r0.edge 6 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 6 7 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 7 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x49).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => n1_7 z)
(fun z => n1_9 z)))
(combine
(combine
(fun z => n1_11 z)
(fun z => n1_13 z))
(combine
(fun z => z (r1.edge 1 (of_decide_eq_true rfl)))
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r1.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r1.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r1.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r1.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem ((r1.adj x44).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r1.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r1.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n2_7 z))))))
(combine
(combine
(combine
(combine
(fun z => n2_9 z)
(combine
(fun z => n2_11 z)
(fun z => n2_12 z)))
(combine
(combine
(fun z => n2_13 z)
(fun z => n2_14 z))
(combine
(fun z => r2.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r2.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r2.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r2.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r2.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r2.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r2.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r2.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r2.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => n3_7 z)
(fun z => n3_9 z))
(combine
(fun z => n3_11 z)
(fun z => n3_12 z))))
(combine
(combine
(combine
(fun z => n3_13 z)
(fun z => n3_14 z))
(combine
(fun z => r3.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r3.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z (r3.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 3 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r3.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r3.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r3.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r3.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r3.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r3.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r3.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r3.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n4_7 z))))
(combine
(combine
(fun z => n4_9 z)
(combine
(fun z => n4_11 z)
(fun z => n4_12 z)))
(combine
(combine
(fun z => n4_13 z)
(fun z => n4_14 z))
(combine
(fun z => r4.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r4.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r4.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r4.edge 1 (of_decide_eq_true rfl)))
(fun z => r4.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => z (r4.edge 2 (of_decide_eq_true rfl)))
(fun z => r4.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r4.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r4.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r4.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r4.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r4.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r4.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r4.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r4.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r4.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r4.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r4.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r4.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r4.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r4.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r4.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r4.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r4.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r4.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r4.adj x44).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r4.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r4.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r4.adj x49).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => n5_7 z)
(fun z => n5_9 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n5_11 z)
(combine
(fun z => n5_12 z)
(fun z => n5_13 z)))
(combine
(combine
(fun z => n5_14 z)
(fun z => r5.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r5.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r5.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r5.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => r5.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r5.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r5.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r5.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r5.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r5.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r5.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r5.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r5.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r5.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r5.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r5.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r5.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r5.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r5.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r5.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r5.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r5.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r5.adj x49).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => n6_7 z)
(fun z => n6_9 z))))
(combine
(combine
(fun z => n6_11 z)
(combine
(fun z => n6_12 z)
(fun z => n6_13 z)))
(combine
(combine
(fun z => n6_14 z)
(fun z => r6.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r6.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r6.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r6.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r6.edge 1 (of_decide_eq_true rfl)))
(fun z => r6.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r6.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r6.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => r6.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r6.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => z (r6.edge 3 (of_decide_eq_true rfl)))
(fun z => r6.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r6.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r6.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r6.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r6.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r6.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r6.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r6.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r6.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r6.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem ((r6.adj x49).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => n7_12 z)
(fun z => n7_14 z)))
(combine
(combine
(fun z => n9_12 z)
(fun z => n9_14 z))
(combine
(fun z => n11_12 z)
(fun z => n11_14 z))))
(combine
(combine
(fun z => r11.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r11.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r11.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => z (r11.edge 3 (of_decide_eq_true rfl)))
(fun z => r11.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r11.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r11.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r11.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r11.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r11.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r11.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x9).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r11.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r11.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r11.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r11.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem ((r11.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r11.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r11.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r11.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r11.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r11.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r11.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n12_13 z)))
(combine
(combine
(fun z => r12.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r12.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r12.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r12.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r12.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r12.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r12.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem ((r12.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n13_14 z))
(combine
(fun z => r13.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r13.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r13.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => r13.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r13.edge 3 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r13.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r13.edge 4 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r13.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem ((r13.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r13.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r13.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r13.adj x9).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x11).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r13.adj x12).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r13.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r13.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r13.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r13.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r13.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r13.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r13.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r13.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r13.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r13.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x48).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r13.adj x49).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => r14.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r14.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r14.edge 1 (of_decide_eq_true rfl)))
(fun z => r14.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => z (r14.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r14.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r14.adj x11).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r14.adj x41).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => noMem ((r14.adj x42).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r14.adj x44).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => noMem ((r14.adj x46).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r14.adj x47).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => nt3 x12 z d12)
(fun z => nt3 x14 z d14))
(combine
(fun z => nt4 x12 z d12)
(fun z => nt4 x14 z d14))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => nt5 x12 z d12)
(combine
(fun z => nt5 x14 z d14)
(fun z => nt6 x12 z d12)))
(combine
(combine
(fun z => nt6 x14 z d14)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))))))
(combine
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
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
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2)))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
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
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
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
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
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
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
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
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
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
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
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
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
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
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o3 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))))
(combine
(combine
(fun z => noMem (o3 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o3 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o3 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))
(combine
(combine
(fun z => noMem (o3 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o3 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o4 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o4 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o4 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem (o4 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o4 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem (o4 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o5 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o5 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o5 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem (o5 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o5 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o5 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o6 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem (o6 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o6 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))
(combine
(combine
(combine
(fun z => noMem (o6 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o6 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o6 2 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))
(combine
(combine
(fun z => noMem (o6 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o6 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o11 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o11 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(combine
(fun z => noMem (o11 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o11 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o11 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o11 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem (o11 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem (o12 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o13 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o13 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o13 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o13 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o13 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem (o13 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o13 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o14 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr1_1.blockOne x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr1_1.blockOne x7 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x7 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr1_1.blockOne x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x9 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => deny gr2_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr2_2.blockOne x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr2_2.blockOne x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr2_2.blockOne x11 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr2_2.blockOne x11 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => gr2_2.blockOne x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => gr2_2.blockOne x13 z.1 x11 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x0 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr3_3.blockOne x0 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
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
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x17 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr3_3.blockOne x17 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr3_3.blockOne x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr3_3.blockOne x18 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr3_3.blockOne x18 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr3_3.blockOne x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr3_3.blockOne x19 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr3_3.blockOne x19 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => deny gr4_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => gr4_4.blockOne x0 z.1 x20 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => gr4_4.blockOne x0 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr4_4.blockOne x20 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr4_4.blockOne x20 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr4_4.blockOne x20 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr4_4.blockOne x21 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr4_4.blockOne x21 z.1 x20 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr4_4.blockOne x21 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr4_4.blockOne x22 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr4_4.blockOne x22 z.1 x20 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr4_4.blockOne x22 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr5_5.blockOne x0 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr5_5.blockOne x0 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr5_5.blockOne x0 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr5_5.blockOne x23 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr5_5.blockOne x23 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr5_5.blockOne x23 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x24 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr5_5.blockOne x24 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr5_5.blockOne x25 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr5_5.blockOne x25 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr5_5.blockOne x25 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr6_6.blockOne x0 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => gr6_6.blockOne x0 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => gr6_6.blockOne x26 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => gr6_6.blockOne x26 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr6_6.blockOne x27 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(combine
(fun z => gr6_6.blockOne x27 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => gr6_6.blockOne x27 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2) allZ))))))))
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
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x28 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr6_6.blockOne x28 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => gr6_6.blockOne x28 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr6_6.blockOne x29 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => gr6_6.blockOne x29 z.1 x26 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ)))))))
(combine
(fun z => deny gr14_14.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr14_14.blockOne x13 z.1 x48 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr14_14.blockOne x48 z.1 x13 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr14_14.blockOne x48 z.1 x49 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr14_14.blockOne x49 z.1 x13 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr14_14.blockOne x49 z.1 x48 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr3_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => gr3_4.block x0 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_4.block x0 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr3_4.block x0 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => gr3_4.outside x17 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(fun z => gr3_4.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_4.block x18 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_4.block x18 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_4.block x18 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr3_4.block x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_4.block x19 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_4.block x19 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))))
(combine
(combine
(combine
(fun z => gr3_4.outside x20 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_4.block x20 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr3_4.block x21 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_4.block x21 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr3_4.block x21 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr3_4.block x21 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_4.block x22 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr3_4.block x22 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_4.block x22 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => deny gr3_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr3_5.block x0 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_5.block x0 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_5.block x0 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr3_5.outside x17 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr3_5.block x17 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_5.outside x18 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))))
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => gr3_5.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr3_5.block x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_5.block x19 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr3_5.block x19 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr3_5.block x19 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => gr3_5.outside x23 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => gr3_5.block x24 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr3_5.block x24 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_5.block x25 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr3_5.block x25 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr3_5.block x25 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr3_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr3_6.block x0 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x0 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr3_6.block x0 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x0 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr3_6.block x0 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_6.block x17 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr3_6.block x17 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x17 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr3_6.block x17 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.outside x18 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_6.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.outside x19 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr3_6.block x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr3_6.block x19 z.1 x27 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_6.block x19 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x19 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(fun z => gr3_6.outside x26 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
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
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr3_6.block x27 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x27 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => gr3_6.block x27 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_6.block x27 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr3_6.block x28 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x28 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr3_6.block x28 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x28 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr3_6.block x29 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_6.block x29 z.1 x17 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr3_6.block x29 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => deny gr4_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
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
(combine
(fun z => gr4_5.block x0 z.1 x20 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr4_5.block x0 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr4_5.outside x20 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_5.block x20 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr4_5.outside x21 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => gr4_5.block x21 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr4_5.block x21 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_5.block x22 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr4_5.block x22 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr4_5.block x22 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => gr4_5.outside x23 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr4_5.block x23 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr4_5.outside x24 z.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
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
(fun z => gr4_5.block x24 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr4_5.block x24 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr4_5.block x25 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr4_5.block x25 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr4_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr4_6.block x0 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr4_6.block x0 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr4_6.block x0 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr4_6.block x0 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr4_6.block x20 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr4_6.outside x21 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_6.block x21 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => gr4_6.outside x22 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr4_6.block x22 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr4_6.block x22 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr4_6.outside x26 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_6.block x26 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr4_6.outside x27 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_6.block x27 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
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
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_6.block x28 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr4_6.block x28 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_6.block x29 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr4_6.block x29 z.1 x26 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => deny gr5_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_6.block x0 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr5_6.block x0 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_6.block x23 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr5_6.block x23 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr5_6.outside x24 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_6.block x24 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr5_6.block x24 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr5_6.outside x25 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr5_6.block x25 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr5_6.block x25 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr5_6.block x25 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr5_6.block x26 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr5_6.block x26 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr5_6.outside x27 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr5_6.block x27 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr5_6.block x27 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr5_6.outside x28 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr5_6.block x28 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr5_6.block x28 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr5_6.block x28 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr5_6.block x28 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_6.block x29 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr5_6.block x29 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr5_6.block x29 z.1 x24 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr5_6.block x29 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => deny gr11_13.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr11_13.block x2 z.1 x40 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr11_13.block x12 z.1 x40 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => gr11_13.block x40 z.1 x40 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x40 z.1 x46 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr11_13.outside x41 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => gr11_13.block x41 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x41 z.1 x40 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr11_13.block x41 z.1 x42 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x41 z.1 x46 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr11_13.block x41 z.1 x47 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => gr11_13.outside x42 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr11_13.block x42 z.1 x40 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x42 z.1 x41 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr11_13.block x42 z.1 x46 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x42 z.1 x47 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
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
(fun z => gr11_13.block x14 z.1 x40 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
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
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr11_13.block x45 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr11_13.block x45 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x45 z.1 x46 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr11_13.outside x46 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr11_13.block x46 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x46 z.1 x40 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr11_13.block x46 z.1 x41 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x46 z.1 x42 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr11_13.outside x47 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => gr11_13.block x47 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x47 z.1 x41 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr11_13.block x47 z.1 x42 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr11_13.block x47 z.1 x14 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(fun z => deny ((r3.add (r4.add (r5.add r6.span))).exit c (by simp) (by change 4 + 2 < n; omega) x0 x29) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 z.2)))))))))))))
end NineQuarters
