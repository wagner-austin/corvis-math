import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatBothAB (include_str "CaseBothAB.cnf") (include_str "CaseBothAB.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeBothAB (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Fin n)
    (d0 : G.degree x0 = 5)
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
    (n0_12 : x0 ≠ x12)
    (n0_13 : x0 ≠ x13)
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (a1_6 : G.Adj x1 x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (n1_11 : x1 ≠ x11)
    (n1_12 : x1 ≠ x12)
    (n1_13 : x1 ≠ x13)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (a2_5 : G.Adj x2 x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (a2_7 : G.Adj x2 x7)
    (n2_8 : x2 ≠ x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (n2_11 : x2 ≠ x11)
    (n2_12 : x2 ≠ x12)
    (n2_13 : x2 ≠ x13)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (n3_10 : x3 ≠ x10)
    (n3_11 : x3 ≠ x11)
    (n3_12 : x3 ≠ x12)
    (n3_13 : x3 ≠ x13)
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
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 6)
    (n6_8 : x6 ≠ x8)
    (a6_8 : G.Adj x6 x8)
    (n6_9 : x6 ≠ x9)
    (a6_9 : G.Adj x6 x9)
    (n6_10 : x6 ≠ x10)
    (a6_10 : G.Adj x6 x10)
    (n6_11 : x6 ≠ x11)
    (n6_12 : x6 ≠ x12)
    (n6_13 : x6 ≠ x13)
    (d7 : G.degree x7 = 6)
    (n7_8 : x7 ≠ x8)
    (n7_9 : x7 ≠ x9)
    (n7_10 : x7 ≠ x10)
    (n7_11 : x7 ≠ x11)
    (a7_11 : G.Adj x7 x11)
    (n7_12 : x7 ≠ x12)
    (n7_13 : x7 ≠ x13)
    (d8 : G.degree x8 = 3)
    (n8_9 : x8 ≠ x9)
    (n8_10 : x8 ≠ x10)
    (n8_12 : x8 ≠ x12)
    (n8_13 : x8 ≠ x13)
    (d9 : G.degree x9 = 3)
    (n9_10 : x9 ≠ x10)
    (n9_12 : x9 ≠ x12)
    (n9_13 : x9 ≠ x13)
    (d10 : G.degree x10 = 3)
    (n10_12 : x10 ≠ x12)
    (n10_13 : x10 ≠ x13)
    (d11 : G.degree x11 = 3)
    (n11_12 : x11 ≠ x12)
    (a11_12 : G.Adj x11 x12)
    (n11_13 : x11 ≠ x13)
    (a11_13 : G.Adj x11 x13)
    (d12 : G.degree x12 = 4)
    (n12_13 : x12 ≠ x13)
    (d13 : G.degree x13 = 5)
    (off0 : ¬ G.Adj x1 x3)
    (off1 : ¬ G.Adj x1 x4)
    (off2 : ¬ G.Adj x2 x3)
    (off3 : ¬ G.Adj x2 x4)
    (off4 : ¬ G.Adj x3 x4)
    (off5 : ¬ G.Adj x4 x5)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt2 : ∀ t, G.Adj x2 t → G.degree t ≠ 3)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    : False := by
  have a7_12 := degree_three_triangle (by omega) h.one d11 a7_11.symm a11_12 n7_12
  have a7_13 := degree_three_triangle (by omega) h.one d11 a7_11.symm a11_13 n7_13
  have a12_13 := degree_three_triangle (by omega) h.one d11 a11_12 a11_13 n12_13
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [x6] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x5,x6] [x3,x4] 0 d1 (by simp [n0_2,n0_5,n0_6,n0_2.symm,n2_5,n2_6,n0_5.symm,n2_5.symm,n5_6,n0_6.symm,n2_6.symm,n5_6.symm]) (by simp [n3_4]) (by simp [a0_1.symm,a1_2,a1_5,a1_6])
  obtain rfl := len0 len0x
  change Row G x1 [x0,x2,x5,x6] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x5,x7] [x3,x4,x6] 0 d2 (by simp [n0_1,n0_5,n0_7,n0_1.symm,n1_5,n1_7,n0_5.symm,n1_5.symm,n5_7,n0_7.symm,n1_7.symm,n5_7.symm]) (by simp [n3_4,n3_6,n4_6]) (by simp [a0_2.symm,a1_2.symm,a2_5,a2_7])
  obtain rfl := len0 len0x
  change Row G x2 [x0,x1,x5,x7] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5] [x1,x2,x4,x6] 2 d3 (by simp [n0_5,n0_5.symm]) (by simp [n1_2,n1_4,n1_6,n2_4,n2_6,n4_6]) (by simp [a0_3.symm,a3_5])
  obtain ⟨x14,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x15,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x5,x14,x15] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x16,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x17,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x18,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x16,x17,x18] at r4
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1,x8,x9,x10] [x0,x2,x3,x4,x5] 2 d6 (by simp [n1_8,n1_9,n1_10,n1_8.symm,n8_9,n8_10,n1_9.symm,n8_9.symm,n9_10,n1_10.symm,n8_10.symm,n9_10.symm]) (by simp [n0_2,n0_3,n0_4,n0_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a1_6.symm,a6_8,a6_9,a6_10])
  obtain ⟨x19,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x20,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x1,x8,x9,x10,x19,x20] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x2,x11,x12,x13] [x0,x1,x3,x4,x5,x6] 2 d7 (by simp [n2_11,n2_12,n2_13,n2_11.symm,n11_12,n11_13,n2_12.symm,n11_12.symm,n12_13,n2_13.symm,n11_13.symm,n12_13.symm]) (by simp [n0_1,n0_3,n0_4,n0_5,n0_6,n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a2_7.symm,a7_11,a7_12,a7_13])
  obtain ⟨x21,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x22,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x2,x11,x12,x13,x21,x22] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x6] [x0,x1,x2,x3,x4,x5] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_8.symm])
  obtain ⟨x23,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x24,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x6,x23,x24] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x6] [x0,x1,x2,x3,x4,x5] 2 d9 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_9.symm])
  obtain ⟨x25,l9t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x26,l9t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x9 [x6,x25,x26] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x6] [x0,x1,x2,x3,x4,x5] 2 d10 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_10.symm])
  obtain ⟨x27,l10t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x28,l10t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x10 [x6,x27,x28] at r10
  obtain ⟨l11,len0x,r11,o11⟩ := sortedRow x11 [x7,x12,x13] [x0,x1,x2,x3,x4,x5,x6] 0 d11 (by simp [n7_12,n7_13,n7_12.symm,n12_13,n7_13.symm,n12_13.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a7_11.symm,a11_12,a11_13])
  obtain rfl := len0 len0x
  change Row G x11 [x7,x12,x13] at r11
  obtain ⟨l12,len0x,r12,o12⟩ := sortedRow x12 [x11,x7,x13] [x0,x1,x2,x3,x4,x5,x6] 1 d12 (by simp [n7_11.symm,n11_13,n7_11,n7_13,n11_13.symm,n7_13.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a11_12.symm,a7_12.symm,a12_13])
  obtain ⟨x29,l12t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x12 [x11,x7,x13,x29] at r12
  obtain ⟨l13,len0x,r13,o13⟩ := sortedRow x13 [x11,x7,x12] [x0,x1,x2,x3,x4,x5,x6] 2 d13 (by simp [n7_11.symm,n11_12,n7_11,n7_12,n11_12.symm,n7_12.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a11_13.symm,a7_13.symm,a12_13.symm])
  obtain ⟨x30,l13t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x31,l13t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x13 [x11,x7,x12,x30,x31] at r13
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  obtain ⟨Pr6_10,gr6_10⟩ := r6.ringPair r10 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_11,gr7_11⟩ := r7.ringPair r11 hn c h (by omega)
  obtain ⟨Pr7_12,gr7_12⟩ := r7.ringPair r12 hn c h (by omega)
  obtain ⟨Pr7_13,gr7_13⟩ := r7.ringPair r13 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  obtain ⟨Pr11_11,gr11_11⟩ := r11.ring hn h (by omega)
  obtain ⟨Pr11_12,gr11_12⟩ := r11.ringPair r12 hn c h (by omega)
  obtain ⟨Pr11_13,gr11_13⟩ := r11.ringPair r13 hn c h (by omega)
  obtain ⟨Pr12_12,gr12_12⟩ := r12.ring hn h (by omega)
  obtain ⟨Pr12_13,gr12_13⟩ := r12.ringPair r13 hn c h (by omega)
  obtain ⟨Pr13_13,gr13_13⟩ := r13.ring hn h (by omega)
  have bad := unsatBothAB (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x7) (x0 = x11) (x0 = x12) (x0 = x13) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x5) (G.Adj x0 x2) (x2 = x3) (x2 = x4) (x2 = x5) (G.Adj x0 x3) (x3 = x5) (G.Adj x0 x4) (x4 = x5) (G.Adj x0 x5) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (x5 = x12) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (x1 = x11) (G.Adj x1 x5) (G.Adj x1 x1) (G.Adj x1 x3) (G.Adj x1 x4) (G.Adj x1 x7) (x6 = x7) (G.Adj x1 x13) (x6 = x13) (x2 = x8) (x2 = x9) (x2 = x10) (G.Adj x2 x2) (G.Adj x2 x3) (G.Adj x2 x4) (G.Adj x2 x12) (x7 = x12) (G.Adj x2 x13) (x7 = x13) (G.Adj x2 x21) (x0 = x21) (x1 = x21) (x5 = x21) (x7 = x21) (G.Adj x2 x22) (x0 = x22) (x1 = x22) (x5 = x22) (x7 = x22) (G.Adj x2 x30) (x0 = x30) (x1 = x30) (x5 = x30) (x7 = x30) (x3 = x8) (x3 = x9) (x3 = x10) (x3 = x11) (G.Adj x3 x5) (G.Adj x6 x19) (G.Adj x2 x6) (x2 = x19) (x2 = x20) (G.Adj x3 x6) (x3 = x19) (x3 = x20) (G.Adj x5 x6) (x5 = x8) (x5 = x9) (x5 = x10) (x5 = x19) (x5 = x20) (G.Adj x6 x12) (x8 = x12) (x9 = x12) (x10 = x12) (x12 = x19) (x12 = x20) (G.Adj x6 x13) (x8 = x13) (x9 = x13) (x10 = x13) (x13 = x19) (x13 = x20) (x7 = x11) (x11 = x12) (x11 = x13) (x11 = x21) (x11 = x22) (G.Adj x7 x12) (x12 = x13) (x12 = x21) (x12 = x22) (G.Adj x7 x13) (x13 = x21) (x13 = x22) (G.Adj x7 x21) (x21 = x22) (G.Adj x7 x22) (G.Adj x3 x7) (x3 = x21) (x3 = x22) (G.Adj x7 x29) (x2 = x29) (x11 = x29) (x12 = x29) (x13 = x29) (x21 = x29) (x22 = x29) (G.Adj x7 x30) (x2 = x30) (x11 = x30) (x12 = x30) (x13 = x30) (x21 = x30) (x22 = x30) (G.Adj x7 x31) (x2 = x31) (x11 = x31) (x12 = x31) (x13 = x31) (x21 = x31) (x22 = x31) (G.Adj x2 x11) (G.Adj x11 x11) (G.Adj x11 x21) (G.Adj x11 x22) (G.Adj x11 x29) (x7 = x29) (G.Adj x11 x30) (G.Adj x11 x31) (x7 = x31) (G.Adj x12 x29) (x0 = x29) (G.Adj x1 x12) (x1 = x29) (G.Adj x3 x12) (x3 = x29) (G.Adj x12 x21) (G.Adj x12 x22) (G.Adj x12 x30) (x29 = x30) (G.Adj x12 x31) (x29 = x31) (G.Adj x13 x30) (x30 = x31) (G.Adj x13 x31) (x0 = x31) (x1 = x31) (G.Adj x3 x13) (x3 = x30) (x3 = x31) (G.Adj x13 x21) (G.Adj x13 x22) (G.Adj x13 x29) (G.Adj x3 x4) (G.Adj x4 x5) (G.Adj x0 x8) (G.Adj x0 x9) (G.Adj x0 x10) (x0 = x0) (G.Adj x0 x19) (x4 = x19) (x1 = x1) (x2 = x2) (x3 = x3) (G.Adj x3 x3) (x4 = x4) (G.Adj x4 x4) (x5 = x5) (G.Adj x5 x5) (x6 = x6) (G.Adj x6 x6) (x0 = x19) (x7 = x7) (G.Adj x7 x7) (x11 = x11) (x12 = x12) (G.Adj x12 x12) (x13 = x13) (G.Adj x13 x13) (x21 = x21) (G.Adj x21 x21) (G.Adj x21 x30) (x22 = x22) (G.Adj x22 x22) (G.Adj x22 x31) (x29 = x29) (G.Adj x21 x29) (G.Adj x29 x30) (G.Adj x22 x29) (G.Adj x29 x29) (G.Adj x29 x31) (x30 = x30) (G.Adj x30 x30) (x31 = x31) (G.Adj x31 x31) (Pr0_1 x1) (Pr0_1 x2) (Pr0_1 x3) (Pr0_1 x4) (Pr0_1 x5) (Pr0_1 x0) (Pr0_1 x6) ((Pr0_1 x1 ∧ G.Adj x2 x1)) ((Pr0_1 x2 ∧ G.Adj x2 x2)) ((Pr0_1 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x2 x3)) ((Pr0_1 x4 ∧ G.Adj x2 x4)) ((Pr0_1 x0 ∧ G.Adj x2 x0)) ((Pr0_1 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x2 x6)) ((Pr0_1 x6 ∧ G.Adj x2 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x3 x1)) ((Pr0_1 x2 ∧ G.Adj x3 x2)) ((Pr0_1 x2 ∧ G.Adj x3 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x3 x3)) ((Pr0_1 x4 ∧ G.Adj x3 x4)) ((Pr0_1 x0 ∧ G.Adj x3 x0)) ((Pr0_1 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x3 x6)) ((Pr0_1 x6 ∧ G.Adj x3 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x4 x1)) ((Pr0_1 x2 ∧ G.Adj x4 x2)) ((Pr0_1 x2 ∧ G.Adj x4 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x4 x3)) ((Pr0_1 x4 ∧ G.Adj x4 x4)) ((Pr0_1 x5 ∧ G.Adj x4 x5)) ((Pr0_1 x5 ∧ G.Adj x4 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x4 x0)) ((Pr0_1 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x5 x1)) ((Pr0_1 x2 ∧ G.Adj x5 x2)) ((Pr0_1 x2 ∧ G.Adj x5 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x4 ∧ G.Adj x5 x4)) ((Pr0_1 x5 ∧ G.Adj x5 x5)) ((Pr0_1 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x5 x0)) ((Pr0_1 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x5 x6)) ((Pr0_1 x6 ∧ G.Adj x5 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x6 x1)) ((Pr0_1 x2 ∧ G.Adj x6 x2)) ((Pr0_1 x2 ∧ G.Adj x6 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x6 x3)) ((Pr0_1 x4 ∧ G.Adj x6 x4)) ((Pr0_1 x0 ∧ G.Adj x6 x0)) ((Pr0_1 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x6 x6)) ((Pr0_1 x6 ∧ G.Adj x6 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) (Pr0_2 x1) (Pr0_2 x2) (Pr0_2 x3) (Pr0_2 x4) (Pr0_2 x5) (Pr0_2 x0) (Pr0_2 x7) ((Pr0_2 x1 ∧ G.Adj x1 x1)) ((Pr0_2 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x1 x2)) ((Pr0_2 x3 ∧ G.Adj x1 x3)) ((Pr0_2 x4 ∧ G.Adj x1 x4)) ((Pr0_2 x0 ∧ G.Adj x1 x0)) ((Pr0_2 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x1 x7)) ((Pr0_2 x7 ∧ G.Adj x1 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x3 x1)) ((Pr0_2 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x3 x2)) ((Pr0_2 x3 ∧ G.Adj x3 x3)) ((Pr0_2 x4 ∧ G.Adj x3 x4)) ((Pr0_2 x0 ∧ G.Adj x3 x0)) ((Pr0_2 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x3 x7)) ((Pr0_2 x7 ∧ G.Adj x3 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x4 x1)) ((Pr0_2 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x4 x2)) ((Pr0_2 x3 ∧ G.Adj x4 x3)) ((Pr0_2 x4 ∧ G.Adj x4 x4)) ((Pr0_2 x5 ∧ G.Adj x4 x5)) ((Pr0_2 x5 ∧ G.Adj x4 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x0 ∧ G.Adj x4 x0)) ((Pr0_2 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x5 x2)) ((Pr0_2 x3 ∧ G.Adj x5 x3)) ((Pr0_2 x4 ∧ G.Adj x5 x4)) ((Pr0_2 x5 ∧ G.Adj x5 x5)) ((Pr0_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x0 ∧ G.Adj x5 x0)) ((Pr0_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x5 x7)) ((Pr0_2 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x7 x1)) ((Pr0_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x7 x2)) ((Pr0_2 x3 ∧ G.Adj x7 x3)) ((Pr0_2 x4 ∧ G.Adj x7 x4)) ((Pr0_2 x0 ∧ G.Adj x7 x0)) ((Pr0_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x7 x7)) ((Pr0_2 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) (Pr7_11 x2) (Pr7_11 x11) (Pr7_11 x12) (Pr7_11 x13) (Pr7_11 x21) (Pr7_11 x22) (Pr7_11 x7) ((Pr7_11 x2 ∧ G.Adj x2 x2)) ((Pr7_11 x11 ∧ G.Adj x2 x11)) ((Pr7_11 x12 ∧ G.Adj x2 x12)) ((Pr7_11 x12 ∧ G.Adj x2 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x13 ∧ G.Adj x2 x13)) ((Pr7_11 x13 ∧ G.Adj x2 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x21 ∧ G.Adj x2 x21)) ((Pr7_11 x7 ∧ G.Adj x2 x7)) ((Pr7_11 x7 ∧ G.Adj x2 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x2 ∧ G.Adj x12 x2)) ((Pr7_11 x11 ∧ G.Adj x12 x11)) ((Pr7_11 x12 ∧ G.Adj x12 x12)) ((Pr7_11 x12 ∧ G.Adj x12 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x21 ∧ G.Adj x12 x21)) ((Pr7_11 x22 ∧ G.Adj x12 x22)) ((Pr7_11 x7 ∧ G.Adj x12 x7)) ((Pr7_11 x7 ∧ G.Adj x12 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x2 ∧ G.Adj x13 x2)) ((Pr7_11 x11 ∧ G.Adj x13 x11)) ((Pr7_11 x12 ∧ G.Adj x13 x12)) ((Pr7_11 x12 ∧ G.Adj x13 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x13 ∧ G.Adj x13 x13)) ((Pr7_11 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x21 ∧ G.Adj x13 x21)) ((Pr7_11 x7 ∧ G.Adj x13 x7)) ((Pr7_11 x7 ∧ G.Adj x13 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x2 ∧ G.Adj x21 x2)) ((Pr7_11 x11 ∧ G.Adj x21 x11)) ((Pr7_11 x12 ∧ G.Adj x21 x12)) ((Pr7_11 x12 ∧ G.Adj x21 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x13 ∧ G.Adj x21 x13)) ((Pr7_11 x13 ∧ G.Adj x21 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x21 ∧ G.Adj x21 x21)) ((Pr7_11 x22 ∧ G.Adj x21 x22)) ((Pr7_11 x7 ∧ G.Adj x21 x7)) ((Pr7_11 x7 ∧ G.Adj x21 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x2 ∧ G.Adj x22 x2)) ((Pr7_11 x11 ∧ G.Adj x22 x11)) ((Pr7_11 x12 ∧ G.Adj x22 x12)) ((Pr7_11 x12 ∧ G.Adj x22 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x13 ∧ G.Adj x22 x13)) ((Pr7_11 x13 ∧ G.Adj x22 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_11 x21 ∧ G.Adj x22 x21)) ((Pr7_11 x22 ∧ G.Adj x22 x22)) ((Pr7_11 x7 ∧ G.Adj x22 x7)) ((Pr7_11 x7 ∧ G.Adj x22 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) (Pr7_12 x2) (Pr7_12 x11) (Pr7_12 x12) (Pr7_12 x13) (Pr7_12 x21) (Pr7_12 x22) (Pr7_12 x7) (Pr7_12 x29) ((Pr7_12 x2 ∧ G.Adj x2 x2)) ((Pr7_12 x11 ∧ G.Adj x2 x11)) ((Pr7_12 x11 ∧ G.Adj x2 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x12 ∧ G.Adj x2 x12)) ((Pr7_12 x13 ∧ G.Adj x2 x13)) ((Pr7_12 x13 ∧ G.Adj x2 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x21 ∧ G.Adj x2 x21)) ((Pr7_12 x7 ∧ G.Adj x2 x7)) ((Pr7_12 x7 ∧ G.Adj x2 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x29 ∧ G.Adj x2 x29 ∧ x29 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x2 ∧ G.Adj x11 x2)) ((Pr7_12 x11 ∧ G.Adj x11 x11)) ((Pr7_12 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x12 ∧ G.Adj x11 x12)) ((Pr7_12 x21 ∧ G.Adj x11 x21)) ((Pr7_12 x22 ∧ G.Adj x11 x22)) ((Pr7_12 x7 ∧ G.Adj x11 x7)) ((Pr7_12 x7 ∧ G.Adj x11 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x29 ∧ G.Adj x11 x29)) ((Pr7_12 x29 ∧ G.Adj x11 x29 ∧ x29 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x2 ∧ G.Adj x13 x2)) ((Pr7_12 x11 ∧ G.Adj x13 x11)) ((Pr7_12 x11 ∧ G.Adj x13 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x12 ∧ G.Adj x13 x12)) ((Pr7_12 x13 ∧ G.Adj x13 x13)) ((Pr7_12 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x21 ∧ G.Adj x13 x21)) ((Pr7_12 x22 ∧ G.Adj x13 x22)) ((Pr7_12 x7 ∧ G.Adj x13 x7)) ((Pr7_12 x7 ∧ G.Adj x13 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x29 ∧ G.Adj x13 x29 ∧ x29 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x2 ∧ G.Adj x21 x2)) ((Pr7_12 x11 ∧ G.Adj x21 x11)) ((Pr7_12 x11 ∧ G.Adj x21 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x12 ∧ G.Adj x21 x12)) ((Pr7_12 x13 ∧ G.Adj x21 x13)) ((Pr7_12 x13 ∧ G.Adj x21 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x21 ∧ G.Adj x21 x21)) ((Pr7_12 x7 ∧ G.Adj x21 x7)) ((Pr7_12 x7 ∧ G.Adj x21 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x29 ∧ G.Adj x21 x29 ∧ x29 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x2 ∧ G.Adj x22 x2)) ((Pr7_12 x11 ∧ G.Adj x22 x11)) ((Pr7_12 x11 ∧ G.Adj x22 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x12 ∧ G.Adj x22 x12)) ((Pr7_12 x13 ∧ G.Adj x22 x13)) ((Pr7_12 x13 ∧ G.Adj x22 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x22 ∧ G.Adj x22 x22)) ((Pr7_12 x7 ∧ G.Adj x22 x7)) ((Pr7_12 x7 ∧ G.Adj x22 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x29 ∧ G.Adj x22 x29 ∧ x29 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x2 ∧ G.Adj x29 x2)) ((Pr7_12 x11 ∧ G.Adj x29 x11)) ((Pr7_12 x11 ∧ G.Adj x29 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x12 ∧ G.Adj x29 x12)) ((Pr7_12 x13 ∧ G.Adj x29 x13)) ((Pr7_12 x13 ∧ G.Adj x29 x13 ∧ x13 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x21 ∧ G.Adj x29 x21)) ((Pr7_12 x22 ∧ G.Adj x29 x22)) ((Pr7_12 x7 ∧ G.Adj x29 x7)) ((Pr7_12 x7 ∧ G.Adj x29 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_12 x29 ∧ G.Adj x29 x29)) ((Pr7_12 x29 ∧ G.Adj x29 x29 ∧ x29 ∉ [x2,x11,x12,x13,x21,x22])) (Pr7_13 x2) (Pr7_13 x11) (Pr7_13 x12) (Pr7_13 x13) (Pr7_13 x21) (Pr7_13 x22) (Pr7_13 x7) (Pr7_13 x30) (Pr7_13 x31) ((Pr7_13 x2 ∧ G.Adj x2 x2)) ((Pr7_13 x11 ∧ G.Adj x2 x11)) ((Pr7_13 x11 ∧ G.Adj x2 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x12 ∧ G.Adj x2 x12)) ((Pr7_13 x12 ∧ G.Adj x2 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x13 ∧ G.Adj x2 x13)) ((Pr7_13 x21 ∧ G.Adj x2 x21)) ((Pr7_13 x22 ∧ G.Adj x2 x22)) ((Pr7_13 x7 ∧ G.Adj x2 x7)) ((Pr7_13 x7 ∧ G.Adj x2 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x30 ∧ G.Adj x2 x30 ∧ x30 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x31 ∧ G.Adj x2 x31 ∧ x31 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x2 ∧ G.Adj x11 x2)) ((Pr7_13 x11 ∧ G.Adj x11 x11)) ((Pr7_13 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x13 ∧ G.Adj x11 x13)) ((Pr7_13 x21 ∧ G.Adj x11 x21)) ((Pr7_13 x22 ∧ G.Adj x11 x22)) ((Pr7_13 x7 ∧ G.Adj x11 x7)) ((Pr7_13 x7 ∧ G.Adj x11 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x30 ∧ G.Adj x11 x30)) ((Pr7_13 x30 ∧ G.Adj x11 x30 ∧ x30 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x31 ∧ G.Adj x11 x31)) ((Pr7_13 x31 ∧ G.Adj x11 x31 ∧ x31 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x2 ∧ G.Adj x12 x2)) ((Pr7_13 x11 ∧ G.Adj x12 x11)) ((Pr7_13 x11 ∧ G.Adj x12 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x12 ∧ G.Adj x12 x12)) ((Pr7_13 x12 ∧ G.Adj x12 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x13 ∧ G.Adj x12 x13)) ((Pr7_13 x21 ∧ G.Adj x12 x21)) ((Pr7_13 x22 ∧ G.Adj x12 x22)) ((Pr7_13 x7 ∧ G.Adj x12 x7)) ((Pr7_13 x7 ∧ G.Adj x12 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x30 ∧ G.Adj x12 x30)) ((Pr7_13 x30 ∧ G.Adj x12 x30 ∧ x30 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x31 ∧ G.Adj x12 x31)) ((Pr7_13 x31 ∧ G.Adj x12 x31 ∧ x31 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x2 ∧ G.Adj x21 x2)) ((Pr7_13 x11 ∧ G.Adj x21 x11)) ((Pr7_13 x11 ∧ G.Adj x21 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x12 ∧ G.Adj x21 x12)) ((Pr7_13 x12 ∧ G.Adj x21 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x13 ∧ G.Adj x21 x13)) ((Pr7_13 x21 ∧ G.Adj x21 x21)) ((Pr7_13 x22 ∧ G.Adj x21 x22)) ((Pr7_13 x7 ∧ G.Adj x21 x7)) ((Pr7_13 x7 ∧ G.Adj x21 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x30 ∧ G.Adj x21 x30 ∧ x30 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x31 ∧ G.Adj x21 x31 ∧ x31 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x2 ∧ G.Adj x22 x2)) ((Pr7_13 x11 ∧ G.Adj x22 x11)) ((Pr7_13 x11 ∧ G.Adj x22 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x12 ∧ G.Adj x22 x12)) ((Pr7_13 x12 ∧ G.Adj x22 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x13 ∧ G.Adj x22 x13)) ((Pr7_13 x21 ∧ G.Adj x22 x21)) ((Pr7_13 x22 ∧ G.Adj x22 x22)) ((Pr7_13 x7 ∧ G.Adj x22 x7)) ((Pr7_13 x7 ∧ G.Adj x22 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x30 ∧ G.Adj x22 x30 ∧ x30 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x31 ∧ G.Adj x22 x31 ∧ x31 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x2 ∧ G.Adj x30 x2)) ((Pr7_13 x11 ∧ G.Adj x30 x11)) ((Pr7_13 x11 ∧ G.Adj x30 x11 ∧ x11 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x12 ∧ G.Adj x30 x12)) ((Pr7_13 x12 ∧ G.Adj x30 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x13 ∧ G.Adj x30 x13)) ((Pr7_13 x21 ∧ G.Adj x30 x21)) ((Pr7_13 x22 ∧ G.Adj x30 x22)) ((Pr7_13 x7 ∧ G.Adj x30 x7)) ((Pr7_13 x7 ∧ G.Adj x30 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x30 ∧ G.Adj x30 x30)) ((Pr7_13 x30 ∧ G.Adj x30 x30 ∧ x30 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x31 ∧ G.Adj x30 x31 ∧ x31 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x2 ∧ G.Adj x31 x2)) ((Pr7_13 x12 ∧ G.Adj x31 x12)) ((Pr7_13 x12 ∧ G.Adj x31 x12 ∧ x12 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x13 ∧ G.Adj x31 x13)) ((Pr7_13 x21 ∧ G.Adj x31 x21)) ((Pr7_13 x22 ∧ G.Adj x31 x22)) ((Pr7_13 x7 ∧ G.Adj x31 x7)) ((Pr7_13 x7 ∧ G.Adj x31 x7 ∧ x7 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x30 ∧ G.Adj x31 x30 ∧ x30 ∉ [x2,x11,x12,x13,x21,x22])) ((Pr7_13 x31 ∧ G.Adj x31 x31)) ((Pr7_13 x31 ∧ G.Adj x31 x31 ∧ x31 ∉ [x2,x11,x12,x13,x21,x22])) (Pr11_12 x7) (Pr11_12 x12) (Pr11_12 x13) (Pr11_12 x11) (Pr11_12 x29) ((Pr11_12 x7 ∧ G.Adj x7 x7)) ((Pr11_12 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x7,x12,x13])) ((Pr11_12 x13 ∧ G.Adj x7 x13)) ((Pr11_12 x13 ∧ G.Adj x7 x13 ∧ x13 ∉ [x7,x12,x13])) ((Pr11_12 x11 ∧ G.Adj x7 x11)) ((Pr11_12 x11 ∧ G.Adj x7 x11 ∧ x11 ∉ [x7,x12,x13])) ((Pr11_12 x29 ∧ G.Adj x7 x29)) ((Pr11_12 x29 ∧ G.Adj x7 x29 ∧ x29 ∉ [x7,x12,x13])) ((Pr11_12 x12 ∧ G.Adj x13 x12)) ((Pr11_12 x13 ∧ G.Adj x13 x13)) ((Pr11_12 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x7,x12,x13])) ((Pr11_12 x11 ∧ G.Adj x13 x11)) ((Pr11_12 x11 ∧ G.Adj x13 x11 ∧ x11 ∉ [x7,x12,x13])) ((Pr11_12 x29 ∧ G.Adj x13 x29)) ((Pr11_12 x29 ∧ G.Adj x13 x29 ∧ x29 ∉ [x7,x12,x13])) ((Pr11_12 x12 ∧ G.Adj x29 x12)) ((Pr11_12 x13 ∧ G.Adj x29 x13)) ((Pr11_12 x13 ∧ G.Adj x29 x13 ∧ x13 ∉ [x7,x12,x13])) ((Pr11_12 x11 ∧ G.Adj x29 x11)) ((Pr11_12 x11 ∧ G.Adj x29 x11 ∧ x11 ∉ [x7,x12,x13])) ((Pr11_12 x29 ∧ G.Adj x29 x29)) ((Pr11_12 x29 ∧ G.Adj x29 x29 ∧ x29 ∉ [x7,x12,x13])) (Pr12_13 x11) (Pr12_13 x7) (Pr12_13 x13) (Pr12_13 x29) (Pr12_13 x12) (Pr12_13 x30) (Pr12_13 x31) ((Pr12_13 x11 ∧ G.Adj x11 x11)) ((Pr12_13 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x11,x7,x13,x29])) ((Pr12_13 x13 ∧ G.Adj x11 x13)) ((Pr12_13 x29 ∧ G.Adj x11 x29)) ((Pr12_13 x12 ∧ G.Adj x11 x12)) ((Pr12_13 x12 ∧ G.Adj x11 x12 ∧ x12 ∉ [x11,x7,x13,x29])) ((Pr12_13 x30 ∧ G.Adj x11 x30)) ((Pr12_13 x30 ∧ G.Adj x11 x30 ∧ x30 ∉ [x11,x7,x13,x29])) ((Pr12_13 x31 ∧ G.Adj x11 x31)) ((Pr12_13 x31 ∧ G.Adj x11 x31 ∧ x31 ∉ [x11,x7,x13,x29])) ((Pr12_13 x11 ∧ G.Adj x7 x11)) ((Pr12_13 x11 ∧ G.Adj x7 x11 ∧ x11 ∉ [x11,x7,x13,x29])) ((Pr12_13 x7 ∧ G.Adj x7 x7)) ((Pr12_13 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x11,x7,x13,x29])) ((Pr12_13 x13 ∧ G.Adj x7 x13)) ((Pr12_13 x29 ∧ G.Adj x7 x29)) ((Pr12_13 x12 ∧ G.Adj x7 x12)) ((Pr12_13 x12 ∧ G.Adj x7 x12 ∧ x12 ∉ [x11,x7,x13,x29])) ((Pr12_13 x30 ∧ G.Adj x7 x30)) ((Pr12_13 x30 ∧ G.Adj x7 x30 ∧ x30 ∉ [x11,x7,x13,x29])) ((Pr12_13 x31 ∧ G.Adj x7 x31 ∧ x31 ∉ [x11,x7,x13,x29])) ((Pr12_13 x11 ∧ G.Adj x29 x11)) ((Pr12_13 x11 ∧ G.Adj x29 x11 ∧ x11 ∉ [x11,x7,x13,x29])) ((Pr12_13 x7 ∧ G.Adj x29 x7)) ((Pr12_13 x7 ∧ G.Adj x29 x7 ∧ x7 ∉ [x11,x7,x13,x29])) ((Pr12_13 x13 ∧ G.Adj x29 x13)) ((Pr12_13 x29 ∧ G.Adj x29 x29)) ((Pr12_13 x12 ∧ G.Adj x29 x12)) ((Pr12_13 x12 ∧ G.Adj x29 x12 ∧ x12 ∉ [x11,x7,x13,x29])) ((Pr12_13 x30 ∧ G.Adj x29 x30 ∧ x30 ∉ [x11,x7,x13,x29])) ((Pr12_13 x31 ∧ G.Adj x29 x31 ∧ x31 ∉ [x11,x7,x13,x29])) ((Pr12_13 x11 ∧ G.Adj x30 x11)) ((Pr12_13 x11 ∧ G.Adj x30 x11 ∧ x11 ∉ [x11,x7,x13,x29])) ((Pr12_13 x7 ∧ G.Adj x30 x7)) ((Pr12_13 x7 ∧ G.Adj x30 x7 ∧ x7 ∉ [x11,x7,x13,x29])) ((Pr12_13 x13 ∧ G.Adj x30 x13)) ((Pr12_13 x29 ∧ G.Adj x30 x29)) ((Pr12_13 x12 ∧ G.Adj x30 x12)) ((Pr12_13 x12 ∧ G.Adj x30 x12 ∧ x12 ∉ [x11,x7,x13,x29])) ((Pr12_13 x30 ∧ G.Adj x30 x30)) ((Pr12_13 x30 ∧ G.Adj x30 x30 ∧ x30 ∉ [x11,x7,x13,x29])) ((Pr12_13 x31 ∧ G.Adj x30 x31 ∧ x31 ∉ [x11,x7,x13,x29])) ((Pr12_13 x11 ∧ G.Adj x31 x11)) ((Pr12_13 x11 ∧ G.Adj x31 x11 ∧ x11 ∉ [x11,x7,x13,x29])) ((Pr12_13 x7 ∧ G.Adj x31 x7)) ((Pr12_13 x7 ∧ G.Adj x31 x7 ∧ x7 ∉ [x11,x7,x13,x29])) ((Pr12_13 x13 ∧ G.Adj x31 x13)) ((Pr12_13 x29 ∧ G.Adj x31 x29)) ((Pr12_13 x12 ∧ G.Adj x31 x12)) ((Pr12_13 x12 ∧ G.Adj x31 x12 ∧ x12 ∉ [x11,x7,x13,x29])) ((Pr12_13 x30 ∧ G.Adj x31 x30 ∧ x30 ∉ [x11,x7,x13,x29])) ((Pr12_13 x31 ∧ G.Adj x31 x31)) ((Pr12_13 x31 ∧ G.Adj x31 x31 ∧ x31 ∉ [x11,x7,x13,x29]))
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
(fun z => n0_7 z))))
(combine
(combine
(fun z => n0_11 z)
(fun z => n0_12 z))
(combine
(fun z => n0_13 z)
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 2 (of_decide_eq_true rfl)))
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 4 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r0.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n1_6 z))))
(combine
(combine
(fun z => n1_7 z)
(fun z => n1_11 z))
(combine
(fun z => n1_12 z)
(combine
(fun z => n1_13 z)
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => noMem ((r1.adj x1).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r1.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n2_7 z)))
(combine
(fun z => n2_8 z)
(combine
(fun z => n2_9 z)
(fun z => n2_10 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n2_12 z)
(fun z => n2_13 z))
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => noMem ((r2.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r2.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r2.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r2.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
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
(fun z => n3_12 z)))
(combine
(fun z => n3_13 z)
(combine
(fun z => z (r3.edge 1 (of_decide_eq_true rfl)))
(fun z => n4_6 z))))))
(combine
(combine
(combine
(combine
(fun z => n4_7 z)
(fun z => n4_12 z))
(combine
(fun z => n4_13 z)
(combine
(fun z => n6_13 z)
(fun z => z (r6.edge 4 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r6.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => n7_11 z)))))
(combine
(combine
(combine
(fun z => n7_12 z)
(fun z => n7_13 z))
(combine
(fun z => r7.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r7.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r7.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(fun z => r7.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r7.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r7.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 3 (of_decide_eq_true rfl))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => r7.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r7.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => r7.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 5 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r7.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r7.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r7.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r7.adj x31).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => n8_12 z)))))
(combine
(combine
(combine
(fun z => n8_13 z)
(fun z => n9_12 z))
(combine
(fun z => n9_13 z)
(combine
(fun z => n10_12 z)
(fun z => n10_13 z))))
(combine
(combine
(fun z => noMem ((r11.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r11.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r11.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r11.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r11.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r11.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r11.adj x31).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => r12.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r12.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r12.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r12.edge 3 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r12.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r12.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r12.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r12.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r12.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r12.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r12.adj x31).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => r13.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r13.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r13.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r13.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r13.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r13.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r13.edge 3 (of_decide_eq_true rfl)))))
(combine
(fun z => r13.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r13.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r13.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r13.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r13.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r13.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r13.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => off4 z)
(fun z => off5 z))
(combine
(fun z => nt0 x8 z d8)
(combine
(fun z => nt0 x9 z d9)
(fun z => nt0 x10 z d10)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z rfl))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z rfl))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o6 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o13 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o13 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => deny gr0_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))
(combine
(fun z => gr0_1.outside x1 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 z.1.1)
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x2 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_1.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr0_1.block x4 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => gr0_1.block x5 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_1.outside x0 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr0_1.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr0_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_2.block x1 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => gr0_2.block x4 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x5 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr0_2.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => deny gr7_11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) (allC (z.2.2.1) (allC (z.2.2.2.1) allZ))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr7_11.block x2 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))
(fun z => gr7_11.outside x11 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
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
(fun z => gr7_11.block x12 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_11.block x13 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_11.block x21 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => gr7_11.block x21 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr7_11.block x22 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => gr7_11.block x22 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr7_11.outside x7 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => deny gr7_12.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr7_12.block x2 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_12.block x11 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr7_12.outside x12 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))
(combine
(combine
(combine
(fun z => gr7_12.block x13 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr7_12.block x13 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => gr7_12.block x21 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))
(combine
(combine
(fun z => gr7_12.block x22 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr7_12.outside x7 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr7_12.block x29 z.1 x2 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr7_12.block x29 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => deny gr7_13.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr7_13.block x2 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr7_13.block x2 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_13.block x11 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => gr7_13.block x12 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr7_13.block x12 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr7_13.outside x13 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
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
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(fun z => gr7_13.block x21 z.1 x2 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr7_13.block x21 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr7_13.block x22 z.1 x2 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr7_13.block x22 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr7_13.outside x7 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(fun z => gr7_13.block x30 z.1 x2 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr7_13.block x30 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_13.block x31 z.1 x11 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => deny gr11_12.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr11_12.block x7 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr11_12.outside x12 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr11_12.block x13 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr11_12.outside x11 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr11_12.block x29 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => deny gr12_13.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr12_13.block x11 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr12_13.block x7 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr12_13.block x7 z.1 x31 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => gr12_13.outside x13 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr12_13.block x29 z.1 x30 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr12_13.block x29 z.1 x31 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => gr12_13.outside x12 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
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
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr12_13.block x30 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => gr12_13.block x30 z.1 x31 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr12_13.block x31 z.1 x29 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr12_13.block x31 z.1 x30 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))))))))))
end NineQuarters
