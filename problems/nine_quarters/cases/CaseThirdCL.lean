import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatThirdCL (include_str "CaseThirdCL.cnf") (include_str "CaseThirdCL.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeThirdCL (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Fin n)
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
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (n1_10 : x1 ≠ x10)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (a2_5 : G.Adj x2 x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (n2_9 : x2 ≠ x9)
    (n2_10 : x2 ≠ x10)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (a3_6 : G.Adj x3 x6)
    (n3_7 : x3 ≠ x7)
    (a3_7 : G.Adj x3 x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (n3_10 : x3 ≠ x10)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n4_10 : x4 ≠ x10)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 6)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (a6_8 : G.Adj x6 x8)
    (n6_9 : x6 ≠ x9)
    (n6_10 : x6 ≠ x10)
    (a6_10 : G.Adj x6 x10)
    (d7 : G.degree x7 = 4)
    (n7_8 : x7 ≠ x8)
    (n7_10 : x7 ≠ x10)
    (d8 : G.degree x8 = 3)
    (n8_9 : x8 ≠ x9)
    (a8_9 : G.Adj x8 x9)
    (n8_10 : x8 ≠ x10)
    (d9 : G.degree x9 = 4)
    (n9_10 : x9 ≠ x10)
    (d10 : G.degree x10 = 3)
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
  have a6_9 := degree_three_triangle (by omega) h.one d8 a6_8.symm a8_9 n6_9
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [x6,x7] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp [n6_7]) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x5] [x3,x4,x6,x7] 1 d1 (by simp [n0_2,n0_5,n0_2.symm,n2_5,n0_5.symm,n2_5.symm]) (by simp [n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_1.symm,a1_2,a1_5])
  obtain ⟨x11,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x2,x5,x11] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x5] [x3,x4,x6,x7] 1 d2 (by simp [n0_1,n0_5,n0_1.symm,n1_5,n0_5.symm,n1_5.symm]) (by simp [n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_2.symm,a1_2.symm,a2_5])
  obtain ⟨x12,l2t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x2 [x0,x1,x5,x12] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5,x6,x7] [x1,x2,x4] 0 d3 (by simp [n0_5,n0_6,n0_7,n0_5.symm,n5_6,n5_7,n0_6.symm,n5_6.symm,n6_7,n0_7.symm,n5_7.symm,n6_7.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_5,a3_6,a3_7])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x5,x6,x7] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6,x7] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n1_7,n2_3,n2_5,n2_6,n2_7,n3_5,n3_6,n3_7,n5_6,n5_7,n6_7]) (by simp [a0_4.symm])
  obtain ⟨x13,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x14,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x15,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x13,x14,x15] at r4
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x3,x8,x10,x9] [x0,x1,x2,x4,x5,x7] 2 d6 (by simp [n3_8,n3_10,n3_9,n3_8.symm,n8_10,n8_9,n3_10.symm,n8_10.symm,n9_10.symm,n3_9.symm,n8_9.symm,n9_10]) (by simp [n0_1,n0_2,n0_4,n0_5,n0_7,n1_2,n1_4,n1_5,n1_7,n2_4,n2_5,n2_7,n4_5,n4_7,n5_7]) (by simp [a3_6.symm,a6_8,a6_10,a6_9])
  obtain ⟨x16,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x17,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x3,x8,x10,x9,x16,x17] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x3] [x0,x1,x2,x4,x5,x6] 3 d7 (by simp []) (by simp [n0_1,n0_2,n0_4,n0_5,n0_6,n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a3_7.symm])
  obtain ⟨x18,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x19,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x20,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x3,x18,x19,x20] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x6,x9] [x0,x1,x2,x3,x4,x5,x7] 1 d8 (by simp [n6_9,n6_9.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_7,n1_2,n1_3,n1_4,n1_5,n1_7,n2_3,n2_4,n2_5,n2_7,n3_4,n3_5,n3_7,n4_5,n4_7,n5_7]) (by simp [a6_8.symm,a8_9])
  obtain ⟨x21,l8t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x8 [x6,x9,x21] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x8,x6] [x0,x1,x2,x3,x4,x5,x7] 2 d9 (by simp [n6_8.symm,n6_8]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_7,n1_2,n1_3,n1_4,n1_5,n1_7,n2_3,n2_4,n2_5,n2_7,n3_4,n3_5,n3_7,n4_5,n4_7,n5_7]) (by simp [a8_9.symm,a6_9.symm])
  obtain ⟨x22,l9t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x23,l9t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x9 [x8,x6,x22,x23] at r9
  obtain ⟨l10,len0x,r10,o10⟩ := sortedRow x10 [x6] [x0,x1,x2,x3,x4,x5,x7] 2 d10 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_7,n1_2,n1_3,n1_4,n1_5,n1_7,n2_3,n2_4,n2_5,n2_7,n3_4,n3_5,n3_7,n4_5,n4_7,n5_7]) (by simp [a6_10.symm])
  obtain ⟨x24,l10t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x25,l10t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x10 [x6,x24,x25] at r10
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  obtain ⟨Pr6_10,gr6_10⟩ := r6.ringPair r10 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr10_10,gr10_10⟩ := r10.ring hn h (by omega)
  have bad := unsatThirdCL (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x8) (x0 = x9) (G.Adj x0 x1) (x1 = x3) (x1 = x5) (G.Adj x0 x2) (x2 = x3) (x2 = x5) (x3 = x5) (G.Adj x0 x4) (x4 = x5) (G.Adj x0 x5) (G.Adj x0 x0) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (G.Adj x0 x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (x5 = x12) (G.Adj x0 x25) (x1 = x25) (x2 = x25) (x3 = x25) (x4 = x25) (x5 = x25) (x1 = x8) (x1 = x10) (x0 = x11) (G.Adj x1 x5) (G.Adj x1 x11) (G.Adj x1 x6) (x6 = x11) (G.Adj x1 x9) (x9 = x11) (G.Adj x1 x12) (x0 = x12) (x11 = x12) (G.Adj x1 x20) (x0 = x20) (x2 = x20) (x5 = x20) (x11 = x20) (x2 = x8) (x2 = x10) (G.Adj x2 x12) (G.Adj x2 x11) (x3 = x8) (G.Adj x3 x5) (x6 = x7) (G.Adj x1 x3) (G.Adj x2 x3) (G.Adj x3 x3) (G.Adj x3 x4) (G.Adj x3 x11) (x7 = x11) (G.Adj x3 x20) (x6 = x20) (x7 = x20) (x6 = x9) (x6 = x10) (x8 = x10) (x8 = x17) (G.Adj x6 x10) (x9 = x10) (x10 = x17) (x9 = x17) (G.Adj x6 x16) (G.Adj x6 x17) (x1 = x16) (x1 = x17) (G.Adj x2 x6) (x2 = x16) (x2 = x17) (G.Adj x5 x6) (x5 = x8) (x5 = x10) (x5 = x16) (x5 = x17) (G.Adj x6 x7) (x7 = x8) (x7 = x10) (x7 = x9) (x7 = x16) (x7 = x17) (G.Adj x6 x12) (x8 = x12) (x10 = x12) (x9 = x12) (x12 = x16) (x12 = x17) (G.Adj x6 x24) (x3 = x24) (x8 = x24) (x10 = x24) (x9 = x24) (x16 = x24) (x17 = x24) (G.Adj x6 x25) (x8 = x25) (x10 = x25) (x9 = x25) (x16 = x25) (x17 = x25) (G.Adj x7 x18) (G.Adj x7 x19) (G.Adj x7 x20) (G.Adj x1 x7) (x1 = x18) (x1 = x19) (x1 = x20) (G.Adj x5 x7) (x5 = x18) (x5 = x19) (G.Adj x7 x8) (x8 = x18) (x8 = x19) (x8 = x20) (G.Adj x7 x12) (x12 = x18) (x12 = x19) (x12 = x20) (G.Adj x8 x9) (G.Adj x8 x10) (x10 = x21) (G.Adj x8 x17) (x6 = x17) (x17 = x21) (G.Adj x9 x22) (x0 = x22) (x0 = x23) (x1 = x22) (x1 = x23) (G.Adj x2 x9) (x2 = x22) (x2 = x23) (G.Adj x3 x9) (x3 = x22) (x3 = x23) (G.Adj x9 x10) (x10 = x22) (x10 = x23) (G.Adj x9 x17) (x17 = x22) (x17 = x23) (G.Adj x10 x24) (x24 = x25) (G.Adj x10 x25) (G.Adj x1 x4) (G.Adj x2 x4) (G.Adj x4 x5) (G.Adj x0 x8) (G.Adj x0 x10) (G.Adj x1 x10) (G.Adj x2 x8) (G.Adj x2 x10) (G.Adj x3 x10) (G.Adj x4 x10) (x0 = x0) (G.Adj x0 x16) (x4 = x16) (x1 = x1) (x1 = x24) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x20) (G.Adj x3 x18) (x4 = x4) (G.Adj x4 x4) (x4 = x19) (x5 = x5) (G.Adj x5 x5) (G.Adj x5 x11) (x6 = x6) (G.Adj x6 x6) (G.Adj x6 x22) (x0 = x16) (x7 = x7) (G.Adj x7 x7) (x0 = x18) (x0 = x19) (x0 = x24) (x2 = x24) (x4 = x24) (x11 = x11) (G.Adj x11 x11) (G.Adj x11 x12) (G.Adj x11 x19) (x2 = x19) (G.Adj x11 x22) (x12 = x12) (G.Adj x5 x12) (G.Adj x12 x17) (G.Adj x12 x12) (G.Adj x12 x18) (G.Adj x17 x25) (x18 = x18) (G.Adj x18 x18) (G.Adj x18 x20) (x19 = x19) (G.Adj x19 x19) (x20 = x20) (G.Adj x20 x20) (x24 = x24) (G.Adj x24 x24) (x25 = x25) (G.Adj x24 x25) (G.Adj x25 x25) (Pr0_1 x1) (Pr0_1 x2) (Pr0_1 x3) (Pr0_1 x4) (Pr0_1 x5) (Pr0_1 x0) (Pr0_1 x11) ((Pr0_1 x1 ∧ G.Adj x2 x1)) ((Pr0_1 x2 ∧ G.Adj x2 x2)) ((Pr0_1 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x2 x3)) ((Pr0_1 x4 ∧ G.Adj x2 x4)) ((Pr0_1 x0 ∧ G.Adj x2 x0)) ((Pr0_1 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x11 ∧ G.Adj x2 x11)) ((Pr0_1 x11 ∧ G.Adj x2 x11 ∧ x11 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x3 x1)) ((Pr0_1 x2 ∧ G.Adj x3 x2)) ((Pr0_1 x2 ∧ G.Adj x3 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x3 x3)) ((Pr0_1 x4 ∧ G.Adj x3 x4)) ((Pr0_1 x0 ∧ G.Adj x3 x0)) ((Pr0_1 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x11 ∧ G.Adj x3 x11)) ((Pr0_1 x11 ∧ G.Adj x3 x11 ∧ x11 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x4 x1)) ((Pr0_1 x2 ∧ G.Adj x4 x2)) ((Pr0_1 x2 ∧ G.Adj x4 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x4 x3)) ((Pr0_1 x4 ∧ G.Adj x4 x4)) ((Pr0_1 x5 ∧ G.Adj x4 x5)) ((Pr0_1 x5 ∧ G.Adj x4 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x4 x0)) ((Pr0_1 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x2 ∧ G.Adj x5 x2)) ((Pr0_1 x2 ∧ G.Adj x5 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x5 x3)) ((Pr0_1 x4 ∧ G.Adj x5 x4)) ((Pr0_1 x5 ∧ G.Adj x5 x5)) ((Pr0_1 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x5 x0)) ((Pr0_1 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x11 ∧ G.Adj x5 x11)) ((Pr0_1 x11 ∧ G.Adj x5 x11 ∧ x11 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x11 x1)) ((Pr0_1 x2 ∧ G.Adj x11 x2)) ((Pr0_1 x2 ∧ G.Adj x11 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x11 x3)) ((Pr0_1 x4 ∧ G.Adj x11 x4)) ((Pr0_1 x0 ∧ G.Adj x11 x0)) ((Pr0_1 x0 ∧ G.Adj x11 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x11 ∧ G.Adj x11 x11)) ((Pr0_1 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x1,x2,x3,x4,x5])) (Pr1_2 x0) (Pr1_2 x2) (Pr1_2 x5) (Pr1_2 x11) (Pr1_2 x1) (Pr1_2 x12) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x2,x5,x11])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x11 ∧ G.Adj x0 x11)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x2,x5,x11])) ((Pr1_2 x12 ∧ G.Adj x0 x12)) ((Pr1_2 x12 ∧ G.Adj x0 x12 ∧ x12 ∉ [x0,x2,x5,x11])) ((Pr1_2 x0 ∧ G.Adj x5 x0)) ((Pr1_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x0,x2,x5,x11])) ((Pr1_2 x2 ∧ G.Adj x5 x2)) ((Pr1_2 x5 ∧ G.Adj x5 x5)) ((Pr1_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x0,x2,x5,x11])) ((Pr1_2 x1 ∧ G.Adj x5 x1)) ((Pr1_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x2,x5,x11])) ((Pr1_2 x12 ∧ G.Adj x5 x12)) ((Pr1_2 x12 ∧ G.Adj x5 x12 ∧ x12 ∉ [x0,x2,x5,x11])) ((Pr1_2 x0 ∧ G.Adj x11 x0)) ((Pr1_2 x0 ∧ G.Adj x11 x0 ∧ x0 ∉ [x0,x2,x5,x11])) ((Pr1_2 x2 ∧ G.Adj x11 x2)) ((Pr1_2 x5 ∧ G.Adj x11 x5)) ((Pr1_2 x5 ∧ G.Adj x11 x5 ∧ x5 ∉ [x0,x2,x5,x11])) ((Pr1_2 x11 ∧ G.Adj x11 x11)) ((Pr1_2 x1 ∧ G.Adj x11 x1)) ((Pr1_2 x1 ∧ G.Adj x11 x1 ∧ x1 ∉ [x0,x2,x5,x11])) ((Pr1_2 x12 ∧ G.Adj x11 x12)) ((Pr1_2 x12 ∧ G.Adj x11 x12 ∧ x12 ∉ [x0,x2,x5,x11])) ((Pr1_2 x0 ∧ G.Adj x12 x0)) ((Pr1_2 x0 ∧ G.Adj x12 x0 ∧ x0 ∉ [x0,x2,x5,x11])) ((Pr1_2 x2 ∧ G.Adj x12 x2)) ((Pr1_2 x5 ∧ G.Adj x12 x5)) ((Pr1_2 x5 ∧ G.Adj x12 x5 ∧ x5 ∉ [x0,x2,x5,x11])) ((Pr1_2 x11 ∧ G.Adj x12 x11)) ((Pr1_2 x1 ∧ G.Adj x12 x1)) ((Pr1_2 x1 ∧ G.Adj x12 x1 ∧ x1 ∉ [x0,x2,x5,x11])) ((Pr1_2 x12 ∧ G.Adj x12 x12)) ((Pr1_2 x12 ∧ G.Adj x12 x12 ∧ x12 ∉ [x0,x2,x5,x11])) (Pr3_3 x0) (Pr3_3 x5) (Pr3_3 x6) (Pr3_3 x7) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x6 ∧ G.Adj x0 x6)) ((Pr3_3 x7 ∧ G.Adj x0 x7)) ((Pr3_3 x0 ∧ G.Adj x5 x0)) ((Pr3_3 x5 ∧ G.Adj x5 x5)) ((Pr3_3 x6 ∧ G.Adj x5 x6)) ((Pr3_3 x0 ∧ G.Adj x6 x0)) ((Pr3_3 x5 ∧ G.Adj x6 x5)) ((Pr3_3 x6 ∧ G.Adj x6 x6)) ((Pr3_3 x0 ∧ G.Adj x7 x0)) ((Pr3_3 x5 ∧ G.Adj x7 x5)) ((Pr3_3 x7 ∧ G.Adj x7 x7)) (Pr7_7 x3) (Pr7_7 x18) (Pr7_7 x19) (Pr7_7 x20) ((Pr7_7 x3 ∧ G.Adj x3 x3)) ((Pr7_7 x18 ∧ G.Adj x3 x18)) ((Pr7_7 x20 ∧ G.Adj x3 x20)) ((Pr7_7 x3 ∧ G.Adj x18 x3)) ((Pr7_7 x18 ∧ G.Adj x18 x18)) ((Pr7_7 x20 ∧ G.Adj x18 x20)) ((Pr7_7 x18 ∧ G.Adj x19 x18)) ((Pr7_7 x19 ∧ G.Adj x19 x19)) ((Pr7_7 x20 ∧ G.Adj x19 x20)) ((Pr7_7 x3 ∧ G.Adj x20 x3)) ((Pr7_7 x18 ∧ G.Adj x20 x18)) ((Pr7_7 x20 ∧ G.Adj x20 x20)) (Pr10_10 x6) (Pr10_10 x24) (Pr10_10 x25) ((Pr10_10 x6 ∧ G.Adj x6 x6)) ((Pr10_10 x25 ∧ G.Adj x6 x25)) ((Pr10_10 x6 ∧ G.Adj x24 x6)) ((Pr10_10 x24 ∧ G.Adj x24 x24)) ((Pr10_10 x25 ∧ G.Adj x24 x25)) ((Pr10_10 x6 ∧ G.Adj x25 x6)) ((Pr10_10 x24 ∧ G.Adj x25 x24)) ((Pr10_10 x25 ∧ G.Adj x25 x25))
  refine (?_ : ¬ _) bad
  exact (combine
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
(fun z => n0_8 z)
(combine
(fun z => n0_9 z)
(fun z => z (r0.edge 0 (of_decide_eq_true rfl)))))
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 4 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => n1_6 z)
(fun z => n1_7 z)))
(combine
(fun z => n1_8 z)
(combine
(fun z => n1_9 z)
(fun z => n1_10 z))))
(combine
(combine
(fun z => r1.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r1.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r1.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r1.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(fun z => n2_6 z)
(combine
(fun z => n2_7 z)
(fun z => n2_8 z))))
(combine
(combine
(fun z => n2_9 z)
(combine
(fun z => n2_10 z)
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r2.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r2.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n3_6 z)
(combine
(fun z => n3_7 z)
(fun z => n3_8 z)))
(combine
(fun z => n3_9 z)
(combine
(fun z => z (r3.edge 1 (of_decide_eq_true rfl)))
(fun z => r3.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r3.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r3.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r3.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n4_6 z)))
(combine
(fun z => n4_7 z)
(combine
(fun z => n4_9 z)
(fun z => n6_9 z))))
(combine
(combine
(fun z => n6_10 z)
(combine
(fun z => r6.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r6.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => r6.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm)
(fun z => r6.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r6.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r6.edge 4 (of_decide_eq_true rfl)))
(fun z => z (r6.edge 5 (of_decide_eq_true rfl)))))
(combine
(fun z => noMem ((r6.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r6.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem ((r6.adj x25).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => n7_8 z)
(fun z => n7_10 z)))))
(combine
(combine
(combine
(fun z => z (r7.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))))
(combine
(fun z => noMem ((r7.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r7.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => z (r8.edge 1 (of_decide_eq_true rfl)))
(fun z => noMem ((r8.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => noMem ((r8.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2) allZ))))
(fun z => z (r9.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r9.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r9.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r9.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r9.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r9.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => z (r10.edge 1 (of_decide_eq_true rfl)))
(fun z => r10.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r10.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => off1 z)
(fun z => off3 z)))
(combine
(fun z => off5 z)
(combine
(fun z => nt0 x8 z d8)
(fun z => nt0 x10 z d10)))))
(combine
(combine
(combine
(fun z => nt1 x10 z d10)
(combine
(fun z => nt2 x8 z d8)
(fun z => nt2 x10 z d10)))
(combine
(fun z => nt3 x10 z d10)
(combine
(fun z => nt4 x10 z d10)
(fun z => z rfl))))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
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
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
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
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))
(combine
(fun z => noMem (o6 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))
(combine
(combine
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o7 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o9 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o9 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o10 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => deny gr0_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => gr0_1.outside x1 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr0_1.block x2 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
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
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_1.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x4 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_1.block x5 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_1.outside x0 z.1 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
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
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x11 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr1_2.block x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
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
(fun z => gr1_2.block x5 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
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
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_2.block x11 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_2.block x11 z.1 x12 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))))
(combine
(combine
(combine
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x12 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr1_2.block x12 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr3_3.blockOne x5 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => deny gr7_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr7_7.blockOne x3 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr7_7.blockOne x18 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr7_7.blockOne x19 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr7_7.blockOne x20 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => deny gr10_10.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr10_10.blockOne x6 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr10_10.blockOne x24 z.1 x6 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(fun z => gr10_10.blockOne x24 z.1 x25 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr10_10.blockOne x25 z.1 x6 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr10_10.blockOne x25 z.1 x24 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))))))))
end NineQuarters
