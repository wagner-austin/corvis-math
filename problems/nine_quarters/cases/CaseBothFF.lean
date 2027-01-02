import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatBothFF (include_str "CaseBothFF.cnf") (include_str "CaseBothFF.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeBothFF (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Fin n)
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
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 5)
    (n6_8 : x6 ≠ x8)
    (a6_8 : G.Adj x6 x8)
    (n6_9 : x6 ≠ x9)
    (d7 : G.degree x7 = 5)
    (n7_8 : x7 ≠ x8)
    (n7_9 : x7 ≠ x9)
    (a7_9 : G.Adj x7 x9)
    (d8 : G.degree x8 = 3)
    (d9 : G.degree x9 = 3)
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
  obtain ⟨x10,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x11,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x5,x10,x11] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x12,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x13,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x14,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x12,x13,x14] at r4
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1,x8] [x0,x2,x3,x4,x5] 3 d6 (by simp [n1_8,n1_8.symm]) (by simp [n0_2,n0_3,n0_4,n0_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a1_6.symm,a6_8])
  obtain ⟨x15,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x16,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x17,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x1,x8,x15,x16,x17] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x2,x9] [x0,x1,x3,x4,x5,x6] 3 d7 (by simp [n2_9,n2_9.symm]) (by simp [n0_1,n0_3,n0_4,n0_5,n0_6,n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a2_7.symm,a7_9])
  obtain ⟨x18,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x19,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x20,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x2,x9,x18,x19,x20] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x6] [x0,x1,x2,x3,x4,x5] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_8.symm])
  obtain ⟨x21,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x22,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x6,x21,x22] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x7] [x0,x1,x2,x3,x4,x5,x6] 2 d9 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n0_6,n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a7_9.symm])
  obtain ⟨x23,l9t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x24,l9t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x9 [x7,x23,x24] at r9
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
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_9,gr7_9⟩ := r7.ringPair r9 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  have bad := unsatBothFF (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x5) (G.Adj x0 x2) (x2 = x3) (x2 = x4) (x2 = x5) (G.Adj x0 x3) (x3 = x5) (G.Adj x0 x4) (x4 = x5) (G.Adj x0 x5) (G.Adj x0 x0) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (x5 = x12) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x5 = x13) (G.Adj x0 x14) (x1 = x14) (x2 = x14) (x3 = x14) (x4 = x14) (x5 = x14) (G.Adj x0 x16) (x1 = x16) (x2 = x16) (x3 = x16) (x4 = x16) (x5 = x16) (x1 = x9) (G.Adj x1 x1) (G.Adj x1 x3) (G.Adj x1 x4) (G.Adj x1 x7) (x6 = x7) (x2 = x8) (G.Adj x2 x2) (G.Adj x2 x3) (G.Adj x2 x4) (G.Adj x2 x6) (G.Adj x2 x19) (x0 = x19) (x1 = x19) (x5 = x19) (x7 = x19) (G.Adj x2 x20) (x0 = x20) (x1 = x20) (x5 = x20) (x7 = x20) (G.Adj x2 x24) (x0 = x24) (x1 = x24) (x5 = x24) (x7 = x24) (x3 = x8) (x3 = x9) (G.Adj x3 x10) (G.Adj x3 x6) (x6 = x10) (x6 = x11) (G.Adj x3 x7) (x7 = x10) (x7 = x11) (G.Adj x3 x20) (x10 = x20) (x11 = x20) (G.Adj x3 x24) (x10 = x24) (x11 = x24) (G.Adj x4 x12) (G.Adj x4 x13) (G.Adj x4 x14) (G.Adj x4 x15) (x0 = x15) (x12 = x15) (x13 = x15) (x14 = x15) (G.Adj x6 x15) (G.Adj x6 x16) (x2 = x15) (x2 = x17) (x3 = x15) (x3 = x17) (G.Adj x5 x6) (x5 = x8) (x5 = x15) (x5 = x17) (G.Adj x6 x7) (x7 = x8) (x7 = x15) (x7 = x16) (x7 = x17) (G.Adj x6 x9) (x8 = x9) (x9 = x15) (x9 = x16) (x9 = x17) (x7 = x9) (G.Adj x7 x18) (G.Adj x7 x19) (x19 = x20) (G.Adj x7 x20) (x3 = x18) (x3 = x19) (x3 = x20) (G.Adj x5 x7) (x5 = x9) (x5 = x18) (G.Adj x7 x24) (x2 = x24) (x9 = x24) (x18 = x24) (x19 = x24) (x20 = x24) (x6 = x22) (G.Adj x8 x21) (G.Adj x8 x22) (G.Adj x5 x8) (x5 = x21) (x5 = x22) (G.Adj x8 x20) (x6 = x20) (x20 = x21) (x20 = x22) (G.Adj x9 x23) (G.Adj x9 x24) (G.Adj x9 x19) (x19 = x23) (G.Adj x9 x22) (x7 = x22) (x22 = x23) (x22 = x24) (G.Adj x3 x4) (G.Adj x4 x5) (G.Adj x0 x8) (G.Adj x0 x9) (G.Adj x1 x8) (G.Adj x1 x9) (G.Adj x2 x8) (G.Adj x2 x9) (G.Adj x3 x8) (G.Adj x3 x9) (G.Adj x4 x8) (G.Adj x4 x9) (x0 = x0) (G.Adj x0 x15) (x1 = x1) (G.Adj x1 x15) (G.Adj x1 x16) (x2 = x2) (G.Adj x2 x18) (x3 = x3) (G.Adj x3 x3) (x1 = x10) (x2 = x10) (x4 = x10) (x3 = x24) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x18) (x5 = x5) (G.Adj x5 x5) (G.Adj x5 x9) (G.Adj x5 x16) (x5 = x23) (x6 = x6) (G.Adj x6 x6) (x10 = x22) (x6 = x24) (x0 = x16) (x7 = x7) (G.Adj x7 x7) (x0 = x18) (x1 = x18) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x15) (G.Adj x8 x16) (x0 = x21) (x1 = x21) (x2 = x21) (x3 = x21) (x4 = x21) (x9 = x9) (G.Adj x9 x9) (G.Adj x9 x18) (x4 = x19) (x0 = x23) (x1 = x23) (x2 = x23) (x3 = x23) (x4 = x23) (x15 = x15) (G.Adj x15 x15) (G.Adj x15 x16) (x16 = x16) (G.Adj x16 x16) (G.Adj x16 x17) (x17 = x17) (G.Adj x17 x17) (x18 = x18) (G.Adj x18 x18) (G.Adj x18 x19) (G.Adj x18 x24) (G.Adj x18 x20) (x19 = x19) (G.Adj x19 x19) (G.Adj x19 x23) (x20 = x20) (G.Adj x9 x20) (G.Adj x20 x20) (G.Adj x20 x24) (x23 = x23) (G.Adj x23 x23) (x24 = x24) (G.Adj x24 x24) (Pr0_1 x1) (Pr0_1 x2) (Pr0_1 x3) (Pr0_1 x4) (Pr0_1 x5) (Pr0_1 x0) (Pr0_1 x6) ((Pr0_1 x1 ∧ G.Adj x2 x1)) ((Pr0_1 x2 ∧ G.Adj x2 x2)) ((Pr0_1 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x2 x3)) ((Pr0_1 x4 ∧ G.Adj x2 x4)) ((Pr0_1 x0 ∧ G.Adj x2 x0)) ((Pr0_1 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x2 x6)) ((Pr0_1 x6 ∧ G.Adj x2 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x3 x1)) ((Pr0_1 x2 ∧ G.Adj x3 x2)) ((Pr0_1 x2 ∧ G.Adj x3 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x3 x3)) ((Pr0_1 x4 ∧ G.Adj x3 x4)) ((Pr0_1 x0 ∧ G.Adj x3 x0)) ((Pr0_1 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x3 x6)) ((Pr0_1 x6 ∧ G.Adj x3 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x4 x1)) ((Pr0_1 x2 ∧ G.Adj x4 x2)) ((Pr0_1 x2 ∧ G.Adj x4 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x4 x3)) ((Pr0_1 x4 ∧ G.Adj x4 x4)) ((Pr0_1 x5 ∧ G.Adj x4 x5)) ((Pr0_1 x5 ∧ G.Adj x4 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x4 x0)) ((Pr0_1 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x2 ∧ G.Adj x5 x2)) ((Pr0_1 x2 ∧ G.Adj x5 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x5 x3)) ((Pr0_1 x4 ∧ G.Adj x5 x4)) ((Pr0_1 x5 ∧ G.Adj x5 x5)) ((Pr0_1 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x0 ∧ G.Adj x5 x0)) ((Pr0_1 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x5 x6)) ((Pr0_1 x6 ∧ G.Adj x5 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x1 ∧ G.Adj x6 x1)) ((Pr0_1 x2 ∧ G.Adj x6 x2)) ((Pr0_1 x2 ∧ G.Adj x6 x2 ∧ x2 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x3 ∧ G.Adj x6 x3)) ((Pr0_1 x4 ∧ G.Adj x6 x4)) ((Pr0_1 x0 ∧ G.Adj x6 x0)) ((Pr0_1 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_1 x6 ∧ G.Adj x6 x6)) ((Pr0_1 x6 ∧ G.Adj x6 x6 ∧ x6 ∉ [x1,x2,x3,x4,x5])) (Pr0_2 x1) (Pr0_2 x2) (Pr0_2 x3) (Pr0_2 x4) (Pr0_2 x5) (Pr0_2 x0) (Pr0_2 x7) ((Pr0_2 x1 ∧ G.Adj x1 x1)) ((Pr0_2 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x1 x2)) ((Pr0_2 x3 ∧ G.Adj x1 x3)) ((Pr0_2 x4 ∧ G.Adj x1 x4)) ((Pr0_2 x0 ∧ G.Adj x1 x0)) ((Pr0_2 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x1 x7)) ((Pr0_2 x7 ∧ G.Adj x1 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x3 x1)) ((Pr0_2 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x3 x2)) ((Pr0_2 x3 ∧ G.Adj x3 x3)) ((Pr0_2 x4 ∧ G.Adj x3 x4)) ((Pr0_2 x0 ∧ G.Adj x3 x0)) ((Pr0_2 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x3 x7)) ((Pr0_2 x7 ∧ G.Adj x3 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x4 x1)) ((Pr0_2 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x4 x2)) ((Pr0_2 x3 ∧ G.Adj x4 x3)) ((Pr0_2 x4 ∧ G.Adj x4 x4)) ((Pr0_2 x5 ∧ G.Adj x4 x5)) ((Pr0_2 x5 ∧ G.Adj x4 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x0 ∧ G.Adj x4 x0)) ((Pr0_2 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x5 x1)) ((Pr0_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x5 x2)) ((Pr0_2 x4 ∧ G.Adj x5 x4)) ((Pr0_2 x5 ∧ G.Adj x5 x5)) ((Pr0_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x0 ∧ G.Adj x5 x0)) ((Pr0_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x5 x7)) ((Pr0_2 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x1 ∧ G.Adj x7 x1)) ((Pr0_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x2 ∧ G.Adj x7 x2)) ((Pr0_2 x3 ∧ G.Adj x7 x3)) ((Pr0_2 x4 ∧ G.Adj x7 x4)) ((Pr0_2 x5 ∧ G.Adj x7 x5)) ((Pr0_2 x5 ∧ G.Adj x7 x5 ∧ x5 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x0 ∧ G.Adj x7 x0)) ((Pr0_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5])) ((Pr0_2 x7 ∧ G.Adj x7 x7)) ((Pr0_2 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x1,x2,x3,x4,x5])) (Pr1_2 x0) (Pr1_2 x2) (Pr1_2 x5) (Pr1_2 x6) (Pr1_2 x1) (Pr1_2 x7) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x6 ∧ G.Adj x0 x6)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x0 x7)) ((Pr1_2 x7 ∧ G.Adj x0 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x5 x0)) ((Pr1_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x5 x2)) ((Pr1_2 x5 ∧ G.Adj x5 x5)) ((Pr1_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x5 x6)) ((Pr1_2 x1 ∧ G.Adj x5 x1)) ((Pr1_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x5 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x6 x0)) ((Pr1_2 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x6 x2)) ((Pr1_2 x5 ∧ G.Adj x6 x5)) ((Pr1_2 x5 ∧ G.Adj x6 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x6 x6)) ((Pr1_2 x1 ∧ G.Adj x6 x1)) ((Pr1_2 x1 ∧ G.Adj x6 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x6 x7 ∧ x7 ∉ [x0,x2,x5,x6])) ((Pr1_2 x0 ∧ G.Adj x7 x0)) ((Pr1_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x2,x5,x6])) ((Pr1_2 x2 ∧ G.Adj x7 x2)) ((Pr1_2 x5 ∧ G.Adj x7 x5)) ((Pr1_2 x5 ∧ G.Adj x7 x5 ∧ x5 ∉ [x0,x2,x5,x6])) ((Pr1_2 x6 ∧ G.Adj x7 x6)) ((Pr1_2 x1 ∧ G.Adj x7 x1)) ((Pr1_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x2,x5,x6])) ((Pr1_2 x7 ∧ G.Adj x7 x7)) ((Pr1_2 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x0,x2,x5,x6])) (Pr6_6 x1) (Pr6_6 x8) (Pr6_6 x15) (Pr6_6 x16) (Pr6_6 x17) ((Pr6_6 x1 ∧ G.Adj x1 x1)) ((Pr6_6 x8 ∧ G.Adj x1 x8)) ((Pr6_6 x15 ∧ G.Adj x1 x15)) ((Pr6_6 x16 ∧ G.Adj x1 x16)) ((Pr6_6 x1 ∧ G.Adj x8 x1)) ((Pr6_6 x8 ∧ G.Adj x8 x8)) ((Pr6_6 x15 ∧ G.Adj x8 x15)) ((Pr6_6 x16 ∧ G.Adj x8 x16)) ((Pr6_6 x1 ∧ G.Adj x15 x1)) ((Pr6_6 x8 ∧ G.Adj x15 x8)) ((Pr6_6 x15 ∧ G.Adj x15 x15)) ((Pr6_6 x16 ∧ G.Adj x15 x16)) ((Pr6_6 x1 ∧ G.Adj x16 x1)) ((Pr6_6 x8 ∧ G.Adj x16 x8)) ((Pr6_6 x15 ∧ G.Adj x16 x15)) ((Pr6_6 x16 ∧ G.Adj x16 x16)) ((Pr6_6 x1 ∧ G.Adj x17 x1)) ((Pr6_6 x8 ∧ G.Adj x17 x8)) ((Pr6_6 x16 ∧ G.Adj x17 x16)) ((Pr6_6 x17 ∧ G.Adj x17 x17)) (Pr7_7 x2) (Pr7_7 x9) (Pr7_7 x18) (Pr7_7 x19) (Pr7_7 x20) ((Pr7_7 x2 ∧ G.Adj x2 x2)) ((Pr7_7 x9 ∧ G.Adj x2 x9)) ((Pr7_7 x18 ∧ G.Adj x2 x18)) ((Pr7_7 x19 ∧ G.Adj x2 x19)) ((Pr7_7 x20 ∧ G.Adj x2 x20)) ((Pr7_7 x2 ∧ G.Adj x9 x2)) ((Pr7_7 x9 ∧ G.Adj x9 x9)) ((Pr7_7 x18 ∧ G.Adj x9 x18)) ((Pr7_7 x19 ∧ G.Adj x9 x19)) ((Pr7_7 x20 ∧ G.Adj x9 x20)) ((Pr7_7 x2 ∧ G.Adj x18 x2)) ((Pr7_7 x9 ∧ G.Adj x18 x9)) ((Pr7_7 x18 ∧ G.Adj x18 x18)) ((Pr7_7 x19 ∧ G.Adj x18 x19)) ((Pr7_7 x20 ∧ G.Adj x18 x20)) ((Pr7_7 x2 ∧ G.Adj x19 x2)) ((Pr7_7 x9 ∧ G.Adj x19 x9)) ((Pr7_7 x19 ∧ G.Adj x19 x19)) ((Pr7_7 x20 ∧ G.Adj x19 x20)) ((Pr7_7 x2 ∧ G.Adj x20 x2)) ((Pr7_7 x9 ∧ G.Adj x20 x9)) ((Pr7_7 x18 ∧ G.Adj x20 x18)) ((Pr7_7 x20 ∧ G.Adj x20 x20)) (Pr7_9 x2) (Pr7_9 x9) (Pr7_9 x18) (Pr7_9 x19) (Pr7_9 x20) (Pr7_9 x7) (Pr7_9 x23) (Pr7_9 x24) ((Pr7_9 x2 ∧ G.Adj x2 x2)) ((Pr7_9 x9 ∧ G.Adj x2 x9)) ((Pr7_9 x18 ∧ G.Adj x2 x18)) ((Pr7_9 x20 ∧ G.Adj x2 x20)) ((Pr7_9 x7 ∧ G.Adj x2 x7)) ((Pr7_9 x7 ∧ G.Adj x2 x7 ∧ x7 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x23 ∧ G.Adj x2 x23 ∧ x23 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x24 ∧ G.Adj x2 x24)) ((Pr7_9 x24 ∧ G.Adj x2 x24 ∧ x24 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x2 ∧ G.Adj x18 x2)) ((Pr7_9 x9 ∧ G.Adj x18 x9)) ((Pr7_9 x18 ∧ G.Adj x18 x18)) ((Pr7_9 x20 ∧ G.Adj x18 x20)) ((Pr7_9 x7 ∧ G.Adj x18 x7)) ((Pr7_9 x7 ∧ G.Adj x18 x7 ∧ x7 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x23 ∧ G.Adj x18 x23 ∧ x23 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x24 ∧ G.Adj x18 x24)) ((Pr7_9 x24 ∧ G.Adj x18 x24 ∧ x24 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x2 ∧ G.Adj x19 x2)) ((Pr7_9 x9 ∧ G.Adj x19 x9)) ((Pr7_9 x18 ∧ G.Adj x19 x18)) ((Pr7_9 x19 ∧ G.Adj x19 x19)) ((Pr7_9 x20 ∧ G.Adj x19 x20)) ((Pr7_9 x7 ∧ G.Adj x19 x7)) ((Pr7_9 x7 ∧ G.Adj x19 x7 ∧ x7 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x24 ∧ G.Adj x19 x24 ∧ x24 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x2 ∧ G.Adj x20 x2)) ((Pr7_9 x9 ∧ G.Adj x20 x9)) ((Pr7_9 x18 ∧ G.Adj x20 x18)) ((Pr7_9 x20 ∧ G.Adj x20 x20)) ((Pr7_9 x7 ∧ G.Adj x20 x7)) ((Pr7_9 x7 ∧ G.Adj x20 x7 ∧ x7 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x23 ∧ G.Adj x20 x23 ∧ x23 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x24 ∧ G.Adj x20 x24 ∧ x24 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x2 ∧ G.Adj x23 x2)) ((Pr7_9 x9 ∧ G.Adj x23 x9)) ((Pr7_9 x19 ∧ G.Adj x23 x19)) ((Pr7_9 x20 ∧ G.Adj x23 x20)) ((Pr7_9 x7 ∧ G.Adj x23 x7)) ((Pr7_9 x7 ∧ G.Adj x23 x7 ∧ x7 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x23 ∧ G.Adj x23 x23)) ((Pr7_9 x23 ∧ G.Adj x23 x23 ∧ x23 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x24 ∧ G.Adj x23 x24 ∧ x24 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x2 ∧ G.Adj x24 x2)) ((Pr7_9 x9 ∧ G.Adj x24 x9)) ((Pr7_9 x18 ∧ G.Adj x24 x18)) ((Pr7_9 x20 ∧ G.Adj x24 x20)) ((Pr7_9 x7 ∧ G.Adj x24 x7)) ((Pr7_9 x7 ∧ G.Adj x24 x7 ∧ x7 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x23 ∧ G.Adj x24 x23 ∧ x23 ∉ [x2,x9,x18,x19,x20])) ((Pr7_9 x24 ∧ G.Adj x24 x24)) ((Pr7_9 x24 ∧ G.Adj x24 x24 ∧ x24 ∉ [x2,x9,x18,x19,x20])) (Pr9_9 x7) (Pr9_9 x23) (Pr9_9 x24) ((Pr9_9 x7 ∧ G.Adj x7 x7)) ((Pr9_9 x24 ∧ G.Adj x7 x24)) ((Pr9_9 x23 ∧ G.Adj x23 x23)) ((Pr9_9 x24 ∧ G.Adj x23 x24)) ((Pr9_9 x7 ∧ G.Adj x24 x7)) ((Pr9_9 x24 ∧ G.Adj x24 x24)) ((x0 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x0 ≠ x0 ∧ x0 ≠ x5)) ((x2 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x2 ≠ x0 ∧ x2 ≠ x5)) ((x5 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x5 ≠ x0 ∧ x5 ≠ x5)) ((x6 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x6 ≠ x0 ∧ x6 ≠ x5)) ((x1 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x1 ≠ x0 ∧ x1 ≠ x5)) ((x7 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x7 ≠ x0 ∧ x7 ≠ x5)) ((x10 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x10 ≠ x0 ∧ x10 ≠ x5)) ((x11 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x11 ≠ x0 ∧ x11 ≠ x5)) ((x8 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x8 ≠ x0 ∧ x8 ≠ x5)) ((x15 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x15 ≠ x0 ∧ x15 ≠ x5)) ((x16 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x16 ≠ x0 ∧ x16 ≠ x5)) ((x17 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x17 ≠ x0 ∧ x17 ≠ x5)) ((x9 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x9 ≠ x0 ∧ x9 ≠ x5)) ((x18 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x18 ≠ x0 ∧ x18 ≠ x5)) ((x19 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x19 ≠ x0 ∧ x19 ≠ x5)) ((x20 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x20 ≠ x0 ∧ x20 ≠ x5)) ((x21 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x21 ≠ x0 ∧ x21 ≠ x5)) ((x22 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x22 ≠ x0 ∧ x22 ≠ x5)) ((x23 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x23 ≠ x0 ∧ x23 ≠ x5)) ((x24 ∉ [x1,x2,x3,x6,x7,x8,x9] ∧ x24 ≠ x0 ∧ x24 ≠ x5))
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
(fun z => n0_4 z)))
(combine
(combine
(fun z => n0_5 z)
(fun z => n0_6 z))
(combine
(fun z => n0_7 z)
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 2 (of_decide_eq_true rfl)))
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r0.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => n1_6 z)
(fun z => n1_7 z)))
(combine
(combine
(fun z => n1_9 z)
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => noMem ((r1.adj x1).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => n2_7 z)
(fun z => n2_8 z)))
(combine
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r2.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => noMem ((r2.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r2.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r2.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => n3_6 z)
(fun z => n3_7 z))
(combine
(fun z => n3_8 z)
(combine
(fun z => n3_9 z)
(fun z => z (r3.edge 2 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r3.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => n4_6 z)
(fun z => n4_7 z))
(combine
(fun z => z (r4.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r4.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r4.edge 3 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => noMem ((r4.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => r6.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r6.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r6.edge 3 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r6.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => n7_8 z)
(fun z => n7_9 z))
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r7.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 4 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r7.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x24).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => r8.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r8.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r8.edge 2 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r8.adj x5).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r8.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => r9.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r9.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r9.edge 2 (of_decide_eq_true rfl))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r9.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r9.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => off4 z)
(fun z => off5 z)))
(combine
(combine
(fun z => nt0 x8 z d8)
(fun z => nt0 x9 z d9))
(combine
(fun z => nt1 x8 z d8)
(fun z => nt1 x9 z d9))))
(combine
(combine
(combine
(fun z => nt2 x8 z d8)
(fun z => nt2 x9 z d9))
(combine
(fun z => nt3 x8 z d8)
(fun z => nt3 x9 z d9)))
(combine
(combine
(fun z => nt4 x8 z d8)
(fun z => nt4 x9 z d9))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))))
(combine
(combine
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
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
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
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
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
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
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
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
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
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => noMem (o3 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o6 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))
(combine
(combine
(combine
(fun z => noMem (o6 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o6 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o6 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(combine
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(combine
(fun z => noMem (o7 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o8 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o9 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem (o9 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => deny gr0_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => gr0_1.outside x1 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x2 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr0_1.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr0_1.block x4 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x5 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr0_1.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_1.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr0_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr0_2.block x1 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr0_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 (z.1.2).symm)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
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
(fun z => gr0_2.block x3 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x4 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x5 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr0_2.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x7 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => gr0_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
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
(fun z => gr1_2.block x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => gr1_2.block x5 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr1_2.block x5 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr1_2.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_2.block x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(combine
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_2.block x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => gr6_6.blockOne x1 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x8 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x15 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr6_6.blockOne x16 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x17 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => deny gr7_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr7_7.blockOne x2 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2) allZ)))))))
(combine
(fun z => gr7_7.blockOne x2 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => gr7_7.blockOne x9 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => gr7_7.blockOne x9 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr7_7.blockOne x18 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => gr7_7.blockOne x18 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))))))
(combine
(combine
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
(fun z => gr7_7.blockOne x19 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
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
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr7_7.blockOne x20 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => deny gr7_9.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr7_9.block x2 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(combine
(fun z => gr7_9.outside x9 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_9.block x18 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(combine
(combine
(fun z => gr7_9.block x19 z.1 x23 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr7_9.block x20 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => gr7_9.outside x7 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => gr7_9.block x23 z.1 x18 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_9.block x24 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(combine
(fun z => deny gr9_9.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => gr9_9.blockOne x7 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr9_9.blockOne x23 z.1 x7 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr9_9.blockOne x24 z.1 x23 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => deny ((r1.add (r2.add (r3.add (r6.add (r7.add (r8.add r9.span)))))).exit c (by simp) (by change 7 + 2 < n; omega) x0 x5) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))))))))))
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (z.2).symm)))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (z.2).symm)))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))))
end NineQuarters
