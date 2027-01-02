import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatPair5FF (include_str "CasePair5FF.cnf") (include_str "CasePair5FF.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludePair5FF (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin n)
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
    (d1 : G.degree x1 = 5)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (a1_5 : G.Adj x1 x5)
    (n1_6 : x1 ≠ x6)
    (a1_6 : G.Adj x1 x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (d2 : G.degree x2 = 5)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (d3 : G.degree x3 = 5)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (a3_7 : G.Adj x3 x7)
    (n3_8 : x3 ≠ x8)
    (d4 : G.degree x4 = 5)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (a4_8 : G.Adj x4 x8)
    (d5 : G.degree x5 = 4)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (d7 : G.degree x7 = 3)
    (d8 : G.degree x8 = 3)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt2 : ∀ t, G.Adj x2 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [x5,x6] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp [n5_6]) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5,x6] [x2,x3,x4] 2 d1 (by simp [n0_5,n0_6,n0_5.symm,n5_6,n0_6.symm,n5_6.symm]) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm,a1_5,a1_6])
  obtain ⟨x9,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x10,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x5,x6,x9,x10] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4,x5,x6] 4 d2 (by simp []) (by simp [n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_2.symm])
  obtain ⟨x11,l2t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x12,l2t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x13,l2t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x14,l2t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x2 [x0,x11,x12,x13,x14] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x7] [x1,x2,x4,x5,x6] 3 d3 (by simp [n0_7,n0_7.symm]) (by simp [n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a0_3.symm,a3_7])
  obtain ⟨x15,l3t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x16,l3t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x17,l3t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x3 [x0,x7,x15,x16,x17] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x8] [x1,x2,x3,x5,x6] 3 d4 (by simp [n0_8,n0_8.symm]) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm,a4_8])
  obtain ⟨x18,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x19,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x20,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x8,x18,x19,x20] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x1] [x0,x2,x3,x4,x6] 3 d5 (by simp []) (by simp [n0_2,n0_3,n0_4,n0_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a1_5.symm])
  obtain ⟨x21,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x22,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x23,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x1,x21,x22,x23] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1] [x0,x2,x3,x4,x5] 3 d6 (by simp []) (by simp [n0_2,n0_3,n0_4,n0_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a1_6.symm])
  obtain ⟨x24,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x25,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x26,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x1,x24,x25,x26] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x3] [x0,x1,x2,x4,x5,x6] 2 d7 (by simp []) (by simp [n0_1,n0_2,n0_4,n0_5,n0_6,n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a3_7.symm])
  obtain ⟨x27,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x28,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x3,x27,x28] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x4] [x0,x1,x2,x3,x5,x6] 2 d8 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_5,n0_6,n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a4_8.symm])
  obtain ⟨x29,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x30,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x4,x29,x30] at r8
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr4_8,gr4_8⟩ := r4.ringPair r8 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_4,gr3_4⟩ := r3.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_8,gr3_8⟩ := r3.ringPair r8 hn c h (by omega)
  obtain ⟨Pr4_7,gr4_7⟩ := r4.ringPair r7 hn c h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  have bad := unsatPair5FF (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x6) (x0 = x7) (x0 = x8) (G.Adj x0 x1) (x1 = x2) (x1 = x3) (x1 = x4) (G.Adj x0 x2) (x2 = x3) (x2 = x4) (x3 = x4) (G.Adj x0 x0) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (G.Adj x0 x17) (x1 = x17) (x2 = x17) (x3 = x17) (x4 = x17) (G.Adj x0 x20) (x1 = x20) (x2 = x20) (x3 = x20) (x4 = x20) (G.Adj x0 x28) (x1 = x28) (x2 = x28) (x3 = x28) (x4 = x28) (G.Adj x0 x29) (x1 = x29) (x2 = x29) (x3 = x29) (x4 = x29) (G.Adj x0 x30) (x1 = x30) (x2 = x30) (x3 = x30) (x4 = x30) (x1 = x6) (G.Adj x1 x9) (x9 = x10) (G.Adj x1 x2) (x2 = x5) (x2 = x6) (x2 = x9) (x2 = x10) (G.Adj x1 x3) (x3 = x5) (x3 = x6) (x3 = x9) (x3 = x10) (G.Adj x1 x4) (x4 = x5) (x4 = x6) (x4 = x9) (x4 = x10) (G.Adj x1 x16) (x0 = x16) (x5 = x16) (x6 = x16) (x9 = x16) (x10 = x16) (G.Adj x1 x17) (x0 = x17) (x5 = x17) (x6 = x17) (x9 = x17) (x10 = x17) (G.Adj x1 x27) (x0 = x27) (x5 = x27) (x6 = x27) (x9 = x27) (x10 = x27) (G.Adj x1 x28) (x0 = x28) (x5 = x28) (x6 = x28) (x9 = x28) (x10 = x28) (G.Adj x1 x29) (x0 = x29) (x5 = x29) (x6 = x29) (x9 = x29) (x10 = x29) (G.Adj x1 x30) (x0 = x30) (x5 = x30) (x6 = x30) (x9 = x30) (x10 = x30) (x0 = x15) (G.Adj x3 x16) (G.Adj x3 x17) (x1 = x15) (x1 = x16) (G.Adj x2 x3) (x2 = x15) (x2 = x16) (G.Adj x3 x4) (x4 = x15) (x4 = x16) (G.Adj x3 x6) (x6 = x7) (x6 = x15) (G.Adj x3 x8) (x7 = x8) (x8 = x15) (x8 = x16) (x8 = x17) (G.Adj x3 x20) (x0 = x20) (x7 = x20) (x15 = x20) (x16 = x20) (x17 = x20) (G.Adj x3 x27) (x7 = x27) (x15 = x27) (x16 = x27) (x17 = x27) (G.Adj x3 x28) (x7 = x28) (x15 = x28) (x16 = x28) (x17 = x28) (x8 = x20) (G.Adj x4 x19) (G.Adj x4 x20) (x1 = x18) (x1 = x19) (G.Adj x2 x4) (x2 = x18) (x2 = x19) (x3 = x18) (x3 = x19) (G.Adj x4 x7) (x7 = x18) (x7 = x19) (G.Adj x4 x15) (x15 = x18) (x15 = x19) (G.Adj x4 x29) (x8 = x29) (x18 = x29) (x19 = x29) (x20 = x29) (G.Adj x4 x30) (x8 = x30) (x18 = x30) (x19 = x30) (x20 = x30) (x3 = x27) (G.Adj x7 x27) (x27 = x28) (G.Adj x7 x28) (G.Adj x8 x29) (x29 = x30) (G.Adj x8 x30) (G.Adj x1 x7) (G.Adj x1 x8) (G.Adj x2 x7) (G.Adj x2 x8) (G.Adj x5 x7) (G.Adj x5 x8) (G.Adj x6 x7) (G.Adj x6 x8) (x0 = x0) (G.Adj x0 x18) (x1 = x1) (G.Adj x1 x1) (G.Adj x1 x15) (x1 = x27) (x2 = x2) (G.Adj x2 x2) (x2 = x27) (G.Adj x2 x10) (G.Adj x2 x15) (x3 = x3) (G.Adj x3 x3) (x3 = x16) (G.Adj x3 x18) (x4 = x4) (G.Adj x4 x4) (x4 = x27) (x7 = x7) (G.Adj x7 x7) (G.Adj x7 x8) (G.Adj x7 x15) (G.Adj x7 x18) (G.Adj x7 x20) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x15) (G.Adj x8 x17) (G.Adj x8 x18) (G.Adj x10 x19) (x15 = x15) (G.Adj x15 x15) (G.Adj x15 x17) (G.Adj x15 x18) (G.Adj x15 x20) (G.Adj x15 x30) (x16 = x16) (G.Adj x15 x16) (G.Adj x16 x16) (G.Adj x16 x27) (x17 = x17) (G.Adj x17 x17) (G.Adj x17 x18) (G.Adj x17 x20) (G.Adj x17 x28) (x18 = x18) (G.Adj x18 x18) (G.Adj x18 x19) (G.Adj x18 x20) (G.Adj x18 x30) (x19 = x19) (G.Adj x19 x19) (G.Adj x19 x29) (x20 = x20) (G.Adj x19 x20) (G.Adj x20 x20) (G.Adj x20 x29) (G.Adj x20 x30) (x27 = x27) (G.Adj x15 x27) (G.Adj x27 x27) (x28 = x28) (G.Adj x15 x28) (G.Adj x28 x28) (x29 = x29) (G.Adj x18 x29) (G.Adj x29 x29) (G.Adj x29 x30) (x30 = x30) (G.Adj x30 x30) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x3 ∧ G.Adj x1 x3)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x3 ∧ G.Adj x2 x3)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x1 ∧ G.Adj x3 x1)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x4 ∧ G.Adj x3 x4)) ((Pr0_0 x1 ∧ G.Adj x4 x1)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x3 ∧ G.Adj x4 x3)) ((Pr0_0 x4 ∧ G.Adj x4 x4)) (Pr3_7 x0) (Pr3_7 x7) (Pr3_7 x15) (Pr3_7 x16) (Pr3_7 x17) (Pr3_7 x3) (Pr3_7 x27) (Pr3_7 x28) ((Pr3_7 x0 ∧ G.Adj x0 x0)) ((Pr3_7 x7 ∧ G.Adj x0 x7)) ((Pr3_7 x15 ∧ G.Adj x0 x15)) ((Pr3_7 x17 ∧ G.Adj x0 x17)) ((Pr3_7 x3 ∧ G.Adj x0 x3)) ((Pr3_7 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x27 ∧ G.Adj x0 x27 ∧ x27 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x28 ∧ G.Adj x0 x28)) ((Pr3_7 x28 ∧ G.Adj x0 x28 ∧ x28 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x7 ∧ G.Adj x15 x7)) ((Pr3_7 x15 ∧ G.Adj x15 x15)) ((Pr3_7 x16 ∧ G.Adj x15 x16)) ((Pr3_7 x17 ∧ G.Adj x15 x17)) ((Pr3_7 x3 ∧ G.Adj x15 x3)) ((Pr3_7 x3 ∧ G.Adj x15 x3 ∧ x3 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x27 ∧ G.Adj x15 x27 ∧ x27 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x28 ∧ G.Adj x15 x28 ∧ x28 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x7 ∧ G.Adj x16 x7)) ((Pr3_7 x15 ∧ G.Adj x16 x15)) ((Pr3_7 x16 ∧ G.Adj x16 x16)) ((Pr3_7 x17 ∧ G.Adj x16 x17)) ((Pr3_7 x3 ∧ G.Adj x16 x3)) ((Pr3_7 x3 ∧ G.Adj x16 x3 ∧ x3 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x27 ∧ G.Adj x16 x27 ∧ x27 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x28 ∧ G.Adj x16 x28 ∧ x28 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x0 ∧ G.Adj x17 x0)) ((Pr3_7 x7 ∧ G.Adj x17 x7)) ((Pr3_7 x15 ∧ G.Adj x17 x15)) ((Pr3_7 x17 ∧ G.Adj x17 x17)) ((Pr3_7 x3 ∧ G.Adj x17 x3)) ((Pr3_7 x3 ∧ G.Adj x17 x3 ∧ x3 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x27 ∧ G.Adj x17 x27 ∧ x27 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x28 ∧ G.Adj x17 x28 ∧ x28 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x7 ∧ G.Adj x27 x7)) ((Pr3_7 x15 ∧ G.Adj x27 x15)) ((Pr3_7 x16 ∧ G.Adj x27 x16)) ((Pr3_7 x17 ∧ G.Adj x27 x17)) ((Pr3_7 x3 ∧ G.Adj x27 x3)) ((Pr3_7 x3 ∧ G.Adj x27 x3 ∧ x3 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x27 ∧ G.Adj x27 x27)) ((Pr3_7 x27 ∧ G.Adj x27 x27 ∧ x27 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x28 ∧ G.Adj x27 x28 ∧ x28 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x0 ∧ G.Adj x28 x0)) ((Pr3_7 x7 ∧ G.Adj x28 x7)) ((Pr3_7 x15 ∧ G.Adj x28 x15)) ((Pr3_7 x17 ∧ G.Adj x28 x17)) ((Pr3_7 x3 ∧ G.Adj x28 x3)) ((Pr3_7 x3 ∧ G.Adj x28 x3 ∧ x3 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x27 ∧ G.Adj x28 x27 ∧ x27 ∉ [x0,x7,x15,x16,x17])) ((Pr3_7 x28 ∧ G.Adj x28 x28)) ((Pr3_7 x28 ∧ G.Adj x28 x28 ∧ x28 ∉ [x0,x7,x15,x16,x17])) (Pr4_8 x0) (Pr4_8 x8) (Pr4_8 x18) (Pr4_8 x19) (Pr4_8 x20) (Pr4_8 x4) (Pr4_8 x29) (Pr4_8 x30) ((Pr4_8 x0 ∧ G.Adj x0 x0)) ((Pr4_8 x8 ∧ G.Adj x0 x8)) ((Pr4_8 x18 ∧ G.Adj x0 x18)) ((Pr4_8 x20 ∧ G.Adj x0 x20)) ((Pr4_8 x4 ∧ G.Adj x0 x4)) ((Pr4_8 x4 ∧ G.Adj x0 x4 ∧ x4 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x29 ∧ G.Adj x0 x29 ∧ x29 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x30 ∧ G.Adj x0 x30)) ((Pr4_8 x30 ∧ G.Adj x0 x30 ∧ x30 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x8 ∧ G.Adj x18 x8)) ((Pr4_8 x18 ∧ G.Adj x18 x18)) ((Pr4_8 x19 ∧ G.Adj x18 x19)) ((Pr4_8 x20 ∧ G.Adj x18 x20)) ((Pr4_8 x4 ∧ G.Adj x18 x4)) ((Pr4_8 x4 ∧ G.Adj x18 x4 ∧ x4 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x29 ∧ G.Adj x18 x29)) ((Pr4_8 x29 ∧ G.Adj x18 x29 ∧ x29 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x30 ∧ G.Adj x18 x30)) ((Pr4_8 x30 ∧ G.Adj x18 x30 ∧ x30 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x8 ∧ G.Adj x19 x8)) ((Pr4_8 x18 ∧ G.Adj x19 x18)) ((Pr4_8 x19 ∧ G.Adj x19 x19)) ((Pr4_8 x20 ∧ G.Adj x19 x20)) ((Pr4_8 x4 ∧ G.Adj x19 x4)) ((Pr4_8 x4 ∧ G.Adj x19 x4 ∧ x4 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x29 ∧ G.Adj x19 x29 ∧ x29 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x30 ∧ G.Adj x19 x30 ∧ x30 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x0 ∧ G.Adj x20 x0)) ((Pr4_8 x8 ∧ G.Adj x20 x8)) ((Pr4_8 x18 ∧ G.Adj x20 x18)) ((Pr4_8 x20 ∧ G.Adj x20 x20)) ((Pr4_8 x4 ∧ G.Adj x20 x4)) ((Pr4_8 x4 ∧ G.Adj x20 x4 ∧ x4 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x29 ∧ G.Adj x20 x29 ∧ x29 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x30 ∧ G.Adj x20 x30 ∧ x30 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x8 ∧ G.Adj x29 x8)) ((Pr4_8 x18 ∧ G.Adj x29 x18)) ((Pr4_8 x19 ∧ G.Adj x29 x19)) ((Pr4_8 x20 ∧ G.Adj x29 x20)) ((Pr4_8 x4 ∧ G.Adj x29 x4)) ((Pr4_8 x4 ∧ G.Adj x29 x4 ∧ x4 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x29 ∧ G.Adj x29 x29)) ((Pr4_8 x29 ∧ G.Adj x29 x29 ∧ x29 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x30 ∧ G.Adj x29 x30 ∧ x30 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x0 ∧ G.Adj x30 x0)) ((Pr4_8 x8 ∧ G.Adj x30 x8)) ((Pr4_8 x18 ∧ G.Adj x30 x18)) ((Pr4_8 x20 ∧ G.Adj x30 x20)) ((Pr4_8 x4 ∧ G.Adj x30 x4)) ((Pr4_8 x4 ∧ G.Adj x30 x4 ∧ x4 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x29 ∧ G.Adj x30 x29 ∧ x29 ∉ [x0,x8,x18,x19,x20])) ((Pr4_8 x30 ∧ G.Adj x30 x30)) ((Pr4_8 x30 ∧ G.Adj x30 x30 ∧ x30 ∉ [x0,x8,x18,x19,x20])) (Pr7_7 x3) (Pr7_7 x27) (Pr7_7 x28) ((Pr7_7 x3 ∧ G.Adj x3 x3)) ((Pr7_7 x27 ∧ G.Adj x3 x27)) ((Pr7_7 x28 ∧ G.Adj x3 x28)) ((Pr7_7 x27 ∧ G.Adj x27 x27)) ((Pr7_7 x28 ∧ G.Adj x27 x28)) ((Pr7_7 x3 ∧ G.Adj x28 x3)) ((Pr7_7 x28 ∧ G.Adj x28 x28)) (Pr8_8 x4) (Pr8_8 x29) (Pr8_8 x30) ((Pr8_8 x4 ∧ G.Adj x4 x4)) ((Pr8_8 x29 ∧ G.Adj x4 x29)) ((Pr8_8 x30 ∧ G.Adj x4 x30)) ((Pr8_8 x29 ∧ G.Adj x29 x29)) ((Pr8_8 x30 ∧ G.Adj x29 x30)) ((Pr8_8 x4 ∧ G.Adj x30 x4)) ((Pr8_8 x29 ∧ G.Adj x30 x29)) ((Pr8_8 x30 ∧ G.Adj x30 x30)) (Pr3_4 x0) (Pr3_4 x7) (Pr3_4 x15) (Pr3_4 x16) (Pr3_4 x17) (Pr3_4 x8) (Pr3_4 x18) (Pr3_4 x19) (Pr3_4 x20) ((Pr3_4 x0 ∧ G.Adj x0 x0)) ((Pr3_4 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x7 ∧ G.Adj x0 x7)) ((Pr3_4 x16 ∧ G.Adj x0 x16)) ((Pr3_4 x17 ∧ G.Adj x0 x17)) ((Pr3_4 x8 ∧ G.Adj x0 x8)) ((Pr3_4 x8 ∧ G.Adj x0 x8 ∧ x8 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x18 ∧ G.Adj x0 x18 ∧ x18 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x19 ∧ G.Adj x0 x19)) ((Pr3_4 x19 ∧ G.Adj x0 x19 ∧ x19 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x20 ∧ G.Adj x0 x20)) ((Pr3_4 x20 ∧ G.Adj x0 x20 ∧ x20 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x0 ∧ G.Adj x7 x0)) ((Pr3_4 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x7 ∧ G.Adj x7 x7)) ((Pr3_4 x15 ∧ G.Adj x7 x15)) ((Pr3_4 x16 ∧ G.Adj x7 x16)) ((Pr3_4 x8 ∧ G.Adj x7 x8 ∧ x8 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x18 ∧ G.Adj x7 x18 ∧ x18 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x19 ∧ G.Adj x7 x19)) ((Pr3_4 x19 ∧ G.Adj x7 x19 ∧ x19 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x20 ∧ G.Adj x7 x20 ∧ x20 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x0 ∧ G.Adj x15 x0)) ((Pr3_4 x0 ∧ G.Adj x15 x0 ∧ x0 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x7 ∧ G.Adj x15 x7)) ((Pr3_4 x15 ∧ G.Adj x15 x15)) ((Pr3_4 x16 ∧ G.Adj x15 x16)) ((Pr3_4 x17 ∧ G.Adj x15 x17)) ((Pr3_4 x8 ∧ G.Adj x15 x8)) ((Pr3_4 x8 ∧ G.Adj x15 x8 ∧ x8 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x18 ∧ G.Adj x15 x18 ∧ x18 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x19 ∧ G.Adj x15 x19)) ((Pr3_4 x19 ∧ G.Adj x15 x19 ∧ x19 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x20 ∧ G.Adj x15 x20)) ((Pr3_4 x20 ∧ G.Adj x15 x20 ∧ x20 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x0 ∧ G.Adj x17 x0)) ((Pr3_4 x0 ∧ G.Adj x17 x0 ∧ x0 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x7 ∧ G.Adj x17 x7)) ((Pr3_4 x15 ∧ G.Adj x17 x15)) ((Pr3_4 x16 ∧ G.Adj x17 x16)) ((Pr3_4 x17 ∧ G.Adj x17 x17)) ((Pr3_4 x8 ∧ G.Adj x17 x8 ∧ x8 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x18 ∧ G.Adj x17 x18 ∧ x18 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x19 ∧ G.Adj x17 x19)) ((Pr3_4 x19 ∧ G.Adj x17 x19 ∧ x19 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x20 ∧ G.Adj x17 x20 ∧ x20 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x0 ∧ G.Adj x8 x0)) ((Pr3_4 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x7 ∧ G.Adj x8 x7)) ((Pr3_4 x15 ∧ G.Adj x8 x15)) ((Pr3_4 x16 ∧ G.Adj x8 x16)) ((Pr3_4 x17 ∧ G.Adj x8 x17)) ((Pr3_4 x8 ∧ G.Adj x8 x8)) ((Pr3_4 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x18 ∧ G.Adj x8 x18 ∧ x18 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x19 ∧ G.Adj x8 x19)) ((Pr3_4 x19 ∧ G.Adj x8 x19 ∧ x19 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x20 ∧ G.Adj x8 x20 ∧ x20 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x0 ∧ G.Adj x18 x0)) ((Pr3_4 x0 ∧ G.Adj x18 x0 ∧ x0 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x7 ∧ G.Adj x18 x7)) ((Pr3_4 x15 ∧ G.Adj x18 x15)) ((Pr3_4 x16 ∧ G.Adj x18 x16)) ((Pr3_4 x17 ∧ G.Adj x18 x17)) ((Pr3_4 x8 ∧ G.Adj x18 x8)) ((Pr3_4 x8 ∧ G.Adj x18 x8 ∧ x8 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x18 ∧ G.Adj x18 x18)) ((Pr3_4 x18 ∧ G.Adj x18 x18 ∧ x18 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x19 ∧ G.Adj x18 x19)) ((Pr3_4 x19 ∧ G.Adj x18 x19 ∧ x19 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x20 ∧ G.Adj x18 x20)) ((Pr3_4 x20 ∧ G.Adj x18 x20 ∧ x20 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x0 ∧ G.Adj x20 x0)) ((Pr3_4 x0 ∧ G.Adj x20 x0 ∧ x0 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x7 ∧ G.Adj x20 x7)) ((Pr3_4 x15 ∧ G.Adj x20 x15)) ((Pr3_4 x16 ∧ G.Adj x20 x16)) ((Pr3_4 x17 ∧ G.Adj x20 x17)) ((Pr3_4 x8 ∧ G.Adj x20 x8 ∧ x8 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x18 ∧ G.Adj x20 x18 ∧ x18 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x19 ∧ G.Adj x20 x19)) ((Pr3_4 x19 ∧ G.Adj x20 x19 ∧ x19 ∉ [x0,x7,x15,x16,x17])) ((Pr3_4 x20 ∧ G.Adj x20 x20)) ((Pr3_4 x20 ∧ G.Adj x20 x20 ∧ x20 ∉ [x0,x7,x15,x16,x17]))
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
(fun z => n0_6 z)
(fun z => n0_7 z))
(combine
(fun z => n0_8 z)
(combine
(fun z => z (r0.edge 0 (of_decide_eq_true rfl)))
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 1 (of_decide_eq_true rfl)))
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r0.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n1_6 z))
(combine
(fun z => n1_7 z)
(combine
(fun z => n1_8 z)
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => r1.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r1.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r1.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r1.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r1.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r1.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r1.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r1.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r1.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n2_5 z))
(combine
(fun z => n2_6 z)
(fun z => n2_7 z)))
(combine
(combine
(fun z => n2_8 z)
(fun z => n3_5 z))
(combine
(fun z => n3_6 z)
(combine
(fun z => n3_7 z)
(fun z => n3_8 z)))))
(combine
(combine
(combine
(fun z => r3.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r3.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r3.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 3 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => z (r3.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r3.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r3.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r3.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => n4_5 z)
(fun z => n4_6 z))
(combine
(fun z => n4_7 z)
(combine
(fun z => n4_8 z)
(fun z => r4.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r4.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r4.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => z (r4.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r4.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r4.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r4.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r4.adj x29).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r4.adj x30).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => n6_7 z)
(fun z => r7.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r7.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r7.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => r8.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r8.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r8.edge 1 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => r8.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r8.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => nt1 x7 z d7)
(fun z => nt1 x8 z d8)))
(combine
(combine
(fun z => nt2 x7 z d7)
(fun z => nt2 x8 z d8))
(combine
(fun z => nt5 x7 z d7)
(combine
(fun z => nt5 x8 z d8)
(fun z => nt6 x7 z d7))))))
(combine
(combine
(combine
(combine
(fun z => nt6 x8 z d8)
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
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
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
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
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))))))
(combine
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
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))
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
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => noMem (o1 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o1 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o3 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o3 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o3 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o3 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o4 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o4 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o4 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))))
(combine
(combine
(combine
(fun z => noMem (o4 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o4 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o7 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o8 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x1 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr0_0.blockOne x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x1 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x2 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr0_0.blockOne x2 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x2 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => gr0_0.blockOne x3 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x3 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr0_0.blockOne x4 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x4 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr0_0.blockOne x4 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => deny gr3_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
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
(fun z => gr3_7.block x0 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(combine
(fun z => gr3_7.outside x7 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr3_7.block x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr3_7.block x16 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => gr3_7.block x17 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(combine
(fun z => gr3_7.outside x3 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => gr3_7.block x27 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => gr3_7.block x28 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => deny gr4_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr4_8.block x0 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => gr4_8.outside x8 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr4_8.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => gr4_8.block x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => gr4_8.block x20 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr4_8.outside x4 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => gr4_8.block x29 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr4_8.block x30 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(fun z => deny gr7_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => gr7_7.blockOne x3 z.1 x27 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => gr7_7.blockOne x3 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => gr7_7.blockOne x27 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr7_7.blockOne x28 z.1 x27 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr8_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr8_8.blockOne x4 z.1 x29 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => gr8_8.blockOne x4 z.1 x30 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => gr8_8.blockOne x29 z.1 x4 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr8_8.blockOne x30 z.1 x4 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr8_8.blockOne x30 z.1 x29 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr3_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_4.block x0 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(combine
(fun z => gr3_4.block x7 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => gr3_4.block x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr3_4.block x15 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_4.outside x16 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(fun z => gr3_4.block x17 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_4.block x17 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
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
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr3_4.block x8 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_4.block x8 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr3_4.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_4.block x18 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr3_4.outside x19 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_4.block x20 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr3_4.block x20 z.1 x17 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))))))))))
end NineQuarters
