import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatTwB (include_str "CaseTwB.cnf") (include_str "CaseTwB.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeTwB (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (a1_3 : G.Adj x1 x3)
    (n1_4 : x1 ≠ x4)
    (a1_4 : G.Adj x1 x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (a2_3 : G.Adj x2 x3)
    (n2_4 : x2 ≠ x4)
    (a2_4 : G.Adj x2 x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_8 : x4 ≠ x8)
    (d5 : G.degree x5 = 6)
    (n5_6 : x5 ≠ x6)
    (a5_6 : G.Adj x5 x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (a6_7 : G.Adj x6 x7)
    (n6_8 : x6 ≠ x8)
    (a6_8 : G.Adj x6 x8)
    (d7 : G.degree x7 = 4)
    (n7_8 : x7 ≠ x8)
    (d8 : G.degree x8 = 5)
    (off0 : ¬ G.Adj x1 x2)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    : False := by
  have a5_7 := degree_three_triangle (by omega) h.one d6 a5_6.symm a6_7 n5_7
  have a5_8 := degree_three_triangle (by omega) h.one d6 a5_6.symm a6_8 n5_8
  have a7_8 := degree_three_triangle (by omega) h.one d6 a6_7 a6_8 n7_8
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [x5] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x3,x4] [x2,x5] 2 d1 (by simp [n0_3,n0_4,n0_3.symm,n3_4,n0_4.symm,n3_4.symm]) (by simp [n2_5]) (by simp [a0_1.symm,a1_3,a1_4])
  obtain ⟨x9,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x10,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x3,x4,x9,x10] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x3,x4] [x1,x5] 3 d2 (by simp [n0_3,n0_4,n0_3.symm,n3_4,n0_4.symm,n3_4.symm]) (by simp [n1_5]) (by simp [a0_2.symm,a2_3,a2_4])
  obtain ⟨x11,l2t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x12,l2t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x13,l2t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x2 [x0,x3,x4,x11,x12,x13] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x2,x5] [x4] 0 d3 (by simp [n0_1,n0_2,n0_5,n0_1.symm,n1_2,n1_5,n0_2.symm,n1_2.symm,n2_5,n0_5.symm,n1_5.symm,n2_5.symm]) (by simp []) (by simp [a0_3.symm,a1_3.symm,a2_3.symm,a3_5])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x1,x2,x5] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x1,x2] [x3,x5] 1 d4 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n3_5]) (by simp [a0_4.symm,a1_4.symm,a2_4.symm])
  obtain ⟨x14,l4t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x4 [x0,x1,x2,x14] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x3,x6,x7,x8] [x0,x1,x2,x4] 2 d5 (by simp [n3_6,n3_7,n3_8,n3_6.symm,n6_7,n6_8,n3_7.symm,n6_7.symm,n7_8,n3_8.symm,n6_8.symm,n7_8.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_5.symm,a5_6,a5_7,a5_8])
  obtain ⟨x15,l5t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x16,l5t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x5 [x3,x6,x7,x8,x15,x16] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x5,x7,x8] [x0,x1,x2,x3,x4] 0 d6 (by simp [n5_7,n5_8,n5_7.symm,n7_8,n5_8.symm,n7_8.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n1_2,n1_3,n1_4,n2_3,n2_4,n3_4]) (by simp [a5_6.symm,a6_7,a6_8])
  obtain rfl := len0 len0x
  change Row G x6 [x5,x7,x8] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x6,x5,x8] [x0,x1,x2,x3,x4] 1 d7 (by simp [n5_6.symm,n6_8,n5_6,n5_8,n6_8.symm,n5_8.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n1_2,n1_3,n1_4,n2_3,n2_4,n3_4]) (by simp [a6_7.symm,a5_7.symm,a7_8])
  obtain ⟨x17,l7t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x7 [x6,x5,x8,x17] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x6,x5,x7] [x0,x1,x2,x3,x4] 2 d8 (by simp [n5_6.symm,n6_7,n5_6,n5_7,n6_7.symm,n5_7.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n1_2,n1_3,n1_4,n2_3,n2_4,n3_4]) (by simp [a6_8.symm,a5_8.symm,a7_8.symm])
  obtain ⟨x18,l8t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x19,l8t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x8 [x6,x5,x7,x18,x19] at r8
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  obtain ⟨Pr5_7,gr5_7⟩ := r5.ringPair r7 hn c h (by omega)
  obtain ⟨Pr5_8,gr5_8⟩ := r5.ringPair r8 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  have bad := unsatTwB (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (G.Adj x0 x1) (x1 = x2) (x1 = x3) (x1 = x4) (G.Adj x0 x2) (x2 = x3) (x2 = x4) (x3 = x4) (G.Adj x0 x4) (G.Adj x0 x0) (G.Adj x0 x5) (x1 = x5) (x2 = x5) (x3 = x5) (x4 = x5) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (G.Adj x0 x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (G.Adj x0 x13) (x1 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (x1 = x6) (x0 = x10) (G.Adj x1 x4) (G.Adj x1 x9) (G.Adj x1 x10) (G.Adj x1 x5) (x5 = x9) (x5 = x10) (G.Adj x1 x7) (x7 = x9) (x7 = x10) (G.Adj x1 x8) (x8 = x9) (x8 = x10) (G.Adj x1 x17) (x0 = x17) (x3 = x17) (x4 = x17) (x9 = x17) (x10 = x17) (x2 = x6) (G.Adj x2 x11) (G.Adj x2 x12) (G.Adj x2 x13) (G.Adj x2 x5) (x5 = x11) (x5 = x12) (x5 = x13) (G.Adj x2 x17) (x11 = x17) (x12 = x17) (x13 = x17) (G.Adj x3 x3) (G.Adj x3 x4) (G.Adj x3 x6) (x5 = x6) (G.Adj x3 x7) (x5 = x7) (G.Adj x3 x8) (x5 = x8) (G.Adj x3 x10) (x4 = x6) (x6 = x7) (x6 = x8) (x6 = x16) (x7 = x15) (x7 = x16) (x8 = x15) (x8 = x16) (G.Adj x5 x15) (G.Adj x5 x16) (x1 = x15) (x1 = x16) (x2 = x15) (x2 = x16) (G.Adj x4 x5) (x4 = x15) (x4 = x16) (G.Adj x5 x17) (x6 = x17) (x7 = x17) (x8 = x17) (x15 = x17) (x16 = x17) (G.Adj x6 x6) (G.Adj x6 x15) (x5 = x15) (G.Adj x6 x16) (x5 = x16) (G.Adj x6 x17) (x5 = x17) (G.Adj x7 x17) (x1 = x17) (G.Adj x4 x7) (G.Adj x8 x18) (x1 = x18) (x1 = x19) (G.Adj x4 x8) (x4 = x18) (x4 = x19) (G.Adj x8 x16) (x16 = x18) (x16 = x19) (G.Adj x8 x17) (x17 = x18) (x17 = x19) (G.Adj x1 x2) (G.Adj x0 x15) (G.Adj x0 x16) (G.Adj x0 x17) (x1 = x1) (G.Adj x1 x1) (x2 = x2) (G.Adj x2 x2) (x1 = x11) (G.Adj x2 x15) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x9) (G.Adj x4 x10) (x5 = x5) (G.Adj x5 x5) (x0 = x15) (x6 = x6) (x7 = x7) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x15) (x0 = x18) (x9 = x9) (G.Adj x9 x9) (x10 = x10) (G.Adj x10 x10) (x15 = x15) (G.Adj x15 x15) (G.Adj x15 x16) (x16 = x16) (G.Adj x16 x16) (x17 = x17) (G.Adj x15 x17) (G.Adj x16 x17) (G.Adj x17 x17) (Pr1_1 x0) (Pr1_1 x3) (Pr1_1 x4) (Pr1_1 x9) (Pr1_1 x10) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x4 ∧ G.Adj x0 x4)) ((Pr1_1 x9 ∧ G.Adj x0 x9)) ((Pr1_1 x10 ∧ G.Adj x0 x10)) ((Pr1_1 x3 ∧ G.Adj x3 x3)) ((Pr1_1 x4 ∧ G.Adj x3 x4)) ((Pr1_1 x9 ∧ G.Adj x3 x9)) ((Pr1_1 x10 ∧ G.Adj x3 x10)) ((Pr1_1 x3 ∧ G.Adj x4 x3)) ((Pr1_1 x4 ∧ G.Adj x4 x4)) ((Pr1_1 x9 ∧ G.Adj x4 x9)) ((Pr1_1 x10 ∧ G.Adj x4 x10)) ((Pr1_1 x0 ∧ G.Adj x9 x0)) ((Pr1_1 x4 ∧ G.Adj x9 x4)) ((Pr1_1 x9 ∧ G.Adj x9 x9)) ((Pr1_1 x10 ∧ G.Adj x9 x10)) ((Pr1_1 x0 ∧ G.Adj x10 x0)) ((Pr1_1 x3 ∧ G.Adj x10 x3)) ((Pr1_1 x4 ∧ G.Adj x10 x4)) ((Pr1_1 x10 ∧ G.Adj x10 x10)) (Pr3_3 x0) (Pr3_3 x1) (Pr3_3 x2) (Pr3_3 x5) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x1 ∧ G.Adj x0 x1)) ((Pr3_3 x2 ∧ G.Adj x0 x2)) ((Pr3_3 x5 ∧ G.Adj x0 x5)) ((Pr3_3 x1 ∧ G.Adj x1 x1)) ((Pr3_3 x2 ∧ G.Adj x1 x2)) ((Pr3_3 x5 ∧ G.Adj x1 x5)) ((Pr3_3 x1 ∧ G.Adj x2 x1)) ((Pr3_3 x2 ∧ G.Adj x2 x2)) ((Pr3_3 x5 ∧ G.Adj x2 x5)) ((Pr3_3 x0 ∧ G.Adj x5 x0)) ((Pr3_3 x1 ∧ G.Adj x5 x1)) ((Pr3_3 x2 ∧ G.Adj x5 x2)) ((Pr3_3 x5 ∧ G.Adj x5 x5)) (Pr5_7 x3) (Pr5_7 x6) (Pr5_7 x7) (Pr5_7 x8) (Pr5_7 x15) (Pr5_7 x16) (Pr5_7 x5) (Pr5_7 x17) ((Pr5_7 x3 ∧ G.Adj x3 x3)) ((Pr5_7 x6 ∧ G.Adj x3 x6)) ((Pr5_7 x6 ∧ G.Adj x3 x6 ∧ x6 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x7 ∧ G.Adj x3 x7)) ((Pr5_7 x8 ∧ G.Adj x3 x8)) ((Pr5_7 x8 ∧ G.Adj x3 x8 ∧ x8 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x15 ∧ G.Adj x3 x15)) ((Pr5_7 x16 ∧ G.Adj x3 x16)) ((Pr5_7 x5 ∧ G.Adj x3 x5)) ((Pr5_7 x5 ∧ G.Adj x3 x5 ∧ x5 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x17 ∧ G.Adj x3 x17 ∧ x17 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x3 ∧ G.Adj x6 x3)) ((Pr5_7 x6 ∧ G.Adj x6 x6)) ((Pr5_7 x6 ∧ G.Adj x6 x6 ∧ x6 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x7 ∧ G.Adj x6 x7)) ((Pr5_7 x15 ∧ G.Adj x6 x15)) ((Pr5_7 x16 ∧ G.Adj x6 x16)) ((Pr5_7 x5 ∧ G.Adj x6 x5)) ((Pr5_7 x5 ∧ G.Adj x6 x5 ∧ x5 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x17 ∧ G.Adj x6 x17)) ((Pr5_7 x17 ∧ G.Adj x6 x17 ∧ x17 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x3 ∧ G.Adj x8 x3)) ((Pr5_7 x6 ∧ G.Adj x8 x6)) ((Pr5_7 x6 ∧ G.Adj x8 x6 ∧ x6 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x7 ∧ G.Adj x8 x7)) ((Pr5_7 x8 ∧ G.Adj x8 x8)) ((Pr5_7 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x15 ∧ G.Adj x8 x15)) ((Pr5_7 x16 ∧ G.Adj x8 x16)) ((Pr5_7 x5 ∧ G.Adj x8 x5)) ((Pr5_7 x5 ∧ G.Adj x8 x5 ∧ x5 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x17 ∧ G.Adj x8 x17 ∧ x17 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x6 ∧ G.Adj x15 x6)) ((Pr5_7 x6 ∧ G.Adj x15 x6 ∧ x6 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x7 ∧ G.Adj x15 x7)) ((Pr5_7 x8 ∧ G.Adj x15 x8)) ((Pr5_7 x8 ∧ G.Adj x15 x8 ∧ x8 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x15 ∧ G.Adj x15 x15)) ((Pr5_7 x16 ∧ G.Adj x15 x16)) ((Pr5_7 x5 ∧ G.Adj x15 x5)) ((Pr5_7 x5 ∧ G.Adj x15 x5 ∧ x5 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x17 ∧ G.Adj x15 x17)) ((Pr5_7 x17 ∧ G.Adj x15 x17 ∧ x17 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x6 ∧ G.Adj x16 x6)) ((Pr5_7 x6 ∧ G.Adj x16 x6 ∧ x6 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x7 ∧ G.Adj x16 x7)) ((Pr5_7 x8 ∧ G.Adj x16 x8)) ((Pr5_7 x8 ∧ G.Adj x16 x8 ∧ x8 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x15 ∧ G.Adj x16 x15)) ((Pr5_7 x16 ∧ G.Adj x16 x16)) ((Pr5_7 x5 ∧ G.Adj x16 x5)) ((Pr5_7 x5 ∧ G.Adj x16 x5 ∧ x5 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x17 ∧ G.Adj x16 x17)) ((Pr5_7 x17 ∧ G.Adj x16 x17 ∧ x17 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x6 ∧ G.Adj x17 x6)) ((Pr5_7 x6 ∧ G.Adj x17 x6 ∧ x6 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x7 ∧ G.Adj x17 x7)) ((Pr5_7 x8 ∧ G.Adj x17 x8)) ((Pr5_7 x8 ∧ G.Adj x17 x8 ∧ x8 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x15 ∧ G.Adj x17 x15)) ((Pr5_7 x16 ∧ G.Adj x17 x16)) ((Pr5_7 x5 ∧ G.Adj x17 x5)) ((Pr5_7 x5 ∧ G.Adj x17 x5 ∧ x5 ∉ [x3,x6,x7,x8,x15,x16])) ((Pr5_7 x17 ∧ G.Adj x17 x17)) ((Pr5_7 x17 ∧ G.Adj x17 x17 ∧ x17 ∉ [x3,x6,x7,x8,x15,x16])) (Pr6_7 x5) (Pr6_7 x7) (Pr6_7 x8) (Pr6_7 x6) (Pr6_7 x17) ((Pr6_7 x5 ∧ G.Adj x5 x5)) ((Pr6_7 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x5,x7,x8])) ((Pr6_7 x7 ∧ G.Adj x5 x7)) ((Pr6_7 x6 ∧ G.Adj x5 x6)) ((Pr6_7 x6 ∧ G.Adj x5 x6 ∧ x6 ∉ [x5,x7,x8])) ((Pr6_7 x17 ∧ G.Adj x5 x17)) ((Pr6_7 x17 ∧ G.Adj x5 x17 ∧ x17 ∉ [x5,x7,x8])) ((Pr6_7 x7 ∧ G.Adj x8 x7)) ((Pr6_7 x8 ∧ G.Adj x8 x8)) ((Pr6_7 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x5,x7,x8])) ((Pr6_7 x6 ∧ G.Adj x8 x6)) ((Pr6_7 x6 ∧ G.Adj x8 x6 ∧ x6 ∉ [x5,x7,x8])) ((Pr6_7 x17 ∧ G.Adj x8 x17)) ((Pr6_7 x17 ∧ G.Adj x8 x17 ∧ x17 ∉ [x5,x7,x8])) ((Pr6_7 x5 ∧ G.Adj x17 x5)) ((Pr6_7 x5 ∧ G.Adj x17 x5 ∧ x5 ∉ [x5,x7,x8])) ((Pr6_7 x7 ∧ G.Adj x17 x7)) ((Pr6_7 x6 ∧ G.Adj x17 x6)) ((Pr6_7 x6 ∧ G.Adj x17 x6 ∧ x6 ∉ [x5,x7,x8])) ((Pr6_7 x17 ∧ G.Adj x17 x17)) ((Pr6_7 x17 ∧ G.Adj x17 x17 ∧ x17 ∉ [x5,x7,x8]))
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
(fun z => n0_2 z))
(combine
(fun z => n0_3 z)
(combine
(fun z => n0_4 z)
(fun z => n0_5 z))))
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
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r0.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r0.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => n1_5 z)
(fun z => n1_6 z))
(combine
(fun z => n1_7 z)
(combine
(fun z => n1_8 z)
(fun z => r1.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => z (r1.edge 4 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r1.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r1.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n2_5 z)
(fun z => n2_6 z))
(combine
(fun z => n2_7 z)
(combine
(fun z => n2_8 z)
(fun z => r2.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r2.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r2.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))
(fun z => z (r2.edge 4 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => z (r2.edge 5 (of_decide_eq_true rfl)))
(fun z => noMem ((r2.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r2.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => n3_5 z)
(fun z => n3_7 z))))
(combine
(combine
(fun z => n3_8 z)
(combine
(fun z => noMem ((r3.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r3.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n4_5 z))
(combine
(fun z => n4_6 z)
(combine
(fun z => n4_8 z)
(fun z => n5_6 z))))
(combine
(combine
(fun z => n5_7 z)
(fun z => n5_8 z))
(combine
(fun z => r5.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r5.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r5.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r5.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r5.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r5.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r5.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r5.edge 4 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => z (r5.edge 5 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r5.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r5.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r5.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r5.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem ((r6.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r6.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r6.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r6.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => r7.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r7.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r7.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x4).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => z (r8.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r8.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r8.adj x4).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r8.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r8.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => off0 z)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))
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
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => noMem (o2 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o2 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o5 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o5 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o8 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))
(combine
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => gr1_1.blockOne x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => gr1_1.blockOne x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => gr1_1.blockOne x4 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr1_1.blockOne x9 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x10 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2) allZ))))))))
(combine
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => gr3_3.blockOne x0 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => gr3_3.blockOne x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x1 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr3_3.blockOne x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr3_3.blockOne x5 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => gr3_3.blockOne x5 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => deny gr5_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(fun z => gr5_7.block x3 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr5_7.block x3 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.2)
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr5_7.block x6 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr5_7.outside x7 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))
(combine
(combine
(fun z => gr5_7.block x8 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr5_7.block x8 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr5_7.block x15 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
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
(fun z => gr5_7.block x16 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr5_7.outside x5 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_7.block x17 z.1 x3 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => deny gr6_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.2 z.1.1)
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
(fun z => gr6_7.block x5 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => gr6_7.outside x7 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr6_7.block x8 z.1 x5 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))))
(combine
(fun z => gr6_7.outside x6 z.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))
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
(fun z => gr6_7.block x17 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2) allZ))))))))))))))
end NineQuarters
