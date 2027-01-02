import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSevHalf7 (include_str "CaseSevHalf7.cnf") (include_str "CaseSevHalf7.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSevHalf7 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin n)
    (d0 : G.degree x0 = 7)
    (n0_1 : x0 ≠ x1)
    (a0_1 : G.Adj x0 x1)
    (n0_2 : x0 ≠ x2)
    (a0_2 : G.Adj x0 x2)
    (n0_3 : x0 ≠ x3)
    (a0_3 : G.Adj x0 x3)
    (n0_4 : x0 ≠ x4)
    (n0_5 : x0 ≠ x5)
    (a0_5 : G.Adj x0 x5)
    (n0_6 : x0 ≠ x6)
    (a0_6 : G.Adj x0 x6)
    (n0_7 : x0 ≠ x7)
    (a0_7 : G.Adj x0 x7)
    (n0_8 : x0 ≠ x8)
    (a0_8 : G.Adj x0 x8)
    (d1 : G.degree x1 = 5)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (a1_3 : G.Adj x1 x3)
    (n1_4 : x1 ≠ x4)
    (a1_4 : G.Adj x1 x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n2_3 : x2 ≠ x3)
    (a2_3 : G.Adj x2 x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (d4 : G.degree x4 = 3)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (d5 : G.degree x5 = 4)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (d7 : G.degree x7 = 4)
    (n7_8 : x7 ≠ x8)
    (d8 : G.degree x8 = 4)
    (off0 : ¬ G.Adj x5 x2)
    (off1 : ¬ G.Adj x6 x2)
    (off2 : ¬ G.Adj x7 x2)
    (off3 : ¬ G.Adj x8 x2)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    (nt7 : ∀ t, G.Adj x7 t → G.degree t ≠ 3)
    (nt8 : ∀ t, G.Adj x8 t → G.degree t ≠ 3)
    (bad0 : ¬ (¬ G.Adj x5 x6 ∧ ¬ G.Adj x5 x7 ∧ ¬ G.Adj x5 x8))
    (bad1 : ¬ (¬ G.Adj x5 x1 ∧ ¬ G.Adj x5 x6 ∧ ¬ G.Adj x5 x7 ∧ ¬ G.Adj x5 x8))
    (bad2 : ¬ (¬ G.Adj x5 x1 ∧ ¬ G.Adj x5 x7 ∧ ¬ G.Adj x5 x8))
    (bad3 : ¬ (¬ G.Adj x5 x1 ∧ ¬ G.Adj x5 x6 ∧ ¬ G.Adj x5 x8))
    (bad4 : ¬ (¬ G.Adj x5 x1 ∧ ¬ G.Adj x5 x6 ∧ ¬ G.Adj x5 x7))
    (bad5 : ¬ (¬ G.Adj x6 x5 ∧ ¬ G.Adj x6 x7 ∧ ¬ G.Adj x6 x8))
    (bad6 : ¬ (¬ G.Adj x6 x1 ∧ ¬ G.Adj x6 x5 ∧ ¬ G.Adj x6 x7 ∧ ¬ G.Adj x6 x8))
    (bad7 : ¬ (¬ G.Adj x6 x1 ∧ ¬ G.Adj x6 x7 ∧ ¬ G.Adj x6 x8))
    (bad8 : ¬ (¬ G.Adj x6 x1 ∧ ¬ G.Adj x6 x5 ∧ ¬ G.Adj x6 x8))
    (bad9 : ¬ (¬ G.Adj x6 x1 ∧ ¬ G.Adj x6 x5 ∧ ¬ G.Adj x6 x7))
    (bad10 : ¬ (¬ G.Adj x7 x5 ∧ ¬ G.Adj x7 x6 ∧ ¬ G.Adj x7 x8))
    (bad11 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x5 ∧ ¬ G.Adj x7 x6 ∧ ¬ G.Adj x7 x8))
    (bad12 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x6 ∧ ¬ G.Adj x7 x8))
    (bad13 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x5 ∧ ¬ G.Adj x7 x8))
    (bad14 : ¬ (¬ G.Adj x7 x1 ∧ ¬ G.Adj x7 x5 ∧ ¬ G.Adj x7 x6))
    (bad15 : ¬ (¬ G.Adj x8 x5 ∧ ¬ G.Adj x8 x6 ∧ ¬ G.Adj x8 x7))
    (bad16 : ¬ (¬ G.Adj x8 x1 ∧ ¬ G.Adj x8 x5 ∧ ¬ G.Adj x8 x6 ∧ ¬ G.Adj x8 x7))
    (bad17 : ¬ (¬ G.Adj x8 x1 ∧ ¬ G.Adj x8 x6 ∧ ¬ G.Adj x8 x7))
    (bad18 : ¬ (¬ G.Adj x8 x1 ∧ ¬ G.Adj x8 x5 ∧ ¬ G.Adj x8 x7))
    (bad19 : ¬ (¬ G.Adj x8 x1 ∧ ¬ G.Adj x8 x5 ∧ ¬ G.Adj x8 x6))
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x5,x6,x7,x8] [x4] 0 d0 (by simp [n1_2,n1_3,n1_5,n1_6,n1_7,n1_8,n1_2.symm,n2_3,n2_5,n2_6,n2_7,n2_8,n1_3.symm,n2_3.symm,n3_5,n3_6,n3_7,n3_8,n1_5.symm,n2_5.symm,n3_5.symm,n5_6,n5_7,n5_8,n1_6.symm,n2_6.symm,n3_6.symm,n5_6.symm,n6_7,n6_8,n1_7.symm,n2_7.symm,n3_7.symm,n5_7.symm,n6_7.symm,n7_8,n1_8.symm,n2_8.symm,n3_8.symm,n5_8.symm,n6_8.symm,n7_8.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_5,a0_6,a0_7,a0_8])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x5,x6,x7,x8] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x3,x2,x4] [x5,x6,x7,x8] 1 d1 (by simp [n0_3,n0_2,n0_4,n0_3.symm,n2_3.symm,n3_4,n0_2.symm,n2_3,n2_4,n0_4.symm,n3_4.symm,n2_4.symm]) (by simp [n5_6,n5_7,n5_8,n6_7,n6_8,n7_8]) (by simp [a0_1.symm,a1_3,a1_2,a1_4])
  obtain ⟨x9,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x3,x2,x4,x9] at r1
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x2] [x4,x5,x6,x7,x8] 0 d3 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n4_5,n4_6,n4_7,n4_8,n5_6,n5_7,n5_8,n6_7,n6_8,n7_8]) (by simp [a0_3.symm,a1_3.symm,a2_3.symm])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x1,x2] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x1] [x0,x2,x3,x5,x6,x7,x8] 2 d4 (by simp []) (by simp [n0_2,n0_3,n0_5,n0_6,n0_7,n0_8,n2_3,n2_5,n2_6,n2_7,n2_8,n3_5,n3_6,n3_7,n3_8,n5_6,n5_7,n5_8,n6_7,n6_8,n7_8]) (by simp [a1_4.symm])
  obtain ⟨x10,l4t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x11,l4t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x4 [x1,x10,x11] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0] [x1,x2,x3,x4,x6,x7,x8] 3 d5 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_6,n1_7,n1_8,n2_3,n2_4,n2_6,n2_7,n2_8,n3_4,n3_6,n3_7,n3_8,n4_6,n4_7,n4_8,n6_7,n6_8,n7_8]) (by simp [a0_5.symm])
  obtain ⟨x12,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x13,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x14,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x0,x12,x13,x14] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0] [x1,x2,x3,x4,x5,x7,x8] 3 d6 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_7,n1_8,n2_3,n2_4,n2_5,n2_7,n2_8,n3_4,n3_5,n3_7,n3_8,n4_5,n4_7,n4_8,n5_7,n5_8,n7_8]) (by simp [a0_6.symm])
  obtain ⟨x15,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x16,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x17,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x0,x15,x16,x17] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x0] [x1,x2,x3,x4,x5,x6,x8] 3 d7 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_8,n2_3,n2_4,n2_5,n2_6,n2_8,n3_4,n3_5,n3_6,n3_8,n4_5,n4_6,n4_8,n5_6,n5_8,n6_8]) (by simp [a0_7.symm])
  obtain ⟨x18,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x19,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x20,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x0,x18,x19,x20] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x0] [x1,x2,x3,x4,x5,x6,x7] 3 d8 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n2_3,n2_4,n2_5,n2_6,n2_7,n3_4,n3_5,n3_6,n3_7,n4_5,n4_6,n4_7,n5_6,n5_7,n6_7]) (by simp [a0_8.symm])
  obtain ⟨x21,l8t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x22,l8t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x23,l8t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x8 [x0,x21,x22,x23] at r8
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr0_7,gr0_7⟩ := r0.ringPair r7 hn c h (by omega)
  obtain ⟨Pr0_8,gr0_8⟩ := r0.ringPair r8 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  obtain ⟨Pr5_7,gr5_7⟩ := r5.ringPair r7 hn c h (by omega)
  obtain ⟨Pr5_8,gr5_8⟩ := r5.ringPair r8 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  have bad := unsatSevHalf7 (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (x1 = x5) (x1 = x6) (x1 = x7) (x1 = x8) (x2 = x5) (x2 = x6) (x2 = x7) (x2 = x8) (x3 = x5) (x3 = x6) (x3 = x7) (x3 = x8) (x5 = x6) (x5 = x7) (x5 = x8) (G.Adj x0 x6) (x6 = x7) (x6 = x8) (G.Adj x0 x7) (x7 = x8) (G.Adj x0 x0) (G.Adj x0 x4) (x1 = x4) (x2 = x4) (x3 = x4) (x4 = x5) (x4 = x6) (x4 = x7) (x4 = x8) (G.Adj x0 x14) (x1 = x14) (x2 = x14) (x3 = x14) (x5 = x14) (x6 = x14) (x7 = x14) (x8 = x14) (G.Adj x0 x17) (x1 = x17) (x2 = x17) (x3 = x17) (x5 = x17) (x6 = x17) (x7 = x17) (x8 = x17) (G.Adj x0 x19) (x1 = x19) (x2 = x19) (x3 = x19) (x5 = x19) (x6 = x19) (x7 = x19) (x8 = x19) (G.Adj x0 x20) (x1 = x20) (x2 = x20) (x3 = x20) (x5 = x20) (x6 = x20) (x7 = x20) (x8 = x20) (G.Adj x0 x23) (x1 = x23) (x2 = x23) (x3 = x23) (x5 = x23) (x6 = x23) (x7 = x23) (x8 = x23) (G.Adj x1 x5) (x5 = x9) (G.Adj x1 x6) (x6 = x9) (G.Adj x1 x7) (x7 = x9) (G.Adj x1 x8) (x8 = x9) (G.Adj x1 x11) (x0 = x11) (x3 = x11) (x2 = x11) (x4 = x11) (x9 = x11) (G.Adj x3 x4) (G.Adj x3 x5) (G.Adj x3 x6) (G.Adj x3 x7) (G.Adj x3 x8) (G.Adj x4 x10) (G.Adj x4 x11) (x0 = x12) (x0 = x13) (x0 = x14) (G.Adj x5 x12) (G.Adj x5 x13) (x13 = x14) (G.Adj x5 x14) (G.Adj x5 x6) (x6 = x12) (x6 = x13) (G.Adj x5 x7) (x7 = x12) (x7 = x13) (G.Adj x5 x8) (x8 = x12) (x8 = x13) (G.Adj x5 x19) (x0 = x19) (x12 = x19) (x13 = x19) (x14 = x19) (G.Adj x5 x20) (x0 = x20) (x12 = x20) (x13 = x20) (x14 = x20) (x0 = x16) (G.Adj x6 x15) (G.Adj x6 x16) (G.Adj x6 x17) (x5 = x15) (x5 = x16) (G.Adj x6 x7) (x7 = x15) (x7 = x16) (G.Adj x6 x8) (x8 = x15) (x8 = x16) (G.Adj x6 x13) (x13 = x15) (x13 = x16) (x13 = x17) (G.Adj x6 x14) (x14 = x15) (x14 = x16) (x14 = x17) (G.Adj x6 x18) (x0 = x18) (x15 = x18) (x16 = x18) (x17 = x18) (G.Adj x6 x20) (x15 = x20) (x16 = x20) (x17 = x20) (G.Adj x7 x18) (G.Adj x7 x19) (x19 = x20) (G.Adj x7 x20) (x5 = x18) (x6 = x18) (G.Adj x7 x8) (x8 = x18) (G.Adj x7 x12) (x12 = x18) (G.Adj x7 x13) (x13 = x18) (G.Adj x7 x14) (x14 = x18) (G.Adj x7 x21) (x0 = x21) (x18 = x21) (x19 = x21) (x20 = x21) (G.Adj x7 x22) (x0 = x22) (x18 = x22) (x19 = x22) (x20 = x22) (G.Adj x8 x21) (G.Adj x8 x22) (G.Adj x8 x23) (x5 = x21) (x5 = x22) (x6 = x21) (x6 = x22) (x7 = x21) (x7 = x22) (G.Adj x8 x12) (x12 = x21) (x12 = x22) (x12 = x23) (G.Adj x8 x13) (x13 = x21) (x13 = x22) (x13 = x23) (G.Adj x8 x14) (x14 = x21) (x14 = x22) (x14 = x23) (G.Adj x8 x16) (x16 = x21) (x16 = x22) (x16 = x23) (G.Adj x8 x19) (x19 = x23) (G.Adj x2 x5) (G.Adj x2 x6) (G.Adj x2 x7) (G.Adj x2 x8) (G.Adj x4 x5) (G.Adj x4 x6) (G.Adj x4 x7) (G.Adj x4 x8) (x0 = x0) (G.Adj x0 x12) (x1 = x1) (G.Adj x1 x1) (x0 = x10) (x5 = x11) (x6 = x11) (x7 = x11) (x8 = x11) (x5 = x12) (x1 = x12) (x2 = x12) (x3 = x12) (x4 = x12) (x5 = x13) (x2 = x13) (x3 = x13) (x4 = x13) (G.Adj x5 x18) (G.Adj x5 x21) (G.Adj x6 x12) (x12 = x16) (x6 = x16) (x1 = x15) (x2 = x15) (x3 = x15) (x4 = x15) (x2 = x16) (x3 = x16) (x4 = x16) (G.Adj x6 x19) (G.Adj x7 x15) (x7 = x18) (G.Adj x7 x16) (x1 = x18) (x2 = x18) (x3 = x18) (x4 = x18) (x4 = x19) (G.Adj x8 x15) (G.Adj x8 x18) (G.Adj x8 x20) (x1 = x21) (x2 = x21) (x3 = x21) (x4 = x21) (x2 = x22) (x3 = x22) (x4 = x22) (x10 = x10) (G.Adj x10 x10) (x11 = x11) (G.Adj x11 x11) (x12 = x12) (G.Adj x12 x12) (G.Adj x12 x13) (G.Adj x12 x14) (G.Adj x12 x17) (G.Adj x12 x19) (G.Adj x12 x20) (G.Adj x12 x22) (G.Adj x12 x23) (x13 = x13) (G.Adj x13 x18) (G.Adj x13 x13) (G.Adj x13 x16) (G.Adj x13 x17) (G.Adj x13 x22) (G.Adj x13 x23) (x14 = x14) (G.Adj x14 x18) (G.Adj x13 x14) (G.Adj x14 x14) (G.Adj x14 x16) (G.Adj x14 x17) (G.Adj x14 x19) (G.Adj x14 x20) (x15 = x15) (x15 = x21) (G.Adj x15 x15) (G.Adj x15 x16) (G.Adj x15 x17) (G.Adj x15 x20) (G.Adj x15 x23) (x16 = x16) (G.Adj x16 x16) (G.Adj x16 x17) (G.Adj x16 x23) (x17 = x17) (G.Adj x17 x17) (x18 = x18) (G.Adj x18 x20) (G.Adj x15 x18) (G.Adj x17 x18) (G.Adj x18 x18) (G.Adj x18 x19) (G.Adj x18 x22) (x19 = x19) (G.Adj x19 x19) (G.Adj x19 x20) (G.Adj x19 x21) (G.Adj x19 x22) (x20 = x20) (G.Adj x17 x20) (G.Adj x20 x20) (x21 = x21) (G.Adj x15 x21) (G.Adj x16 x21) (G.Adj x18 x21) (G.Adj x21 x21) (x22 = x22) (G.Adj x22 x22) (x23 = x23) (G.Adj x23 x23) (x1 = x13) (x1 = x16) (x1 = x22) (Pr4_4 x1) (Pr4_4 x10) (Pr4_4 x11) ((Pr4_4 x1 ∧ G.Adj x1 x1)) ((Pr4_4 x11 ∧ G.Adj x1 x11)) ((Pr4_4 x10 ∧ G.Adj x10 x10)) ((Pr4_4 x11 ∧ G.Adj x10 x11)) ((Pr4_4 x1 ∧ G.Adj x11 x1)) ((Pr4_4 x11 ∧ G.Adj x11 x11)) (Pr5_5 x0) (Pr5_5 x12) (Pr5_5 x13) (Pr5_5 x14) ((Pr5_5 x0 ∧ G.Adj x0 x0)) ((Pr5_5 x12 ∧ G.Adj x0 x12)) ((Pr5_5 x13 ∧ G.Adj x0 x13)) ((Pr5_5 x14 ∧ G.Adj x0 x14)) ((Pr5_5 x12 ∧ G.Adj x12 x12)) ((Pr5_5 x13 ∧ G.Adj x12 x13)) ((Pr5_5 x14 ∧ G.Adj x12 x14)) ((Pr5_5 x12 ∧ G.Adj x13 x12)) ((Pr5_5 x13 ∧ G.Adj x13 x13)) ((Pr5_5 x14 ∧ G.Adj x13 x14)) ((Pr5_5 x0 ∧ G.Adj x14 x0)) ((Pr5_5 x12 ∧ G.Adj x14 x12)) ((Pr5_5 x13 ∧ G.Adj x14 x13)) ((Pr5_5 x14 ∧ G.Adj x14 x14)) (Pr6_6 x0) (Pr6_6 x15) (Pr6_6 x16) (Pr6_6 x17) ((Pr6_6 x0 ∧ G.Adj x0 x0)) ((Pr6_6 x16 ∧ G.Adj x0 x16)) ((Pr6_6 x17 ∧ G.Adj x0 x17)) ((Pr6_6 x15 ∧ G.Adj x15 x15)) ((Pr6_6 x16 ∧ G.Adj x15 x16)) ((Pr6_6 x17 ∧ G.Adj x15 x17)) ((Pr6_6 x15 ∧ G.Adj x16 x15)) ((Pr6_6 x16 ∧ G.Adj x16 x16)) ((Pr6_6 x17 ∧ G.Adj x16 x17)) ((Pr6_6 x0 ∧ G.Adj x17 x0)) ((Pr6_6 x16 ∧ G.Adj x17 x16)) ((Pr6_6 x17 ∧ G.Adj x17 x17)) (Pr7_7 x0) (Pr7_7 x18) (Pr7_7 x19) (Pr7_7 x20) ((Pr7_7 x0 ∧ G.Adj x0 x0)) ((Pr7_7 x18 ∧ G.Adj x0 x18)) ((Pr7_7 x19 ∧ G.Adj x0 x19)) ((Pr7_7 x20 ∧ G.Adj x0 x20)) ((Pr7_7 x18 ∧ G.Adj x18 x18)) ((Pr7_7 x19 ∧ G.Adj x18 x19)) ((Pr7_7 x20 ∧ G.Adj x18 x20)) ((Pr7_7 x0 ∧ G.Adj x19 x0)) ((Pr7_7 x18 ∧ G.Adj x19 x18)) ((Pr7_7 x19 ∧ G.Adj x19 x19)) ((Pr7_7 x20 ∧ G.Adj x19 x20)) ((Pr7_7 x0 ∧ G.Adj x20 x0)) ((Pr7_7 x18 ∧ G.Adj x20 x18)) ((Pr7_7 x19 ∧ G.Adj x20 x19)) ((Pr7_7 x20 ∧ G.Adj x20 x20)) (Pr5_6 x0) (Pr5_6 x12) (Pr5_6 x13) (Pr5_6 x14) (Pr5_6 x15) (Pr5_6 x16) (Pr5_6 x17) ((Pr5_6 x0 ∧ G.Adj x0 x0)) ((Pr5_6 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x12,x13,x14])) ((Pr5_6 x13 ∧ G.Adj x0 x13)) ((Pr5_6 x14 ∧ G.Adj x0 x14)) ((Pr5_6 x15 ∧ G.Adj x0 x15)) ((Pr5_6 x15 ∧ G.Adj x0 x15 ∧ x15 ∉ [x0,x12,x13,x14])) ((Pr5_6 x16 ∧ G.Adj x0 x16 ∧ x16 ∉ [x0,x12,x13,x14])) ((Pr5_6 x17 ∧ G.Adj x0 x17 ∧ x17 ∉ [x0,x12,x13,x14])) ((Pr5_6 x12 ∧ G.Adj x13 x12)) ((Pr5_6 x13 ∧ G.Adj x13 x13)) ((Pr5_6 x14 ∧ G.Adj x13 x14)) ((Pr5_6 x15 ∧ G.Adj x13 x15)) ((Pr5_6 x15 ∧ G.Adj x13 x15 ∧ x15 ∉ [x0,x12,x13,x14])) ((Pr5_6 x16 ∧ G.Adj x13 x16 ∧ x16 ∉ [x0,x12,x13,x14])) ((Pr5_6 x17 ∧ G.Adj x13 x17 ∧ x17 ∉ [x0,x12,x13,x14])) ((Pr5_6 x12 ∧ G.Adj x14 x12)) ((Pr5_6 x13 ∧ G.Adj x14 x13)) ((Pr5_6 x14 ∧ G.Adj x14 x14)) ((Pr5_6 x15 ∧ G.Adj x14 x15)) ((Pr5_6 x15 ∧ G.Adj x14 x15 ∧ x15 ∉ [x0,x12,x13,x14])) ((Pr5_6 x16 ∧ G.Adj x14 x16 ∧ x16 ∉ [x0,x12,x13,x14])) ((Pr5_6 x17 ∧ G.Adj x14 x17 ∧ x17 ∉ [x0,x12,x13,x14])) ((Pr5_6 x12 ∧ G.Adj x16 x12)) ((Pr5_6 x13 ∧ G.Adj x16 x13)) ((Pr5_6 x14 ∧ G.Adj x16 x14)) ((Pr5_6 x15 ∧ G.Adj x16 x15)) ((Pr5_6 x15 ∧ G.Adj x16 x15 ∧ x15 ∉ [x0,x12,x13,x14])) ((Pr5_6 x16 ∧ G.Adj x16 x16)) ((Pr5_6 x16 ∧ G.Adj x16 x16 ∧ x16 ∉ [x0,x12,x13,x14])) ((Pr5_6 x17 ∧ G.Adj x16 x17 ∧ x17 ∉ [x0,x12,x13,x14])) ((Pr5_6 x12 ∧ G.Adj x17 x12)) ((Pr5_6 x13 ∧ G.Adj x17 x13)) ((Pr5_6 x14 ∧ G.Adj x17 x14)) ((Pr5_6 x15 ∧ G.Adj x17 x15)) ((Pr5_6 x15 ∧ G.Adj x17 x15 ∧ x15 ∉ [x0,x12,x13,x14])) ((Pr5_6 x16 ∧ G.Adj x17 x16 ∧ x16 ∉ [x0,x12,x13,x14])) ((Pr5_6 x17 ∧ G.Adj x17 x17)) ((Pr5_6 x17 ∧ G.Adj x17 x17 ∧ x17 ∉ [x0,x12,x13,x14])) (Pr5_7 x0) (Pr5_7 x12) (Pr5_7 x13) (Pr5_7 x14) (Pr5_7 x18) (Pr5_7 x19) (Pr5_7 x20) ((Pr5_7 x12 ∧ G.Adj x0 x12)) ((Pr5_7 x13 ∧ G.Adj x0 x13)) ((Pr5_7 x14 ∧ G.Adj x0 x14)) ((Pr5_7 x18 ∧ G.Adj x0 x18)) ((Pr5_7 x18 ∧ G.Adj x0 x18 ∧ x18 ∉ [x0,x12,x13,x14])) ((Pr5_7 x19 ∧ G.Adj x0 x19 ∧ x19 ∉ [x0,x12,x13,x14])) ((Pr5_7 x20 ∧ G.Adj x0 x20 ∧ x20 ∉ [x0,x12,x13,x14])) ((Pr5_7 x12 ∧ G.Adj x12 x12)) ((Pr5_7 x13 ∧ G.Adj x12 x13)) ((Pr5_7 x14 ∧ G.Adj x12 x14)) ((Pr5_7 x18 ∧ G.Adj x12 x18)) ((Pr5_7 x18 ∧ G.Adj x12 x18 ∧ x18 ∉ [x0,x12,x13,x14])) ((Pr5_7 x19 ∧ G.Adj x12 x19 ∧ x19 ∉ [x0,x12,x13,x14])) ((Pr5_7 x20 ∧ G.Adj x12 x20)) ((Pr5_7 x20 ∧ G.Adj x12 x20 ∧ x20 ∉ [x0,x12,x13,x14])) ((Pr5_7 x12 ∧ G.Adj x14 x12)) ((Pr5_7 x13 ∧ G.Adj x14 x13)) ((Pr5_7 x14 ∧ G.Adj x14 x14)) ((Pr5_7 x18 ∧ G.Adj x14 x18)) ((Pr5_7 x18 ∧ G.Adj x14 x18 ∧ x18 ∉ [x0,x12,x13,x14])) ((Pr5_7 x19 ∧ G.Adj x14 x19 ∧ x19 ∉ [x0,x12,x13,x14])) ((Pr5_7 x20 ∧ G.Adj x14 x20)) ((Pr5_7 x20 ∧ G.Adj x14 x20 ∧ x20 ∉ [x0,x12,x13,x14])) ((Pr5_7 x12 ∧ G.Adj x19 x12)) ((Pr5_7 x13 ∧ G.Adj x19 x13)) ((Pr5_7 x14 ∧ G.Adj x19 x14)) ((Pr5_7 x18 ∧ G.Adj x19 x18)) ((Pr5_7 x18 ∧ G.Adj x19 x18 ∧ x18 ∉ [x0,x12,x13,x14])) ((Pr5_7 x19 ∧ G.Adj x19 x19)) ((Pr5_7 x19 ∧ G.Adj x19 x19 ∧ x19 ∉ [x0,x12,x13,x14])) ((Pr5_7 x20 ∧ G.Adj x19 x20)) ((Pr5_7 x20 ∧ G.Adj x19 x20 ∧ x20 ∉ [x0,x12,x13,x14])) ((Pr5_7 x12 ∧ G.Adj x20 x12)) ((Pr5_7 x13 ∧ G.Adj x20 x13)) ((Pr5_7 x14 ∧ G.Adj x20 x14)) ((Pr5_7 x18 ∧ G.Adj x20 x18)) ((Pr5_7 x18 ∧ G.Adj x20 x18 ∧ x18 ∉ [x0,x12,x13,x14])) ((Pr5_7 x19 ∧ G.Adj x20 x19 ∧ x19 ∉ [x0,x12,x13,x14])) ((Pr5_7 x20 ∧ G.Adj x20 x20)) ((Pr5_7 x20 ∧ G.Adj x20 x20 ∧ x20 ∉ [x0,x12,x13,x14])) (Pr5_8 x0) (Pr5_8 x12) (Pr5_8 x13) (Pr5_8 x14) (Pr5_8 x21) (Pr5_8 x22) (Pr5_8 x23) ((Pr5_8 x0 ∧ G.Adj x0 x0)) ((Pr5_8 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x12,x13,x14])) ((Pr5_8 x12 ∧ G.Adj x0 x12)) ((Pr5_8 x14 ∧ G.Adj x0 x14)) ((Pr5_8 x21 ∧ G.Adj x0 x21)) ((Pr5_8 x21 ∧ G.Adj x0 x21 ∧ x21 ∉ [x0,x12,x13,x14])) ((Pr5_8 x22 ∧ G.Adj x0 x22 ∧ x22 ∉ [x0,x12,x13,x14])) ((Pr5_8 x23 ∧ G.Adj x0 x23 ∧ x23 ∉ [x0,x12,x13,x14])) ((Pr5_8 x12 ∧ G.Adj x12 x12)) ((Pr5_8 x13 ∧ G.Adj x12 x13)) ((Pr5_8 x14 ∧ G.Adj x12 x14)) ((Pr5_8 x21 ∧ G.Adj x12 x21)) ((Pr5_8 x21 ∧ G.Adj x12 x21 ∧ x21 ∉ [x0,x12,x13,x14])) ((Pr5_8 x22 ∧ G.Adj x12 x22 ∧ x22 ∉ [x0,x12,x13,x14])) ((Pr5_8 x23 ∧ G.Adj x12 x23 ∧ x23 ∉ [x0,x12,x13,x14])) ((Pr5_8 x12 ∧ G.Adj x13 x12)) ((Pr5_8 x13 ∧ G.Adj x13 x13)) ((Pr5_8 x14 ∧ G.Adj x13 x14)) ((Pr5_8 x21 ∧ G.Adj x13 x21)) ((Pr5_8 x21 ∧ G.Adj x13 x21 ∧ x21 ∉ [x0,x12,x13,x14])) ((Pr5_8 x22 ∧ G.Adj x13 x22 ∧ x22 ∉ [x0,x12,x13,x14])) ((Pr5_8 x23 ∧ G.Adj x13 x23 ∧ x23 ∉ [x0,x12,x13,x14])) ((Pr5_8 x12 ∧ G.Adj x22 x12)) ((Pr5_8 x13 ∧ G.Adj x22 x13)) ((Pr5_8 x14 ∧ G.Adj x22 x14)) ((Pr5_8 x21 ∧ G.Adj x22 x21)) ((Pr5_8 x21 ∧ G.Adj x22 x21 ∧ x21 ∉ [x0,x12,x13,x14])) ((Pr5_8 x22 ∧ G.Adj x22 x22)) ((Pr5_8 x22 ∧ G.Adj x22 x22 ∧ x22 ∉ [x0,x12,x13,x14])) ((Pr5_8 x23 ∧ G.Adj x22 x23 ∧ x23 ∉ [x0,x12,x13,x14])) ((Pr5_8 x12 ∧ G.Adj x23 x12)) ((Pr5_8 x13 ∧ G.Adj x23 x13)) ((Pr5_8 x14 ∧ G.Adj x23 x14)) ((Pr5_8 x21 ∧ G.Adj x23 x21)) ((Pr5_8 x21 ∧ G.Adj x23 x21 ∧ x21 ∉ [x0,x12,x13,x14])) ((Pr5_8 x22 ∧ G.Adj x23 x22 ∧ x22 ∉ [x0,x12,x13,x14])) ((Pr5_8 x23 ∧ G.Adj x23 x23)) ((Pr5_8 x23 ∧ G.Adj x23 x23 ∧ x23 ∉ [x0,x12,x13,x14])) (Pr6_7 x0) (Pr6_7 x15) (Pr6_7 x16) (Pr6_7 x17) (Pr6_7 x18) (Pr6_7 x19) (Pr6_7 x20) ((Pr6_7 x0 ∧ G.Adj x0 x0)) ((Pr6_7 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x15,x16,x17])) ((Pr6_7 x15 ∧ G.Adj x0 x15)) ((Pr6_7 x17 ∧ G.Adj x0 x17)) ((Pr6_7 x18 ∧ G.Adj x0 x18 ∧ x18 ∉ [x0,x15,x16,x17])) ((Pr6_7 x19 ∧ G.Adj x0 x19)) ((Pr6_7 x19 ∧ G.Adj x0 x19 ∧ x19 ∉ [x0,x15,x16,x17])) ((Pr6_7 x20 ∧ G.Adj x0 x20 ∧ x20 ∉ [x0,x15,x16,x17])) ((Pr6_7 x15 ∧ G.Adj x15 x15)) ((Pr6_7 x16 ∧ G.Adj x15 x16)) ((Pr6_7 x17 ∧ G.Adj x15 x17)) ((Pr6_7 x18 ∧ G.Adj x15 x18 ∧ x18 ∉ [x0,x15,x16,x17])) ((Pr6_7 x19 ∧ G.Adj x15 x19)) ((Pr6_7 x19 ∧ G.Adj x15 x19 ∧ x19 ∉ [x0,x15,x16,x17])) ((Pr6_7 x20 ∧ G.Adj x15 x20)) ((Pr6_7 x20 ∧ G.Adj x15 x20 ∧ x20 ∉ [x0,x15,x16,x17])) ((Pr6_7 x15 ∧ G.Adj x17 x15)) ((Pr6_7 x16 ∧ G.Adj x17 x16)) ((Pr6_7 x17 ∧ G.Adj x17 x17)) ((Pr6_7 x18 ∧ G.Adj x17 x18 ∧ x18 ∉ [x0,x15,x16,x17])) ((Pr6_7 x19 ∧ G.Adj x17 x19)) ((Pr6_7 x19 ∧ G.Adj x17 x19 ∧ x19 ∉ [x0,x15,x16,x17])) ((Pr6_7 x20 ∧ G.Adj x17 x20 ∧ x20 ∉ [x0,x15,x16,x17])) ((Pr6_7 x15 ∧ G.Adj x18 x15)) ((Pr6_7 x16 ∧ G.Adj x18 x16)) ((Pr6_7 x17 ∧ G.Adj x18 x17)) ((Pr6_7 x18 ∧ G.Adj x18 x18)) ((Pr6_7 x18 ∧ G.Adj x18 x18 ∧ x18 ∉ [x0,x15,x16,x17])) ((Pr6_7 x19 ∧ G.Adj x18 x19)) ((Pr6_7 x19 ∧ G.Adj x18 x19 ∧ x19 ∉ [x0,x15,x16,x17])) ((Pr6_7 x20 ∧ G.Adj x18 x20)) ((Pr6_7 x20 ∧ G.Adj x18 x20 ∧ x20 ∉ [x0,x15,x16,x17])) ((Pr6_7 x15 ∧ G.Adj x20 x15)) ((Pr6_7 x16 ∧ G.Adj x20 x16)) ((Pr6_7 x17 ∧ G.Adj x20 x17)) ((Pr6_7 x18 ∧ G.Adj x20 x18 ∧ x18 ∉ [x0,x15,x16,x17])) ((Pr6_7 x19 ∧ G.Adj x20 x19)) ((Pr6_7 x19 ∧ G.Adj x20 x19 ∧ x19 ∉ [x0,x15,x16,x17])) ((Pr6_7 x20 ∧ G.Adj x20 x20)) ((Pr6_7 x20 ∧ G.Adj x20 x20 ∧ x20 ∉ [x0,x15,x16,x17])) (Pr6_8 x0) (Pr6_8 x15) (Pr6_8 x16) (Pr6_8 x17) (Pr6_8 x21) (Pr6_8 x22) (Pr6_8 x23) ((Pr6_8 x0 ∧ G.Adj x0 x0)) ((Pr6_8 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x15,x16,x17])) ((Pr6_8 x15 ∧ G.Adj x0 x15)) ((Pr6_8 x16 ∧ G.Adj x0 x16)) ((Pr6_8 x17 ∧ G.Adj x0 x17)) ((Pr6_8 x22 ∧ G.Adj x0 x22)) ((Pr6_8 x22 ∧ G.Adj x0 x22 ∧ x22 ∉ [x0,x15,x16,x17])) ((Pr6_8 x23 ∧ G.Adj x0 x23 ∧ x23 ∉ [x0,x15,x16,x17])) ((Pr6_8 x15 ∧ G.Adj x15 x15)) ((Pr6_8 x16 ∧ G.Adj x15 x16)) ((Pr6_8 x17 ∧ G.Adj x15 x17)) ((Pr6_8 x21 ∧ G.Adj x15 x21 ∧ x21 ∉ [x0,x15,x16,x17])) ((Pr6_8 x22 ∧ G.Adj x15 x22)) ((Pr6_8 x22 ∧ G.Adj x15 x22 ∧ x22 ∉ [x0,x15,x16,x17])) ((Pr6_8 x23 ∧ G.Adj x15 x23 ∧ x23 ∉ [x0,x15,x16,x17])) ((Pr6_8 x15 ∧ G.Adj x16 x15)) ((Pr6_8 x16 ∧ G.Adj x16 x16)) ((Pr6_8 x17 ∧ G.Adj x16 x17)) ((Pr6_8 x21 ∧ G.Adj x16 x21 ∧ x21 ∉ [x0,x15,x16,x17])) ((Pr6_8 x22 ∧ G.Adj x16 x22)) ((Pr6_8 x22 ∧ G.Adj x16 x22 ∧ x22 ∉ [x0,x15,x16,x17])) ((Pr6_8 x23 ∧ G.Adj x16 x23 ∧ x23 ∉ [x0,x15,x16,x17])) ((Pr6_8 x15 ∧ G.Adj x21 x15)) ((Pr6_8 x16 ∧ G.Adj x21 x16)) ((Pr6_8 x17 ∧ G.Adj x21 x17)) ((Pr6_8 x21 ∧ G.Adj x21 x21)) ((Pr6_8 x21 ∧ G.Adj x21 x21 ∧ x21 ∉ [x0,x15,x16,x17])) ((Pr6_8 x22 ∧ G.Adj x21 x22)) ((Pr6_8 x22 ∧ G.Adj x21 x22 ∧ x22 ∉ [x0,x15,x16,x17])) ((Pr6_8 x23 ∧ G.Adj x21 x23 ∧ x23 ∉ [x0,x15,x16,x17])) ((Pr6_8 x15 ∧ G.Adj x23 x15)) ((Pr6_8 x16 ∧ G.Adj x23 x16)) ((Pr6_8 x17 ∧ G.Adj x23 x17)) ((Pr6_8 x21 ∧ G.Adj x23 x21 ∧ x21 ∉ [x0,x15,x16,x17])) ((Pr6_8 x22 ∧ G.Adj x23 x22)) ((Pr6_8 x22 ∧ G.Adj x23 x22 ∧ x22 ∉ [x0,x15,x16,x17])) ((Pr6_8 x23 ∧ G.Adj x23 x23)) ((Pr6_8 x23 ∧ G.Adj x23 x23 ∧ x23 ∉ [x0,x15,x16,x17])) (Pr7_8 x0) (Pr7_8 x18) (Pr7_8 x19) (Pr7_8 x20) (Pr7_8 x21) (Pr7_8 x22) (Pr7_8 x23) ((Pr7_8 x0 ∧ G.Adj x0 x0)) ((Pr7_8 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x18,x19,x20])) ((Pr7_8 x19 ∧ G.Adj x0 x19)) ((Pr7_8 x20 ∧ G.Adj x0 x20)) ((Pr7_8 x21 ∧ G.Adj x0 x21 ∧ x21 ∉ [x0,x18,x19,x20])) ((Pr7_8 x22 ∧ G.Adj x0 x22 ∧ x22 ∉ [x0,x18,x19,x20])) ((Pr7_8 x23 ∧ G.Adj x0 x23)) ((Pr7_8 x23 ∧ G.Adj x0 x23 ∧ x23 ∉ [x0,x18,x19,x20])) ((Pr7_8 x18 ∧ G.Adj x18 x18)) ((Pr7_8 x19 ∧ G.Adj x18 x19)) ((Pr7_8 x20 ∧ G.Adj x18 x20)) ((Pr7_8 x21 ∧ G.Adj x18 x21 ∧ x21 ∉ [x0,x18,x19,x20])) ((Pr7_8 x22 ∧ G.Adj x18 x22 ∧ x22 ∉ [x0,x18,x19,x20])) ((Pr7_8 x23 ∧ G.Adj x18 x23)) ((Pr7_8 x23 ∧ G.Adj x18 x23 ∧ x23 ∉ [x0,x18,x19,x20])) ((Pr7_8 x18 ∧ G.Adj x19 x18)) ((Pr7_8 x19 ∧ G.Adj x19 x19)) ((Pr7_8 x20 ∧ G.Adj x19 x20)) ((Pr7_8 x21 ∧ G.Adj x19 x21 ∧ x21 ∉ [x0,x18,x19,x20])) ((Pr7_8 x22 ∧ G.Adj x19 x22 ∧ x22 ∉ [x0,x18,x19,x20])) ((Pr7_8 x23 ∧ G.Adj x19 x23)) ((Pr7_8 x23 ∧ G.Adj x19 x23 ∧ x23 ∉ [x0,x18,x19,x20])) ((Pr7_8 x18 ∧ G.Adj x21 x18)) ((Pr7_8 x19 ∧ G.Adj x21 x19)) ((Pr7_8 x20 ∧ G.Adj x21 x20)) ((Pr7_8 x21 ∧ G.Adj x21 x21)) ((Pr7_8 x21 ∧ G.Adj x21 x21 ∧ x21 ∉ [x0,x18,x19,x20])) ((Pr7_8 x22 ∧ G.Adj x21 x22 ∧ x22 ∉ [x0,x18,x19,x20])) ((Pr7_8 x23 ∧ G.Adj x21 x23)) ((Pr7_8 x23 ∧ G.Adj x21 x23 ∧ x23 ∉ [x0,x18,x19,x20])) ((Pr7_8 x18 ∧ G.Adj x22 x18)) ((Pr7_8 x19 ∧ G.Adj x22 x19)) ((Pr7_8 x20 ∧ G.Adj x22 x20)) ((Pr7_8 x21 ∧ G.Adj x22 x21 ∧ x21 ∉ [x0,x18,x19,x20])) ((Pr7_8 x22 ∧ G.Adj x22 x22)) ((Pr7_8 x22 ∧ G.Adj x22 x22 ∧ x22 ∉ [x0,x18,x19,x20])) ((Pr7_8 x23 ∧ G.Adj x22 x23)) ((Pr7_8 x23 ∧ G.Adj x22 x23 ∧ x23 ∉ [x0,x18,x19,x20])) ((x0 ∉ [x5,x7,x8] ∧ x0 ≠ x0 ∧ x0 ≠ x12)) ((x12 ∉ [x5,x7,x8] ∧ x12 ≠ x0 ∧ x12 ≠ x12)) ((x13 ∉ [x5,x7,x8] ∧ x13 ≠ x0 ∧ x13 ≠ x12)) ((x14 ∉ [x5,x7,x8] ∧ x14 ≠ x0 ∧ x14 ≠ x12)) ((x18 ∉ [x5,x7,x8] ∧ x18 ≠ x0 ∧ x18 ≠ x12)) ((x19 ∉ [x5,x7,x8] ∧ x19 ≠ x0 ∧ x19 ≠ x12)) ((x20 ∉ [x5,x7,x8] ∧ x20 ≠ x0 ∧ x20 ≠ x12)) ((x21 ∉ [x5,x7,x8] ∧ x21 ≠ x0 ∧ x21 ≠ x12)) ((x22 ∉ [x5,x7,x8] ∧ x22 ≠ x0 ∧ x22 ≠ x12)) ((x23 ∉ [x5,x7,x8] ∧ x23 ≠ x0 ∧ x23 ≠ x12)) ((x0 ∉ [x5,x6,x7,x8] ∧ x0 ≠ x0 ∧ x0 ≠ x14)) ((x12 ∉ [x5,x6,x7,x8] ∧ x12 ≠ x0 ∧ x12 ≠ x14)) ((x13 ∉ [x5,x6,x7,x8] ∧ x13 ≠ x0 ∧ x13 ≠ x14)) ((x14 ∉ [x5,x6,x7,x8] ∧ x14 ≠ x0 ∧ x14 ≠ x14)) ((x15 ∉ [x5,x6,x7,x8] ∧ x15 ≠ x0 ∧ x15 ≠ x14)) ((x16 ∉ [x5,x6,x7,x8] ∧ x16 ≠ x0 ∧ x16 ≠ x14)) ((x17 ∉ [x5,x6,x7,x8] ∧ x17 ≠ x0 ∧ x17 ≠ x14)) ((x18 ∉ [x5,x6,x7,x8] ∧ x18 ≠ x0 ∧ x18 ≠ x14)) ((x19 ∉ [x5,x6,x7,x8] ∧ x19 ≠ x0 ∧ x19 ≠ x14)) ((x20 ∉ [x5,x6,x7,x8] ∧ x20 ≠ x0 ∧ x20 ≠ x14)) ((x21 ∉ [x5,x6,x7,x8] ∧ x21 ≠ x0 ∧ x21 ≠ x14)) ((x22 ∉ [x5,x6,x7,x8] ∧ x22 ≠ x0 ∧ x22 ≠ x14)) ((x23 ∉ [x5,x6,x7,x8] ∧ x23 ≠ x0 ∧ x23 ≠ x14))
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
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 3 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 4 (of_decide_eq_true rfl)))
(fun z => r0.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r0.ne 4 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r0.edge 5 (of_decide_eq_true rfl)))
(fun z => r0.ne 5 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r0.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(fun z => noMem ((r0.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ)))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x17).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r0.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => noMem ((r0.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => n1_4 z))
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => noMem ((r1.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r1.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r1.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r3.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n4_5 z))
(combine
(fun z => n4_6 z)
(fun z => n4_7 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => n4_8 z)
(combine
(fun z => z (r4.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r4.edge 2 (of_decide_eq_true rfl)))))
(combine
(fun z => r5.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r5.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r5.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r5.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))
(fun z => r5.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r5.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r5.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r5.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r5.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r5.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(fun z => r6.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r6.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r6.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => z (r6.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r6.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x18).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r6.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => r7.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r7.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r7.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r7.edge 1 (of_decide_eq_true rfl)))
(fun z => z (r7.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => r7.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r7.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r7.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r7.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r7.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r7.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(fun z => r8.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r8.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r8.edge 1 (of_decide_eq_true rfl))))))
(combine
(combine
(fun z => z (r8.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => z (r8.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r8.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r8.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r8.adj x12).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x13).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r8.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r8.adj x16).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => off0 (z).symm)
(combine
(fun z => off1 (z).symm)
(fun z => off2 (z).symm))))
(combine
(combine
(fun z => off3 (z).symm)
(combine
(fun z => nt5 x4 (z).symm d4)
(fun z => nt6 x4 (z).symm d4)))
(combine
(fun z => nt7 x4 (z).symm d4)
(combine
(fun z => nt8 x4 (z).symm d4)
(fun z => bad2 ⟨(fun f => z.1 f.symm),z.2.1,z.2.2⟩)))))
(combine
(combine
(combine
(fun z => bad3 ⟨(fun f => z.1 f.symm),z.2.1,z.2.2⟩)
(combine
(fun z => bad4 ⟨(fun f => z.1 f.symm),z.2.1,z.2.2⟩)
(fun z => bad7 ⟨(fun f => z.1 f.symm),z.2.1,z.2.2⟩)))
(combine
(fun z => bad8 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),z.2.2⟩)
(combine
(fun z => bad9 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),z.2.2⟩)
(fun z => bad12 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),z.2.2⟩))))
(combine
(combine
(fun z => bad13 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),z.2.2⟩)
(combine
(fun z => bad14 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),(fun f => z.2.2 f.symm)⟩)
(fun z => bad17 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),(fun f => z.2.2 f.symm)⟩)))
(combine
(combine
(fun z => bad18 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),(fun f => z.2.2 f.symm)⟩)
(fun z => bad19 ⟨(fun f => z.1 f.symm),(fun f => z.2.1 f.symm),(fun f => z.2.2 f.symm)⟩))
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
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
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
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
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))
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
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))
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
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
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
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o4 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o5 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o5 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o5 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem (o5 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o5 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o5 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))
(combine
(combine
(fun z => noMem (o5 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o5 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem (o6 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o6 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o6 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o6 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o6 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem (o6 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o6 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(fun z => noMem (o7 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem (o7 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o7 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem (o7 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem (o7 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem (o8 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o8 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o8 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(combine
(fun z => noMem (o8 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o8 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o8 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem (o8 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2)) allZ)))))))
(combine
(fun z => deny gr4_4.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr4_4.blockOne x1 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr4_4.blockOne x10 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => gr4_4.blockOne x11 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => gr5_5.blockOne x0 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => gr5_5.blockOne x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x12 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr5_5.blockOne x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr5_5.blockOne x14 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr5_5.blockOne x14 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => deny gr6_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x0 z.1 x15 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => gr6_6.blockOne x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr6_6.blockOne x16 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr6_6.blockOne x17 z.1 x15 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(fun z => deny gr7_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr7_7.blockOne x0 z.1 x18 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr7_7.blockOne x0 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => gr7_7.blockOne x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => gr7_7.blockOne x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr7_7.blockOne x19 z.1 x18 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr7_7.blockOne x20 z.1 x18 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(fun z => gr7_7.blockOne x20 z.1 x19 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => deny gr5_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr5_6.block x0 z.1 x12 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr5_6.outside x12 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr5_6.block x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr5_6.block x14 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr5_6.outside x15 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr5_6.block x16 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr5_6.block x17 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => deny gr5_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => gr5_7.block x0 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr5_7.block x12 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr5_7.outside x13 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr5_7.block x14 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr5_7.outside x18 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 (z.1.2).symm)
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
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_7.block x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr5_7.block x20 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr5_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr5_8.block x0 z.1 x13 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr5_8.block x12 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr5_8.block x13 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr5_8.outside x14 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(combine
(fun z => gr5_8.outside x21 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm)))))
(combine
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => gr5_8.block x22 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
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
(fun z => gr5_8.block x23 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => deny gr6_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(combine
(fun z => gr6_7.block x0 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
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
(fun z => gr6_7.block x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr6_7.outside x16 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr6_7.block x17 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.2)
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
(fun z => gr6_7.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr6_7.outside x19 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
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
(fun z => gr6_7.block x20 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => deny gr6_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr6_8.block x0 z.1 x21 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr6_8.block x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr6_8.block x16 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr6_8.outside x17 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 (z.1.2).symm)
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => gr6_8.block x21 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr6_8.outside x22 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr6_8.block x23 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr7_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_8.block x0 z.1 x18 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => gr7_8.block x18 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_8.block x19 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr7_8.outside x20 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr (z.2).symm))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))))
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
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_8.block x21 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr7_8.block x22 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr7_8.outside x23 z.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(combine
(fun z => deny ((r5.add (r7.add r8.span)).exit c (by simp) (by change 3 + 2 < n; omega) x0 x12) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2) allZ)))))))))))))
(fun z => z.1.2.1 z.2))))
(combine
(combine
(fun z => z.1.2.2 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => deny ((r5.add (r6.add (r7.add r8.span))).exit c (by simp) (by change 4 + 2 < n; omega) x0 x14) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))
(combine
(fun z => z.1.2.1 z.2)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 z.2)))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (z.2).symm)))))))))))
end NineQuarters
