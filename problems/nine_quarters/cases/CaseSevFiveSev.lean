import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSevFiveSev (include_str "CaseSevFiveSev.cnf") (include_str "CaseSevFiveSev.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSevFiveSev (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin n)
    (d0 : G.degree x0 = 7)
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
    (a0_8 : G.Adj x0 x8)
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
    (d2 : G.degree x2 = 5)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (a2_5 : G.Adj x2 x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (d3 : G.degree x3 = 5)
    (n3_4 : x3 ≠ x4)
    (a3_4 : G.Adj x3 x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (a3_6 : G.Adj x3 x6)
    (n3_7 : x3 ≠ x7)
    (a3_7 : G.Adj x3 x7)
    (n3_8 : x3 ≠ x8)
    (d4 : G.degree x4 = 7)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (a4_6 : G.Adj x4 x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (d6 : G.degree x6 = 3)
    (n6_7 : x6 ≠ x7)
    (n6_8 : x6 ≠ x8)
    (d7 : G.degree x7 = 3)
    (n7_8 : x7 ≠ x8)
    (d8 : G.degree x8 = 4)
    (off0 : ¬ G.Adj x8 x4)
    (nt8 : ∀ t, G.Adj x8 t → G.degree t ≠ 3)
    (bad0 : ¬ (¬ G.Adj x8 x2 ∧ ¬ G.Adj x8 x3))
    (bad1 : ¬ (¬ G.Adj x8 x1 ∧ ¬ G.Adj x8 x3))
    (bad2 : ¬ (¬ G.Adj x8 x1 ∧ ¬ G.Adj x8 x2))
    (bad3 : ¬ (¬ G.Adj x8 x1 ∧ ¬ G.Adj x8 x2 ∧ ¬ G.Adj x8 x3))
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6,x8] [x7] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_8,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n2_8,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n3_8,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n4_8,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n5_8,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm,n6_8,n1_8.symm,n2_8.symm,n3_8.symm,n4_8.symm,n5_8.symm,n6_8.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_8])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x8] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x5,x2] [x3,x4,x6,x7,x8] 1 d1 (by simp [n0_5,n0_2,n0_5.symm,n2_5.symm,n0_2.symm,n2_5]) (by simp [n3_4,n3_6,n3_7,n3_8,n4_6,n4_7,n4_8,n6_7,n6_8,n7_8]) (by simp [a0_1.symm,a1_5,a1_2])
  obtain ⟨x9,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x5,x2,x9] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x5,x1] [x3,x4,x6,x7,x8] 2 d2 (by simp [n0_5,n0_1,n0_5.symm,n1_5.symm,n0_1.symm,n1_5]) (by simp [n3_4,n3_6,n3_7,n3_8,n4_6,n4_7,n4_8,n6_7,n6_8,n7_8]) (by simp [a0_2.symm,a2_5,a1_2.symm])
  obtain ⟨x10,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x11,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x5,x1,x10,x11] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x6,x4,x7] [x1,x2,x5,x8] 1 d3 (by simp [n0_6,n0_4,n0_7,n0_6.symm,n4_6.symm,n6_7,n0_4.symm,n4_6,n4_7,n0_7.symm,n6_7.symm,n4_7.symm]) (by simp [n1_2,n1_5,n1_8,n2_5,n2_8,n5_8]) (by simp [a0_3.symm,a3_6,a3_4,a3_7])
  obtain ⟨x12,l3t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x3 [x0,x6,x4,x7,x12] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x6,x3] [x1,x2,x5,x7,x8] 4 d4 (by simp [n0_6,n0_3,n0_6.symm,n3_6.symm,n0_3.symm,n3_6]) (by simp [n1_2,n1_5,n1_7,n1_8,n2_5,n2_7,n2_8,n5_7,n5_8,n7_8]) (by simp [a0_4.symm,a4_6,a3_4.symm])
  obtain ⟨x13,l4t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x14,l4t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x15,l4t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x16,l4t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x4 [x0,x6,x3,x13,x14,x15,x16] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0,x1,x2] [x3,x4,x6,x7,x8] 0 d5 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n3_4,n3_6,n3_7,n3_8,n4_6,n4_7,n4_8,n6_7,n6_8,n7_8]) (by simp [a0_5.symm,a1_5.symm,a2_5.symm])
  obtain rfl := len0 len0x
  change Row G x5 [x0,x1,x2] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0,x3,x4] [x1,x2,x5,x7,x8] 0 d6 (by simp [n0_3,n0_4,n0_3.symm,n3_4,n0_4.symm,n3_4.symm]) (by simp [n1_2,n1_5,n1_7,n1_8,n2_5,n2_7,n2_8,n5_7,n5_8,n7_8]) (by simp [a0_6.symm,a3_6.symm,a4_6.symm])
  obtain rfl := len0 len0x
  change Row G x6 [x0,x3,x4] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x3] [x0,x1,x2,x4,x5,x6,x8] 2 d7 (by simp []) (by simp [n0_1,n0_2,n0_4,n0_5,n0_6,n0_8,n1_2,n1_4,n1_5,n1_6,n1_8,n2_4,n2_5,n2_6,n2_8,n4_5,n4_6,n4_8,n5_6,n5_8,n6_8]) (by simp [a3_7.symm])
  obtain ⟨x17,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x18,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x3,x17,x18] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x0] [x1,x2,x3,x4,x5,x6,x7] 3 d8 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n2_3,n2_4,n2_5,n2_6,n2_7,n3_4,n3_5,n3_6,n3_7,n4_5,n4_6,n4_7,n5_6,n5_7,n6_7]) (by simp [a0_8.symm])
  obtain ⟨x19,l8t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x20,l8t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x21,l8t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x8 [x0,x19,x20,x21] at r8
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr0_8,gr0_8⟩ := r0.ringPair r8 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_5,gr1_5⟩ := r1.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_5,gr2_5⟩ := r2.ringPair r5 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_4,gr3_4⟩ := r3.ringPair r4 hn c h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_6,gr4_6⟩ := r4.ringPair r6 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  have bad := unsatSevFiveSev (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x8) (x1 = x2) (x1 = x4) (x1 = x5) (x1 = x6) (x1 = x8) (x2 = x3) (x2 = x4) (x2 = x5) (x2 = x8) (G.Adj x0 x3) (x3 = x8) (G.Adj x0 x4) (x4 = x8) (x5 = x8) (x6 = x8) (G.Adj x0 x8) (G.Adj x0 x0) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (x6 = x7) (x7 = x8) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (x6 = x10) (x8 = x10) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (x6 = x11) (x8 = x11) (G.Adj x0 x21) (x1 = x21) (x2 = x21) (x3 = x21) (x4 = x21) (x5 = x21) (x6 = x21) (x8 = x21) (x0 = x9) (x5 = x9) (x2 = x9) (G.Adj x1 x9) (G.Adj x1 x8) (x8 = x9) (x0 = x10) (x0 = x11) (G.Adj x2 x10) (G.Adj x2 x11) (G.Adj x2 x8) (G.Adj x2 x9) (x1 = x9) (x9 = x10) (x9 = x11) (G.Adj x1 x3) (x1 = x12) (G.Adj x3 x8) (x8 = x12) (G.Adj x5 x5) (G.Adj x5 x8) (G.Adj x5 x9) (G.Adj x5 x10) (G.Adj x5 x11) (G.Adj x2 x6) (G.Adj x6 x8) (G.Adj x8 x21) (x1 = x19) (x1 = x20) (x2 = x19) (x2 = x20) (G.Adj x8 x10) (x10 = x19) (x10 = x20) (x10 = x21) (G.Adj x4 x8) (G.Adj x7 x8) (x0 = x0) (G.Adj x0 x9) (x7 = x10) (x1 = x1) (x3 = x9) (x2 = x2) (G.Adj x2 x2) (x3 = x3) (x4 = x4) (G.Adj x4 x4) (x4 = x9) (G.Adj x4 x12) (x5 = x5) (x6 = x6) (x7 = x7) (G.Adj x7 x7) (G.Adj x7 x11) (G.Adj x7 x12) (G.Adj x8 x9) (x9 = x9) (G.Adj x9 x9) (G.Adj x9 x11) (x10 = x10) (G.Adj x9 x10) (G.Adj x10 x10) (G.Adj x10 x11) (x11 = x11) (G.Adj x11 x11) (x12 = x12) (G.Adj x12 x12) (Pr1_2 x0) (Pr1_2 x5) (Pr1_2 x2) (Pr1_2 x9) (Pr1_2 x1) (Pr1_2 x10) (Pr1_2 x11) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x5,x2,x9])) ((Pr1_2 x5 ∧ G.Adj x0 x5)) ((Pr1_2 x5 ∧ G.Adj x0 x5 ∧ x5 ∉ [x0,x5,x2,x9])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x9 ∧ G.Adj x0 x9)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x5,x2,x9])) ((Pr1_2 x10 ∧ G.Adj x0 x10)) ((Pr1_2 x10 ∧ G.Adj x0 x10 ∧ x10 ∉ [x0,x5,x2,x9])) ((Pr1_2 x11 ∧ G.Adj x0 x11)) ((Pr1_2 x11 ∧ G.Adj x0 x11 ∧ x11 ∉ [x0,x5,x2,x9])) ((Pr1_2 x5 ∧ G.Adj x5 x5)) ((Pr1_2 x5 ∧ G.Adj x5 x5 ∧ x5 ∉ [x0,x5,x2,x9])) ((Pr1_2 x2 ∧ G.Adj x5 x2)) ((Pr1_2 x9 ∧ G.Adj x5 x9)) ((Pr1_2 x1 ∧ G.Adj x5 x1)) ((Pr1_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x0,x5,x2,x9])) ((Pr1_2 x10 ∧ G.Adj x5 x10)) ((Pr1_2 x10 ∧ G.Adj x5 x10 ∧ x10 ∉ [x0,x5,x2,x9])) ((Pr1_2 x11 ∧ G.Adj x5 x11)) ((Pr1_2 x11 ∧ G.Adj x5 x11 ∧ x11 ∉ [x0,x5,x2,x9])) ((Pr1_2 x0 ∧ G.Adj x9 x0)) ((Pr1_2 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x5,x2,x9])) ((Pr1_2 x5 ∧ G.Adj x9 x5)) ((Pr1_2 x5 ∧ G.Adj x9 x5 ∧ x5 ∉ [x0,x5,x2,x9])) ((Pr1_2 x2 ∧ G.Adj x9 x2)) ((Pr1_2 x9 ∧ G.Adj x9 x9)) ((Pr1_2 x1 ∧ G.Adj x9 x1)) ((Pr1_2 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x5,x2,x9])) ((Pr1_2 x10 ∧ G.Adj x9 x10)) ((Pr1_2 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x0,x5,x2,x9])) ((Pr1_2 x11 ∧ G.Adj x9 x11)) ((Pr1_2 x11 ∧ G.Adj x9 x11 ∧ x11 ∉ [x0,x5,x2,x9])) ((Pr1_2 x0 ∧ G.Adj x10 x0)) ((Pr1_2 x0 ∧ G.Adj x10 x0 ∧ x0 ∉ [x0,x5,x2,x9])) ((Pr1_2 x5 ∧ G.Adj x10 x5)) ((Pr1_2 x5 ∧ G.Adj x10 x5 ∧ x5 ∉ [x0,x5,x2,x9])) ((Pr1_2 x2 ∧ G.Adj x10 x2)) ((Pr1_2 x9 ∧ G.Adj x10 x9)) ((Pr1_2 x1 ∧ G.Adj x10 x1)) ((Pr1_2 x1 ∧ G.Adj x10 x1 ∧ x1 ∉ [x0,x5,x2,x9])) ((Pr1_2 x10 ∧ G.Adj x10 x10)) ((Pr1_2 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x0,x5,x2,x9])) ((Pr1_2 x11 ∧ G.Adj x10 x11)) ((Pr1_2 x11 ∧ G.Adj x10 x11 ∧ x11 ∉ [x0,x5,x2,x9])) ((Pr1_2 x0 ∧ G.Adj x11 x0)) ((Pr1_2 x0 ∧ G.Adj x11 x0 ∧ x0 ∉ [x0,x5,x2,x9])) ((Pr1_2 x5 ∧ G.Adj x11 x5)) ((Pr1_2 x5 ∧ G.Adj x11 x5 ∧ x5 ∉ [x0,x5,x2,x9])) ((Pr1_2 x2 ∧ G.Adj x11 x2)) ((Pr1_2 x9 ∧ G.Adj x11 x9)) ((Pr1_2 x1 ∧ G.Adj x11 x1)) ((Pr1_2 x1 ∧ G.Adj x11 x1 ∧ x1 ∉ [x0,x5,x2,x9])) ((Pr1_2 x10 ∧ G.Adj x11 x10)) ((Pr1_2 x10 ∧ G.Adj x11 x10 ∧ x10 ∉ [x0,x5,x2,x9])) ((Pr1_2 x11 ∧ G.Adj x11 x11)) ((Pr1_2 x11 ∧ G.Adj x11 x11 ∧ x11 ∉ [x0,x5,x2,x9])) (Pr1_5 x0) (Pr1_5 x5) (Pr1_5 x2) (Pr1_5 x9) (Pr1_5 x1) ((Pr1_5 x0 ∧ G.Adj x0 x0)) ((Pr1_5 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x5,x2,x9])) ((Pr1_5 x5 ∧ G.Adj x0 x5)) ((Pr1_5 x9 ∧ G.Adj x0 x9)) ((Pr1_5 x1 ∧ G.Adj x0 x1)) ((Pr1_5 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x5,x2,x9])) ((Pr1_5 x5 ∧ G.Adj x2 x5)) ((Pr1_5 x2 ∧ G.Adj x2 x2)) ((Pr1_5 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x0,x5,x2,x9])) ((Pr1_5 x9 ∧ G.Adj x2 x9)) ((Pr1_5 x1 ∧ G.Adj x2 x1)) ((Pr1_5 x1 ∧ G.Adj x2 x1 ∧ x1 ∉ [x0,x5,x2,x9])) ((Pr1_5 x0 ∧ G.Adj x9 x0)) ((Pr1_5 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x5,x2,x9])) ((Pr1_5 x5 ∧ G.Adj x9 x5)) ((Pr1_5 x9 ∧ G.Adj x9 x9)) ((Pr1_5 x1 ∧ G.Adj x9 x1)) ((Pr1_5 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x5,x2,x9])) (Pr3_6 x0) (Pr3_6 x6) (Pr3_6 x4) (Pr3_6 x7) (Pr3_6 x12) (Pr3_6 x3) ((Pr3_6 x0 ∧ G.Adj x0 x0)) ((Pr3_6 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x6,x4,x7,x12])) ((Pr3_6 x6 ∧ G.Adj x0 x6)) ((Pr3_6 x7 ∧ G.Adj x0 x7)) ((Pr3_6 x12 ∧ G.Adj x0 x12)) ((Pr3_6 x3 ∧ G.Adj x0 x3)) ((Pr3_6 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x6,x4,x7,x12])) ((Pr3_6 x6 ∧ G.Adj x4 x6)) ((Pr3_6 x4 ∧ G.Adj x4 x4)) ((Pr3_6 x4 ∧ G.Adj x4 x4 ∧ x4 ∉ [x0,x6,x4,x7,x12])) ((Pr3_6 x7 ∧ G.Adj x4 x7)) ((Pr3_6 x12 ∧ G.Adj x4 x12)) ((Pr3_6 x3 ∧ G.Adj x4 x3)) ((Pr3_6 x3 ∧ G.Adj x4 x3 ∧ x3 ∉ [x0,x6,x4,x7,x12])) ((Pr3_6 x0 ∧ G.Adj x7 x0)) ((Pr3_6 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x6,x4,x7,x12])) ((Pr3_6 x6 ∧ G.Adj x7 x6)) ((Pr3_6 x7 ∧ G.Adj x7 x7)) ((Pr3_6 x12 ∧ G.Adj x7 x12)) ((Pr3_6 x3 ∧ G.Adj x7 x3)) ((Pr3_6 x3 ∧ G.Adj x7 x3 ∧ x3 ∉ [x0,x6,x4,x7,x12])) ((Pr3_6 x6 ∧ G.Adj x12 x6)) ((Pr3_6 x4 ∧ G.Adj x12 x4)) ((Pr3_6 x4 ∧ G.Adj x12 x4 ∧ x4 ∉ [x0,x6,x4,x7,x12])) ((Pr3_6 x7 ∧ G.Adj x12 x7)) ((Pr3_6 x12 ∧ G.Adj x12 x12)) ((Pr3_6 x3 ∧ G.Adj x12 x3)) ((Pr3_6 x3 ∧ G.Adj x12 x3 ∧ x3 ∉ [x0,x6,x4,x7,x12]))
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
(fun z => n0_4 z)))
(combine
(combine
(fun z => n0_5 z)
(fun z => n0_6 z))
(combine
(fun z => n0_8 z)
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(combine
(fun z => z (r0.edge 2 (of_decide_eq_true rfl)))
(fun z => r0.ne 2 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 3 (of_decide_eq_true rfl)))
(fun z => r0.ne 3 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 4 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 5 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r0.edge 6 (of_decide_eq_true rfl)))
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => noMem ((r0.adj x21).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(combine
(fun z => n1_7 z)
(fun z => r1.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r1.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => n2_7 z))
(combine
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r2.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))
(fun z => z (r2.edge 4 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r2.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r2.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => n3_7 z)
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r3.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC (z.2.2.2.2.2) allZ))))))
(fun z => n5_7 z))
(combine
(fun z => noMem ((r5.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r5.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => noMem ((r5.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r5.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r5.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => noMem ((r6.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => n7_8 z))
(combine
(fun z => z (r8.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r8.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r8.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => off0 (z).symm)
(combine
(fun z => nt8 x7 (z).symm d7)
(fun z => bad0 ⟨(fun f => z.1 f.symm),(fun f => z.2 f.symm)⟩))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => bad1 ⟨(fun f => z.1 f.symm),(fun f => z.2 f.symm)⟩)
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(combine
(fun z => noMem (o2 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o2 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o8 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o8 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o8 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))))))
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
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_2.block x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => gr1_2.block x0 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))))
(combine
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
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_2.block x5 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_2.block x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => gr1_2.block x9 z.1 x10 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr1_2.outside x1 z.1 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr1_2.block x10 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr1_2.block x10 z.1 x5 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr1_2.block x10 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_2.block x11 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => gr1_2.block x11 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => deny gr1_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2) (allC (z.2.2.1) allZ))))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_5.block x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(combine
(combine
(fun z => gr1_5.outside x5 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_5.block x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr1_5.block x9 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => gr1_5.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => deny gr3_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2) (allC (z.2.2.1) allZ)))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_6.block x0 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(combine
(fun z => gr3_6.outside x6 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))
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
(fun z => gr3_6.block x4 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr3_6.block x7 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr3_6.block x12 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))
(fun z => gr3_6.outside x3 z.1 (List.mem_cons.mpr (.inl z.2))))))))))))
end NineQuarters
