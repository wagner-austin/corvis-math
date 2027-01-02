import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatSevFive2 (include_str "CaseSevFive2.cnf") (include_str "CaseSevFive2.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeSevFive2 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n)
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
    (a0_7 : G.Adj x0 x7)
    (d1 : G.degree x1 = 4)
    (n1_2 : x1 ≠ x2)
    (a1_2 : G.Adj x1 x2)
    (n1_3 : x1 ≠ x3)
    (a1_3 : G.Adj x1 x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (d2 : G.degree x2 = 5)
    (n2_3 : x2 ≠ x3)
    (a2_3 : G.Adj x2 x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (d3 : G.degree x3 = 3)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (d4 : G.degree x4 = 4)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (d5 : G.degree x5 = 4)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 5)
    (n6_7 : x6 ≠ x7)
    (d7 : G.degree x7 = 5)
    (off0 : ¬ G.Adj x4 x6)
    (off1 : ¬ G.Adj x4 x7)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    (nt7 : ∀ t, G.Adj x7 t → G.degree t ≠ 3)
    (bad0 : ¬ (¬ G.Adj x4 x2 ∧ ¬ G.Adj x4 x5))
    (bad1 : ¬ (¬ G.Adj x4 x1 ∧ ¬ G.Adj x4 x5))
    (bad2 : ¬ (¬ G.Adj x4 x1 ∧ ¬ G.Adj x4 x2))
    (bad3 : ¬ (¬ G.Adj x4 x1 ∧ ¬ G.Adj x4 x2 ∧ ¬ G.Adj x4 x5))
    (bad4 : ¬ (¬ G.Adj x4 x1 ∧ ¬ G.Adj x4 x2 ∧ ¬ G.Adj x4 x5))
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6,x7] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_7,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n2_7,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n3_7,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n4_7,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n5_7,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm,n6_7,n1_7.symm,n2_7.symm,n3_7.symm,n4_7.symm,n5_7.symm,n6_7.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6,a0_7])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x7] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x3,x2] [x4,x5,x6,x7] 1 d1 (by simp [n0_3,n0_2,n0_3.symm,n2_3.symm,n0_2.symm,n2_3]) (by simp [n4_5,n4_6,n4_7,n5_6,n5_7,n6_7]) (by simp [a0_1.symm,a1_3,a1_2])
  obtain ⟨x8,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x3,x2,x8] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x3,x1] [x4,x5,x6,x7] 2 d2 (by simp [n0_3,n0_1,n0_3.symm,n1_3.symm,n0_1.symm,n1_3]) (by simp [n4_5,n4_6,n4_7,n5_6,n5_7,n6_7]) (by simp [a0_2.symm,a2_3,a1_2.symm])
  obtain ⟨x9,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x10,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x3,x1,x9,x10] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x2] [x4,x5,x6,x7] 0 d3 (by simp [n0_1,n0_2,n0_1.symm,n1_2,n0_2.symm,n1_2.symm]) (by simp [n4_5,n4_6,n4_7,n5_6,n5_7,n6_7]) (by simp [a0_3.symm,a1_3.symm,a2_3.symm])
  obtain rfl := len0 len0x
  change Row G x3 [x0,x1,x2] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6,x7] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n1_7,n2_3,n2_5,n2_6,n2_7,n3_5,n3_6,n3_7,n5_6,n5_7,n6_7]) (by simp [a0_4.symm])
  obtain ⟨x11,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x12,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x13,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x11,x12,x13] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0] [x1,x2,x3,x4,x6,x7] 3 d5 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_6,n1_7,n2_3,n2_4,n2_6,n2_7,n3_4,n3_6,n3_7,n4_6,n4_7,n6_7]) (by simp [a0_5.symm])
  obtain ⟨x14,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x15,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x16,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x0,x14,x15,x16] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0] [x1,x2,x3,x4,x5,x7] 4 d6 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_7,n2_3,n2_4,n2_5,n2_7,n3_4,n3_5,n3_7,n4_5,n4_7,n5_7]) (by simp [a0_6.symm])
  obtain ⟨x17,l6t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x18,l6t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x19,l6t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x20,l6t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x6 [x0,x17,x18,x19,x20] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x0] [x1,x2,x3,x4,x5,x6] 4 d7 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_7.symm])
  obtain ⟨x21,l7t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x22,l7t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x23,l7t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x24,l7t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x7 [x0,x21,x22,x23,x24] at r7
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr0_7,gr0_7⟩ := r0.ringPair r7 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  have bad := unsatSevFive2 (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x5) (x1 = x6) (x1 = x7) (x2 = x3) (x2 = x4) (x2 = x5) (x2 = x6) (x2 = x7) (x3 = x4) (x3 = x6) (x3 = x7) (x4 = x6) (x4 = x7) (x6 = x7) (G.Adj x0 x0) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (x6 = x8) (x7 = x8) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (x6 = x10) (x7 = x10) (x0 = x8) (G.Adj x1 x8) (G.Adj x1 x4) (G.Adj x1 x6) (G.Adj x1 x7) (G.Adj x1 x9) (x0 = x9) (x3 = x9) (x2 = x9) (x8 = x9) (G.Adj x1 x10) (x0 = x10) (x8 = x10) (x1 = x9) (G.Adj x2 x9) (x9 = x10) (G.Adj x2 x10) (G.Adj x2 x4) (x4 = x9) (G.Adj x2 x6) (x6 = x9) (G.Adj x2 x8) (G.Adj x3 x3) (G.Adj x3 x4) (G.Adj x3 x5) (G.Adj x3 x6) (G.Adj x3 x7) (G.Adj x3 x8) (G.Adj x3 x9) (G.Adj x3 x10) (G.Adj x5 x14) (G.Adj x5 x15) (G.Adj x1 x5) (x1 = x14) (x1 = x15) (x1 = x16) (G.Adj x2 x5) (x2 = x14) (x2 = x15) (x2 = x16) (G.Adj x4 x5) (x4 = x14) (x4 = x15) (x4 = x16) (G.Adj x5 x6) (x6 = x14) (x6 = x15) (x6 = x16) (G.Adj x5 x7) (x7 = x14) (x7 = x15) (x7 = x16) (G.Adj x5 x8) (x8 = x14) (x8 = x15) (x8 = x16) (G.Adj x4 x6) (G.Adj x4 x7) (x0 = x0) (x1 = x1) (G.Adj x1 x1) (x2 = x2) (G.Adj x2 x2) (x3 = x3) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x8) (G.Adj x4 x9) (x7 = x9) (x5 = x5) (G.Adj x5 x5) (G.Adj x5 x10) (x3 = x15) (x6 = x6) (G.Adj x6 x6) (G.Adj x6 x8) (G.Adj x6 x9) (G.Adj x6 x10) (x7 = x7) (G.Adj x7 x7) (G.Adj x7 x8) (G.Adj x7 x9) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x9) (G.Adj x8 x10) (x9 = x9) (G.Adj x9 x9) (G.Adj x9 x10) (x10 = x10) (G.Adj x10 x10) (Pr0_2 x1) (Pr0_2 x2) (Pr0_2 x3) (Pr0_2 x4) (Pr0_2 x5) (Pr0_2 x6) (Pr0_2 x7) (Pr0_2 x0) (Pr0_2 x9) (Pr0_2 x10) ((Pr0_2 x1 ∧ G.Adj x1 x1)) ((Pr0_2 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x1 x2)) ((Pr0_2 x3 ∧ G.Adj x1 x3)) ((Pr0_2 x3 ∧ G.Adj x1 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x1 x4)) ((Pr0_2 x5 ∧ G.Adj x1 x5)) ((Pr0_2 x6 ∧ G.Adj x1 x6)) ((Pr0_2 x7 ∧ G.Adj x1 x7)) ((Pr0_2 x0 ∧ G.Adj x1 x0)) ((Pr0_2 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x1 x9)) ((Pr0_2 x9 ∧ G.Adj x1 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x1 x10)) ((Pr0_2 x10 ∧ G.Adj x1 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x3 x2)) ((Pr0_2 x3 ∧ G.Adj x3 x3)) ((Pr0_2 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x3 x4)) ((Pr0_2 x5 ∧ G.Adj x3 x5)) ((Pr0_2 x6 ∧ G.Adj x3 x6)) ((Pr0_2 x7 ∧ G.Adj x3 x7)) ((Pr0_2 x0 ∧ G.Adj x3 x0)) ((Pr0_2 x0 ∧ G.Adj x3 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x3 x9)) ((Pr0_2 x9 ∧ G.Adj x3 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x3 x10)) ((Pr0_2 x10 ∧ G.Adj x3 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x1 ∧ G.Adj x4 x1)) ((Pr0_2 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x4 x2)) ((Pr0_2 x3 ∧ G.Adj x4 x3)) ((Pr0_2 x3 ∧ G.Adj x4 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x4 x4)) ((Pr0_2 x6 ∧ G.Adj x4 x6)) ((Pr0_2 x7 ∧ G.Adj x4 x7)) ((Pr0_2 x0 ∧ G.Adj x4 x0)) ((Pr0_2 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x4 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x4 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x1 ∧ G.Adj x5 x1)) ((Pr0_2 x1 ∧ G.Adj x5 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x5 x2)) ((Pr0_2 x3 ∧ G.Adj x5 x3)) ((Pr0_2 x3 ∧ G.Adj x5 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x5 x4)) ((Pr0_2 x5 ∧ G.Adj x5 x5)) ((Pr0_2 x6 ∧ G.Adj x5 x6)) ((Pr0_2 x7 ∧ G.Adj x5 x7)) ((Pr0_2 x0 ∧ G.Adj x5 x0)) ((Pr0_2 x0 ∧ G.Adj x5 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x5 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x5 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x1 ∧ G.Adj x6 x1)) ((Pr0_2 x1 ∧ G.Adj x6 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x6 x2)) ((Pr0_2 x3 ∧ G.Adj x6 x3)) ((Pr0_2 x3 ∧ G.Adj x6 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x6 x4)) ((Pr0_2 x5 ∧ G.Adj x6 x5)) ((Pr0_2 x6 ∧ G.Adj x6 x6)) ((Pr0_2 x7 ∧ G.Adj x6 x7)) ((Pr0_2 x0 ∧ G.Adj x6 x0)) ((Pr0_2 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x6 x9)) ((Pr0_2 x9 ∧ G.Adj x6 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x6 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x1 ∧ G.Adj x7 x1)) ((Pr0_2 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x7 x2)) ((Pr0_2 x3 ∧ G.Adj x7 x3)) ((Pr0_2 x3 ∧ G.Adj x7 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x7 x4)) ((Pr0_2 x5 ∧ G.Adj x7 x5)) ((Pr0_2 x6 ∧ G.Adj x7 x6)) ((Pr0_2 x7 ∧ G.Adj x7 x7)) ((Pr0_2 x0 ∧ G.Adj x7 x0)) ((Pr0_2 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x7 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x7 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x1 ∧ G.Adj x9 x1)) ((Pr0_2 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x9 x2)) ((Pr0_2 x3 ∧ G.Adj x9 x3)) ((Pr0_2 x3 ∧ G.Adj x9 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x9 x4)) ((Pr0_2 x6 ∧ G.Adj x9 x6)) ((Pr0_2 x7 ∧ G.Adj x9 x7)) ((Pr0_2 x0 ∧ G.Adj x9 x0)) ((Pr0_2 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x9 x9)) ((Pr0_2 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x1 ∧ G.Adj x10 x1)) ((Pr0_2 x1 ∧ G.Adj x10 x1 ∧ x1 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x2 ∧ G.Adj x10 x2)) ((Pr0_2 x3 ∧ G.Adj x10 x3)) ((Pr0_2 x3 ∧ G.Adj x10 x3 ∧ x3 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x4 ∧ G.Adj x10 x4)) ((Pr0_2 x5 ∧ G.Adj x10 x5)) ((Pr0_2 x6 ∧ G.Adj x10 x6)) ((Pr0_2 x7 ∧ G.Adj x10 x7)) ((Pr0_2 x0 ∧ G.Adj x10 x0)) ((Pr0_2 x0 ∧ G.Adj x10 x0 ∧ x0 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x1,x2,x3,x4,x5,x6,x7])) ((Pr0_2 x10 ∧ G.Adj x10 x10)) ((Pr0_2 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x1,x2,x3,x4,x5,x6,x7])) (Pr1_2 x0) (Pr1_2 x3) (Pr1_2 x2) (Pr1_2 x8) (Pr1_2 x1) (Pr1_2 x9) (Pr1_2 x10) ((Pr1_2 x0 ∧ G.Adj x0 x0)) ((Pr1_2 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x3,x2,x8])) ((Pr1_2 x3 ∧ G.Adj x0 x3)) ((Pr1_2 x3 ∧ G.Adj x0 x3 ∧ x3 ∉ [x0,x3,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x0 x2)) ((Pr1_2 x8 ∧ G.Adj x0 x8)) ((Pr1_2 x1 ∧ G.Adj x0 x1)) ((Pr1_2 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x3,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x0 x9)) ((Pr1_2 x9 ∧ G.Adj x0 x9 ∧ x9 ∉ [x0,x3,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x0 x10)) ((Pr1_2 x10 ∧ G.Adj x0 x10 ∧ x10 ∉ [x0,x3,x2,x8])) ((Pr1_2 x3 ∧ G.Adj x3 x3)) ((Pr1_2 x3 ∧ G.Adj x3 x3 ∧ x3 ∉ [x0,x3,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x3 x2)) ((Pr1_2 x8 ∧ G.Adj x3 x8)) ((Pr1_2 x1 ∧ G.Adj x3 x1)) ((Pr1_2 x1 ∧ G.Adj x3 x1 ∧ x1 ∉ [x0,x3,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x3 x9)) ((Pr1_2 x9 ∧ G.Adj x3 x9 ∧ x9 ∉ [x0,x3,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x3 x10)) ((Pr1_2 x10 ∧ G.Adj x3 x10 ∧ x10 ∉ [x0,x3,x2,x8])) ((Pr1_2 x3 ∧ G.Adj x8 x3)) ((Pr1_2 x3 ∧ G.Adj x8 x3 ∧ x3 ∉ [x0,x3,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x8 x2)) ((Pr1_2 x8 ∧ G.Adj x8 x8)) ((Pr1_2 x1 ∧ G.Adj x8 x1)) ((Pr1_2 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x3,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x8 x9)) ((Pr1_2 x9 ∧ G.Adj x8 x9 ∧ x9 ∉ [x0,x3,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x8 x10)) ((Pr1_2 x10 ∧ G.Adj x8 x10 ∧ x10 ∉ [x0,x3,x2,x8])) ((Pr1_2 x3 ∧ G.Adj x9 x3)) ((Pr1_2 x3 ∧ G.Adj x9 x3 ∧ x3 ∉ [x0,x3,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x9 x2)) ((Pr1_2 x8 ∧ G.Adj x9 x8)) ((Pr1_2 x1 ∧ G.Adj x9 x1)) ((Pr1_2 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x3,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x9 x9)) ((Pr1_2 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x0,x3,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x9 x10)) ((Pr1_2 x10 ∧ G.Adj x9 x10 ∧ x10 ∉ [x0,x3,x2,x8])) ((Pr1_2 x0 ∧ G.Adj x10 x0)) ((Pr1_2 x0 ∧ G.Adj x10 x0 ∧ x0 ∉ [x0,x3,x2,x8])) ((Pr1_2 x3 ∧ G.Adj x10 x3)) ((Pr1_2 x3 ∧ G.Adj x10 x3 ∧ x3 ∉ [x0,x3,x2,x8])) ((Pr1_2 x2 ∧ G.Adj x10 x2)) ((Pr1_2 x8 ∧ G.Adj x10 x8)) ((Pr1_2 x1 ∧ G.Adj x10 x1)) ((Pr1_2 x1 ∧ G.Adj x10 x1 ∧ x1 ∉ [x0,x3,x2,x8])) ((Pr1_2 x9 ∧ G.Adj x10 x9)) ((Pr1_2 x9 ∧ G.Adj x10 x9 ∧ x9 ∉ [x0,x3,x2,x8])) ((Pr1_2 x10 ∧ G.Adj x10 x10)) ((Pr1_2 x10 ∧ G.Adj x10 x10 ∧ x10 ∉ [x0,x3,x2,x8])) (Pr1_3 x0) (Pr1_3 x3) (Pr1_3 x2) (Pr1_3 x8) (Pr1_3 x1) ((Pr1_3 x0 ∧ G.Adj x0 x0)) ((Pr1_3 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x3,x2,x8])) ((Pr1_3 x3 ∧ G.Adj x0 x3)) ((Pr1_3 x2 ∧ G.Adj x0 x2)) ((Pr1_3 x2 ∧ G.Adj x0 x2 ∧ x2 ∉ [x0,x3,x2,x8])) ((Pr1_3 x8 ∧ G.Adj x0 x8)) ((Pr1_3 x1 ∧ G.Adj x0 x1)) ((Pr1_3 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x3,x2,x8])) ((Pr1_3 x3 ∧ G.Adj x2 x3)) ((Pr1_3 x2 ∧ G.Adj x2 x2)) ((Pr1_3 x2 ∧ G.Adj x2 x2 ∧ x2 ∉ [x0,x3,x2,x8])) ((Pr1_3 x8 ∧ G.Adj x2 x8)) ((Pr1_3 x1 ∧ G.Adj x2 x1)) ((Pr1_3 x1 ∧ G.Adj x2 x1 ∧ x1 ∉ [x0,x3,x2,x8])) ((Pr1_3 x0 ∧ G.Adj x8 x0)) ((Pr1_3 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x3,x2,x8])) ((Pr1_3 x3 ∧ G.Adj x8 x3)) ((Pr1_3 x2 ∧ G.Adj x8 x2)) ((Pr1_3 x2 ∧ G.Adj x8 x2 ∧ x2 ∉ [x0,x3,x2,x8])) ((Pr1_3 x8 ∧ G.Adj x8 x8)) ((Pr1_3 x1 ∧ G.Adj x8 x1)) ((Pr1_3 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x3,x2,x8]))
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
(fun z => n0_7 z)
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 0 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 2 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r0.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 3 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 5 6 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(fun z => r1.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r1.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r1.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(fun z => r2.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r2.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => r2.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r2.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(fun z => z (r2.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => r2.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 4 (of_decide_eq_true rfl)))))
(combine
(fun z => noMem ((r2.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r2.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r2.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r3.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r3.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem ((r3.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem ((r3.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => z (r5.edge 1 (of_decide_eq_true rfl)))))
(combine
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r5.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r5.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r5.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r5.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r5.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => off0 z)
(fun z => off1 z))))
(combine
(combine
(fun z => bad1 ⟨(fun f => z.1 f.symm),z.2⟩)
(combine
(fun z => bad2 ⟨(fun f => z.1 f.symm),(fun f => z.2 f.symm)⟩)
(fun z => z rfl)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(fun z => z rfl)
(fun z => z rfl))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2))))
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
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))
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
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))
(combine
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o2 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o5 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))))
(combine
(combine
(fun z => noMem (o5 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o5 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o5 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(fun z => noMem (o5 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => deny gr0_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2) allZ)))))))))))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr0_2.block x1 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => gr0_2.block x1 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr0_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))))
(combine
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
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr0_2.block x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(fun z => gr0_2.block x4 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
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
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => gr0_2.block x5 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr0_2.block x5 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => gr0_2.block x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr0_2.block x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => gr0_2.block x7 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => gr0_2.block x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr0_2.outside x0 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr0_2.block x9 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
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
(fun z => gr0_2.block x10 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.1) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => gr0_2.block x10 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))))) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => deny gr1_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(fun z => gr1_2.block x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_2.block x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 z.1.2)))))
(combine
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
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr1_2.block x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_2.outside x2 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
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
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_2.block x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))))))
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
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => gr1_2.block x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr1_2.block x10 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_2.block x10 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(fun z => deny gr1_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2) (allC (z.2.2.1) allZ)))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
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
(fun z => gr1_3.block x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))
(combine
(fun z => gr1_3.block x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => gr1_3.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2)))))))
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
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_3.block x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_3.block x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_3.block x8 z.1 x2 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => gr1_3.outside x1 z.1 (List.mem_cons.mpr (.inl z.2))))))))))))
end NineQuarters
