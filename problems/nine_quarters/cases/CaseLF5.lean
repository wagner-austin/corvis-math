import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatLF5 (include_str "CaseLF5.cnf") (include_str "CaseLF5.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeLF5 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 : Fin n)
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
    (d1 : G.degree x1 = 5)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (a1_3 : G.Adj x1 x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (a1_6 : G.Adj x1 x6)
    (n1_7 : x1 ≠ x7)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (a3_7 : G.Adj x3 x7)
    (d4 : G.degree x4 = 5)
    (n4_5 : x4 ≠ x5)
    (a4_5 : G.Adj x4 x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (d7 : G.degree x7 = 5)
    (off0 : ¬ G.Adj x1 x2)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [x5,x6,x7] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp [n5_6,n5_7,n6_7]) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x3,x6] [x2,x4,x5,x7] 2 d1 (by simp [n0_3,n0_6,n0_3.symm,n3_6,n0_6.symm,n3_6.symm]) (by simp [n2_4,n2_5,n2_7,n4_5,n4_7,n5_7]) (by simp [a0_1.symm,a1_3,a1_6])
  obtain ⟨x8,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x9,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x3,x6,x8,x9] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4,x5,x6,x7] 5 d2 (by simp []) (by simp [n1_3,n1_4,n1_5,n1_6,n1_7,n3_4,n3_5,n3_6,n3_7,n4_5,n4_6,n4_7,n5_6,n5_7,n6_7]) (by simp [a0_2.symm])
  obtain ⟨x10,l2t0,rfl,len1x⟩ := lenS (k := 4) len0x
  obtain ⟨x11,l2t1,rfl,len2x⟩ := lenS (k := 3) len1x
  obtain ⟨x12,l2t2,rfl,len3x⟩ := lenS (k := 2) len2x
  obtain ⟨x13,l2t3,rfl,len4x⟩ := lenS (k := 1) len3x
  obtain ⟨x14,l2t4,rfl,len5x⟩ := lenS (k := 0) len4x
  obtain rfl := len0 len5x
  change Row G x2 [x0,x10,x11,x12,x13,x14] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x7] [x2,x4,x5,x6] 1 d3 (by simp [n0_1,n0_7,n0_1.symm,n1_7,n0_7.symm,n1_7.symm]) (by simp [n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a0_3.symm,a1_3.symm,a3_7])
  obtain ⟨x15,l3t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x3 [x0,x1,x7,x15] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0,x5] [x1,x2,x3,x6,x7] 3 d4 (by simp [n0_5,n0_5.symm]) (by simp [n1_2,n1_3,n1_6,n1_7,n2_3,n2_6,n2_7,n3_6,n3_7,n6_7]) (by simp [a0_4.symm,a4_5])
  obtain ⟨x16,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x17,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x18,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x5,x16,x17,x18] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x4] [x0,x1,x2,x3,x6,x7] 2 d5 (by simp []) (by simp [n0_1,n0_2,n0_3,n0_6,n0_7,n1_2,n1_3,n1_6,n1_7,n2_3,n2_6,n2_7,n3_6,n3_7,n6_7]) (by simp [a4_5.symm])
  obtain ⟨x19,l5t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x20,l5t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x5 [x4,x19,x20] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1] [x0,x2,x3,x4,x5,x7] 3 d6 (by simp []) (by simp [n0_2,n0_3,n0_4,n0_5,n0_7,n2_3,n2_4,n2_5,n2_7,n3_4,n3_5,n3_7,n4_5,n4_7,n5_7]) (by simp [a1_6.symm])
  obtain ⟨x21,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x22,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x23,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x1,x21,x22,x23] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x3] [x0,x1,x2,x4,x5,x6] 4 d7 (by simp []) (by simp [n0_1,n0_2,n0_4,n0_5,n0_6,n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a3_7.symm])
  obtain ⟨x24,l7t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x25,l7t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x26,l7t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x27,l7t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x7 [x3,x24,x25,x26,x27] at r7
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr4_5,gr4_5⟩ := r4.ringPair r5 hn c h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr1_4,gr1_4⟩ := r1.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_3,gr2_3⟩ := r2.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_4,gr2_4⟩ := r2.ringPair r4 hn c h (by omega)
  obtain ⟨Pr2_5,gr2_5⟩ := r2.ringPair r5 hn c h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_7,gr4_7⟩ := r4.ringPair r7 hn c h (by omega)
  obtain ⟨Pr5_7,gr5_7⟩ := r5.ringPair r7 hn c h (by omega)
  have bad := unsatLF5 (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x6) (x0 = x7) (x1 = x2) (x1 = x3) (x1 = x4) (x2 = x3) (x2 = x4) (x3 = x4) (G.Adj x0 x0) (G.Adj x0 x5) (x1 = x5) (x2 = x5) (x3 = x5) (x4 = x5) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (G.Adj x0 x15) (x1 = x15) (x2 = x15) (x3 = x15) (x4 = x15) (x0 = x8) (G.Adj x1 x8) (G.Adj x1 x9) (G.Adj x1 x4) (x4 = x8) (G.Adj x1 x7) (x6 = x7) (x7 = x8) (x7 = x9) (G.Adj x1 x15) (x0 = x15) (x6 = x15) (x8 = x15) (x9 = x15) (G.Adj x3 x7) (x7 = x15) (G.Adj x3 x15) (G.Adj x2 x3) (G.Adj x3 x4) (G.Adj x3 x6) (G.Adj x3 x8) (x1 = x8) (G.Adj x4 x17) (G.Adj x4 x18) (x1 = x16) (x1 = x17) (x1 = x18) (G.Adj x2 x4) (x2 = x16) (x2 = x17) (x2 = x18) (x3 = x16) (x3 = x17) (x3 = x18) (G.Adj x4 x6) (x5 = x6) (x6 = x16) (x6 = x17) (x6 = x18) (G.Adj x4 x7) (x5 = x7) (x7 = x16) (x7 = x17) (x7 = x18) (G.Adj x4 x19) (x0 = x19) (x5 = x19) (x16 = x19) (x17 = x19) (x18 = x19) (G.Adj x4 x20) (x0 = x20) (x5 = x20) (x16 = x20) (x17 = x20) (x18 = x20) (G.Adj x5 x19) (G.Adj x5 x20) (G.Adj x7 x24) (G.Adj x7 x25) (G.Adj x7 x26) (x1 = x24) (x1 = x25) (x1 = x26) (x1 = x27) (G.Adj x2 x7) (x2 = x24) (x2 = x25) (x2 = x26) (x2 = x27) (x4 = x24) (x4 = x25) (x4 = x26) (x4 = x27) (G.Adj x5 x7) (x5 = x24) (x5 = x25) (x5 = x26) (x5 = x27) (G.Adj x6 x7) (x6 = x24) (x6 = x25) (x6 = x26) (x6 = x27) (G.Adj x1 x2) (G.Adj x1 x5) (G.Adj x3 x5) (G.Adj x5 x6) (x0 = x0) (x1 = x1) (G.Adj x1 x1) (x2 = x8) (x1 = x19) (x1 = x20) (x2 = x2) (G.Adj x2 x2) (G.Adj x2 x15) (x2 = x20) (G.Adj x2 x18) (x3 = x3) (G.Adj x3 x3) (x3 = x19) (x4 = x4) (G.Adj x4 x4) (G.Adj x4 x15) (x5 = x5) (G.Adj x5 x18) (x6 = x19) (x7 = x19) (x6 = x20) (x7 = x20) (x6 = x6) (G.Adj x6 x6) (G.Adj x6 x8) (G.Adj x6 x9) (G.Adj x6 x15) (x7 = x7) (G.Adj x7 x18) (G.Adj x7 x7) (G.Adj x7 x8) (G.Adj x7 x15) (G.Adj x7 x9) (x0 = x24) (x0 = x25) (x0 = x26) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x9) (G.Adj x8 x15) (G.Adj x8 x17) (G.Adj x8 x18) (x9 = x9) (G.Adj x9 x9) (x15 = x15) (G.Adj x9 x15) (G.Adj x15 x15) (G.Adj x17 x18) (x19 = x19) (G.Adj x19 x19) (x20 = x20) (G.Adj x20 x20) (x2 = x19) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x3 ∧ G.Adj x2 x3)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x1 ∧ G.Adj x3 x1)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x1 ∧ G.Adj x4 x1)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x3 ∧ G.Adj x4 x3)) ((Pr0_0 x4 ∧ G.Adj x4 x4)) (Pr0_3 x1) (Pr0_3 x2) (Pr0_3 x3) (Pr0_3 x4) (Pr0_3 x0) (Pr0_3 x7) (Pr0_3 x15) ((Pr0_3 x1 ∧ G.Adj x1 x1)) ((Pr0_3 x1 ∧ G.Adj x1 x1 ∧ x1 ∉ [x1,x2,x3,x4])) ((Pr0_3 x2 ∧ G.Adj x1 x2)) ((Pr0_3 x3 ∧ G.Adj x1 x3)) ((Pr0_3 x4 ∧ G.Adj x1 x4)) ((Pr0_3 x0 ∧ G.Adj x1 x0)) ((Pr0_3 x0 ∧ G.Adj x1 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x7 ∧ G.Adj x1 x7)) ((Pr0_3 x7 ∧ G.Adj x1 x7 ∧ x7 ∉ [x1,x2,x3,x4])) ((Pr0_3 x15 ∧ G.Adj x1 x15)) ((Pr0_3 x15 ∧ G.Adj x1 x15 ∧ x15 ∉ [x1,x2,x3,x4])) ((Pr0_3 x1 ∧ G.Adj x2 x1)) ((Pr0_3 x1 ∧ G.Adj x2 x1 ∧ x1 ∉ [x1,x2,x3,x4])) ((Pr0_3 x2 ∧ G.Adj x2 x2)) ((Pr0_3 x3 ∧ G.Adj x2 x3)) ((Pr0_3 x4 ∧ G.Adj x2 x4)) ((Pr0_3 x0 ∧ G.Adj x2 x0)) ((Pr0_3 x0 ∧ G.Adj x2 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x7 ∧ G.Adj x2 x7)) ((Pr0_3 x7 ∧ G.Adj x2 x7 ∧ x7 ∉ [x1,x2,x3,x4])) ((Pr0_3 x15 ∧ G.Adj x2 x15)) ((Pr0_3 x15 ∧ G.Adj x2 x15 ∧ x15 ∉ [x1,x2,x3,x4])) ((Pr0_3 x1 ∧ G.Adj x4 x1)) ((Pr0_3 x1 ∧ G.Adj x4 x1 ∧ x1 ∉ [x1,x2,x3,x4])) ((Pr0_3 x2 ∧ G.Adj x4 x2)) ((Pr0_3 x3 ∧ G.Adj x4 x3)) ((Pr0_3 x4 ∧ G.Adj x4 x4)) ((Pr0_3 x0 ∧ G.Adj x4 x0)) ((Pr0_3 x0 ∧ G.Adj x4 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x7 ∧ G.Adj x4 x7)) ((Pr0_3 x7 ∧ G.Adj x4 x7 ∧ x7 ∉ [x1,x2,x3,x4])) ((Pr0_3 x15 ∧ G.Adj x4 x15)) ((Pr0_3 x15 ∧ G.Adj x4 x15 ∧ x15 ∉ [x1,x2,x3,x4])) ((Pr0_3 x1 ∧ G.Adj x7 x1)) ((Pr0_3 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x1,x2,x3,x4])) ((Pr0_3 x2 ∧ G.Adj x7 x2)) ((Pr0_3 x3 ∧ G.Adj x7 x3)) ((Pr0_3 x4 ∧ G.Adj x7 x4)) ((Pr0_3 x0 ∧ G.Adj x7 x0)) ((Pr0_3 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x7 ∧ G.Adj x7 x7)) ((Pr0_3 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x1,x2,x3,x4])) ((Pr0_3 x15 ∧ G.Adj x7 x15)) ((Pr0_3 x15 ∧ G.Adj x7 x15 ∧ x15 ∉ [x1,x2,x3,x4])) ((Pr0_3 x1 ∧ G.Adj x15 x1)) ((Pr0_3 x1 ∧ G.Adj x15 x1 ∧ x1 ∉ [x1,x2,x3,x4])) ((Pr0_3 x2 ∧ G.Adj x15 x2)) ((Pr0_3 x3 ∧ G.Adj x15 x3)) ((Pr0_3 x4 ∧ G.Adj x15 x4)) ((Pr0_3 x0 ∧ G.Adj x15 x0)) ((Pr0_3 x0 ∧ G.Adj x15 x0 ∧ x0 ∉ [x1,x2,x3,x4])) ((Pr0_3 x7 ∧ G.Adj x15 x7)) ((Pr0_3 x7 ∧ G.Adj x15 x7 ∧ x7 ∉ [x1,x2,x3,x4])) ((Pr0_3 x15 ∧ G.Adj x15 x15)) ((Pr0_3 x15 ∧ G.Adj x15 x15 ∧ x15 ∉ [x1,x2,x3,x4])) (Pr1_1 x0) (Pr1_1 x3) (Pr1_1 x6) (Pr1_1 x8) (Pr1_1 x9) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x6 ∧ G.Adj x0 x6)) ((Pr1_1 x8 ∧ G.Adj x0 x8)) ((Pr1_1 x9 ∧ G.Adj x0 x9)) ((Pr1_1 x3 ∧ G.Adj x3 x3)) ((Pr1_1 x6 ∧ G.Adj x3 x6)) ((Pr1_1 x8 ∧ G.Adj x3 x8)) ((Pr1_1 x9 ∧ G.Adj x3 x9)) ((Pr1_1 x0 ∧ G.Adj x6 x0)) ((Pr1_1 x3 ∧ G.Adj x6 x3)) ((Pr1_1 x6 ∧ G.Adj x6 x6)) ((Pr1_1 x8 ∧ G.Adj x6 x8)) ((Pr1_1 x3 ∧ G.Adj x8 x3)) ((Pr1_1 x6 ∧ G.Adj x8 x6)) ((Pr1_1 x8 ∧ G.Adj x8 x8)) ((Pr1_1 x9 ∧ G.Adj x8 x9)) ((Pr1_1 x0 ∧ G.Adj x9 x0)) ((Pr1_1 x6 ∧ G.Adj x9 x6)) ((Pr1_1 x8 ∧ G.Adj x9 x8)) ((Pr1_1 x9 ∧ G.Adj x9 x9)) (Pr1_3 x0) (Pr1_3 x3) (Pr1_3 x6) (Pr1_3 x8) (Pr1_3 x9) (Pr1_3 x1) (Pr1_3 x7) (Pr1_3 x15) ((Pr1_3 x0 ∧ G.Adj x0 x0)) ((Pr1_3 x0 ∧ G.Adj x0 x0 ∧ x0 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x3 ∧ G.Adj x0 x3)) ((Pr1_3 x6 ∧ G.Adj x0 x6)) ((Pr1_3 x9 ∧ G.Adj x0 x9)) ((Pr1_3 x1 ∧ G.Adj x0 x1)) ((Pr1_3 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x7 ∧ G.Adj x0 x7)) ((Pr1_3 x7 ∧ G.Adj x0 x7 ∧ x7 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x15 ∧ G.Adj x0 x15 ∧ x15 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x0 ∧ G.Adj x6 x0)) ((Pr1_3 x0 ∧ G.Adj x6 x0 ∧ x0 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x3 ∧ G.Adj x6 x3)) ((Pr1_3 x6 ∧ G.Adj x6 x6)) ((Pr1_3 x8 ∧ G.Adj x6 x8)) ((Pr1_3 x9 ∧ G.Adj x6 x9)) ((Pr1_3 x1 ∧ G.Adj x6 x1)) ((Pr1_3 x1 ∧ G.Adj x6 x1 ∧ x1 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x7 ∧ G.Adj x6 x7)) ((Pr1_3 x7 ∧ G.Adj x6 x7 ∧ x7 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x15 ∧ G.Adj x6 x15 ∧ x15 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x0 ∧ G.Adj x8 x0)) ((Pr1_3 x0 ∧ G.Adj x8 x0 ∧ x0 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x3 ∧ G.Adj x8 x3)) ((Pr1_3 x6 ∧ G.Adj x8 x6)) ((Pr1_3 x8 ∧ G.Adj x8 x8)) ((Pr1_3 x9 ∧ G.Adj x8 x9)) ((Pr1_3 x1 ∧ G.Adj x8 x1)) ((Pr1_3 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x7 ∧ G.Adj x8 x7)) ((Pr1_3 x7 ∧ G.Adj x8 x7 ∧ x7 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x15 ∧ G.Adj x8 x15 ∧ x15 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x0 ∧ G.Adj x9 x0)) ((Pr1_3 x0 ∧ G.Adj x9 x0 ∧ x0 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x3 ∧ G.Adj x9 x3)) ((Pr1_3 x6 ∧ G.Adj x9 x6)) ((Pr1_3 x8 ∧ G.Adj x9 x8)) ((Pr1_3 x9 ∧ G.Adj x9 x9)) ((Pr1_3 x1 ∧ G.Adj x9 x1)) ((Pr1_3 x1 ∧ G.Adj x9 x1 ∧ x1 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x7 ∧ G.Adj x9 x7)) ((Pr1_3 x7 ∧ G.Adj x9 x7 ∧ x7 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x15 ∧ G.Adj x9 x15 ∧ x15 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x0 ∧ G.Adj x7 x0)) ((Pr1_3 x0 ∧ G.Adj x7 x0 ∧ x0 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x3 ∧ G.Adj x7 x3)) ((Pr1_3 x6 ∧ G.Adj x7 x6)) ((Pr1_3 x8 ∧ G.Adj x7 x8)) ((Pr1_3 x9 ∧ G.Adj x7 x9)) ((Pr1_3 x1 ∧ G.Adj x7 x1)) ((Pr1_3 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x7 ∧ G.Adj x7 x7)) ((Pr1_3 x7 ∧ G.Adj x7 x7 ∧ x7 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x15 ∧ G.Adj x7 x15)) ((Pr1_3 x15 ∧ G.Adj x7 x15 ∧ x15 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x0 ∧ G.Adj x15 x0)) ((Pr1_3 x0 ∧ G.Adj x15 x0 ∧ x0 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x3 ∧ G.Adj x15 x3)) ((Pr1_3 x6 ∧ G.Adj x15 x6)) ((Pr1_3 x8 ∧ G.Adj x15 x8)) ((Pr1_3 x9 ∧ G.Adj x15 x9)) ((Pr1_3 x1 ∧ G.Adj x15 x1)) ((Pr1_3 x1 ∧ G.Adj x15 x1 ∧ x1 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x7 ∧ G.Adj x15 x7)) ((Pr1_3 x7 ∧ G.Adj x15 x7 ∧ x7 ∉ [x0,x3,x6,x8,x9])) ((Pr1_3 x15 ∧ G.Adj x15 x15)) ((Pr1_3 x15 ∧ G.Adj x15 x15 ∧ x15 ∉ [x0,x3,x6,x8,x9])) (Pr3_3 x0) (Pr3_3 x1) (Pr3_3 x7) (Pr3_3 x15) ((Pr3_3 x0 ∧ G.Adj x0 x0)) ((Pr3_3 x7 ∧ G.Adj x0 x7)) ((Pr3_3 x15 ∧ G.Adj x0 x15)) ((Pr3_3 x1 ∧ G.Adj x1 x1)) ((Pr3_3 x7 ∧ G.Adj x1 x7)) ((Pr3_3 x15 ∧ G.Adj x1 x15)) ((Pr3_3 x0 ∧ G.Adj x7 x0)) ((Pr3_3 x1 ∧ G.Adj x7 x1)) ((Pr3_3 x7 ∧ G.Adj x7 x7)) ((Pr3_3 x15 ∧ G.Adj x7 x15)) ((Pr3_3 x0 ∧ G.Adj x15 x0)) ((Pr3_3 x1 ∧ G.Adj x15 x1)) ((Pr3_3 x7 ∧ G.Adj x15 x7)) ((Pr3_3 x15 ∧ G.Adj x15 x15)) (Pr5_5 x4) (Pr5_5 x19) (Pr5_5 x20) ((Pr5_5 x4 ∧ G.Adj x4 x4)) ((Pr5_5 x19 ∧ G.Adj x4 x19)) ((Pr5_5 x20 ∧ G.Adj x4 x20)) ((Pr5_5 x4 ∧ G.Adj x19 x4)) ((Pr5_5 x19 ∧ G.Adj x19 x19)) ((Pr5_5 x20 ∧ G.Adj x19 x20)) ((Pr5_5 x4 ∧ G.Adj x20 x4)) ((Pr5_5 x19 ∧ G.Adj x20 x19)) ((Pr5_5 x20 ∧ G.Adj x20 x20)) ((x1 ∉ [x0,x1,x3,x4,x5,x7] ∧ x1 ≠ x2 ∧ x1 ≠ x6)) ((x2 ∉ [x0,x1,x3,x4,x5,x7] ∧ x2 ≠ x2 ∧ x2 ≠ x6)) ((x3 ∉ [x0,x1,x3,x4,x5,x7] ∧ x3 ≠ x2 ∧ x3 ≠ x6)) ((x4 ∉ [x0,x1,x3,x4,x5,x7] ∧ x4 ≠ x2 ∧ x4 ≠ x6)) ((x0 ∉ [x0,x1,x3,x4,x5,x7] ∧ x0 ≠ x2 ∧ x0 ≠ x6)) ((x6 ∉ [x0,x1,x3,x4,x5,x7] ∧ x6 ≠ x2 ∧ x6 ≠ x6)) ((x8 ∉ [x0,x1,x3,x4,x5,x7] ∧ x8 ≠ x2 ∧ x8 ≠ x6)) ((x9 ∉ [x0,x1,x3,x4,x5,x7] ∧ x9 ≠ x2 ∧ x9 ≠ x6)) ((x7 ∉ [x0,x1,x3,x4,x5,x7] ∧ x7 ≠ x2 ∧ x7 ≠ x6)) ((x15 ∉ [x0,x1,x3,x4,x5,x7] ∧ x15 ≠ x2 ∧ x15 ≠ x6)) ((x5 ∉ [x0,x1,x3,x4,x5,x7] ∧ x5 ≠ x2 ∧ x5 ≠ x6)) ((x16 ∉ [x0,x1,x3,x4,x5,x7] ∧ x16 ≠ x2 ∧ x16 ≠ x6)) ((x17 ∉ [x0,x1,x3,x4,x5,x7] ∧ x17 ≠ x2 ∧ x17 ≠ x6)) ((x18 ∉ [x0,x1,x3,x4,x5,x7] ∧ x18 ≠ x2 ∧ x18 ≠ x6)) ((x19 ∉ [x0,x1,x3,x4,x5,x7] ∧ x19 ≠ x2 ∧ x19 ≠ x6)) ((x20 ∉ [x0,x1,x3,x4,x5,x7] ∧ x20 ≠ x2 ∧ x20 ≠ x6)) ((x24 ∉ [x0,x1,x3,x4,x5,x7] ∧ x24 ≠ x2 ∧ x24 ≠ x6)) ((x25 ∉ [x0,x1,x3,x4,x5,x7] ∧ x25 ≠ x2 ∧ x25 ≠ x6)) ((x26 ∉ [x0,x1,x3,x4,x5,x7] ∧ x26 ≠ x2 ∧ x26 ≠ x6)) ((x27 ∉ [x0,x1,x3,x4,x5,x7] ∧ x27 ≠ x2 ∧ x27 ≠ x6))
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
(combine
(fun z => n0_4 z)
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
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r0.adj x5).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem ((r0.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => n1_5 z)
(fun z => n1_6 z))
(combine
(fun z => n1_7 z)
(fun z => r1.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(fun z => z (r1.edge 4 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r1.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r1.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r1.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n2_5 z))))))
(combine
(combine
(combine
(combine
(fun z => n2_6 z)
(combine
(fun z => n2_7 z)
(fun z => n3_5 z)))
(combine
(combine
(fun z => n3_7 z)
(fun z => r3.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r3.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 2 (of_decide_eq_true rfl))))))
(combine
(combine
(combine
(fun z => r3.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r3.edge 3 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r3.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x4).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r3.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => n4_5 z)
(fun z => n4_6 z)))))
(combine
(combine
(combine
(fun z => n4_7 z)
(combine
(fun z => z (r4.edge 3 (of_decide_eq_true rfl)))
(fun z => z (r4.edge 4 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r4.adj x1).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r4.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r4.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r4.adj x19).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem ((r4.adj x20).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n5_6 z)))
(combine
(combine
(fun z => n5_7 z)
(fun z => z (r5.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r5.edge 2 (of_decide_eq_true rfl)))
(fun z => n6_7 z)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z (r7.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r7.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r7.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r7.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r7.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r7.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r7.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => off0 z))
(combine
(fun z => nt1 x5 z d5)
(fun z => nt3 x5 z d5)))
(combine
(combine
(fun z => nt6 x5 (z).symm d5)
(fun z => z rfl))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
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
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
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
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))))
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
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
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
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))))
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => noMem (o1 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))
(combine
(combine
(fun z => noMem (o4 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o4 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o4 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o4 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o5 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o5 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))
(combine
(fun z => noMem (o7 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))
(combine
(combine
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o7 2 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o7 2 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))))
(combine
(combine
(combine
(fun z => noMem (o7 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => gr0_0.blockOne x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => gr0_0.blockOne x2 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr0_0.blockOne x2 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => gr0_0.blockOne x3 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x4 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => gr0_0.blockOne x4 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr0_0.blockOne x4 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => deny gr0_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))
(combine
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
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(fun z => gr0_3.block x1 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_3.block x1 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(combine
(combine
(fun z => gr0_3.block x2 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_3.block x2 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr0_3.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))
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
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr0_3.block x4 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr0_3.block x4 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => gr0_3.block x4 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_3.outside x0 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2))))))))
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
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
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
(fun z => gr0_3.block x7 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr0_3.block x7 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => gr0_3.block x7 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr0_3.block x15 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr0_3.block x15 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr0_3.block x15 z.1 x4 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr0_3.block x15 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ)))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => gr1_1.blockOne x0 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => gr1_1.blockOne x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x6 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => gr1_1.blockOne x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ))))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x9 z.1 x3 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2) allZ)))))))
(combine
(fun z => deny gr1_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2) allZ))))))))))
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => gr1_3.block x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr1_3.outside x3 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))))
(combine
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
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_3.block x6 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_3.block x6 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_3.block x8 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_3.block x8 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => gr1_3.block x9 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_3.block x9 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr1_3.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(fun z => gr1_3.block x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => gr1_3.block x7 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_3.block x7 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr1_3.block x15 z.1 x6 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_3.block x15 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))))) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ)))))
(fun z => deny gr3_3.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => gr3_3.blockOne x0 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x1 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x7 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => gr3_3.blockOne x7 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => gr3_3.blockOne x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => gr3_3.blockOne x15 z.1 x1 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => gr3_3.blockOne x15 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => deny gr5_5.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => gr5_5.blockOne x4 z.1 x19 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => gr5_5.blockOne x4 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => gr5_5.blockOne x19 z.1 x4 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr5_5.blockOne x19 z.1 x20 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr5_5.blockOne x20 z.1 x4 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr5_5.blockOne x20 z.1 x19 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny ((r0.add (r1.add (r3.add (r4.add (r5.add r7.span))))).exit c (by simp) (by change 6 + 2 < n; omega) x2 x6) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.1.2.1 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.1.2.2 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(fun z => z.1.2.1 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))))))))))
end NineQuarters
