import problems.nine_quarters.RingEight
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOctEEOOO (include_str "CaseOctEEOOO.cnf") (include_str "CaseOctEEOOO.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOctEEOOO (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : Fin n)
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
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (n0_9 : x0 ≠ x9)
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (a1_6 : G.Adj x1 x6)
    (n1_7 : x1 ≠ x7)
    (a1_7 : G.Adj x1 x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (d2 : G.degree x2 = 3)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (a2_8 : G.Adj x2 x8)
    (n2_9 : x2 ≠ x9)
    (a2_9 : G.Adj x2 x9)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (n3_9 : x3 ≠ x9)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (n4_8 : x4 ≠ x8)
    (n4_9 : x4 ≠ x9)
    (n5_6 : x5 ≠ x6)
    (n5_7 : x5 ≠ x7)
    (n5_8 : x5 ≠ x8)
    (n5_9 : x5 ≠ x9)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (n6_9 : x6 ≠ x9)
    (d7 : G.degree x7 = 6)
    (n7_8 : x7 ≠ x8)
    (d8 : G.degree x8 = 4)
    (n8_9 : x8 ≠ x9)
    (d9 : G.degree x9 = 6)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [] 3 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain ⟨x10,l0t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x11,l0t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x12,l0t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x0 [x1,x2,x3,x4,x5,x10,x11,x12] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x6,x7] [x2,x3,x4,x5] 0 d1 (by simp [n0_6,n0_7,n0_6.symm,n6_7,n0_7.symm,n6_7.symm]) (by simp [n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a0_1.symm,a1_6,a1_7])
  obtain rfl := len0 len0x
  change Row G x1 [x0,x6,x7] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x8,x9] [x1,x3,x4,x5] 0 d2 (by simp [n0_8,n0_9,n0_8.symm,n8_9,n0_9.symm,n8_9.symm]) (by simp [n1_3,n1_4,n1_5,n3_4,n3_5,n4_5]) (by simp [a0_2.symm,a2_8,a2_9])
  obtain rfl := len0 len0x
  change Row G x2 [x0,x8,x9] at r2
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x1] [x0,x2,x3,x4,x5] 3 d6 (by simp []) (by simp [n0_2,n0_3,n0_4,n0_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a1_6.symm])
  obtain ⟨x13,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x14,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x15,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x1,x13,x14,x15] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x1] [x0,x2,x3,x4,x5] 5 d7 (by simp []) (by simp [n0_2,n0_3,n0_4,n0_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a1_7.symm])
  obtain ⟨x16,l7t0,rfl,len1x⟩ := lenS (k := 4) len0x
  obtain ⟨x17,l7t1,rfl,len2x⟩ := lenS (k := 3) len1x
  obtain ⟨x18,l7t2,rfl,len3x⟩ := lenS (k := 2) len2x
  obtain ⟨x19,l7t3,rfl,len4x⟩ := lenS (k := 1) len3x
  obtain ⟨x20,l7t4,rfl,len5x⟩ := lenS (k := 0) len4x
  obtain rfl := len0 len5x
  change Row G x7 [x1,x16,x17,x18,x19,x20] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x2] [x0,x1,x3,x4,x5] 3 d8 (by simp []) (by simp [n0_1,n0_3,n0_4,n0_5,n1_3,n1_4,n1_5,n3_4,n3_5,n4_5]) (by simp [a2_8.symm])
  obtain ⟨x21,l8t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x22,l8t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x23,l8t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x8 [x2,x21,x22,x23] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x2] [x0,x1,x3,x4,x5] 5 d9 (by simp []) (by simp [n0_1,n0_3,n0_4,n0_5,n1_3,n1_4,n1_5,n3_4,n3_5,n4_5]) (by simp [a2_9.symm])
  obtain ⟨x24,l9t0,rfl,len1x⟩ := lenS (k := 4) len0x
  obtain ⟨x25,l9t1,rfl,len2x⟩ := lenS (k := 3) len1x
  obtain ⟨x26,l9t2,rfl,len3x⟩ := lenS (k := 2) len2x
  obtain ⟨x27,l9t3,rfl,len4x⟩ := lenS (k := 1) len3x
  obtain ⟨x28,l9t4,rfl,len5x⟩ := lenS (k := 0) len4x
  obtain rfl := len0 len5x
  change Row G x9 [x2,x24,x25,x26,x27,x28] at r9
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringEight hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringEight hn h (by omega)
  obtain ⟨Pr1_6,gr1_6⟩ := r1.ringPair r6 hn c h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringEight hn h (by omega)
  obtain ⟨Pr2_8,gr2_8⟩ := r2.ringPair r8 hn c h (by omega)
  obtain ⟨Pr2_9,gr2_9⟩ := r2.ringPair r9 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ringEight hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ringEight hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ringEight hn h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ringEight hn h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr0_8,gr0_8⟩ := r0.ringPair r8 hn c h (by omega)
  obtain ⟨Pr1_8,gr1_8⟩ := r1.ringPair r8 hn c h (by omega)
  obtain ⟨Pr1_9,gr1_9⟩ := r1.ringPair r9 hn c h (by omega)
  obtain ⟨Pr2_6,gr2_6⟩ := r2.ringPair r6 hn c h (by omega)
  obtain ⟨Pr2_7,gr2_7⟩ := r2.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  have bad := unsatOctEEOOO (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (x0 = x9) (G.Adj x0 x1) (x1 = x2) (x1 = x3) (x1 = x4) (x1 = x5) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (x6 = x10) (x6 = x11) (x6 = x12) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (x7 = x10) (x7 = x11) (x7 = x12) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (x8 = x10) (x8 = x11) (x8 = x12) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (x9 = x10) (x9 = x11) (x9 = x12) (G.Adj x0 x15) (x1 = x15) (x2 = x15) (x3 = x15) (x4 = x15) (x5 = x15) (x10 = x15) (x11 = x15) (x12 = x15) (G.Adj x0 x26) (x1 = x26) (x2 = x26) (x3 = x26) (x4 = x26) (x5 = x26) (x10 = x26) (x11 = x26) (x12 = x26) (G.Adj x0 x27) (x1 = x27) (x2 = x27) (x3 = x27) (x4 = x27) (x5 = x27) (x10 = x27) (x11 = x27) (x12 = x27) (G.Adj x0 x28) (x1 = x28) (x2 = x28) (x3 = x28) (x4 = x28) (x5 = x28) (x10 = x28) (x11 = x28) (x12 = x28) (G.Adj x1 x6) (x6 = x7) (G.Adj x1 x7) (G.Adj x1 x8) (x6 = x8) (x7 = x8) (G.Adj x2 x8) (x8 = x9) (G.Adj x2 x9) (G.Adj x2 x6) (x6 = x9) (G.Adj x2 x7) (x7 = x9) (x1 = x14) (G.Adj x6 x14) (x14 = x15) (G.Adj x6 x15) (x0 = x13) (x0 = x14) (x0 = x15) (x2 = x13) (x2 = x14) (G.Adj x3 x6) (x3 = x13) (x3 = x14) (G.Adj x4 x6) (x4 = x13) (x4 = x14) (G.Adj x5 x6) (x5 = x13) (x5 = x14) (G.Adj x6 x7) (x7 = x13) (x7 = x14) (x7 = x15) (G.Adj x6 x8) (x8 = x13) (x8 = x14) (x8 = x15) (G.Adj x6 x9) (x9 = x13) (x9 = x14) (x9 = x15) (G.Adj x6 x26) (x13 = x26) (x14 = x26) (x15 = x26) (x2 = x22) (x2 = x23) (G.Adj x8 x22) (G.Adj x8 x23) (x0 = x21) (x0 = x22) (x0 = x23) (x1 = x21) (x1 = x22) (x1 = x23) (x6 = x21) (x6 = x22) (x6 = x23) (G.Adj x7 x8) (x7 = x21) (x7 = x22) (x7 = x23) (G.Adj x8 x9) (x9 = x21) (x9 = x22) (x9 = x23) (G.Adj x9 x26) (x26 = x27) (x26 = x28) (G.Adj x9 x27) (x27 = x28) (G.Adj x9 x28) (x0 = x24) (x0 = x25) (x0 = x26) (x0 = x27) (x0 = x28) (G.Adj x1 x9) (x1 = x24) (x1 = x25) (x6 = x24) (x6 = x25) (x6 = x26) (x6 = x27) (x6 = x28) (x8 = x24) (x8 = x25) (x8 = x26) (x8 = x27) (x8 = x28) (G.Adj x9 x14) (x14 = x24) (x14 = x25) (x14 = x27) (x14 = x28) (G.Adj x9 x15) (x15 = x24) (x15 = x25) (x15 = x27) (x15 = x28) (G.Adj x9 x22) (x22 = x24) (x22 = x25) (x22 = x26) (x22 = x27) (x22 = x28) (G.Adj x9 x23) (x23 = x24) (x23 = x25) (x23 = x26) (x23 = x27) (x23 = x28) (x0 = x0) (G.Adj x0 x0) (G.Adj x0 x13) (G.Adj x0 x21) (G.Adj x0 x24) (x1 = x1) (G.Adj x1 x24) (x2 = x2) (G.Adj x3 x27) (G.Adj x4 x27) (G.Adj x5 x27) (x6 = x6) (G.Adj x6 x6) (x6 = x15) (G.Adj x6 x11) (x6 = x14) (G.Adj x6 x27) (G.Adj x6 x28) (x7 = x7) (G.Adj x7 x7) (x7 = x26) (x7 = x27) (x7 = x28) (G.Adj x7 x14) (G.Adj x7 x15) (x8 = x8) (G.Adj x8 x8) (x8 = x22) (x15 = x22) (G.Adj x8 x15) (x8 = x23) (x15 = x23) (x9 = x9) (x9 = x26) (x9 = x27) (x9 = x28) (G.Adj x9 x9) (G.Adj x10 x11) (G.Adj x11 x15) (x13 = x13) (G.Adj x13 x13) (x14 = x14) (G.Adj x14 x15) (G.Adj x14 x14) (x14 = x22) (x14 = x23) (x15 = x15) (G.Adj x15 x27) (G.Adj x15 x15) (x21 = x21) (G.Adj x21 x21) (x22 = x22) (G.Adj x22 x26) (G.Adj x22 x22) (G.Adj x22 x23) (x23 = x23) (G.Adj x23 x26) (G.Adj x23 x23) (G.Adj x21 x24) (G.Adj x26 x27) (Pr1_1 x0) (Pr1_1 x6) (Pr1_1 x7) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x6 ∧ G.Adj x0 x6)) ((Pr1_1 x7 ∧ G.Adj x0 x7)) ((Pr1_1 x0 ∧ G.Adj x6 x0)) ((Pr1_1 x6 ∧ G.Adj x6 x6)) ((Pr1_1 x7 ∧ G.Adj x6 x7)) ((Pr1_1 x0 ∧ G.Adj x7 x0)) ((Pr1_1 x6 ∧ G.Adj x7 x6)) ((Pr1_1 x7 ∧ G.Adj x7 x7)) (Pr1_6 x0) (Pr1_6 x6) (Pr1_6 x7) (Pr1_6 x1) (Pr1_6 x13) (Pr1_6 x14) (Pr1_6 x15) ((Pr1_6 x0 ∧ G.Adj x0 x0)) ((Pr1_6 x6 ∧ G.Adj x0 x6)) ((Pr1_6 x1 ∧ G.Adj x0 x1)) ((Pr1_6 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x6,x7])) ((Pr1_6 x13 ∧ G.Adj x0 x13 ∧ x13 ∉ [x0,x6,x7])) ((Pr1_6 x14 ∧ G.Adj x0 x14)) ((Pr1_6 x14 ∧ G.Adj x0 x14 ∧ x14 ∉ [x0,x6,x7])) ((Pr1_6 x15 ∧ G.Adj x0 x15)) ((Pr1_6 x15 ∧ G.Adj x0 x15 ∧ x15 ∉ [x0,x6,x7])) ((Pr1_6 x6 ∧ G.Adj x7 x6)) ((Pr1_6 x7 ∧ G.Adj x7 x7)) ((Pr1_6 x1 ∧ G.Adj x7 x1)) ((Pr1_6 x1 ∧ G.Adj x7 x1 ∧ x1 ∉ [x0,x6,x7])) ((Pr1_6 x13 ∧ G.Adj x7 x13 ∧ x13 ∉ [x0,x6,x7])) ((Pr1_6 x14 ∧ G.Adj x7 x14)) ((Pr1_6 x14 ∧ G.Adj x7 x14 ∧ x14 ∉ [x0,x6,x7])) ((Pr1_6 x15 ∧ G.Adj x7 x15)) ((Pr1_6 x15 ∧ G.Adj x7 x15 ∧ x15 ∉ [x0,x6,x7])) ((Pr1_6 x0 ∧ G.Adj x13 x0)) ((Pr1_6 x6 ∧ G.Adj x13 x6)) ((Pr1_6 x1 ∧ G.Adj x13 x1)) ((Pr1_6 x1 ∧ G.Adj x13 x1 ∧ x1 ∉ [x0,x6,x7])) ((Pr1_6 x13 ∧ G.Adj x13 x13)) ((Pr1_6 x13 ∧ G.Adj x13 x13 ∧ x13 ∉ [x0,x6,x7])) ((Pr1_6 x14 ∧ G.Adj x13 x14)) ((Pr1_6 x14 ∧ G.Adj x13 x14 ∧ x14 ∉ [x0,x6,x7])) ((Pr1_6 x15 ∧ G.Adj x13 x15)) ((Pr1_6 x15 ∧ G.Adj x13 x15 ∧ x15 ∉ [x0,x6,x7])) ((Pr1_6 x6 ∧ G.Adj x14 x6)) ((Pr1_6 x7 ∧ G.Adj x14 x7)) ((Pr1_6 x1 ∧ G.Adj x14 x1)) ((Pr1_6 x1 ∧ G.Adj x14 x1 ∧ x1 ∉ [x0,x6,x7])) ((Pr1_6 x13 ∧ G.Adj x14 x13 ∧ x13 ∉ [x0,x6,x7])) ((Pr1_6 x14 ∧ G.Adj x14 x14)) ((Pr1_6 x14 ∧ G.Adj x14 x14 ∧ x14 ∉ [x0,x6,x7])) ((Pr1_6 x15 ∧ G.Adj x14 x15)) ((Pr1_6 x15 ∧ G.Adj x14 x15 ∧ x15 ∉ [x0,x6,x7])) ((Pr1_6 x0 ∧ G.Adj x15 x0)) ((Pr1_6 x6 ∧ G.Adj x15 x6)) ((Pr1_6 x7 ∧ G.Adj x15 x7)) ((Pr1_6 x1 ∧ G.Adj x15 x1)) ((Pr1_6 x1 ∧ G.Adj x15 x1 ∧ x1 ∉ [x0,x6,x7])) ((Pr1_6 x13 ∧ G.Adj x15 x13 ∧ x13 ∉ [x0,x6,x7])) ((Pr1_6 x14 ∧ G.Adj x15 x14)) ((Pr1_6 x14 ∧ G.Adj x15 x14 ∧ x14 ∉ [x0,x6,x7])) ((Pr1_6 x15 ∧ G.Adj x15 x15)) ((Pr1_6 x15 ∧ G.Adj x15 x15 ∧ x15 ∉ [x0,x6,x7])) (Pr2_2 x0) (Pr2_2 x8) (Pr2_2 x9) ((Pr2_2 x0 ∧ G.Adj x0 x0)) ((Pr2_2 x9 ∧ G.Adj x0 x9)) ((Pr2_2 x0 ∧ G.Adj x8 x0)) ((Pr2_2 x8 ∧ G.Adj x8 x8)) ((Pr2_2 x9 ∧ G.Adj x8 x9)) ((Pr2_2 x0 ∧ G.Adj x9 x0)) ((Pr2_2 x8 ∧ G.Adj x9 x8)) ((Pr2_2 x9 ∧ G.Adj x9 x9)) (Pr2_8 x0) (Pr2_8 x8) (Pr2_8 x9) (Pr2_8 x2) (Pr2_8 x21) (Pr2_8 x22) (Pr2_8 x23) ((Pr2_8 x0 ∧ G.Adj x0 x0)) ((Pr2_8 x8 ∧ G.Adj x0 x8)) ((Pr2_8 x9 ∧ G.Adj x0 x9)) ((Pr2_8 x2 ∧ G.Adj x0 x2)) ((Pr2_8 x2 ∧ G.Adj x0 x2 ∧ x2 ∉ [x0,x8,x9])) ((Pr2_8 x21 ∧ G.Adj x0 x21 ∧ x21 ∉ [x0,x8,x9])) ((Pr2_8 x22 ∧ G.Adj x0 x22)) ((Pr2_8 x22 ∧ G.Adj x0 x22 ∧ x22 ∉ [x0,x8,x9])) ((Pr2_8 x23 ∧ G.Adj x0 x23)) ((Pr2_8 x23 ∧ G.Adj x0 x23 ∧ x23 ∉ [x0,x8,x9])) ((Pr2_8 x8 ∧ G.Adj x9 x8)) ((Pr2_8 x9 ∧ G.Adj x9 x9)) ((Pr2_8 x2 ∧ G.Adj x9 x2)) ((Pr2_8 x2 ∧ G.Adj x9 x2 ∧ x2 ∉ [x0,x8,x9])) ((Pr2_8 x21 ∧ G.Adj x9 x21 ∧ x21 ∉ [x0,x8,x9])) ((Pr2_8 x22 ∧ G.Adj x9 x22)) ((Pr2_8 x22 ∧ G.Adj x9 x22 ∧ x22 ∉ [x0,x8,x9])) ((Pr2_8 x23 ∧ G.Adj x9 x23)) ((Pr2_8 x23 ∧ G.Adj x9 x23 ∧ x23 ∉ [x0,x8,x9])) ((Pr2_8 x0 ∧ G.Adj x21 x0)) ((Pr2_8 x8 ∧ G.Adj x21 x8)) ((Pr2_8 x9 ∧ G.Adj x21 x9)) ((Pr2_8 x2 ∧ G.Adj x21 x2)) ((Pr2_8 x2 ∧ G.Adj x21 x2 ∧ x2 ∉ [x0,x8,x9])) ((Pr2_8 x21 ∧ G.Adj x21 x21)) ((Pr2_8 x21 ∧ G.Adj x21 x21 ∧ x21 ∉ [x0,x8,x9])) ((Pr2_8 x22 ∧ G.Adj x21 x22)) ((Pr2_8 x22 ∧ G.Adj x21 x22 ∧ x22 ∉ [x0,x8,x9])) ((Pr2_8 x23 ∧ G.Adj x21 x23)) ((Pr2_8 x23 ∧ G.Adj x21 x23 ∧ x23 ∉ [x0,x8,x9])) ((Pr2_8 x8 ∧ G.Adj x22 x8)) ((Pr2_8 x9 ∧ G.Adj x22 x9)) ((Pr2_8 x2 ∧ G.Adj x22 x2)) ((Pr2_8 x2 ∧ G.Adj x22 x2 ∧ x2 ∉ [x0,x8,x9])) ((Pr2_8 x21 ∧ G.Adj x22 x21 ∧ x21 ∉ [x0,x8,x9])) ((Pr2_8 x22 ∧ G.Adj x22 x22)) ((Pr2_8 x22 ∧ G.Adj x22 x22 ∧ x22 ∉ [x0,x8,x9])) ((Pr2_8 x23 ∧ G.Adj x22 x23)) ((Pr2_8 x23 ∧ G.Adj x22 x23 ∧ x23 ∉ [x0,x8,x9])) ((Pr2_8 x8 ∧ G.Adj x23 x8)) ((Pr2_8 x9 ∧ G.Adj x23 x9)) ((Pr2_8 x2 ∧ G.Adj x23 x2)) ((Pr2_8 x2 ∧ G.Adj x23 x2 ∧ x2 ∉ [x0,x8,x9])) ((Pr2_8 x21 ∧ G.Adj x23 x21 ∧ x21 ∉ [x0,x8,x9])) ((Pr2_8 x22 ∧ G.Adj x23 x22)) ((Pr2_8 x22 ∧ G.Adj x23 x22 ∧ x22 ∉ [x0,x8,x9])) ((Pr2_8 x23 ∧ G.Adj x23 x23)) ((Pr2_8 x23 ∧ G.Adj x23 x23 ∧ x23 ∉ [x0,x8,x9])) ((x0 ∉ [x1,x2,x8] ∧ x0 ≠ x0 ∧ x0 ≠ x7)) ((x6 ∉ [x1,x2,x8] ∧ x6 ≠ x0 ∧ x6 ≠ x7)) ((x7 ∉ [x1,x2,x8] ∧ x7 ≠ x0 ∧ x7 ≠ x7)) ((x8 ∉ [x1,x2,x8] ∧ x8 ≠ x0 ∧ x8 ≠ x7)) ((x9 ∉ [x1,x2,x8] ∧ x9 ≠ x0 ∧ x9 ≠ x7)) ((x2 ∉ [x1,x2,x8] ∧ x2 ≠ x0 ∧ x2 ≠ x7)) ((x21 ∉ [x1,x2,x8] ∧ x21 ≠ x0 ∧ x21 ≠ x7)) ((x22 ∉ [x1,x2,x8] ∧ x22 ≠ x0 ∧ x22 ≠ x7)) ((x23 ∉ [x1,x2,x8] ∧ x23 ≠ x0 ∧ x23 ≠ x7)) ((x0 ∉ [x1,x2,x6,x8] ∧ x0 ≠ x0 ∧ x0 ≠ x7)) ((x6 ∉ [x1,x2,x6,x8] ∧ x6 ≠ x0 ∧ x6 ≠ x7)) ((x7 ∉ [x1,x2,x6,x8] ∧ x7 ≠ x0 ∧ x7 ≠ x7)) ((x8 ∉ [x1,x2,x6,x8] ∧ x8 ≠ x0 ∧ x8 ≠ x7)) ((x9 ∉ [x1,x2,x6,x8] ∧ x9 ≠ x0 ∧ x9 ≠ x7)) ((x1 ∉ [x1,x2,x6,x8] ∧ x1 ≠ x0 ∧ x1 ≠ x7)) ((x13 ∉ [x1,x2,x6,x8] ∧ x13 ≠ x0 ∧ x13 ≠ x7)) ((x14 ∉ [x1,x2,x6,x8] ∧ x14 ≠ x0 ∧ x14 ≠ x7)) ((x15 ∉ [x1,x2,x6,x8] ∧ x15 ≠ x0 ∧ x15 ≠ x7)) ((x2 ∉ [x1,x2,x6,x8] ∧ x2 ≠ x0 ∧ x2 ≠ x7)) ((x21 ∉ [x1,x2,x6,x8] ∧ x21 ≠ x0 ∧ x21 ≠ x7)) ((x22 ∉ [x1,x2,x6,x8] ∧ x22 ≠ x0 ∧ x22 ≠ x7)) ((x23 ∉ [x1,x2,x6,x8] ∧ x23 ≠ x0 ∧ x23 ≠ x7)) ((x0 ∉ [x1,x2,x6,x8,x9] ∧ x0 ≠ x0 ∧ x0 ≠ x14)) ((x6 ∉ [x1,x2,x6,x8,x9] ∧ x6 ≠ x0 ∧ x6 ≠ x14)) ((x7 ∉ [x1,x2,x6,x8,x9] ∧ x7 ≠ x0 ∧ x7 ≠ x14)) ((x8 ∉ [x1,x2,x6,x8,x9] ∧ x8 ≠ x0 ∧ x8 ≠ x14)) ((x9 ∉ [x1,x2,x6,x8,x9] ∧ x9 ≠ x0 ∧ x9 ≠ x14)) ((x1 ∉ [x1,x2,x6,x8,x9] ∧ x1 ≠ x0 ∧ x1 ≠ x14)) ((x13 ∉ [x1,x2,x6,x8,x9] ∧ x13 ≠ x0 ∧ x13 ≠ x14)) ((x14 ∉ [x1,x2,x6,x8,x9] ∧ x14 ≠ x0 ∧ x14 ≠ x14)) ((x15 ∉ [x1,x2,x6,x8,x9] ∧ x15 ≠ x0 ∧ x15 ≠ x14)) ((x2 ∉ [x1,x2,x6,x8,x9] ∧ x2 ≠ x0 ∧ x2 ≠ x14)) ((x21 ∉ [x1,x2,x6,x8,x9] ∧ x21 ≠ x0 ∧ x21 ≠ x14)) ((x22 ∉ [x1,x2,x6,x8,x9] ∧ x22 ≠ x0 ∧ x22 ≠ x14)) ((x23 ∉ [x1,x2,x6,x8,x9] ∧ x23 ≠ x0 ∧ x23 ≠ x14)) ((x24 ∉ [x1,x2,x6,x8,x9] ∧ x24 ≠ x0 ∧ x24 ≠ x14)) ((x25 ∉ [x1,x2,x6,x8,x9] ∧ x25 ≠ x0 ∧ x25 ≠ x14)) ((x26 ∉ [x1,x2,x6,x8,x9] ∧ x26 ≠ x0 ∧ x26 ≠ x14)) ((x27 ∉ [x1,x2,x6,x8,x9] ∧ x27 ≠ x0 ∧ x27 ≠ x14)) ((x28 ∉ [x1,x2,x6,x8,x9] ∧ x28 ≠ x0 ∧ x28 ≠ x14))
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
(fun z => n0_8 z))))
(combine
(combine
(combine
(fun z => n0_9 z)
(fun z => z (r0.edge 0 (of_decide_eq_true rfl))))
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(combine
(fun z => r0.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))
(combine
(fun z => noMem ((r0.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => noMem ((r0.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => n1_6 z))
(combine
(fun z => n1_7 z)
(combine
(fun z => n1_8 z)
(fun z => n1_9 z)))))
(combine
(combine
(combine
(fun z => z (r1.edge 1 (of_decide_eq_true rfl)))
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(fun z => noMem ((r1.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))))
(combine
(combine
(fun z => n2_6 z)
(fun z => n2_7 z))
(combine
(fun z => n2_8 z)
(combine
(fun z => n2_9 z)
(fun z => z (r2.edge 1 (of_decide_eq_true rfl)))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => r2.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r2.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r2.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(fun z => noMem ((r2.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))))
(combine
(combine
(fun z => n3_6 z)
(fun z => n3_7 z))
(combine
(fun z => n3_8 z)
(combine
(fun z => n3_9 z)
(fun z => n4_6 z)))))
(combine
(combine
(combine
(fun z => n4_7 z)
(fun z => n4_8 z))
(combine
(fun z => n4_9 z)
(fun z => n5_6 z)))
(combine
(combine
(fun z => n5_7 z)
(fun z => n5_8 z))
(combine
(fun z => n5_9 z)
(combine
(fun z => n6_9 z)
(fun z => r6.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r6.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r6.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => r6.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r6.edge 3 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => noMem ((r6.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x2).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => noMem ((r6.adj x4).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x5).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r6.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r6.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r6.adj x26).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => n7_8 z)
(fun z => r8.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r8.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r8.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r8.edge 3 (of_decide_eq_true rfl))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r8.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r8.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x7).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => noMem ((r8.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => r9.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r9.ne 0 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r9.ne 0 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))
(combine
(combine
(combine
(fun z => z (r9.edge 3 (of_decide_eq_true rfl)))
(fun z => r9.ne 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))
(combine
(fun z => r9.ne 3 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r9.edge 4 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => r9.ne 4 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r9.edge 5 (of_decide_eq_true rfl))))
(combine
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r9.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r9.adj x6).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))))
(combine
(combine
(combine
(combine
(fun z => noMem ((r9.adj x8).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r9.adj x14).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(combine
(fun z => noMem ((r9.adj x15).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r9.adj x22).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(combine
(fun z => noMem ((r9.adj x23).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))))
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
(combine
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))))))
(combine
(combine
(combine
(combine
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
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.1.ne z.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1))))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))))
(combine
(combine
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))))))
(combine
(combine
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1))))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))
(combine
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
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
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
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))))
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
(fun z => z rfl)
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))
(combine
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
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))))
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
(fun z => z rfl)
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))))
(combine
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))))))
(combine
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
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z rfl)))
(combine
(combine
(fun z => z.2.2 (swapEdge (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))))
(combine
(combine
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
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.2.2 ((swapEdge (z.1).symm z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))))))
(combine
(combine
(combine
(fun z => noMem (o6 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o6 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o6 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o6 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))))
(combine
(combine
(fun z => noMem (o6 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o6 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ))))))
(combine
(fun z => noMem (o8 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => noMem (o8 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o8 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ)))))))
(combine
(combine
(combine
(combine
(fun z => noMem (o9 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o9 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o9 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o9 2 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))
(combine
(combine
(fun z => noMem (o9 2 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o9 2 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o9 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(combine
(fun z => noMem (o9 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => noMem (o9 3 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)))))
(combine
(combine
(combine
(fun z => noMem (o9 3 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(fun z => noMem (o9 3 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ))))
(combine
(fun z => noMem (o9 3 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ))))
(fun z => noMem (o9 3 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))))
(combine
(combine
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => gr1_1.blockOne x0 z.1 x6 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => gr1_1.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => gr1_1.blockOne x6 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr1_1.blockOne x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x7 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr1_1.blockOne x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr1_6.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => gr1_6.block x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr1_6.outside x6 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr1_6.block x7 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_6.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => gr1_6.block x13 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr1_6.block x14 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))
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
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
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
(fun z => gr1_6.block x15 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_6.block x15 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => deny gr2_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => gr2_2.blockOne x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.1)
(fun z => gr2_2.blockOne x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))))
(combine
(combine
(fun z => gr2_2.blockOne x8 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => gr2_2.blockOne x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(fun z => gr2_2.blockOne x9 z.1 x8 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => deny gr2_8.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => gr2_8.block x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => gr2_8.block x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr2_8.block x0 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr2_8.outside x8 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => gr2_8.block x9 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr2_8.outside x2 z.1 (List.mem_cons.mpr (.inl z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))))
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
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))))
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr2_8.block x21 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr2_8.block x21 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr2_8.block x21 z.1 x22 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr2_8.block x22 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr2_8.block x23 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => deny ((r1.add (r2.add r8.span)).exit c (by simp) (by change 3 + 2 < n; omega) x0 x7) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ))))))))))))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.1 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.1.2.2 (z.2).symm)))))
(combine
(combine
(combine
(fun z => deny ((r1.add (r2.add (r6.add r8.span))).exit c (by simp) (by change 4 + 2 < n; omega) x0 x7) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))
(fun z => z.1.2.1 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.2.2 z.2)))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(combine
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.2 (z.2).symm)))))
(combine
(combine
(combine
(fun z => deny ((r1.add (r2.add (r6.add (r8.add r9.span)))).exit c (by simp) (by change 5 + 2 < n; omega) x0 x14) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))))))))
(fun z => z.1.2.1 z.2))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2)))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 z.2))))))
(combine
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (z.2).symm))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.2 (z.2).symm)))))))))))
end NineQuarters
