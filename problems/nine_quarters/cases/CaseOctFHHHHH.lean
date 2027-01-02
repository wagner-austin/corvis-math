import problems.nine_quarters.RingEight
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatOctFHHHHH (include_str "CaseOctFHHHHH.cnf") (include_str "CaseOctFHHHHH.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeOctFHHHHH (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 : Fin n)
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
    (a0_6 : G.Adj x0 x6)
    (n0_7 : x0 ≠ x7)
    (n0_8 : x0 ≠ x8)
    (d1 : G.degree x1 = 3)
    (n1_2 : x1 ≠ x2)
    (n1_3 : x1 ≠ x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (a1_7 : G.Adj x1 x7)
    (n1_8 : x1 ≠ x8)
    (a1_8 : G.Adj x1 x8)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (n2_8 : x2 ≠ x8)
    (d3 : G.degree x3 = 4)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (n3_8 : x3 ≠ x8)
    (d4 : G.degree x4 = 4)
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
    (d8 : G.degree x8 = 7)
    (off0 : ¬ G.Adj x2 x8)
    (off1 : ¬ G.Adj x3 x8)
    (off2 : ¬ G.Adj x4 x8)
    (off3 : ¬ G.Adj x5 x8)
    (off4 : ¬ G.Adj x6 x8)
    (nt2 : ∀ t, G.Adj x2 t → G.degree t ≠ 3)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    (nt5 : ∀ t, G.Adj x5 t → G.degree t ≠ 3)
    (nt6 : ∀ t, G.Adj x6 t → G.degree t ≠ 3)
    (two2 : ∀ y z, y ≠ z → y ≠ x0 → z ≠ x0 → G.Adj x2 y → G.Adj x2 z → G.Adj x0 y ∨ G.Adj x0 z)
    (two3 : ∀ y z, y ≠ z → y ≠ x0 → z ≠ x0 → G.Adj x3 y → G.Adj x3 z → G.Adj x0 y ∨ G.Adj x0 z)
    (two4 : ∀ y z, y ≠ z → y ≠ x0 → z ≠ x0 → G.Adj x4 y → G.Adj x4 z → G.Adj x0 y ∨ G.Adj x0 z)
    (two5 : ∀ y z, y ≠ z → y ≠ x0 → z ≠ x0 → G.Adj x5 y → G.Adj x5 z → G.Adj x0 y ∨ G.Adj x0 z)
    (two6 : ∀ y z, y ≠ z → y ≠ x0 → z ≠ x0 → G.Adj x6 y → G.Adj x6 z → G.Adj x0 y ∨ G.Adj x0 z)
    (cap : ∀ y, x0 ≠ y → G.Adj x2 y → G.Adj x3 y → G.Adj x4 y → G.Adj x5 y → G.Adj x6 y → False)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5,x6] [] 2 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_6,n1_2.symm,n2_3,n2_4,n2_5,n2_6,n1_3.symm,n2_3.symm,n3_4,n3_5,n3_6,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n4_6,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm,n5_6,n1_6.symm,n2_6.symm,n3_6.symm,n4_6.symm,n5_6.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5,a0_6])
  obtain ⟨x9,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x10,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5,x6,x9,x10] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x7,x8] [x2,x3,x4,x5,x6] 0 d1 (by simp [n0_7,n0_8,n0_7.symm,n7_8,n0_8.symm,n7_8.symm]) (by simp [n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_1.symm,a1_7,a1_8])
  obtain rfl := len0 len0x
  change Row G x1 [x0,x7,x8] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4,x5,x6] 3 d2 (by simp []) (by simp [n1_3,n1_4,n1_5,n1_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a0_2.symm])
  obtain ⟨x11,l2t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x12,l2t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x13,l2t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x2 [x0,x11,x12,x13] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0] [x1,x2,x4,x5,x6] 3 d3 (by simp []) (by simp [n1_2,n1_4,n1_5,n1_6,n2_4,n2_5,n2_6,n4_5,n4_6,n5_6]) (by simp [a0_3.symm])
  obtain ⟨x14,l3t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x15,l3t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x16,l3t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x3 [x0,x14,x15,x16] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x17,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x18,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x19,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x17,x18,x19] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x0] [x1,x2,x3,x4,x6] 3 d5 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_6,n2_3,n2_4,n2_6,n3_4,n3_6,n4_6]) (by simp [a0_5.symm])
  obtain ⟨x20,l5t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x21,l5t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x22,l5t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x5 [x0,x20,x21,x22] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x0] [x1,x2,x3,x4,x5] 3 d6 (by simp []) (by simp [n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a0_6.symm])
  obtain ⟨x23,l6t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x24,l6t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x25,l6t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x6 [x0,x23,x24,x25] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x1] [x0,x2,x3,x4,x5,x6] 3 d7 (by simp []) (by simp [n0_2,n0_3,n0_4,n0_5,n0_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a1_7.symm])
  obtain ⟨x26,l7t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x27,l7t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x28,l7t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x7 [x1,x26,x27,x28] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x1] [x0,x2,x3,x4,x5,x6] 6 d8 (by simp []) (by simp [n0_2,n0_3,n0_4,n0_5,n0_6,n2_3,n2_4,n2_5,n2_6,n3_4,n3_5,n3_6,n4_5,n4_6,n5_6]) (by simp [a1_8.symm])
  obtain ⟨x29,l8t0,rfl,len1x⟩ := lenS (k := 5) len0x
  obtain ⟨x30,l8t1,rfl,len2x⟩ := lenS (k := 4) len1x
  obtain ⟨x31,l8t2,rfl,len3x⟩ := lenS (k := 3) len2x
  obtain ⟨x32,l8t3,rfl,len4x⟩ := lenS (k := 2) len3x
  obtain ⟨x33,l8t4,rfl,len5x⟩ := lenS (k := 1) len4x
  obtain ⟨x34,l8t5,rfl,len6x⟩ := lenS (k := 0) len5x
  obtain rfl := len0 len6x
  change Row G x8 [x1,x29,x30,x31,x32,x33,x34] at r8
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ringEight hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr0_5,gr0_5⟩ := r0.ringPair r5 hn c h (by omega)
  obtain ⟨Pr0_6,gr0_6⟩ := r0.ringPair r6 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ringEight hn h (by omega)
  obtain ⟨Pr1_7,gr1_7⟩ := r1.ringPair r7 hn c h (by omega)
  obtain ⟨Pr1_8,gr1_8⟩ := r1.ringPair r8 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ringEight hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ringEight hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ringEight hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ringEight hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ringEight hn h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ringEight hn h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ringEight hn h (by omega)
  have bad := unsatOctFHHHHH (x0 = x1) (x0 = x8) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (x6 = x7) (x7 = x9) (x7 = x10) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (x6 = x8) (x8 = x9) (x8 = x10) (G.Adj x0 x27) (x1 = x27) (x2 = x27) (x3 = x27) (x4 = x27) (x5 = x27) (x6 = x27) (x9 = x27) (x10 = x27) (G.Adj x0 x28) (x1 = x28) (x2 = x28) (x3 = x28) (x4 = x28) (x5 = x28) (x6 = x28) (x9 = x28) (x10 = x28) (x7 = x8) (G.Adj x7 x27) (x27 = x28) (G.Adj x7 x28) (x0 = x26) (x0 = x27) (x0 = x28) (G.Adj x7 x8) (x8 = x26) (x8 = x27) (x8 = x28) (G.Adj x2 x8) (G.Adj x3 x8) (G.Adj x4 x8) (G.Adj x5 x8) (G.Adj x6 x8) (x0 = x0) (G.Adj x0 x0) (G.Adj x0 x26) (x1 = x1) (x7 = x7) (G.Adj x7 x7) (x7 = x27) (x7 = x28) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x27) (G.Adj x8 x28) (x26 = x26) (G.Adj x26 x26) (x27 = x27) (G.Adj x27 x27) (x28 = x28) (G.Adj x26 x28) (G.Adj x28 x28) (Pr1_1 x0) (Pr1_1 x7) (Pr1_1 x8) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x7 ∧ G.Adj x0 x7)) ((Pr1_1 x8 ∧ G.Adj x0 x8)) ((Pr1_1 x0 ∧ G.Adj x7 x0)) ((Pr1_1 x7 ∧ G.Adj x7 x7)) ((Pr1_1 x8 ∧ G.Adj x7 x8)) ((Pr1_1 x0 ∧ G.Adj x8 x0)) ((Pr1_1 x7 ∧ G.Adj x8 x7)) ((Pr1_1 x8 ∧ G.Adj x8 x8)) (Pr1_7 x0) (Pr1_7 x7) (Pr1_7 x8) (Pr1_7 x1) (Pr1_7 x26) (Pr1_7 x27) (Pr1_7 x28) ((Pr1_7 x0 ∧ G.Adj x0 x0)) ((Pr1_7 x7 ∧ G.Adj x0 x7)) ((Pr1_7 x1 ∧ G.Adj x0 x1)) ((Pr1_7 x1 ∧ G.Adj x0 x1 ∧ x1 ∉ [x0,x7,x8])) ((Pr1_7 x26 ∧ G.Adj x0 x26 ∧ x26 ∉ [x0,x7,x8])) ((Pr1_7 x27 ∧ G.Adj x0 x27)) ((Pr1_7 x27 ∧ G.Adj x0 x27 ∧ x27 ∉ [x0,x7,x8])) ((Pr1_7 x28 ∧ G.Adj x0 x28)) ((Pr1_7 x28 ∧ G.Adj x0 x28 ∧ x28 ∉ [x0,x7,x8])) ((Pr1_7 x0 ∧ G.Adj x8 x0)) ((Pr1_7 x7 ∧ G.Adj x8 x7)) ((Pr1_7 x8 ∧ G.Adj x8 x8)) ((Pr1_7 x1 ∧ G.Adj x8 x1)) ((Pr1_7 x1 ∧ G.Adj x8 x1 ∧ x1 ∉ [x0,x7,x8])) ((Pr1_7 x26 ∧ G.Adj x8 x26 ∧ x26 ∉ [x0,x7,x8])) ((Pr1_7 x27 ∧ G.Adj x8 x27)) ((Pr1_7 x27 ∧ G.Adj x8 x27 ∧ x27 ∉ [x0,x7,x8])) ((Pr1_7 x28 ∧ G.Adj x8 x28 ∧ x28 ∉ [x0,x7,x8])) ((Pr1_7 x0 ∧ G.Adj x26 x0)) ((Pr1_7 x7 ∧ G.Adj x26 x7)) ((Pr1_7 x1 ∧ G.Adj x26 x1)) ((Pr1_7 x1 ∧ G.Adj x26 x1 ∧ x1 ∉ [x0,x7,x8])) ((Pr1_7 x26 ∧ G.Adj x26 x26)) ((Pr1_7 x26 ∧ G.Adj x26 x26 ∧ x26 ∉ [x0,x7,x8])) ((Pr1_7 x27 ∧ G.Adj x26 x27)) ((Pr1_7 x27 ∧ G.Adj x26 x27 ∧ x27 ∉ [x0,x7,x8])) ((Pr1_7 x28 ∧ G.Adj x26 x28)) ((Pr1_7 x28 ∧ G.Adj x26 x28 ∧ x28 ∉ [x0,x7,x8])) ((Pr1_7 x0 ∧ G.Adj x27 x0)) ((Pr1_7 x7 ∧ G.Adj x27 x7)) ((Pr1_7 x8 ∧ G.Adj x27 x8)) ((Pr1_7 x1 ∧ G.Adj x27 x1)) ((Pr1_7 x1 ∧ G.Adj x27 x1 ∧ x1 ∉ [x0,x7,x8])) ((Pr1_7 x26 ∧ G.Adj x27 x26 ∧ x26 ∉ [x0,x7,x8])) ((Pr1_7 x27 ∧ G.Adj x27 x27)) ((Pr1_7 x27 ∧ G.Adj x27 x27 ∧ x27 ∉ [x0,x7,x8])) ((Pr1_7 x28 ∧ G.Adj x27 x28)) ((Pr1_7 x28 ∧ G.Adj x27 x28 ∧ x28 ∉ [x0,x7,x8])) ((Pr1_7 x0 ∧ G.Adj x28 x0)) ((Pr1_7 x7 ∧ G.Adj x28 x7)) ((Pr1_7 x8 ∧ G.Adj x28 x8)) ((Pr1_7 x1 ∧ G.Adj x28 x1)) ((Pr1_7 x1 ∧ G.Adj x28 x1 ∧ x1 ∉ [x0,x7,x8])) ((Pr1_7 x26 ∧ G.Adj x28 x26 ∧ x26 ∉ [x0,x7,x8])) ((Pr1_7 x27 ∧ G.Adj x28 x27)) ((Pr1_7 x27 ∧ G.Adj x28 x27 ∧ x27 ∉ [x0,x7,x8])) ((Pr1_7 x28 ∧ G.Adj x28 x28)) ((Pr1_7 x28 ∧ G.Adj x28 x28 ∧ x28 ∉ [x0,x7,x8]))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => n0_1 z)
(fun z => n0_8 z))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2) allZ)))))))))
(fun z => noMem ((r0.adj x27).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ))))))))))))
(combine
(combine
(fun z => noMem ((r0.adj x28).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2.2.2.2)) allZ)))))))))
(fun z => n1_7 z))
(combine
(fun z => n1_8 z)
(combine
(fun z => r1.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => n2_7 z)))))
(combine
(combine
(combine
(fun z => n2_8 z)
(fun z => n3_7 z))
(combine
(fun z => n3_8 z)
(combine
(fun z => n4_7 z)
(fun z => n4_8 z))))
(combine
(combine
(fun z => n5_7 z)
(fun z => n5_8 z))
(combine
(fun z => n6_7 z)
(combine
(fun z => n6_8 z)
(fun z => r7.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z))))))
(combine
(combine
(combine
(combine
(fun z => r7.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r7.edge 2 (of_decide_eq_true rfl))))
(combine
(fun z => r7.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => z (r7.edge 3 (of_decide_eq_true rfl)))
(fun z => noMem ((r7.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r7.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => off0 z))
(combine
(fun z => off1 z)
(combine
(fun z => off2 z)
(fun z => off3 z)))))
(combine
(combine
(combine
(fun z => off4 z)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z rfl)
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
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
(fun z => z.2.2 (Eq.trans z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (Eq.trans z.1 z.2.1))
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
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))))
(combine
(combine
(fun z => z.2.2 (Eq.trans (z.1).symm z.2.1))
(fun z => z.1.ne z.2))
(combine
(fun z => z rfl)
(combine
(fun z => z.2.2 ((swapEdge (z.1).symm (z.2.1).symm).symm))
(fun z => z.1.ne z.2)))))
(combine
(combine
(combine
(fun z => noMem (o7 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o7 1 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o7 1 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))
(combine
(fun z => noMem (o7 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2)) allZ)))
(fun z => noMem (o7 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2)) allZ)))))))
(combine
(combine
(fun z => noMem (o7 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem (o7 1 5 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => gr1_1.blockOne x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2))
(combine
(fun z => gr1_1.blockOne x7 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr1_1.blockOne x7 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => gr1_1.blockOne x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => gr1_1.blockOne x8 z.1 x7 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny gr1_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))))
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
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr1_7.block x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_7.outside x7 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => gr1_7.block x8 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_7.block x8 z.1 x28 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) allZ))) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => gr1_7.outside x1 z.1 (List.mem_cons.mpr (.inl z.2)))
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => gr1_7.block x26 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))))
(combine
(combine
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => gr1_7.block x27 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr1_7.block x27 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inl (z.2).symm)))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr1_7.block x28 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))
(fun z => gr1_7.block x28 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) allZ))) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2) allZ)))))))))))))
end NineQuarters
