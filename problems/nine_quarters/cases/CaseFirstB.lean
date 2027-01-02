import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatFirstB (include_str "CaseFirstB.cnf") (include_str "CaseFirstB.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludeFirstB (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (a1_3 : G.Adj x1 x3)
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (n1_8 : x1 ≠ x8)
    (n1_9 : x1 ≠ x9)
    (d2 : G.degree x2 = 4)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (a2_5 : G.Adj x2 x5)
    (n2_6 : x2 ≠ x6)
    (a2_6 : G.Adj x2 x6)
    (n2_7 : x2 ≠ x7)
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
    (d6 : G.degree x6 = 6)
    (n6_7 : x6 ≠ x7)
    (a6_7 : G.Adj x6 x7)
    (n6_8 : x6 ≠ x8)
    (n6_9 : x6 ≠ x9)
    (d7 : G.degree x7 = 3)
    (n7_8 : x7 ≠ x8)
    (a7_8 : G.Adj x7 x8)
    (n7_9 : x7 ≠ x9)
    (a7_9 : G.Adj x7 x9)
    (d8 : G.degree x8 = 4)
    (n8_9 : x8 ≠ x9)
    (d9 : G.degree x9 = 5)
    (off0 : ¬ G.Adj x1 x4)
    (off1 : ¬ G.Adj x1 x5)
    (off2 : ¬ G.Adj x2 x3)
    (off3 : ¬ G.Adj x2 x4)
    (off4 : ¬ G.Adj x3 x4)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt2 : ∀ t, G.Adj x2 t → G.degree t ≠ 3)
    (nt3 : ∀ t, G.Adj x3 t → G.degree t ≠ 3)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    : False := by
  have a6_8 := degree_three_triangle (by omega) h.one d7 a6_7.symm a7_8 n6_8
  have a6_9 := degree_three_triangle (by omega) h.one d7 a6_7.symm a7_9 n6_9
  have a8_9 := degree_three_triangle (by omega) h.one d7 a7_8 a7_9 n8_9
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4,x5] [x6] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_5,n1_2.symm,n2_3,n2_4,n2_5,n1_3.symm,n2_3.symm,n3_4,n3_5,n1_4.symm,n2_4.symm,n3_4.symm,n4_5,n1_5.symm,n2_5.symm,n3_5.symm,n4_5.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4,a0_5])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0,x2,x3] [x4,x5,x6] 1 d1 (by simp [n0_2,n0_3,n0_2.symm,n2_3,n0_3.symm,n2_3.symm]) (by simp [n4_5,n4_6,n5_6]) (by simp [a0_1.symm,a1_2,a1_3])
  obtain ⟨x10,l1t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x1 [x0,x2,x3,x10] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0,x1,x5,x6] [x3,x4] 0 d2 (by simp [n0_1,n0_5,n0_6,n0_1.symm,n1_5,n1_6,n0_5.symm,n1_5.symm,n5_6,n0_6.symm,n1_6.symm,n5_6.symm]) (by simp [n3_4]) (by simp [a0_2.symm,a1_2.symm,a2_5,a2_6])
  obtain rfl := len0 len0x
  change Row G x2 [x0,x1,x5,x6] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x1,x5] [x2,x4,x6] 1 d3 (by simp [n0_1,n0_5,n0_1.symm,n1_5,n0_5.symm,n1_5.symm]) (by simp [n2_4,n2_6,n4_6]) (by simp [a0_3.symm,a1_3.symm,a3_5])
  obtain ⟨x11,l3t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x3 [x0,x1,x5,x11] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3,x5,x6] 3 d4 (by simp []) (by simp [n1_2,n1_3,n1_5,n1_6,n2_3,n2_5,n2_6,n3_5,n3_6,n5_6]) (by simp [a0_4.symm])
  obtain ⟨x12,l4t0,rfl,len1x⟩ := lenS (k := 2) len0x
  obtain ⟨x13,l4t1,rfl,len2x⟩ := lenS (k := 1) len1x
  obtain ⟨x14,l4t2,rfl,len3x⟩ := lenS (k := 0) len2x
  obtain rfl := len0 len3x
  change Row G x4 [x0,x12,x13,x14] at r4
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x2,x7,x8,x9] [x0,x1,x3,x4,x5] 2 d6 (by simp [n2_7,n2_8,n2_9,n2_7.symm,n7_8,n7_9,n2_8.symm,n7_8.symm,n8_9,n2_9.symm,n7_9.symm,n8_9.symm]) (by simp [n0_1,n0_3,n0_4,n0_5,n1_3,n1_4,n1_5,n3_4,n3_5,n4_5]) (by simp [a2_6.symm,a6_7,a6_8,a6_9])
  obtain ⟨x15,l6t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x16,l6t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x6 [x2,x7,x8,x9,x15,x16] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x6,x8,x9] [x0,x1,x2,x3,x4,x5] 0 d7 (by simp [n6_8,n6_9,n6_8.symm,n8_9,n6_9.symm,n8_9.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a6_7.symm,a7_8,a7_9])
  obtain rfl := len0 len0x
  change Row G x7 [x6,x8,x9] at r7
  obtain ⟨l8,len0x,r8,o8⟩ := sortedRow x8 [x7,x6,x9] [x0,x1,x2,x3,x4,x5] 1 d8 (by simp [n6_7.symm,n7_9,n6_7,n6_9,n7_9.symm,n6_9.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a7_8.symm,a6_8.symm,a8_9])
  obtain ⟨x17,l8t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x8 [x7,x6,x9,x17] at r8
  obtain ⟨l9,len0x,r9,o9⟩ := sortedRow x9 [x7,x6,x8] [x0,x1,x2,x3,x4,x5] 2 d9 (by simp [n6_7.symm,n7_8,n6_7,n6_8,n7_8.symm,n6_8.symm]) (by simp [n0_1,n0_2,n0_3,n0_4,n0_5,n1_2,n1_3,n1_4,n1_5,n2_3,n2_4,n2_5,n3_4,n3_5,n4_5]) (by simp [a7_9.symm,a6_9.symm,a8_9.symm])
  obtain ⟨x18,l9t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x19,l9t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x9 [x7,x6,x8,x18,x19] at r9
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr1_2,gr1_2⟩ := r1.ringPair r2 hn c h (by omega)
  obtain ⟨Pr1_3,gr1_3⟩ := r1.ringPair r3 hn c h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr2_6,gr2_6⟩ := r2.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_8,gr6_8⟩ := r6.ringPair r8 hn c h (by omega)
  obtain ⟨Pr6_9,gr6_9⟩ := r6.ringPair r9 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  obtain ⟨Pr7_8,gr7_8⟩ := r7.ringPair r8 hn c h (by omega)
  obtain ⟨Pr7_9,gr7_9⟩ := r7.ringPair r9 hn c h (by omega)
  obtain ⟨Pr8_8,gr8_8⟩ := r8.ring hn h (by omega)
  obtain ⟨Pr8_9,gr8_9⟩ := r8.ringPair r9 hn c h (by omega)
  obtain ⟨Pr9_9,gr9_9⟩ := r9.ring hn h (by omega)
  have bad := unsatFirstB (x0 = x1) (x0 = x2) (x0 = x3) (x0 = x4) (x0 = x5) (x0 = x6) (x0 = x7) (x0 = x8) (x0 = x9) (x1 = x2) (x1 = x3) (x2 = x3) (x2 = x5) (x3 = x5) (G.Adj x0 x5) (G.Adj x0 x0) (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (x1 = x7) (x0 = x10) (G.Adj x1 x10) (G.Adj x1 x6) (x6 = x10) (G.Adj x1 x8) (x8 = x10) (G.Adj x1 x9) (x9 = x10) (x2 = x7) (G.Adj x2 x5) (G.Adj x2 x2) (G.Adj x2 x3) (G.Adj x2 x8) (x6 = x8) (G.Adj x2 x9) (x6 = x9) (x3 = x7) (G.Adj x3 x5) (G.Adj x3 x8) (x8 = x11) (G.Adj x3 x9) (x9 = x11) (G.Adj x3 x10) (x10 = x11) (G.Adj x6 x15) (x1 = x15) (x1 = x16) (G.Adj x3 x6) (x3 = x15) (x3 = x16) (G.Adj x2 x7) (x0 = x17) (x2 = x17) (x0 = x18) (x0 = x19) (x2 = x18) (x2 = x19) (x3 = x18) (x3 = x19) (G.Adj x1 x4) (G.Adj x1 x5) (x1 = x1) (G.Adj x1 x1) (G.Adj x2 x16) (x3 = x3) (G.Adj x3 x3) (x5 = x5) (G.Adj x5 x5) (x6 = x6) (G.Adj x6 x6) (x0 = x15) (x7 = x7) (x8 = x8) (G.Adj x8 x8) (G.Adj x8 x15) (G.Adj x8 x16) (x9 = x9) (G.Adj x9 x9) (G.Adj x9 x15) (G.Adj x9 x16) (x10 = x10) (G.Adj x10 x10) (x15 = x15) (G.Adj x15 x15) (x16 = x16) (G.Adj x16 x16) (Pr1_1 x0) (Pr1_1 x2) (Pr1_1 x3) (Pr1_1 x10) ((Pr1_1 x0 ∧ G.Adj x0 x0)) ((Pr1_1 x3 ∧ G.Adj x0 x3)) ((Pr1_1 x10 ∧ G.Adj x0 x10)) ((Pr1_1 x2 ∧ G.Adj x2 x2)) ((Pr1_1 x3 ∧ G.Adj x2 x3)) ((Pr1_1 x10 ∧ G.Adj x2 x10)) ((Pr1_1 x2 ∧ G.Adj x3 x2)) ((Pr1_1 x3 ∧ G.Adj x3 x3)) ((Pr1_1 x10 ∧ G.Adj x3 x10)) ((Pr1_1 x0 ∧ G.Adj x10 x0)) ((Pr1_1 x3 ∧ G.Adj x10 x3)) ((Pr1_1 x10 ∧ G.Adj x10 x10)) (Pr2_2 x0) (Pr2_2 x1) (Pr2_2 x5) (Pr2_2 x6) ((Pr2_2 x0 ∧ G.Adj x0 x0)) ((Pr2_2 x1 ∧ G.Adj x0 x1)) ((Pr2_2 x6 ∧ G.Adj x0 x6)) ((Pr2_2 x1 ∧ G.Adj x1 x1)) ((Pr2_2 x5 ∧ G.Adj x1 x5)) ((Pr2_2 x6 ∧ G.Adj x1 x6)) ((Pr2_2 x1 ∧ G.Adj x5 x1)) ((Pr2_2 x5 ∧ G.Adj x5 x5)) ((Pr2_2 x6 ∧ G.Adj x5 x6)) ((Pr2_2 x0 ∧ G.Adj x6 x0)) ((Pr2_2 x1 ∧ G.Adj x6 x1)) ((Pr2_2 x6 ∧ G.Adj x6 x6)) (Pr6_7 x2) (Pr6_7 x7) (Pr6_7 x8) (Pr6_7 x9) (Pr6_7 x15) (Pr6_7 x16) (Pr6_7 x6) ((Pr6_7 x2 ∧ G.Adj x2 x2)) ((Pr6_7 x7 ∧ G.Adj x2 x7)) ((Pr6_7 x8 ∧ G.Adj x2 x8)) ((Pr6_7 x8 ∧ G.Adj x2 x8 ∧ x8 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x9 ∧ G.Adj x2 x9)) ((Pr6_7 x9 ∧ G.Adj x2 x9 ∧ x9 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x16 ∧ G.Adj x2 x16)) ((Pr6_7 x6 ∧ G.Adj x2 x6)) ((Pr6_7 x6 ∧ G.Adj x2 x6 ∧ x6 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x2 ∧ G.Adj x8 x2)) ((Pr6_7 x7 ∧ G.Adj x8 x7)) ((Pr6_7 x8 ∧ G.Adj x8 x8)) ((Pr6_7 x8 ∧ G.Adj x8 x8 ∧ x8 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x15 ∧ G.Adj x8 x15)) ((Pr6_7 x16 ∧ G.Adj x8 x16)) ((Pr6_7 x6 ∧ G.Adj x8 x6)) ((Pr6_7 x6 ∧ G.Adj x8 x6 ∧ x6 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x2 ∧ G.Adj x9 x2)) ((Pr6_7 x7 ∧ G.Adj x9 x7)) ((Pr6_7 x9 ∧ G.Adj x9 x9)) ((Pr6_7 x9 ∧ G.Adj x9 x9 ∧ x9 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x15 ∧ G.Adj x9 x15)) ((Pr6_7 x16 ∧ G.Adj x9 x16)) ((Pr6_7 x6 ∧ G.Adj x9 x6)) ((Pr6_7 x6 ∧ G.Adj x9 x6 ∧ x6 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x2 ∧ G.Adj x15 x2)) ((Pr6_7 x7 ∧ G.Adj x15 x7)) ((Pr6_7 x8 ∧ G.Adj x15 x8)) ((Pr6_7 x8 ∧ G.Adj x15 x8 ∧ x8 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x9 ∧ G.Adj x15 x9)) ((Pr6_7 x9 ∧ G.Adj x15 x9 ∧ x9 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x15 ∧ G.Adj x15 x15)) ((Pr6_7 x6 ∧ G.Adj x15 x6)) ((Pr6_7 x6 ∧ G.Adj x15 x6 ∧ x6 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x2 ∧ G.Adj x16 x2)) ((Pr6_7 x7 ∧ G.Adj x16 x7)) ((Pr6_7 x8 ∧ G.Adj x16 x8)) ((Pr6_7 x8 ∧ G.Adj x16 x8 ∧ x8 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x9 ∧ G.Adj x16 x9)) ((Pr6_7 x9 ∧ G.Adj x16 x9 ∧ x9 ∉ [x2,x7,x8,x9,x15,x16])) ((Pr6_7 x16 ∧ G.Adj x16 x16)) ((Pr6_7 x6 ∧ G.Adj x16 x6)) ((Pr6_7 x6 ∧ G.Adj x16 x6 ∧ x6 ∉ [x2,x7,x8,x9,x15,x16]))
  refine (?_ : ¬ _) bad
  exact (combine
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
(fun z => n0_9 z)))
(combine
(fun z => r0.ne 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 0 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r0.ne 1 2 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))))
(combine
(combine
(combine
(fun z => r0.ne 1 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r0.ne 2 4 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => z (r0.edge 4 (of_decide_eq_true rfl)))))
(combine
(fun z => noMem ((r0.adj x0).mp z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => n1_6 z)))
(combine
(fun z => n1_7 z)
(combine
(fun z => n1_8 z)
(fun z => n1_9 z))))))
(combine
(combine
(combine
(combine
(fun z => r1.ne 0 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => r1.ne 1 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(fun z => r1.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)))
(combine
(fun z => z (r1.edge 3 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r1.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r1.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ))))))))
(combine
(combine
(fun z => noMem ((r1.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => n2_6 z)
(fun z => n2_7 z)))
(combine
(fun z => n2_8 z)
(combine
(fun z => n2_9 z)
(fun z => z (r2.edge 2 (of_decide_eq_true rfl)))))))
(combine
(combine
(combine
(fun z => r2.ne 2 3 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)
(combine
(fun z => noMem ((r2.adj x2).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r2.adj x3).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))
(combine
(fun z => noMem ((r2.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(combine
(fun z => noMem ((r2.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2)) allZ)))))
(fun z => n3_6 z))))
(combine
(combine
(fun z => n3_7 z)
(combine
(fun z => n3_8 z)
(fun z => n3_9 z)))
(combine
(fun z => z (r3.edge 2 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r3.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r3.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r3.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC (z.2.2.2.2) allZ)))))
(combine
(fun z => n4_6 z)
(fun z => n4_8 z)))
(combine
(fun z => n4_9 z)
(combine
(fun z => n6_8 z)
(fun z => n6_9 z))))
(combine
(combine
(fun z => z (r6.edge 4 (of_decide_eq_true rfl)))
(combine
(fun z => noMem ((r6.adj x1).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))
(fun z => noMem ((r6.adj x3).mp (z.1).symm) (allC ((Ne.symm z.2.1)) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) allZ)))))))))
(combine
(fun z => noMem ((r7.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ))))
(combine
(fun z => noMem ((r8.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))
(fun z => noMem ((r8.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2) allZ)))))))))
(combine
(combine
(combine
(fun z => noMem ((r9.adj x0).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(combine
(fun z => noMem ((r9.adj x2).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))
(fun z => noMem ((r9.adj x3).mp (z.1).symm) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2) allZ))))))))
(combine
(fun z => off0 z)
(combine
(fun z => off1 z)
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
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
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 z.2.1)))))
(combine
(combine
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (swapEdge z.1 z.2.1))
(fun z => z.2.2 (swapEdge z.1 (z.2.1).symm))))))
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))))
(combine
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(combine
(fun z => z rfl)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm)))
(combine
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm))
(fun z => z.2.2 ((swapEdge z.1 (z.2.1).symm).symm)))))))))
(combine
(combine
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.2.2 (Eq.trans z.1 (z.2.1).symm))))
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
(fun z => noMem (o6 0 1 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z.1).symm) (allC ((Ne.symm z.2)) allZ))))))
(combine
(combine
(combine
(fun z => noMem (o9 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(combine
(fun z => deny gr1_1.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x0 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => gr1_1.blockOne x2 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr1_1.blockOne x3 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => gr1_1.blockOne x10 z.1 x2 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(fun z => deny gr2_2.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => gr2_2.blockOne x0 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr2_2.blockOne x1 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => gr2_2.blockOne x5 z.1 x0 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 (z.1.2).symm)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => gr2_2.blockOne x6 z.1 x5 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))
(combine
(fun z => deny gr6_7.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2) (allC (z.2.2.1) (allC (z.2.2.2.1) allZ))))))))))
(fun z => z.2 z.1.2)))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.2 z.1.2))))
(combine
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => gr6_7.block x2 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))))
(combine
(fun z => gr6_7.outside x7 z.1 (List.mem_cons.mpr (.inr (List.mem_singleton.mpr z.2))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))))
(combine
(combine
(fun z => gr6_7.block x8 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.1)))
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(fun z => z.2 z.1.2))))))
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)))
(combine
(fun z => gr6_7.block x9 z.1 x8 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.2.2) allZ))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.1)))))
(combine
(combine
(combine
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩)
(combine
(fun z => gr6_7.block x15 z.1 x16 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))
(fun z => z.2 (z.1.2).symm)))
(combine
(fun z => z.2 z.1.1)
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2))))))))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.1.2.2 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 ⟨z.1.1, z.1.2.1⟩))
(combine
(fun z => gr6_7.block x16 z.1 x15 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2.1) (allC (fun _ => z.2.2.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2.2.2.1) allZ)))))) (allC (fun _ => z.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.1) (allC (fun _ => z.2.2.2.2.2.2.2.2) allZ))))
(fun z => gr6_7.outside x6 z.1 (List.mem_cons.mpr (.inl z.2)))))))))))
end NineQuarters
