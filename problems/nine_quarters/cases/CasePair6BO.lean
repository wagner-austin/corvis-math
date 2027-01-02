import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsatPair6BO (include_str "CasePair6BO.cnf") (include_str "CasePair6BO.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem excludePair6BO (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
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
    (n1_4 : x1 ≠ x4)
    (n1_5 : x1 ≠ x5)
    (n1_6 : x1 ≠ x6)
    (n1_7 : x1 ≠ x7)
    (d2 : G.degree x2 = 6)
    (n2_3 : x2 ≠ x3)
    (n2_4 : x2 ≠ x4)
    (n2_5 : x2 ≠ x5)
    (n2_6 : x2 ≠ x6)
    (n2_7 : x2 ≠ x7)
    (d3 : G.degree x3 = 6)
    (n3_4 : x3 ≠ x4)
    (n3_5 : x3 ≠ x5)
    (a3_5 : G.Adj x3 x5)
    (n3_6 : x3 ≠ x6)
    (n3_7 : x3 ≠ x7)
    (d4 : G.degree x4 = 5)
    (n4_5 : x4 ≠ x5)
    (n4_6 : x4 ≠ x6)
    (n4_7 : x4 ≠ x7)
    (d5 : G.degree x5 = 3)
    (n5_6 : x5 ≠ x6)
    (a5_6 : G.Adj x5 x6)
    (n5_7 : x5 ≠ x7)
    (a5_7 : G.Adj x5 x7)
    (d6 : G.degree x6 = 4)
    (n6_7 : x6 ≠ x7)
    (d7 : G.degree x7 = 5)
    (off0 : ¬ G.Adj x1 x2)
    (off1 : ¬ G.Adj x4 x1)
    (off2 : ¬ G.Adj x4 x2)
    (off3 : ¬ G.Adj x4 x3)
    (nt0 : ∀ t, G.Adj x0 t → G.degree t ≠ 3)
    (nt1 : ∀ t, G.Adj x1 t → G.degree t ≠ 3)
    (nt4 : ∀ t, G.Adj x4 t → G.degree t ≠ 3)
    : False := by
  have a3_6 := degree_three_triangle (by omega) h.one d5 a3_5.symm a5_6 n3_6
  have a3_7 := degree_three_triangle (by omega) h.one d5 a3_5.symm a5_7 n3_7
  have a6_7 := degree_three_triangle (by omega) h.one d5 a5_6 a5_7 n6_7
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3,x4] [] 0 d0 (by simp [n1_2,n1_3,n1_4,n1_2.symm,n2_3,n2_4,n1_3.symm,n2_3.symm,n3_4,n1_4.symm,n2_4.symm,n3_4.symm]) (by simp []) (by simp [a0_1,a0_2,a0_3,a0_4])
  obtain rfl := len0 len0x
  change Row G x0 [x1,x2,x3,x4] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0] [x2,x3,x4] 4 d1 (by simp []) (by simp [n2_3,n2_4,n3_4]) (by simp [a0_1.symm])
  obtain ⟨x8,l1t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x9,l1t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x10,l1t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x11,l1t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x1 [x0,x8,x9,x10,x11] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3,x4] 5 d2 (by simp []) (by simp [n1_3,n1_4,n3_4]) (by simp [a0_2.symm])
  obtain ⟨x12,l2t0,rfl,len1x⟩ := lenS (k := 4) len0x
  obtain ⟨x13,l2t1,rfl,len2x⟩ := lenS (k := 3) len1x
  obtain ⟨x14,l2t2,rfl,len3x⟩ := lenS (k := 2) len2x
  obtain ⟨x15,l2t3,rfl,len4x⟩ := lenS (k := 1) len3x
  obtain ⟨x16,l2t4,rfl,len5x⟩ := lenS (k := 0) len4x
  obtain rfl := len0 len5x
  change Row G x2 [x0,x12,x13,x14,x15,x16] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0,x5,x6,x7] [x1,x2,x4] 2 d3 (by simp [n0_5,n0_6,n0_7,n0_5.symm,n5_6,n5_7,n0_6.symm,n5_6.symm,n6_7,n0_7.symm,n5_7.symm,n6_7.symm]) (by simp [n1_2,n1_4,n2_4]) (by simp [a0_3.symm,a3_5,a3_6,a3_7])
  obtain ⟨x17,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x18,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x5,x6,x7,x17,x18] at r3
  obtain ⟨l4,len0x,r4,o4⟩ := sortedRow x4 [x0] [x1,x2,x3] 4 d4 (by simp []) (by simp [n1_2,n1_3,n2_3]) (by simp [a0_4.symm])
  obtain ⟨x19,l4t0,rfl,len1x⟩ := lenS (k := 3) len0x
  obtain ⟨x20,l4t1,rfl,len2x⟩ := lenS (k := 2) len1x
  obtain ⟨x21,l4t2,rfl,len3x⟩ := lenS (k := 1) len2x
  obtain ⟨x22,l4t3,rfl,len4x⟩ := lenS (k := 0) len3x
  obtain rfl := len0 len4x
  change Row G x4 [x0,x19,x20,x21,x22] at r4
  obtain ⟨l5,len0x,r5,o5⟩ := sortedRow x5 [x3,x6,x7] [x0,x1,x2,x4] 0 d5 (by simp [n3_6,n3_7,n3_6.symm,n6_7,n3_7.symm,n6_7.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a3_5.symm,a5_6,a5_7])
  obtain rfl := len0 len0x
  change Row G x5 [x3,x6,x7] at r5
  obtain ⟨l6,len0x,r6,o6⟩ := sortedRow x6 [x5,x3,x7] [x0,x1,x2,x4] 1 d6 (by simp [n3_5.symm,n5_7,n3_5,n3_7,n5_7.symm,n3_7.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a5_6.symm,a3_6.symm,a6_7])
  obtain ⟨x23,l6t0,rfl,len1x⟩ := lenS (k := 0) len0x
  obtain rfl := len0 len1x
  change Row G x6 [x5,x3,x7,x23] at r6
  obtain ⟨l7,len0x,r7,o7⟩ := sortedRow x7 [x5,x3,x6] [x0,x1,x2,x4] 2 d7 (by simp [n3_5.symm,n5_6,n3_5,n3_6,n5_6.symm,n3_6.symm]) (by simp [n0_1,n0_2,n0_4,n1_2,n1_4,n2_4]) (by simp [a5_7.symm,a3_7.symm,a6_7.symm])
  obtain ⟨x24,l7t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x25,l7t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x7 [x5,x3,x6,x24,x25] at r7
  obtain ⟨Pr0_0,gr0_0⟩ := r0.ring hn h (by omega)
  obtain ⟨Pr0_1,gr0_1⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨Pr0_2,gr0_2⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨Pr0_3,gr0_3⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨Pr0_4,gr0_4⟩ := r0.ringPair r4 hn c h (by omega)
  obtain ⟨Pr1_1,gr1_1⟩ := r1.ring hn h (by omega)
  obtain ⟨Pr2_2,gr2_2⟩ := r2.ring hn h (by omega)
  obtain ⟨Pr3_3,gr3_3⟩ := r3.ring hn h (by omega)
  obtain ⟨Pr3_5,gr3_5⟩ := r3.ringPair r5 hn c h (by omega)
  obtain ⟨Pr3_6,gr3_6⟩ := r3.ringPair r6 hn c h (by omega)
  obtain ⟨Pr3_7,gr3_7⟩ := r3.ringPair r7 hn c h (by omega)
  obtain ⟨Pr4_4,gr4_4⟩ := r4.ring hn h (by omega)
  obtain ⟨Pr5_5,gr5_5⟩ := r5.ring hn h (by omega)
  obtain ⟨Pr5_6,gr5_6⟩ := r5.ringPair r6 hn c h (by omega)
  obtain ⟨Pr5_7,gr5_7⟩ := r5.ringPair r7 hn c h (by omega)
  obtain ⟨Pr6_6,gr6_6⟩ := r6.ring hn h (by omega)
  obtain ⟨Pr6_7,gr6_7⟩ := r6.ringPair r7 hn c h (by omega)
  obtain ⟨Pr7_7,gr7_7⟩ := r7.ring hn h (by omega)
  have bad := unsatPair6BO (G.Adj x1 x2) (G.Adj x1 x4) (G.Adj x2 x4) (G.Adj x3 x4) (x1 = x1) (G.Adj x1 x1) (x2 = x2) (G.Adj x2 x2) (x3 = x3) (G.Adj x3 x3) (x4 = x4) (G.Adj x4 x4) (Pr0_0 x1) (Pr0_0 x2) (Pr0_0 x3) (Pr0_0 x4) ((Pr0_0 x1 ∧ G.Adj x1 x1)) ((Pr0_0 x2 ∧ G.Adj x1 x2)) ((Pr0_0 x4 ∧ G.Adj x1 x4)) ((Pr0_0 x1 ∧ G.Adj x2 x1)) ((Pr0_0 x2 ∧ G.Adj x2 x2)) ((Pr0_0 x4 ∧ G.Adj x2 x4)) ((Pr0_0 x2 ∧ G.Adj x3 x2)) ((Pr0_0 x3 ∧ G.Adj x3 x3)) ((Pr0_0 x4 ∧ G.Adj x3 x4)) ((Pr0_0 x2 ∧ G.Adj x4 x2)) ((Pr0_0 x3 ∧ G.Adj x4 x3)) ((Pr0_0 x4 ∧ G.Adj x4 x4))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(fun z => off0 z)
(combine
(fun z => off1 (z).symm)
(fun z => off2 (z).symm)))
(combine
(combine
(fun z => off3 (z).symm)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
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
(fun z => z.1.ne z.2))
(combine
(fun z => deny gr0_0.start (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2) allZ)))))
(fun z => z.2 z.1.2)))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x1 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x2 z.1 x3 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.2))
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x3 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ)))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 z.1.1))
(combine
(fun z => z.2 z.1.2)
(fun z => gr0_0.blockOne x4 z.1 x1 (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.1) (allC (fun _ => z.2.2.1) (allC (fun _ => z.2.2.2) allZ))))))))))
end NineQuarters
