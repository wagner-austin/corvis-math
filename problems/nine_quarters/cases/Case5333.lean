import problems.nine_quarters.Transfer
import Mathlib.Tactic.Sat.FromLRAT
open SimpleGraph Finset
namespace NineQuarters
set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
lrat_proof unsat5333 (include_str "Case5333.cnf") (include_str "Case5333.lrat")
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
theorem exclude5333 (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
    (x0 x1 x2 x3 : Fin n)
    (d0 : G.degree x0 = 5)
    (n01 : x0 ≠ x1)
    (a01 : G.Adj x0 x1)
    (n02 : x0 ≠ x2)
    (a02 : G.Adj x0 x2)
    (n03 : x0 ≠ x3)
    (a03 : G.Adj x0 x3)
    (d1 : G.degree x1 = 3)
    (n12 : x1 ≠ x2)
    (n13 : x1 ≠ x3)
    (d2 : G.degree x2 = 3)
    (n23 : x2 ≠ x3)
    (d3 : G.degree x3 = 3)
    : False := by
  obtain ⟨l0,len0x,r0,o0⟩ := sortedRow x0 [x1,x2,x3] [] 2 d0 (by simp [n12,n13,n12.symm,n23,n13.symm,n23.symm]) (by simp []) (by simp [a01,a02,a03])
  obtain ⟨x4,l0t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x5,l0t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x0 [x1,x2,x3,x4,x5] at r0
  obtain ⟨l1,len0x,r1,o1⟩ := sortedRow x1 [x0] [x2,x3] 2 d1 (by simp []) (by simp [n23]) (by simp [a01.symm])
  obtain ⟨x6,l1t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x7,l1t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x1 [x0,x6,x7] at r1
  obtain ⟨l2,len0x,r2,o2⟩ := sortedRow x2 [x0] [x1,x3] 2 d2 (by simp []) (by simp [n13]) (by simp [a02.symm])
  obtain ⟨x8,l2t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x9,l2t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x2 [x0,x8,x9] at r2
  obtain ⟨l3,len0x,r3,o3⟩ := sortedRow x3 [x0] [x1,x2] 2 d3 (by simp []) (by simp [n12]) (by simp [a03.symm])
  obtain ⟨x10,l3t0,rfl,len1x⟩ := lenS (k := 1) len0x
  obtain ⟨x11,l3t1,rfl,len2x⟩ := lenS (k := 0) len1x
  obtain rfl := len0 len2x
  change Row G x3 [x0,x10,x11] at r3
  obtain ⟨P00,g00⟩ := r0.ring hn h (by omega)
  obtain ⟨P01,g01⟩ := r0.ringPair r1 hn c h (by omega)
  obtain ⟨P02,g02⟩ := r0.ringPair r2 hn c h (by omega)
  obtain ⟨P03,g03⟩ := r0.ringPair r3 hn c h (by omega)
  obtain ⟨P11,g11⟩ := r1.ring hn h (by omega)
  obtain ⟨P22,g22⟩ := r2.ring hn h (by omega)
  obtain ⟨P33,g33⟩ := r3.ring hn h (by omega)
  have bad := unsat5333 (G.Adj x0 x6) (x1 = x6) (x2 = x6) (x3 = x6) (x4 = x6) (x5 = x6) (G.Adj x0 x7) (x1 = x7) (x2 = x7) (x3 = x7) (x4 = x7) (x5 = x7) (G.Adj x0 x8) (x1 = x8) (x2 = x8) (x3 = x8) (x4 = x8) (x5 = x8) (G.Adj x0 x9) (x1 = x9) (x2 = x9) (x3 = x9) (x4 = x9) (x5 = x9) (G.Adj x0 x10) (x1 = x10) (x2 = x10) (x3 = x10) (x4 = x10) (x5 = x10) (G.Adj x0 x11) (x1 = x11) (x2 = x11) (x3 = x11) (x4 = x11) (x5 = x11) (G.Adj x1 x6) (G.Adj x1 x7) (G.Adj x2 x8) (G.Adj x2 x9) (G.Adj x3 x10) (G.Adj x3 x11) (x0 = x0) (G.Adj x0 x0) (x1 = x1) (x2 = x2) (x3 = x3) (x4 = x4) (x5 = x5) (x6 = x6) (G.Adj x6 x6) (x7 = x7) (G.Adj x7 x7) (x8 = x8) (G.Adj x8 x8) (x9 = x9) (G.Adj x9 x9) (x10 = x10) (G.Adj x10 x10) (x11 = x11) (G.Adj x11 x11) (P11 x0) (P11 x6) (P11 x7) ((P11 x0 ∧ G.Adj x0 x0)) ((P11 x6 ∧ G.Adj x0 x6)) ((P11 x7 ∧ G.Adj x0 x7)) ((P11 x0 ∧ G.Adj x6 x0)) ((P11 x6 ∧ G.Adj x6 x6)) ((P11 x0 ∧ G.Adj x7 x0)) ((P11 x7 ∧ G.Adj x7 x7)) (P22 x0) (P22 x8) (P22 x9) ((P22 x0 ∧ G.Adj x0 x0)) ((P22 x8 ∧ G.Adj x0 x8)) ((P22 x9 ∧ G.Adj x0 x9)) ((P22 x0 ∧ G.Adj x8 x0)) ((P22 x8 ∧ G.Adj x8 x8)) ((P22 x0 ∧ G.Adj x9 x0)) ((P22 x9 ∧ G.Adj x9 x9)) (P33 x0) (P33 x10) (P33 x11) ((P33 x0 ∧ G.Adj x0 x0)) ((P33 x10 ∧ G.Adj x0 x10)) ((P33 x11 ∧ G.Adj x0 x11)) ((P33 x0 ∧ G.Adj x10 x0)) ((P33 x10 ∧ G.Adj x10 x10)) ((P33 x0 ∧ G.Adj x11 x0)) ((P33 x11 ∧ G.Adj x11 x11)) ((x1 ∉ [x0,x1,x2,x3] ∧ x1 ≠ x4 ∧ x1 ≠ x5)) ((x2 ∉ [x0,x1,x2,x3] ∧ x2 ≠ x4 ∧ x2 ≠ x5)) ((x3 ∉ [x0,x1,x2,x3] ∧ x3 ≠ x4 ∧ x3 ≠ x5)) ((x4 ∉ [x0,x1,x2,x3] ∧ x4 ≠ x4 ∧ x4 ≠ x5)) ((x5 ∉ [x0,x1,x2,x3] ∧ x5 ≠ x4 ∧ x5 ≠ x5)) ((x0 ∉ [x0,x1,x2,x3] ∧ x0 ≠ x4 ∧ x0 ≠ x5)) ((x6 ∉ [x0,x1,x2,x3] ∧ x6 ≠ x4 ∧ x6 ≠ x5)) ((x7 ∉ [x0,x1,x2,x3] ∧ x7 ≠ x4 ∧ x7 ≠ x5)) ((x8 ∉ [x0,x1,x2,x3] ∧ x8 ≠ x4 ∧ x8 ≠ x5)) ((x9 ∉ [x0,x1,x2,x3] ∧ x9 ≠ x4 ∧ x9 ≠ x5)) ((x10 ∉ [x0,x1,x2,x3] ∧ x10 ≠ x4 ∧ x10 ≠ x5)) ((x11 ∉ [x0,x1,x2,x3] ∧ x11 ≠ x4 ∧ x11 ≠ x5))
  refine (?_ : ¬ _) bad
  exact (combine
(combine
(combine
(combine
(combine
(combine
(fun z => noMem ((r0.adj x6).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x7).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x8).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))))
(combine
(fun z => noMem ((r0.adj x9).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(combine
(fun z => noMem ((r0.adj x10).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ))))))
(fun z => noMem ((r0.adj x11).mp z.1) (allC ((Ne.symm z.2.1)) (allC ((Ne.symm z.2.2.1)) (allC ((Ne.symm z.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.1)) (allC ((Ne.symm z.2.2.2.2.2)) allZ)))))))))
(combine
(combine
(fun z => z (r1.edge 1 (of_decide_eq_true rfl)))
(combine
(fun z => z (r1.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r2.edge 1 (of_decide_eq_true rfl)))))
(combine
(combine
(fun z => z (r2.edge 2 (of_decide_eq_true rfl)))
(fun z => z (r3.edge 1 (of_decide_eq_true rfl))))
(combine
(fun z => z (r3.edge 2 (of_decide_eq_true rfl)))
(fun z => z rfl)))))
(combine
(combine
(combine
(fun z => z.1.ne z.2)
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl))
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2))))
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z.1.ne z.2)))
(combine
(combine
(fun z => z rfl)
(fun z => z rfl))
(combine
(fun z => z rfl)
(fun z => z.1.ne z.2))))))
(combine
(combine
(combine
(combine
(fun z => z rfl)
(combine
(fun z => z.1.ne z.2)
(fun z => z rfl)))
(combine
(combine
(fun z => z.1.ne z.2)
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
(fun z => noMem (o1 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => noMem (o2 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ))
(combine
(fun z => noMem (o3 0 0 (of_decide_eq_true rfl) (of_decide_eq_true rfl) (z).symm) allZ)
(fun z => deny g11.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => g11.blockOne x0 z.1 x6 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => g11.blockOne x0 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ)))))
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))))
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => g11.blockOne x6 z.1 x7 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1)))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(fun z => z.2 z.1.2))
(combine
(fun z => g11.blockOne x7 z.1 x6 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(fun z => deny g22.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))))))))
(combine
(combine
(combine
(combine
(combine
(fun z => z.2 z.1.2)
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(fun z => g22.blockOne x0 z.1 x8 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))
(combine
(fun z => g22.blockOne x0 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => g22.blockOne x8 z.1 x9 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => g22.blockOne x9 z.1 x8 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ))))))))
(combine
(combine
(combine
(fun z => deny g33.start (allC (z.1) (allC (z.2.1) (allC (z.2.2) allZ))))
(combine
(fun z => z.2 z.1.2)
(fun z => z.2 z.1.2)))
(combine
(combine
(fun z => z.2 z.1.2)
(fun z => g33.blockOne x0 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))
(combine
(fun z => g33.blockOne x0 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))
(fun z => z.2 z.1.1))))
(combine
(combine
(fun z => z.2 (z.1.2).symm)
(combine
(fun z => z.2 z.1.2)
(fun z => g33.blockOne x10 z.1 x11 (allC (fun _ => z.2.1) (allC (fun _ => z.2.2) (allC (fun f => False.elim (f rfl)) allZ))))))
(combine
(combine
(fun z => z.2 z.1.1)
(fun z => z.2 (z.1.2).symm))
(combine
(fun z => z.2 z.1.2)
(fun z => g33.blockOne x11 z.1 x10 (allC (fun _ => z.2.1) (allC (fun f => False.elim (f rfl)) (allC (fun _ => z.2.2) allZ)))))))))
(combine
(combine
(combine
(combine
(fun z => deny ((r0.add (r1.add (r2.add r3.span))).exit c (by simp) (by change 4 + 2 < n; omega) x4 x5) (allC (z.1) (allC (z.2.1) (allC (z.2.2.1) (allC (z.2.2.2.1) (allC (z.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.1) (allC (z.2.2.2.2.2.2.2.2.2.2.2) allZ)))))))))))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl z.2)))))))))
(fun z => z.1.2.1 z.2))
(combine
(fun z => z.1.2.2 z.2)
(fun z => z.1.1 (List.mem_cons.mpr (.inl z.2))))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.1 (z.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 (z.2).symm)))))
(combine
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))))
(fun z => z.1.2.1 (z.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 (z.2).symm))))
(combine
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))
(combine
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm)))))))
(fun z => z.1.2.1 (z.2).symm)))
(combine
(combine
(fun z => z.1.2.2 (z.2).symm)
(fun z => z.1.1 (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (z.2).symm))))))))
(combine
(fun z => z.1.2.1 (z.2).symm)
(fun z => z.1.2.2 (z.2).symm))))))))
end NineQuarters
