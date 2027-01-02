import problems.nine_quarters.Bounds
open SimpleGraph Finset
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem cap62 {v a t0 t1 : Fin n} (dv : G.degree v = 6) (o : ordinary G a) (va : G.Adj v a)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (nd : [t0,t1].Nodup)
    (p1 : price G v t1 ≤ price G v t0)
    (l0 : ¬ L G t0) (l1 : ¬ L G t1)
    : price G v t0 + price G v t1 < 3 := by
  by_contra! ge
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  by_cases b0_3 : 3/2 < price G v t0
  ·
    have z0 := (r0.half (by linarith)).resolve_right l0
    exact barSpent6AC hn c h dv o va h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
  ·
    rcases r0.sharp6 dv l0 (by linarith) with z0|z0 <;>
      rcases r1.sharp6 dv l1 (by linarith) with z1|z1
    · exact barSpent6AC hn c h dv o va h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1
    · exact barSpent6AC hn c h dv o va h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
    · exact barSpent6AC hn c h dv o va h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1
    · exact barSpent6JJ hn c h dv o va h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1

theorem cap72 {v a t0 t1 : Fin n} (dv : G.degree v = 7) (o : ordinary G a) (va : G.Adj v a)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (nd : [t0,t1].Nodup)
    (p1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 < 5 := by
  by_contra! ge
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  by_cases b0_5 : 5/2 < price G v t0
  ·
    have z0 := (r0.high (by linarith)).resolve_right (by rintro ⟨e,_⟩; omega)
    rcases r1.half (by linarith) with z1|z1
    · exact barSpent7CD hn c h dv o va h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
    · exact barSpent7LD hn c h dv o va h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
  ·
    exact twin_price hn c h dv o va h0 h1 (by simpa using nd) r0 r1 (by linarith) (by linarith)

theorem cap73 {v a t0 t1 t2 : Fin n} (dv : G.degree v = 7) (o : ordinary G a) (va : G.Adj v a)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (nd : [t0,t1,t2].Nodup)
    (p1 : price G v t1 ≤ price G v t0)
    (p2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 < 5 := by
  by_contra! ge
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  by_cases b0_2 : 2 < price G v t0
  ·
    have w : D G t0 5 ∨ D G t0 6 := by
      rcases r0.two (by linarith) with f|⟨_,f,_⟩|⟨e,_⟩ <;> first | exact .inl f | exact .inr f | omega
    rcases w with z0|z0
    · exact barSpent7AAD hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
    · exact barSpent7AAE hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
  ·
    by_cases b1_3 : 3/2 < price G v t1
    ·
      rcases r0.half (by linarith) with z0|z0 <;>
        rcases r1.half (by linarith) with z1|z1
      · exact barSpent7ACC hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACL hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACL hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent7ALL hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
    ·
      rcases r0.half (by linarith) with z0|z0 <;>
        rcases r1.sharp7 dv (by linarith) with z1|z1|z1|z1 <;>
          rcases r2.sharp7 dv (by linarith) with z2|z2|z2|z2
      · exact barSpent7ACC hn c h dv o va h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2
      · exact barSpent7ACC hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACC hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACC hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACC hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7ACL hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7ACL hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACL hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACC hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7ACL hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7BBC hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1.disc z2.disc z0
      · exact barSpent7BBC hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1.disc z2.disc z0
      · exact barSpent7ACC hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7ACL hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7BBC hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1.disc z2.disc z0
      · exact barSpent7BBC hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1.disc z2.disc z0
      · exact barSpent7ACC hn c h dv o va h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2
      · exact barSpent7ACL hn c h dv o va h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2
      · exact barSpent7ACL hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent7ACL hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent7ACL hn c h dv o va h0 h2 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1
      · exact barSpent7ALL hn c h dv o va h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2
      · exact barSpent7ALL hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ALL hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent7ACL hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
      · exact barSpent7ALL hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7JJL hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent7JKL hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent7ACL hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
      · exact barSpent7ALL hn c h dv o va h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
      · exact barSpent7JKL hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1 z0
      · exact barSpent7KKL hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0

theorem cap74 {v a t0 t1 t2 t3 : Fin n} (dv : G.degree v = 7) (o : ordinary G a) (va : G.Adj v a)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (nd : [t0,t1,t2,t3].Nodup)
    (p1 : price G v t1 ≤ price G v t0)
    (p2 : price G v t2 ≤ price G v t1)
    (p3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 < 5 := by
  by_contra! ge
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  by_cases b0_3 : 3/2 < price G v t0
  ·
    rcases r0.half (by linarith) with z0|z0
    · exact barSpent7AAAC hn c h dv o va h1 h2 h3 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
    · exact barSpent7AAAL hn c h dv o va h1 h2 h3 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
  ·
    rcases r0.one (by linarith) with z0|z0 <;>
      rcases r1.one (by linarith) with z1|z1
    · exact barSpent7AABB hn c h dv o va h2 h3 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
    · exact barSpent7AAAL hn c h dv o va h0 h2 h3 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1
    · exact barSpent7AAAL hn c h dv o va h1 h2 h3 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
    · exact barSpent7AAAL hn c h dv o va h0 h2 h3 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1

theorem cap83 {v a t0 t1 t2 : Fin n} (dv : G.degree v = 8) (o : ordinary G a) (va : G.Adj v a)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (nd : [t0,t1,t2].Nodup)
    (p1 : price G v t1 ≤ price G v t0)
    (p2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 < 7 := by
  by_contra! ge
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  by_cases b0_5 : 5/2 < price G v t0
  ·
    by_cases b1_2 : 2 < price G v t1
    ·
      rcases r0.very (by linarith) with z0|z0 <;>
        rcases r1.more (by linarith) with z1|z1|z1
      · exact barSpent8ADD hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent8ADE hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent8ADF hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent8ADE hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AEE hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent8AEF hn c h dv o va h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
    ·
      rcases r0.more (by linarith) with z0|z0|z0 <;>
        rcases r1.half (by linarith) with z1|z1 <;>
          rcases r2.half (by linarith) with z2|z2
      · exact barSpent8CCD hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CLD hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CLD hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1 z0
      · exact barSpent8LLD hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CCE hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CLE hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CLE hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1 z0
      · exact barSpent8LLE hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CCF hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CLF hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8CLF hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1 z0
      · exact barSpent8LLF hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
  ·
    rcases r0.more (by linarith) with z0|z0|z0 <;>
      rcases r1.half (by linarith) with z1|z1 <;>
        rcases r2.half (by linarith) with z2|z2
    · exact barSpent8CCD hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CLD hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CLD hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1 z0
    · exact barSpent8LLD hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CCE hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CLE hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CLE hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1 z0
    · exact barSpent8LLE hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CCF hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CLF hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
    · exact barSpent8CLF hn c h dv o va h2 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z1 z0
    · exact barSpent8LLF hn c h dv o va h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0

theorem cap84 {v a t0 t1 t2 t3 : Fin n} (dv : G.degree v = 8) (o : ordinary G a) (va : G.Adj v a)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (nd : [t0,t1,t2,t3].Nodup)
    (p1 : price G v t1 ≤ price G v t0)
    (p2 : price G v t2 ≤ price G v t1)
    (p3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 < 7 := by
  by_contra! ge
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  by_cases b0_2 : 2 < price G v t0
  ·
    by_cases b1_3 : 3/2 < price G v t1
    ·
      rcases r0.more (by linarith) with z0|z0|z0 <;>
        rcases r1.half (by linarith) with z1|z1
      · exact barSpent8AACD hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AALD hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AACE hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AALE hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AACF hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AALF hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
    ·
      rcases r0.more (by linarith) with z0|z0|z0 <;>
        rcases r1.one (by linarith) with z1|z1 <;>
          rcases r2.one (by linarith) with z2|z2
      · exact barSpent8ABBD hn c h dv o va h3 h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8AALD hn c h dv o va h1 h3 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
      · exact barSpent8AALD hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AALD hn c h dv o va h1 h3 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
      · exact barSpent8ABBE hn c h dv o va h3 h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8AALE hn c h dv o va h1 h3 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
      · exact barSpent8AALE hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AALE hn c h dv o va h1 h3 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
      · exact barSpent8ABBF hn c h dv o va h3 h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8AALF hn c h dv o va h1 h3 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
      · exact barSpent8AALF hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AALF hn c h dv o va h1 h3 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0
  ·
    by_cases b2_3 : 3/2 < price G v t2
    ·
      rcases r0.half (by linarith) with z0|z0 <;>
        rcases r1.half (by linarith) with z1|z1 <;>
          rcases r2.half (by linarith) with z2|z2
      · exact barSpent8ACCC hn c h dv o va h3 h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2
      · exact barSpent8ACCL hn c h dv o va h3 h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2
      · exact barSpent8ACCL hn c h dv o va h3 h0 h2 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2 z1
      · exact barSpent8ACLL hn c h dv o va h3 h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2
      · exact barSpent8ACCL hn c h dv o va h3 h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
      · exact barSpent8ACLL hn c h dv o va h3 h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0 z2
      · exact barSpent8ACLL hn c h dv o va h3 h2 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z0 z1
      · exact barSpent8ALLL hn c h dv o va h3 h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2
    ·
      rcases r0.half (by linarith) with z0|z0 <;>
        rcases r1.half (by linarith) with z1|z1 <;>
          rcases r2.one (by linarith) with z2|z2 <;>
            rcases r3.one (by linarith) with z3|z3
      · exact barSpent8BBCC hn c h dv o va h2 h3 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3 z0 z1
      · exact barSpent8ACCL hn c h dv o va h2 h0 h1 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z3
      · exact barSpent8ACCL hn c h dv o va h3 h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2
      · exact barSpent8ACCL hn c h dv o va h2 h0 h1 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z3
      · exact barSpent8BBCL hn c h dv o va h2 h3 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3 z0 z1
      · exact barSpent8ACLL hn c h dv o va h2 h0 h1 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z3
      · exact barSpent8ACLL hn c h dv o va h3 h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2
      · exact barSpent8ACLL hn c h dv o va h1 h0 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2 z3
      · exact barSpent8BBCL hn c h dv o va h2 h3 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3 z1 z0
      · exact barSpent8ACLL hn c h dv o va h2 h1 h0 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0 z3
      · exact barSpent8ACLL hn c h dv o va h3 h1 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0 z2
      · exact barSpent8ACLL hn c h dv o va h0 h1 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z3
      · exact barSpent8BBLL hn c h dv o va h2 h3 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3 z0 z1
      · exact barSpent8ALLL hn c h dv o va h2 h0 h1 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z3
      · exact barSpent8ALLL hn c h dv o va h3 h0 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2
      · exact barSpent8ALLL hn c h dv o va h0 h1 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z3

theorem cap85 {v a t0 t1 t2 t3 t4 : Fin n} (dv : G.degree v = 8) (o : ordinary G a) (va : G.Adj v a)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (h4 : t4 ∈ ts G v)
    (nd : [t0,t1,t2,t3,t4].Nodup)
    (p1 : price G v t1 ≤ price G v t0)
    (p2 : price G v t2 ≤ price G v t1)
    (p3 : price G v t3 ≤ price G v t2)
    (p4 : price G v t4 ≤ price G v t3)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 + price G v t4 < 7 := by
  by_contra! ge
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  have r4 := rate hn c h (by omega) (by omega) h4
  have m4 := r4.max
  by_cases b0_2 : 2 < price G v t0
  ·
    rcases r0.more (by linarith) with z0|z0|z0
    · exact barSpent8AAAAD hn c h dv o va h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
    · exact barSpent8AAAAE hn c h dv o va h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
    · exact barSpent8AAAAF hn c h dv o va h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0
  ·
    by_cases b1_3 : 3/2 < price G v t1
    ·
      rcases r0.half (by linarith) with z0|z0 <;>
        rcases r1.half (by linarith) with z1|z1
      · exact barSpent8AAACC hn c h dv o va h2 h3 h4 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent8AAACL hn c h dv o va h2 h3 h4 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
      · exact barSpent8AAACL hn c h dv o va h2 h3 h4 h1 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z0
      · exact barSpent8AAALL hn c h dv o va h2 h3 h4 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
    ·
      by_cases b0_3 : 3/2 < price G v t0
      ·
        rcases r0.half (by linarith) with z0|z0 <;>
          rcases r1.one (by linarith) with z1|z1 <;>
            rcases r2.one (by linarith) with z2|z2
        · exact barSpent8AABBC hn c h dv o va h3 h4 h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
        · exact barSpent8AAACL hn c h dv o va h1 h3 h4 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
        · exact barSpent8AAACL hn c h dv o va h2 h3 h4 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
        · exact barSpent8AAACL hn c h dv o va h1 h3 h4 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
        · exact barSpent8AABBL hn c h dv o va h3 h4 h1 h2 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z0
        · exact barSpent8AAALL hn c h dv o va h1 h3 h4 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
        · exact barSpent8AAALL hn c h dv o va h2 h3 h4 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
        · exact barSpent8AAALL hn c h dv o va h0 h3 h4 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2
      ·
        rcases r0.one (by linarith) with z0|z0 <;>
          rcases r1.one (by linarith) with z1|z1 <;>
            rcases r2.one (by linarith) with z2|z2 <;>
              rcases r3.one (by linarith) with z3|z3
        · exact barSpent8ABBBB hn c h dv o va h4 h0 h1 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1 z2 z3
        · exact barSpent8AABBL hn c h dv o va h0 h4 h1 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2 z3
        · exact barSpent8AABBL hn c h dv o va h0 h4 h1 h3 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z3 z2
        · exact barSpent8AAALL hn c h dv o va h0 h1 h4 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3
        · exact barSpent8AABBL hn c h dv o va h0 h4 h2 h3 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3 z1
        · exact barSpent8AAALL hn c h dv o va h0 h2 h4 h1 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z3
        · exact barSpent8AAALL hn c h dv o va h0 h3 h4 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2
        · exact barSpent8AAALL hn c h dv o va h0 h1 h4 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3
        · exact barSpent8AABBL hn c h dv o va h1 h4 h2 h3 h0 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3 z0
        · exact barSpent8AAALL hn c h dv o va h1 h2 h4 h0 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z3
        · exact barSpent8AAALL hn c h dv o va h1 h3 h4 h0 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z2
        · exact barSpent8AAALL hn c h dv o va h0 h1 h4 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3
        · exact barSpent8AAALL hn c h dv o va h2 h3 h4 h0 h1 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z0 z1
        · exact barSpent8AAALL hn c h dv o va h0 h2 h4 h1 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z3
        · exact barSpent8AAALL hn c h dv o va h0 h3 h4 h1 h2 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z1 z2
        · exact barSpent8AAALL hn c h dv o va h0 h1 h4 h2 h3 (by simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil] at nd ⊢; grind) z2 z3

end NineQuarters.Rule
