import problems.nine_quarters.Close

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h
set_option maxHeartbeats 4000000

theorem upper1HHHHH {v t0 a0 a1 a2 a3 a4 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (p3 : Paid G v a3)
    (p4 : Paid G v a4)
    (ns : [a0,a1,a2,a3,a4].Nodup)
    : price G v t0 ≤ 4/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banh (b0 : 4/2 < price G v t0) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctDLLLLL hn c h dv h0 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 p3.free p3.ord.1 p4.free p4.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctEHHHHL hn c h dv h0 p0 p1 p2 p3 p4.free p4.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctFHHHHH hn c h dv h0 p0 p1 p2 p3 p4 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  grind only

theorem upper1HHHHL {v t0 a0 a1 a2 a3 a4 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (p3 : Paid G v a3)
    (p4 : Free G v a4) (_d4 : G.degree a4 = 4)
    (ns : [a0,a1,a2,a3,a4].Nodup)
    : price G v t0 ≤ 5/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have band (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctDLLLLL hn c h dv h0 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 p3.free p3.ord.1 p4 _d4 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctEHHHHL hn c h dv h0 p0 p1 p2 p3 p4 _d4 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  grind only

theorem upper1HHHHV {v t0 a0 a1 a2 a3 a4 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (p3 : Paid G v a3)
    (p4 : Five G v a4)
    (ns : [a0,a1,a2,a3,a4].Nodup)
    : price G v t0 ≤ 5/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have band (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctDHHHHV hn c h dv h0 p0 p1 p2 p3 p4 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctEHHHHV hn c h dv h0 p0 p1 p2 p3 p4 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  grind only

theorem upper2HH {v t0 t1 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 10/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bandh (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDDLL hn c h dv h0 h1 p0.free p0.ord.1 p1.free p1.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDEHL hn c h dv h0 h1 p0 p1.free p1.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFHH hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDEHL hn c h dv h1 h0 p0 p1.free p1.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact splitSix hn c h dv h0 h1 p0 p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctEFHH hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper2HL {v t0 t1 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Free G v a1) (_d1 : G.degree a1 = 4)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 11/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bandd (b0 : 5/2 < price G v t0) (b1 : 5/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctDDLL hn c h dv h0 h1 p0.free p0.ord.1 p1 _d1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDEHL hn c h dv h0 h1 p0 p1 _d1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctDEHL hn c h dv h1 h0 p0 p1 _d1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact splitSix hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper2HV {v t0 t1 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Five G v a1)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 11/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bandd (b0 : 5/2 < price G v t0) (b1 : 5/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctDDHV hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDEHV hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctDEHV hn c h dv h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact splitSix hn c h dv h0 h1 p0 p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper2OOO {v t0 t1 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Free G v a0)
    (p1 : Free G v a1)
    (p2 : Free G v a2)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 10/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bandh (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDDOOO hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDEOOO hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFOOO hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDEOOO hn c h dv h1 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctEEOOO hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctEFOOO hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper2HHH {v t0 t1 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 8/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banhc (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctBEOOO hn c h dv h1 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctEXLLL hn c h dv h0 h1 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCFLLL hn c h dv h1 h0 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctFXHHH hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have bandb (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctBEOOO hn c h dv h1 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctEXLLL hn c h dv h0 h1 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper2HHL {v t0 t1 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Free G v a2) (_d2 : G.degree a2 = 4)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 9/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banhh (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADLOO hn c h dv h0 h1 p0.free p0.ord.1 p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact splitSix hn c h dv h0 h1 p0 p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctEFHH hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADLOO hn c h dv h0 h1 p0.free p0.ord.1 p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctEFHH hn c h dv h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctFFHHL hn c h dv h0 h1 p0 p1 p2 _d2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have bandc (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctBEOOO hn c h dv h1 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctEXLLL hn c h dv h0 h1 p0.free p0.ord.1 p1.free p1.ord.1 p2 _d2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper2HHV {v t0 t1 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Five G v a2)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 9/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banhh (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADLOO hn c h dv h0 h1 p0.free p0.ord.1 p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact splitSix hn c h dv h0 h1 p0 p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctEFHH hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADLOO hn c h dv h0 h1 p0.free p0.ord.1 p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctEFHH hn c h dv h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctFFHHV hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have bandc (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctBEOOO hn c h dv h1 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctEXHHV hn c h dv h0 h1 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper2OOOO {v t0 t1 a0 a1 a2 a3 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Free G v a0)
    (p1 : Free G v a1)
    (p2 : Free G v a2)
    (p3 : Free G v a3)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2,a3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 8/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banhc (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0 p1 p2 p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0 p1 p2 p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0 p1 p2 p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandb (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0 p1 p2 p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0 p1 p2 p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper2HHHH {v t0 t1 a0 a1 a2 a3 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (p3 : Paid G v a3)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2,a3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 6/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bancb (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctBCLLLL hn c h dv h1 h0 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 p3.free p3.ord.1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAXOOOO hn c h dv h0 h1 p0.free p1.free p2.free p3.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banha (b0 : 4/2 < price G v t0) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper2HHHL {v t0 t1 a0 a1 a2 a3 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (p3 : Free G v a3) (_d3 : G.degree a3 = 4)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2,a3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 7/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bancc (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctBCLLLL hn c h dv h0 h1 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 p3 _d3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctAXOOOO hn c h dv h0 h1 p0.free p1.free p2.free p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhb (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have banda (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper2HHHV {v t0 t1 a0 a1 a2 a3 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (p3 : Five G v a3)
    (nd : [t0,t1].Nodup)
    (ns : [a0,a1,a2,a3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    : price G v t0 + price G v t1 ≤ 7/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bancc (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCCLLLV hn c h dv h0 h1 p0.free p0.ord.1 p1.free p1.ord.1 p2.free p2.ord.1 p3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAXOOOO hn c h dv h0 h1 p0.free p1.free p2.free p3.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhb (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have banda (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctADLOO hn c h dv h1 h0 p0.free p0.ord.1 p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAXOOOO hn c h dv h1 h0 p0.free p1.free p2.free p3.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper3Zero {v t0 t1 t2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (nd : [t0,t1,t2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 14/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banhhh (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 4/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        rcases r2.more (by linarith only [b2]) with z2|z2|z2
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctDFA hn c h dv h0 h2 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z2
      ·
        rcases r2.more (by linarith only [b2]) with z2|z2|z2
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctDFA hn c h dv h0 h2 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z2
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        rcases r2.more (by linarith only [b2]) with z2|z2|z2
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctDFA hn c h dv h1 h2 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z2
      ·
        rcases r2.more (by linarith only [b2]) with z2|z2|z2
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
      ·
        rcases r2.more (by linarith only [b2]) with z2|z2|z2
        ·
          exact barOctDFA hn c h dv h2 h1 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDFA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        rcases r2.more (by linarith only [b2]) with z2|z2|z2
        ·
          exact barOctDFA hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
      ·
        rcases r2.more (by linarith only [b2]) with z2|z2|z2
        ·
          exact barOctDFA hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2.low
  have bandhc (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h1 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z1 z0.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctCXA hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctCXA hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
  have banddb (b0 : 5/2 < price G v t0) (b1 : 5/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0 z1.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0 z1.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h1 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z1 z0.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctYEE hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
  grind only

theorem upper3H {v t0 t1 t2 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Paid G v a0)
    (nd : [t0,t1,t2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 12/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banhcc (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBEXO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctCXA hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0.low
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
  have banhhb (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDFA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEFO hn c h dv h2 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBFFO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
  have bandcb (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBEXO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2 z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
  have bandha (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper3L {v t0 t1 t2 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Free G v a0) (_d0 : G.degree a0 = 4)
    (nd : [t0,t1,t2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 13/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banhhc (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDFA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEFO hn c h dv h2 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBFFO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
  have bandcc (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBEXO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
  have bandhb (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have bandda (b0 : 5/2 < price G v t0) (b1 : 5/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper3V {v t0 t1 t2 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Five G v a0)
    (nd : [t0,t1,t2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 13/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banhhc (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDFA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEFO hn c h dv h2 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBFFO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low z2
  have bandcc (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBDX hn c h dv h2 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        rcases r2.half (by linarith only [b2]) with z2|z2
        ·
          exact barOctBEXO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2.disc z0 z1
        ·
          exact barOctXXX hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1 z2
  have bandhb (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have bandda (b0 : 5/2 < price G v t0) (b1 : 5/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.very (by linarith only [b1]) with z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper3OO {v t0 t1 t2 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Free G v a0)
    (p1 : Free G v a1)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 12/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banhcc (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhhb (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDFA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEFO hn c h dv h2 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
  have bandcb (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandha (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEEO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  grind only

theorem upper3HH {v t0 t1 t2 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 10/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banccb (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABZOO hn c h dv h2 h0 h1 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banhbb (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctABDHH hn c h dv h2 h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBBFHH hn c h dv h1 h2 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z2 z0
        ·
          exact barOctXXAOO hn c h dv h0 h2 h1 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z2
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhca (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABDHH hn c h dv h2 h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandba (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctABDHH hn c h dv h2 h1 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  grind only

theorem upper3HL {v t0 t1 t2 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Free G v a1) (_d1 : G.degree a1 = 4)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 11/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banccc (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABZOO hn c h dv h2 h0 h1 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banhcb (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhha (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact splitSix hn c h dv h0 h1 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDFA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEFO hn c h dv h2 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
  have bandbb (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBBDOO hn c h dv h1 h2 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z2 z0
        ·
          exact barOctBDX hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0 z2
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandca (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  grind only

theorem upper3HV {v t0 t1 t2 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Five G v a1)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 11/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banccc (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABZOO hn c h dv h2 h0 h1 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banhcb (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhha (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADDO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctADEO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctDFA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctADEO hn c h dv h2 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact splitSix hn c h dv h0 h1 p0 p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAEFO hn c h dv h2 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctDFA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAEFO hn c h dv h2 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
  have bandbb (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctBBDOO hn c h dv h1 h2 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z2 z0
        ·
          exact barOctBDX hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0 z2
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandca (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctABEOO hn c h dv h2 h1 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctXXAOO hn c h dv h0 h1 h2 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  grind only

theorem upper3OOO {v t0 t1 t2 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Free G v a0)
    (p1 : Free G v a1)
    (p2 : Free G v a2)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 10/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banccb (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAABOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhbb (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have banhca (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandba (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0 p1 p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper3HHH {v t0 t1 t2 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Paid G v a2)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 8/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banbbb (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      exact barOctAABOOO hn c h dv h1 h2 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancba (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAABOOO hn c h dv h1 h2 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhaa (b0 : 4/2 < price G v t0) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper3HHL {v t0 t1 t2 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Free G v a2) (_d2 : G.degree a2 = 4)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 9/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bancbb (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAABOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancca (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAABOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhba (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandaa (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper3HHV {v t0 t1 t2 a0 a1 a2 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (p2 : Five G v a2)
    (nd : [t0,t1,t2].Nodup)
    (ns : [a0,a1,a2].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    : price G v t0 + price G v t1 + price G v t2 ≤ 9/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bancbb (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAABOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancca (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAABOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhba (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandaa (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAXOOO hn c h dv h1 h2 h0 p0.free p1.free p2.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper4Zero {v t0 t1 t2 t3 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (nd : [t0,t1,t2,t3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 14/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have bancccb (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAAZZ hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banhcbb (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhcca (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhhba (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctAAAD hn c h dv h0 h2 h3 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctAAAD hn c h dv h0 h2 h3 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
  have bandbbb (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          rcases r3.one (by linarith only [b3]) with z3|z3
          ·
            exact barOctBBBE hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z2 z3 z0
          ·
            exact barOctAAXX hn c h dv h1 h2 h0 h3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z3
        ·
          exact barOctAAXX hn c h dv h1 h3 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z2
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandcba (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandhaa (b0 : 5/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctAAAD hn c h dv h0 h2 h3 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
  grind only

theorem upper4H {v t0 t1 t2 t3 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (p0 : Paid G v a0)
    (nd : [t0,t1,t2,t3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 12/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have bancbbb (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          rcases r3.one (by linarith only [b3]) with z3|z3
          ·
            exact barOctBBBXH hn c h dv h1 h2 h3 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z2 z3 z0
          ·
            exact barOctAAXX hn c h dv h1 h2 h0 h3 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z3
        ·
          exact barOctAAXX hn c h dv h1 h3 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z2
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banccba (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h0 h1 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banhbba (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABFO hn c h dv h2 h3 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhcaa (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABFO hn c h dv h2 h3 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandbaa (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  grind only

theorem upper4L {v t0 t1 t2 t3 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (p0 : Free G v a0) (_d0 : G.degree a0 = 4)
    (nd : [t0,t1,t2,t3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 13/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banccbb (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banccca (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banhbbb (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABFO hn c h dv h2 h3 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhcba (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABFO hn c h dv h2 h3 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhhaa (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctAAAD hn c h dv h0 h2 h3 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctAAAD hn c h dv h0 h2 h3 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
  have bandbba (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandcaa (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  grind only

theorem upper4V {v t0 t1 t2 t3 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (p0 : Five G v a0)
    (nd : [t0,t1,t2,t3].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 13/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banccbb (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banccca (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 3/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctCXA hn c h dv h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctCXA hn c h dv h1 h0 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
  have banhbbb (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABFO hn c h dv h2 h3 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhcba (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABFO hn c h dv h2 h3 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have banhhaa (b0 : 4/2 < price G v t0) (b1 : 4/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctAAAD hn c h dv h0 h2 h3 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
    ·
      rcases r1.more (by linarith only [b1]) with z1|z1|z1
      ·
        exact barOctAAAD hn c h dv h0 h2 h3 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1.low
  have bandbba (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  have bandcaa (b0 : 5/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABEO hn c h dv h2 h3 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1.disc z0
      ·
        exact barOctAAXX hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low z1
  grind only

theorem upper4OO {v t0 t1 t2 t3 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (p0 : Free G v a0)
    (p1 : Free G v a1)
    (nd : [t0,t1,t2,t3].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 12/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have bancbbb (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banccba (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhbba (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have banhcaa (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandbaa (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0 p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper4HH {v t0 t1 t2 t3 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Paid G v a1)
    (nd : [t0,t1,t2,t3].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 10/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banbbba (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbaa (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhaaa (b0 : 4/2 < price G v t0) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper4HL {v t0 t1 t2 t3 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Free G v a1) (_d1 : G.degree a1 = 4)
    (nd : [t0,t1,t2,t3].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 11/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banbbbb (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbba (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banccaa (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhbaa (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandaaa (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper4HV {v t0 t1 t2 t3 a0 a1 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (p0 : Paid G v a0)
    (p1 : Five G v a1)
    (nd : [t0,t1,t2,t3].Nodup)
    (ns : [a0,a1].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 ≤ 11/2 := by
  have r0 := rate hn c h (by omega) (by omega) h0
  have m0 := r0.max
  have r1 := rate hn c h (by omega) (by omega) h1
  have m1 := r1.max
  have r2 := rate hn c h (by omega) (by omega) h2
  have m2 := r2.max
  have r3 := rate hn c h (by omega) (by omega) h3
  have m3 := r3.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at ns
  have banbbbb (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbba (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banccaa (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAABOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhbaa (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandaaa (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAD hn c h dv h1 h2 h3 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAXOO hn c h dv h1 h2 h3 h0 p0.free p1.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper5Zero {v t0 t1 t2 t3 t4 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (h4 : t4 ∈ ts G v)
    (nd : [t0,t1,t2,t3,t4].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    (le4 : price G v t4 ≤ price G v t3)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 + price G v t4 ≤ 14/2 := by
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
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banbbbbb (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) (b4 : 2/2 < price G v t4) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctAABBB hn c h dv h3 h4 h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1 z2
        ·
          exact barOctAAAAX hn c h dv h0 h1 h3 h4 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbbba (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctAABBB hn c h dv h3 h4 h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1 z2
        ·
          exact barOctAAAAX hn c h dv h0 h1 h3 h4 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banccbaa (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAAZZ hn c h dv h2 h3 h0 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhbbaa (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have banhcaaa (b0 : 4/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandbaaa (b0 : 5/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper5H {v t0 t1 t2 t3 t4 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (h4 : t4 ∈ ts G v)
    (p0 : Paid G v a0)
    (nd : [t0,t1,t2,t3,t4].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    (le4 : price G v t4 ≤ price G v t3)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 + price G v t4 ≤ 12/2 := by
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
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banbbbaa (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctAABBB hn c h dv h3 h4 h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1 z2
        ·
          exact barOctAAAAX hn c h dv h0 h1 h3 h4 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbaaa (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h1 h0 p0.free (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhaaaa (b0 : 4/2 < price G v t0) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper5L {v t0 t1 t2 t3 t4 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (h4 : t4 ∈ ts G v)
    (p0 : Free G v a0) (_d0 : G.degree a0 = 4)
    (nd : [t0,t1,t2,t3,t4].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    (le4 : price G v t4 ≤ price G v t3)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 + price G v t4 ≤ 13/2 := by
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
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banbbbba (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctAABBB hn c h dv h3 h4 h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1 z2
        ·
          exact barOctAAAAX hn c h dv h0 h1 h3 h4 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbbaa (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h1 h0 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banccaaa (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h0 h1 p0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhbaaa (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandaaaa (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper5V {v t0 t1 t2 t3 t4 a0 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (h4 : t4 ∈ ts G v)
    (p0 : Five G v a0)
    (nd : [t0,t1,t2,t3,t4].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    (le4 : price G v t4 ≤ price G v t3)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 + price G v t4 ≤ 13/2 := by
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
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banbbbba (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) (b3 : 2/2 < price G v t3) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        rcases r2.one (by linarith only [b2]) with z2|z2
        ·
          exact barOctAABBB hn c h dv h3 h4 h0 h1 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0 z1 z2
        ·
          exact barOctAAAAX hn c h dv h0 h1 h3 h4 h2 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z2
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbbaa (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.one (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h1 h0 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1 z0
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banccaaa (b0 : 3/2 < price G v t0) (b1 : 3/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      rcases r1.half (by linarith only [b1]) with z1|z1
      ·
        exact barOctAABCO hn c h dv h2 h3 h0 h1 p0.toFree (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc z1
      ·
        exact barOctAAAAX hn c h dv h0 h2 h3 h4 h1 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z1
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhbaaa (b0 : 4/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  have bandaaaa (b0 : 5/2 < price G v t0) : False := by
    rcases r0.very (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

theorem upper6Zero {v t0 t1 t2 t3 t4 t5 : Fin n} (dv : G.degree v = 8)
    (h0 : t0 ∈ ts G v)
    (h1 : t1 ∈ ts G v)
    (h2 : t2 ∈ ts G v)
    (h3 : t3 ∈ ts G v)
    (h4 : t4 ∈ ts G v)
    (h5 : t5 ∈ ts G v)
    (nd : [t0,t1,t2,t3,t4,t5].Nodup)
    (le1 : price G v t1 ≤ price G v t0)
    (le2 : price G v t2 ≤ price G v t1)
    (le3 : price G v t3 ≤ price G v t2)
    (le4 : price G v t4 ≤ price G v t3)
    (le5 : price G v t5 ≤ price G v t4)
    : price G v t0 + price G v t1 + price G v t2 + price G v t3 + price G v t4 + price G v t5 ≤ 14/2 := by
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
  have r5 := rate hn c h (by omega) (by omega) h5
  have m5 := r5.max
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nd
  have banbbbaaa (b0 : 2/2 < price G v t0) (b1 : 2/2 < price G v t1) (b2 : 2/2 < price G v t2) : False := by
    rcases r0.one (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAAAB hn c h dv h1 h2 h3 h4 h5 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have bancbaaaa (b0 : 3/2 < price G v t0) (b1 : 2/2 < price G v t1) : False := by
    rcases r0.half (by linarith only [b0]) with z0|z0
    ·
      exact barOctAAAAAB hn c h dv h1 h2 h3 h4 h5 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.disc
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0
  have banhaaaaa (b0 : 4/2 < price G v t0) : False := by
    rcases r0.more (by linarith only [b0]) with z0|z0|z0
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
    ·
      exact barOctAAAAX hn c h dv h1 h2 h3 h4 h0 (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]; grind) z0.low
  grind only

end NineQuarters.Rule.Eight
