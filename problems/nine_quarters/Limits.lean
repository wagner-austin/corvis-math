import problems.nine_quarters.Thresholds

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h
set_option maxHeartbeats 4000000

theorem boundO {v : Fin n} (dv : G.degree v = 8) {s : Finset (Fin n)}
    (ps : ∀ a ∈ s, Free G v a)
    (room : (ts G v).card + s.card ≤ 6) :
    (∑ t ∈ ts G v, price G v t) + s.card ≤ (if s.card = 0 then 7 else 8) := by
  obtain ⟨l,nd,mem,len,bill,cmp⟩ := ordered_prices G v
  have ns := s.nodup_toList
  have sz : s.toList.length = s.card := by simp
  have pa : ∀ a ∈ s.toList, Free G v a := fun a m => ps a (mem_toList.mp m)
  rw [← bill,← sz]
  rw [← len,← sz] at room
  generalize s.toList = y at *
  rcases l with _|⟨t0,l⟩
  ·
    simp only [List.map_nil,List.sum_nil]
    rcases y with _|⟨a0,y⟩
    ·
      norm_num
    rcases y with _|⟨a1,y⟩
    ·
      norm_num
    rcases y with _|⟨a2,y⟩
    ·
      norm_num
    rcases y with _|⟨a3,y⟩
    ·
      norm_num
    rcases y with _|⟨a4,y⟩
    ·
      norm_num
    rcases y with _|⟨a5,y⟩
    ·
      norm_num
    rcases y with _|⟨a6,y⟩
    ·
      norm_num
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t1,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have h0 := mem t0 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a4,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a5,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t2,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      have m1 := (rate hn c h (by omega) (by omega) h1).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      have m1 := (rate hn c h (by omega) (by omega) h1).max
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      have m1 := (rate hn c h (by omega) (by omega) h1).max
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have cost := upper2OOO hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) nd ns (by grind)
      norm_num
      linarith
    rcases y with _|⟨a4,y⟩
    ·
      have cost := upper2OOOO hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) (pa a3 (by simp)) nd ns (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t3,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper3Zero hn c h dv h0 h1 h2 nd (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper3Zero hn c h dv h0 h1 h2 nd (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper3OO hn c h dv h0 h1 h2 (pa a0 (by simp)) (pa a1 (by simp)) nd ns (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have cost := upper3OOO hn c h dv h0 h1 h2 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) nd ns (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t4,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper4Zero hn c h dv h0 h1 h2 h3 nd (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper4Zero hn c h dv h0 h1 h2 h3 nd (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper4OO hn c h dv h0 h1 h2 h3 (pa a0 (by simp)) (pa a1 (by simp)) nd ns (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t5,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    have h4 := mem t4 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper5Zero hn c h dv h0 h1 h2 h3 h4 nd (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper5Zero hn c h dv h0 h1 h2 h3 h4 nd (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t6,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    have h4 := mem t4 (by simp)
    have h5 := mem t5 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper6Zero hn c h dv h0 h1 h2 h3 h4 h5 nd (by grind) (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  simp only [List.length_cons] at room
  omega

theorem boundH {v : Fin n} (dv : G.degree v = 8) {s : Finset (Fin n)}
    (ps : ∀ a ∈ s, Paid G v a)
    (room : (ts G v).card + s.card ≤ 6) :
    (∑ t ∈ ts G v, price G v t) + s.card ≤ (7) := by
  obtain ⟨l,nd,mem,len,bill,cmp⟩ := ordered_prices G v
  have ns := s.nodup_toList
  have sz : s.toList.length = s.card := by simp
  have pa : ∀ a ∈ s.toList, Paid G v a := fun a m => ps a (mem_toList.mp m)
  rw [← bill,← sz]
  rw [← len,← sz] at room
  generalize s.toList = y at *
  rcases l with _|⟨t0,l⟩
  ·
    simp only [List.map_nil,List.sum_nil]
    rcases y with _|⟨a0,y⟩
    ·
      norm_num
    rcases y with _|⟨a1,y⟩
    ·
      norm_num
    rcases y with _|⟨a2,y⟩
    ·
      norm_num
    rcases y with _|⟨a3,y⟩
    ·
      norm_num
    rcases y with _|⟨a4,y⟩
    ·
      norm_num
    rcases y with _|⟨a5,y⟩
    ·
      norm_num
    rcases y with _|⟨a6,y⟩
    ·
      norm_num
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t1,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have h0 := mem t0 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a4,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a5,y⟩
    ·
      have cost := upper1HHHHH hn c h dv h0 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) (pa a3 (by simp)) (pa a4 (by simp)) ns
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t2,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      have m1 := (rate hn c h (by omega) (by omega) h1).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      have m1 := (rate hn c h (by omega) (by omega) h1).max
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper2HH hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) nd ns (by grind)
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have cost := upper2HHH hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) nd ns (by grind)
      norm_num
      linarith
    rcases y with _|⟨a4,y⟩
    ·
      have cost := upper2HHHH hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) (pa a3 (by simp)) nd ns (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t3,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper3Zero hn c h dv h0 h1 h2 nd (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper3H hn c h dv h0 h1 h2 (pa a0 (by simp)) nd (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper3HH hn c h dv h0 h1 h2 (pa a0 (by simp)) (pa a1 (by simp)) nd ns (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have cost := upper3HHH hn c h dv h0 h1 h2 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) nd ns (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t4,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper4Zero hn c h dv h0 h1 h2 h3 nd (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper4H hn c h dv h0 h1 h2 h3 (pa a0 (by simp)) nd (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper4HH hn c h dv h0 h1 h2 h3 (pa a0 (by simp)) (pa a1 (by simp)) nd ns (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t5,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    have h4 := mem t4 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper5Zero hn c h dv h0 h1 h2 h3 h4 nd (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper5H hn c h dv h0 h1 h2 h3 h4 (pa a0 (by simp)) nd (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t6,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    have h4 := mem t4 (by simp)
    have h5 := mem t5 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper6Zero hn c h dv h0 h1 h2 h3 h4 h5 nd (by grind) (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  simp only [List.length_cons] at room
  omega

theorem boundL {v x : Fin n} (dv : G.degree v = 8) {s : Finset (Fin n)}
    (ps : ∀ a ∈ s, Paid G v a)
    (hx : x ∉ s) (vx : Free G v x) (dx : G.degree x = 4)
    (room : (ts G v).card + s.card + 1 ≤ 6) :
    (∑ t ∈ ts G v, price G v t) + s.card ≤ (13/2) := by
  obtain ⟨l,nd,mem,len,bill,cmp⟩ := ordered_prices G v
  have ns := s.nodup_toList
  have sz : s.toList.length = s.card := by simp
  have pa : ∀ a ∈ s.toList, Paid G v a := fun a m => ps a (mem_toList.mp m)
  have nx : x ∉ s.toList := by simpa using hx
  rw [← bill,← sz]
  rw [← len,← sz] at room
  generalize s.toList = y at *
  rcases l with _|⟨t0,l⟩
  ·
    simp only [List.map_nil,List.sum_nil]
    rcases y with _|⟨a0,y⟩
    ·
      norm_num
    rcases y with _|⟨a1,y⟩
    ·
      norm_num
    rcases y with _|⟨a2,y⟩
    ·
      norm_num
    rcases y with _|⟨a3,y⟩
    ·
      norm_num
    rcases y with _|⟨a4,y⟩
    ·
      norm_num
    rcases y with _|⟨a5,y⟩
    ·
      norm_num
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t1,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have h0 := mem t0 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a4,y⟩
    ·
      have cost := upper1HHHHL hn c h dv h0 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) (pa a3 (by simp)) vx dx (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t2,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      have m1 := (rate hn c h (by omega) (by omega) h1).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper2HL hn c h dv h0 h1 (pa a0 (by simp)) vx dx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper2HHL hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) vx dx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have cost := upper2HHHL hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) vx dx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t3,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper3L hn c h dv h0 h1 h2 vx dx nd (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper3HL hn c h dv h0 h1 h2 (pa a0 (by simp)) vx dx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper3HHL hn c h dv h0 h1 h2 (pa a0 (by simp)) (pa a1 (by simp)) vx dx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t4,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper4L hn c h dv h0 h1 h2 h3 vx dx nd (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper4HL hn c h dv h0 h1 h2 h3 (pa a0 (by simp)) vx dx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t5,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    have h4 := mem t4 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper5L hn c h dv h0 h1 h2 h3 h4 vx dx nd (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  simp only [List.length_cons] at room
  omega

theorem boundV {v x : Fin n} (dv : G.degree v = 8) {s : Finset (Fin n)}
    (ps : ∀ a ∈ s, Paid G v a)
    (hx : x ∉ s) (vx : Five G v x)
    (room : (ts G v).card + s.card + 1 ≤ 6) :
    (∑ t ∈ ts G v, price G v t) + s.card ≤ (13/2) := by
  obtain ⟨l,nd,mem,len,bill,cmp⟩ := ordered_prices G v
  have ns := s.nodup_toList
  have sz : s.toList.length = s.card := by simp
  have pa : ∀ a ∈ s.toList, Paid G v a := fun a m => ps a (mem_toList.mp m)
  have nx : x ∉ s.toList := by simpa using hx
  rw [← bill,← sz]
  rw [← len,← sz] at room
  generalize s.toList = y at *
  rcases l with _|⟨t0,l⟩
  ·
    simp only [List.map_nil,List.sum_nil]
    rcases y with _|⟨a0,y⟩
    ·
      norm_num
    rcases y with _|⟨a1,y⟩
    ·
      norm_num
    rcases y with _|⟨a2,y⟩
    ·
      norm_num
    rcases y with _|⟨a3,y⟩
    ·
      norm_num
    rcases y with _|⟨a4,y⟩
    ·
      norm_num
    rcases y with _|⟨a5,y⟩
    ·
      norm_num
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t1,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    have h0 := mem t0 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      norm_num
      linarith
    rcases y with _|⟨a4,y⟩
    ·
      have cost := upper1HHHHV hn c h dv h0 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) (pa a3 (by simp)) vx (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t2,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have m0 := (rate hn c h (by omega) (by omega) h0).max
      have m1 := (rate hn c h (by omega) (by omega) h1).max
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper2HV hn c h dv h0 h1 (pa a0 (by simp)) vx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper2HHV hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) vx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a3,y⟩
    ·
      have cost := upper2HHHV hn c h dv h0 h1 (pa a0 (by simp)) (pa a1 (by simp)) (pa a2 (by simp)) vx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t3,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper3V hn c h dv h0 h1 h2 vx nd (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper3HV hn c h dv h0 h1 h2 (pa a0 (by simp)) vx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a2,y⟩
    ·
      have cost := upper3HHV hn c h dv h0 h1 h2 (pa a0 (by simp)) (pa a1 (by simp)) vx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t4,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper4V hn c h dv h0 h1 h2 h3 vx nd (by grind) (by grind) (by grind)
      norm_num
      linarith
    rcases y with _|⟨a1,y⟩
    ·
      have cost := upper4HV hn c h dv h0 h1 h2 h3 (pa a0 (by simp)) vx nd (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil] at nx ns ⊢; grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  rcases l with _|⟨t5,l⟩
  ·
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil] at cmp
    have h0 := mem t0 (by simp)
    have h1 := mem t1 (by simp)
    have h2 := mem t2 (by simp)
    have h3 := mem t3 (by simp)
    have h4 := mem t4 (by simp)
    rcases y with _|⟨a0,y⟩
    ·
      have cost := upper5V hn c h dv h0 h1 h2 h3 h4 vx nd (by grind) (by grind) (by grind) (by grind)
      norm_num
      linarith
    simp only [List.length_cons,List.length_nil] at room
    omega
  simp only [List.length_cons] at room
  omega

end NineQuarters.Rule.Eight
