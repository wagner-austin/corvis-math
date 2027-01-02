import problems.nine_quarters.Debit
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule.Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v x y z t u a b d e f : Fin n}

theorem amount (s : Finset (Fin n)) (v) (le : ∀ a ∈ s, debit G v a ≤ 1) :
    (∑ a ∈ s, debit G v a) ≤ s.card := by
  simpa using sum_le_card_nsmul s (debit G v) 1 le

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem budget (cov : Covered G) (dv : G.degree v = 8) :
    (∑ t ∈ ts G v, price G v t) + (∑ a ∈ spareSet G v, debit G v a) ≤ 7 := by
  let s := spareSet G v
  let P := ∑ t ∈ ts G v, price G v t
  have fr (a) (m : a ∈ s) := spare_mem.mp m
  have unit (a) (m : a ∈ s) := debit_le hn c h cov dv (fr a m).edge
  have seat : s.card ≤ 8 := by
    simpa [dv] using card_le_card (spare_sub (G := G) (v := v))
  have empty (k : ¬ (ts G v).Nonempty) : P = 0 := by
    simp [P,not_nonempty_iff_eq_empty.mp k]
  by_cases g : (ts G v).Nonempty ∨ fullAt G v
  swap
  · have giftV : gift G v = 5/6 := by simp [gift,dv,not_or.mp g |>.1,not_or.mp g |>.2]
    have each (a) (m : a ∈ s) : debit G v a ≤ 5/6 := by
      by_contra! big
      rcases (debit_cases hn c h cov dv (fr a m).edge (by linarith)).2.2 with e|⟨o,k⟩|e
      · linarith
      · have nf : ¬ fullPayer G a v := fun f => g (.inr ⟨a,o,f⟩)
        rw [k,← giftV] at big
        exact big.not_ge (three_le_gift (by omega) nf)
      · exact no_high hn c h cov dv giftV e
    have le := sum_le_card_nsmul s (debit G v) (5/6) each
    rw [nsmul_eq_mul] at le
    have size : (s.card : ℚ) ≤ 8 := by exact_mod_cast seat
    change P + (∑ a ∈ s, debit G v a) ≤ 7
    linarith [empty (not_or.mp g).1]
  have giftV : gift G v = 1/2 := by
    unfold gift
    rw [ite_eq_right (by omega),ite_eq_left dv,ite_eq_left g]
  have coarse : P + s.card ≤ 8 := by
    by_cases ne : (ts G v).Nonempty
    · exact (boundO hn c h dv fr (room hn c h dv ne)).trans (by split <;> norm_num)
    · rw [empty ne,zero_add]
      exact_mod_cast seat
  by_contra! fail
  change 7 < P + (∑ a ∈ s, debit G v a) at fail
  have slack : (∑ a ∈ s, (1 - debit G v a)) < 1 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    linarith
  have nn (a) (m : a ∈ s) : 0 ≤ 1 - debit G v a := sub_nonneg.mpr (unit a m)
  have nz (a) (m : a ∈ s) : debit G v a ≠ 0 := by
    have le := single_le_sum (f := fun a => 1 - debit G v a) nn m
    linarith
  have unique (a) (ma : a ∈ s) (la : debit G v a ≤ 1/2)
      (b) (mb : b ∈ s) (lb : debit G v b ≤ 1/2) (ab : a ≠ b) : False := by
    have sub : ({a,b} : Finset _) ⊆ s := by simp [insert_subset_iff,ma,mb]
    have le := sum_le_sum_of_subset_of_nonneg (f := fun x => 1 - debit G v x)
      sub (fun y k _ => nn y k)
    rw [sum_pair ab] at le
    linarith
  have cheap (a) (m : a ∈ s) (p : ¬ Paid G v a) : debit G v a ≤ 1/2 := by
    rcases (debit_cases hn c h cov dv (fr a m).edge (nz a m)).2.2 with e|⟨o,k⟩|e
    · exact e
    · exact light hn c h cov dv (fr a m) giftV.le p o.1
    obtain ⟨_,size,all⟩ := heavy_four hn c h cov e
    have save (y) (my : y ∈ asking G a) : y ∈ s ∧ debit G v y ≤ 1/2 := by
      obtain ⟨yv,nf⟩ := all y my
      have o := (ask_data my).1
      have free : Free G v y := ⟨yv.symm,o.1.ge,noT o.2.2.1⟩
      exact ⟨spare_mem.mpr free,light hn c h cov dv free giftV.le (fun k => nf k.full) o.1⟩
    obtain ⟨y,my,z,mz,yz⟩ := one_lt_card.mp (show 1 < (asking G a).card by omega)
    exact False.elim (unique y (save y my).1 (save y my).2 z (save z mz).1 (save z mz).2 yz)
  by_cases all : ∀ a ∈ s, Paid G v a
  · have priceBound : P + s.card ≤ 7 := by
      by_cases ne : (ts G v).Nonempty
      · exact boundH hn c h dv all (room hn c h dv ne)
      rw [empty ne,zero_add]
      suffices s.card ≤ 7 by exact_mod_cast this
      by_contra! gt
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
      exact sevenPaid hn c h dv (s := s.erase x) (by rw [card_erase_of_mem hx]; omega)
        (fun u m => all u (mem_erase.mp m).2) (notMem_erase _ _) (fr x hx) (.inl (all x hx).ord.1)
    linarith [amount s v unit]
  push Not at all
  obtain ⟨x,hx,nf⟩ := all
  have ps (a) (m : a ∈ s.erase x) : Paid G v a := by
    obtain ⟨ne,ha⟩ := mem_erase.mp m
    by_contra bad
    exact unique a ha (cheap a ha bad) x hx (cheap x hx nf) ne
  have dx := (debit_cases hn c h cov dv (fr x hx).edge (nz x hx)).2.1
  have fine : P + (s.erase x).card ≤ 13/2 := by
    by_cases ne : (ts G v).Nonempty
    · have room' : (ts G v).card + (s.erase x).card + 1 ≤ 6 := by
        rw [add_assoc,card_erase_add_one hx]
        exact room hn c h dv ne
      rcases dx with l|j
      · exact boundL hn c h dv ps (notMem_erase _ _) (fr x hx) l room'
      · exact boundV hn c h dv ps (notMem_erase _ _) j room'
    have ct : (s.erase x).card ≤ 6 := by
      rw [card_erase_of_mem hx]
      by_contra! gt
      exact sevenPaid hn c h dv (s := s.erase x) (by rw [card_erase_of_mem hx]; omega)
        ps (notMem_erase _ _) (fr x hx) dx
    rw [empty ne,zero_add]
    have le : ((s.erase x).card : ℚ) ≤ 6 := by exact_mod_cast ct
    linarith
  have le := amount (s.erase x) v (fun u m => unit u (mem_erase.mp m).2)
  rw [← add_sum_erase _ _ hx] at fail
  linarith [cheap x hx nf]

end NineQuarters.Rule.Eight

namespace NineQuarters.Rule
open Eight
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem eight_nonneg (cov : Covered G) {v : Fin n} (dv : G.degree v = 8) :
    0 ≤ finalCharge G v := by
  have d : 6 ≤ G.degree v := by omega
  have i := fun u => large_in (G := G) (u := u) d
  have eq : (∑ a ∈ spareSet G v, debit G v a) = ∑ a ∈ G.neighborFinset v, debit G v a := by
    apply sum_subset spare_sub
    intro a m k
    by_contra nz
    exact k (spare_mem.mpr (debit_cases hn c h cov dv ((mem_neighborFinset ..).mp m) nz).1)
  have bound := budget hn c h cov dv
  rw [eq] at bound
  simp only [debit,sum_add_distrib] at bound
  have init : initial G v = 7 := by norm_num [initial,dv]
  simp only [finalCharge,balance3,after,(i _).2.2.1,(i _).2.2.2,sum_const_zero,add_zero,
    balance_eq d,init,three_sum,four_sum]
  linarith [zero_pay hn c h d]

end NineQuarters.Rule
