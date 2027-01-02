import problems.nine_quarters.Rule
import problems.nine_quarters.Conservation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {u v q : Fin n}

theorem total_charge (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∑ v, finalCharge G v) = ∑ v, initial G v := by
  unfold finalCharge balance3 balance1
  rw [payments_preserve, payments_preserve, payments_preserve, payments_preserve]

theorem share_total {S : Finset (Fin n)} (ne : S.Nonempty) (r : ℚ) :
    (∑ u, share S r u) = r := by
  have nz : (S.card : ℚ) ≠ 0 := by exact_mod_cast ne.card_pos.ne'
  simp only [share, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_div_cancel₀ r nz

theorem gift_bounds (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    0 ≤ gift G v ∧ gift G v ≤ 1 ∧
    (gift G v = 0 ↔ G.degree v < 6) ∧
    (6 ≤ G.degree v → 1/2 ≤ gift G v) := by
  unfold gift
  split_ifs <;> norm_num <;> omega

theorem full_mem (f : fullPayer G v u) : u ∈ payers G v := by
  rcases f with e|⟨_,q,_,e,_⟩ <;> simp [e]

theorem full_unique (f : fullPayer G v u) (g : fullPayer G v q) : u = q := by
  rcases f with e|⟨d,p,dp,e,_⟩
  · exact (mem_singleton.mp (e ▸ full_mem g)).symm
  rcases g with t|⟨l,b,db,t,_⟩
  · have : u ∈ payers G v := by simp [e]
    simpa [t] using this
  have : q ∈ payers G v := by simp [t]
  rw [e,mem_insert,mem_singleton] at this
  grind

theorem three_nonneg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    0 ≤ three G u v := by
  have g := (gift_bounds G u).1
  have t : 0 ≤ ∑ w ∈ payers G v, gift G w := sum_nonneg fun w _ => (gift_bounds G w).1
  unfold three share
  dsimp only
  split_ifs <;> first | positivity | exact add_nonneg g (div_nonneg (by linarith) (by positivity))

theorem three_support (a : 0 < three G u v) : ordinary G v ∧ u ∈ payers G v := by
  by_contra k
  simp [three,k] at a

theorem three_total (o : ordinary G v) (ne : (payers G v).Nonempty) :
    (∑ u, three G u v) = 1 := by
  by_cases f : ∃ p, fullPayer G v p
  · obtain ⟨p,hp⟩ := f
    rw [sum_eq_single p]
    · simp [three,o,full_mem hp,show ∃ p, fullPayer G v p from ⟨_,hp⟩,hp]
    · intro u _ up
      have nh : ¬ fullPayer G v u := fun hu => up (full_unique hu hp)
      simp [three,o,nh,show ∃ p, fullPayer G v p from ⟨_,hp⟩]
    · simp
  let P := payers G v
  let T := ∑ w ∈ P, gift G w
  let Z := P.filter fun w => gift G w = 0
  let R := if Z = ∅ then P else Z
  have sub : R ⊆ P := by unfold R; split <;> simp [Z]
  have rne : R.Nonempty := by
    unfold R
    split
    · exact ne
    · exact ne_empty_iff_nonempty.mp (by assumption)
  rw [← sum_subset (subset_univ P) (fun w _ hw => by simp [three,show w ∉ payers G v from hw])]
  by_cases k : 1 ≤ T
  · calc
      _ = ∑ u ∈ P, gift G u / T := by
        refine sum_congr rfl fun u hu => ?_
        simp [three,o,f,show u ∈ payers G v from hu,show 1 ≤ ∑ w ∈ payers G v, gift G w from k,T,P]
      _ = 1 := by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ (show T ≠ 0 by linarith)
  calc
    _ = ∑ u ∈ P, (gift G u + share R (1-T) u) := by
      refine sum_congr rfl fun u hu => ?_
      simp [three,o,f,show u ∈ payers G v from hu,show ¬ 1 ≤ ∑ w ∈ payers G v, gift G w from k,R,Z,T,P]
    _ = 1 := by
      have eq := sum_subset (subset_univ P) (f := share R (1-T))
        (fun w _ hw => by simp [share,show w ∉ R from fun a => hw (sub a)])
      rw [sum_add_distrib,eq,share_total rne]
      exact add_sub_cancel _ _

theorem three_le_one (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n) :
    three G u v ≤ 1 := by
  by_cases k : 0 < three G u v
  · obtain ⟨o,p⟩ := three_support k
    exact (single_le_sum (f := fun x => three G x v) (fun x _ => three_nonneg G x v)
      (mem_univ u)).trans (three_total o ⟨u,p⟩).le
  · exact le_trans (le_of_not_gt k) zero_le_one

theorem five_request (dq : G.degree q = 5) (a : 0 < three G q v)
    (two : 2 ≤ (payers G v).card) :
    (eligible G v).card ≤ 1 ∧
    ((payers G v).card : ℚ) * three G q v ≤
      1 + (eligible G v).card * (three G q v - 1/2) := by
  obtain ⟨o,p⟩ := three_support a
  have g : gift G q = 0 := (gift_bounds G q).2.2.1.mpr (by omega)
  have nf : ¬ ∃ u, fullPayer G v u := by
    intro f
    have k : ¬ fullPayer G v q := by
      rintro (e|⟨d,_⟩)
      · simp [e] at two
      · omega
    simp [three,f,k] at a
  let P := payers G v
  let Z := P.filter fun w => gift G w = 0
  let T := ∑ w ∈ P, gift G w
  have qz : q ∈ Z := mem_filter.mpr ⟨p,g⟩
  have small : T < 1 := by
    by_contra! k
    simp [three,o,p,nf,show 1 ≤ ∑ w ∈ payers G v, gift G w from k,g] at a
  have bill : three G q v = (1 - T) / Z.card := by
    rw [three,ite_eq_left ⟨o,p⟩,ite_eq_right nf]
    change (if 1 ≤ T then _ else gift G q + share (if Z = ∅ then P else Z) (1-T) q) = _
    rw [ite_eq_right small.not_ge, ite_eq_right (ne_empty_of_mem qz),share,ite_eq_left qz,g,zero_add]
  have nz : (Z.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨q,qz⟩).ne'
  have prod : (Z.card : ℚ) * three G q v = 1 - T := by rw [bill,mul_div_cancel₀ _ nz]
  have count : Z.card + (eligible G v).card = P.card := by
    have eq : Z = P.filter fun w => ¬ 6 ≤ G.degree w := by
      ext w
      simp only [Z,mem_filter,(gift_bounds G w).2.2.1,not_le]
    rw [eq,add_comm]
    exact card_filter_add_card_filter_not _
  have lb : ((eligible G v).card : ℚ) * (1/2) ≤ T := by
    calc
      _ = ∑ _w ∈ eligible G v, (1/2 : ℚ) := by simp
      _ ≤ ∑ w ∈ eligible G v, gift G w := sum_le_sum fun w hw =>
        (gift_bounds G w).2.2.2 (mem_filter.mp hw).2
      _ ≤ T := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => (gift_bounds G w).1)
  constructor
  · have : ((eligible G v).card : ℚ) < 2 := by linarith
    have : (eligible G v).card < 2 := by exact_mod_cast this
    omega
  · change (P.card : ℚ) * _ ≤ _
    rw [← count,Nat.cast_add,add_mul,prod]
    linarith

theorem five_half (dq : G.degree q = 5) (a : 0 < three G q v)
    (two : 2 ≤ (payers G v).card) :
    three G q v ≤ 1/2 ∧
    (1/3 < three G q v → (payers G v).card = 2) ∧
    (1/4 < three G q v → (payers G v).card ≤ 3 ∧
      ((payers G v).card = 3 → eligible G v = ∅)) := by
  obtain ⟨le,b⟩ := five_request dq a two
  have bound (k : ℕ) (h : k ≤ (payers G v).card) :
      (k : ℚ) * three G q v ≤ 1 + (eligible G v).card * (three G q v - 1/2) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) a.le).trans b
  have t := bound 2 two
  rcases (show (eligible G v).card = 0 ∨ (eligible G v).card = 1 by omega) with e|e
  · refine ⟨by norm_num [e] at t; linarith,fun k => ?_,fun k => ⟨?_,fun _ => card_eq_zero.mp e⟩⟩
    · by_contra! r
      have := bound 3 (by omega)
      norm_num [e] at this
      linarith
    · by_contra! r
      have := bound 4 r
      norm_num [e] at this
      linarith
  · have lim (k : 1/4 < three G q v) : (payers G v).card = 2 := by
      by_contra! r
      have := bound 3 (by omega)
      norm_num [e] at this
      linarith
    exact ⟨by norm_num [e] at t; linarith,fun k => lim (by linarith),fun k =>
      ⟨by rw [lim k]; omega,by rw [lim k]; intro h; omega⟩⟩

end NineQuarters.Rule
