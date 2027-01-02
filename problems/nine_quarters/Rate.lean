import problems.nine_quarters.Big
open SimpleGraph Finset
open scoped Classical
noncomputable section

namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v a t u x y z : Fin n}

def price (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v t : Fin n) : ℚ :=
  ∑ w, if outside G w then atT G t v w else 0

def Discount (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t x : Fin n) :=
  G.Adj t x ∧ G.degree x = 5 ∧ ∃ s, t ≠ s ∧ G.Adj x s ∧ G.degree s = 3
def B (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) :=
  ∃ x, Discount G t x
def C (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) :=
  ∃ x y, x ≠ y ∧ Discount G t x ∧ Discount G t y
def J (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) (k : ℕ) :=
  ∃ x y, x ≠ y ∧ Discount G t x ∧ G.Adj t y ∧ G.degree y = k
def L (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) :=
  ∃ x, G.Adj t x ∧ G.degree x = 4
def D (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : Fin n) (k : ℕ) :=
  ∃ x y, G.Adj t x ∧ G.degree x = 4 ∧ G.Adj t y ∧ G.degree y = k

structure Rate (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v t : Fin n) : Prop where
  max : price G v t ≤ 3
  one : 1 < price G v t → B G t ∨ L G t
  sharp : 3/2 ≤ price G v t → C G t ∨ L G t ∨ J G t 5 ∨ (7 ≤ G.degree v ∧ J G t 6) ∨ 8 ≤ G.degree v
  half : 3/2 < price G v t → C G t ∨ L G t
  two : 2 < price G v t → D G t 5 ∨ (7 ≤ G.degree v ∧ D G t 6 ∧
    (G.degree v = 7 → ¬ twin G v)) ∨ (8 ≤ G.degree v ∧ D G t 7)
  high : 5/2 < price G v t → D G t 5 ∨ (8 ≤ G.degree v ∧ D G t 6)

theorem strict_share (d : 6 ≤ G.degree v) (ty : G.Adj t y) (vy : v ≠ y)
    (mx : G.degree v ≤ G.degree y) : share (top G t) (1/2) v < 1/2 := by
  unfold share
  split
  · rename_i p
    have m : y ∈ large G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr ty,by omega⟩
    have q : y ∈ top G t := mem_filter.mpr ⟨m,fun w hw => ((mem_filter.mp p).2 w hw).trans mx⟩
    have sz : (1:ℚ) < (top G t).card := by
      exact_mod_cast one_lt_card.mpr ⟨_,p,_,q,vy⟩
    exact (div_lt_iff₀ (by linarith : (0:ℚ) < (top G t).card)).mpr (by linarith)
  · norm_num

theorem one_discount (d : 6 ≤ G.degree v) (disc : Discount G t x)
    (ty : G.Adj t y) (dy : 5 ≤ G.degree y) (xy : x ≠ y) (vy : v ≠ y)
    (bill : price G v t = 1 + share (top G t) (1/2) v) : Rate G v t := by
  have le : price G v t ≤ 3/2 := by
    rw [bill]
    linarith [share_le (S := top G t) (u := v) (show (0:ℚ) ≤ 1/2 by norm_num)]
  refine ⟨by linarith,fun _ => .inl ⟨x,disc⟩,?_,by intro; linarith,by intro; linarith,
    by intro; linarith⟩
  intro bound
  have lt : G.degree y < G.degree v := by
    by_contra! ge
    linarith [strict_share d ty vy ge]
  by_cases k : G.degree y = 5
  · exact .inr (.inr (.inl ⟨x,y,xy,disc,ty,k⟩))
  by_cases k' : G.degree y = 6
  · exact .inr (.inr (.inr (.inl ⟨by omega,x,y,xy,disc,ty,k'⟩)))
  exact .inr (.inr (.inr (.inr (by omega))))

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem single_rate (d : 6 ≤ G.degree v) (dt : G.degree t = 3) (tv : G.Adj t v)
    (no : lows G t = ∅) : Rate G v t := by
  obtain ⟨x,y,vx,vy,xy,row⟩ := other_two dt tv
  have tx : G.Adj t x := by rw [← mem_neighborFinset,row]; simp
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have high (u) (tu : G.Adj t u) : 5 ≤ G.degree u := by
    have l := no_adjacent_three (by omega) c h.one dt tu
    have n4 : G.degree u ≠ 4 := fun a => by
      have : u ∈ lows G t := mem_filter.mpr ⟨(mem_neighborFinset ..).mpr tu,a⟩
      simp [no] at this
    omega
  have opt (u) (tu : G.Adj t u) :
      base G u t = 1 ∨ (base G u t = 1/2 ∧ Discount G t u) := by
    have := high _ tu
    by_cases ge : 6 ≤ G.degree u
    · simp [base,tu,ge]
    have e : G.degree u = 5 := by omega
    by_cases k : (ts G u).card = 2
    · obtain ⟨s,m⟩ := card_pos.mp (show 0 < ((ts G u).erase t).card by
        rw [card_erase_of_mem (in_ts tu.symm dt),k]; decide)
      obtain ⟨ne,p⟩ := mem_erase.mp m
      exact Or.inr ⟨by simp [base,tu,e,k],tu,e,s,ne.symm,
        (mem_neighborFinset ..).mp (mem_filter.mp p).1,(mem_filter.mp p).2⟩
    simp [base,tu,e,k]
  have bv : base G v t = 1 := by simp [base,tv,d]
  have bill : price G v t = 1 + share (top G t) (2 - base G x t - base G y t) v := by
    have sum : (∑ w, base G w t) = 1 + base G x t + base G y t := by
      rw [← sum_subset (subset_univ (G.neighborFinset t)) (by
        intro w _ hw
        rw [mem_neighborFinset] at hw
        simp [base,hw]),row,sum_insert (by simp [vx,vy]),sum_pair xy,bv]
      ring
    rw [price,single_neighbour dt no,single,sum,bv]
    congr 2
    ring
  rcases opt _ tx with f|⟨f,b⟩ <;> rcases opt _ ty with g|⟨g,k⟩ <;> rw [f,g] at bill
  · norm_num [share] at bill
    exact ⟨by linarith,by intro; linarith,by intro; linarith,by intro; linarith,
      by intro; linarith,by intro; linarith⟩
  · apply one_discount d k tx (high x tx) xy.symm vx
    convert bill using 3
    norm_num
  · apply one_discount d b ty (high y ty) xy vy
    convert bill using 3
    norm_num
  · have le : price G v t ≤ 2 := by
      rw [bill]
      linarith [share_le (S := top G t) (u := v) (show (0:ℚ) ≤ 2-1/2-1/2 by norm_num)]
    exact ⟨by linarith,fun _ => .inl ⟨x,b⟩,fun _ => .inl ⟨x,y,xy,b,k⟩,
      fun _ => .inl ⟨x,y,xy,b,k⟩,by intro; linarith,by intro; linarith⟩

theorem rate (d : 6 ≤ G.degree v) (dv : G.degree v ≤ 8) (m : t ∈ ts G v) :
    Rate G v t := by
  obtain ⟨vt,dt⟩ := mem_filter.mp m
  have tv := ((mem_neighborFinset ..).mp vt).symm
  by_cases no : lows G t = ∅
  · exact single_rate hn c h d dt tv no
  obtain ⟨a,y,z,low,ta,row,ay,az,yz,ord⟩ := t_row hn c h dt (ne_empty_iff_nonempty.mp no)
  have da := (mem_filter.mp (show a ∈ lows G t by simp [low])).2
  have l : L G t := ⟨a,ta,da⟩
  have ty : G.Adj t y := by rw [← mem_neighborFinset,row]; simp
  have tz : G.Adj t z := by rw [← mem_neighborFinset,row]; simp
  have va : v ≠ a := by grind
  have bill : price G v t =
      if v = y then lowerBill G y z else if v = z then 4 - lowerBill G y z else 0 := by
    unfold price
    simp_rw [pair_eq low row ay az ord]
    exact joint_send ta.ne (three_out dt) (low_out dt da ta)
  have mv := (mem_neighborFinset ..).mpr tv
  simp only [row,mem_insert,mem_singleton] at mv
  rcases mv.resolve_left va with rfl|rfl
  · have le : price G v t ≤ 2 := by
      rw [bill,ite_eq_left rfl]
      unfold lowerBill
      have nn : (0:ℚ) ≤ 1 / (common G v z).card := by positivity
      split_ifs <;> linarith
    exact ⟨by linarith,fun _ => .inr l,fun _ => .inr (.inl l),fun _ => .inr l,
      by intro; linarith,by intro; linarith⟩
  · rw [ite_eq_right yz.symm,ite_eq_left rfl] at bill
    have dy : 5 ≤ G.degree y := by
      have := no_adjacent_three (by omega) c h.one dt ty
      have n4 : G.degree y ≠ 4 := fun f => no_two_four (by omega) h dt ta ty ay da f
      omega
    have le : G.degree y ≤ G.degree v := by unfold ordered at ord; omega
    have yk (k) (e : G.degree y = k) : D G t k := ⟨a,y,ta,da,ty,e⟩
    unfold lowerBill at bill
    rw [ite_eq_right (show ¬ 9 ≤ G.degree v by omega)] at bill
    refine ⟨?_,fun _ => .inr l,fun _ => .inr (.inl l),fun _ => .inr l,?_,?_⟩
    · split_ifs at bill <;> linarith
    · intro gt
      by_cases e : G.degree y = 5
      · exact .inl (yk _ e)
      by_cases f : G.degree y = G.degree v
      · rw [ite_eq_right e,ite_eq_left (.inl f)] at bill
        linarith
      by_cases g : G.degree y = 6
      · refine .inr (.inl ⟨by omega,yk _ g,fun _ tw => ?_⟩)
        simp [g,tw] at bill
        linarith
      exact .inr (.inr ⟨by omega,yk _ (by omega)⟩)
    · intro gt
      by_cases e : G.degree y = 5
      · exact .inl (yk _ e)
      right
      rw [ite_eq_right e] at bill
      split_ifs at bill <;> first | linarith | exact ⟨by omega,yk _ (by omega)⟩

omit hn c h in
theorem bill_sum (d : 6 ≤ G.degree v) :
    (∑ u, one G v u) = ∑ t ∈ ts G v, price G v t := by
  rw [send_one (outside_large d)]
  symm
  apply sum_subset
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  · intro t ht no
    have e : ¬ G.Adj t v := fun tv => no (in_ts tv.symm (mem_filter.mp ht).2)
    simp [price,no_neighbour_send e]

end NineQuarters.Rule
