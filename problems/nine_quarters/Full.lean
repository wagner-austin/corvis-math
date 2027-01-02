import problems.nine_quarters.Halves
import problems.nine_quarters.F3Proof

open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {a v x q : Fin n}

theorem full_three (o : ordinary G a) (f : fullPayer G a v) : three G v a = 1 := by
  have e : ∃ p, fullPayer G a p := ⟨v,f⟩
  simp [three,o,full_mem f,e,f]

theorem full_miss (f : fullPayer G a v) (ax : G.Adj a x) (vx : G.Adj v x) :
    x ∉ payers G a := by
  intro m
  have mv := full_mem f
  have ne := vx.ne.symm
  rcases f with e|⟨dv,q,_,e,k⟩
  · simp [e,ne] at m
  have eq : x = q := by simpa [e,ne] using m
  subst x
  have : v ∈ eligible G q := mem_filter.mpr ⟨payer_move mv vx.symm,by omega⟩
  simp [k] at this

theorem full_no_five (f : fullPayer G a v) (ax : G.Adj a x) (vx : G.Adj v x)
    (dx : G.degree x = 5) (ox : outside G x) (nt : ts G x = ∅) : False :=
  full_miss f ax vx (mem_filter.mpr ⟨(mem_neighborFinset ..).mpr ax,ox,.inl ⟨dx,nt⟩⟩)

theorem three_le_gift (dv : 6 ≤ G.degree v) (nf : ¬ fullPayer G a v) :
    three G v a ≤ gift G v := by
  have g := (gift_bounds G v).2.2.2 dv
  by_cases pos : 0 < three G v a
  swap
  · linarith
  obtain ⟨o,m⟩ := three_support pos
  have single : payers G a ≠ {v} := fun e => nf (.inl e)
  by_cases f : ∃ p, fullPayer G a p
  · simp [three,f,nf] at pos
  let P := payers G a
  let T := ∑ w ∈ P, gift G w
  have le : gift G v ≤ T := single_le_sum (f := fun w => gift G w)
    (fun w _ => (gift_bounds G w).1) m
  rw [three,ite_eq_left ⟨o,m⟩,ite_eq_right f]
  change (if 1 ≤ T then gift G v / T else gift G v +
    share (if P.filter (fun w => gift G w = 0) = ∅ then P else P.filter (fun w => gift G w = 0))
      (1-T) v) ≤ _
  by_cases k : 1 ≤ T
  · rw [ite_eq_left k]
    rw [div_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_right (by linarith) k
  rw [ite_eq_right k]
  by_cases e : P.filter (fun w => gift G w = 0) = ∅
  · exfalso
    apply k
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (P.erase v).card by
      rw [card_pos]
      by_contra no
      apply single
      have em := not_nonempty_iff_eq_empty.mp no
      rcases (erase_eq_empty_iff P v).mp em with q|q
      · have : v ∈ P := m
        simp [q] at this
      · exact q)
    obtain ⟨wv,mw⟩ := mem_erase.mp hw
    have big : 1/2 ≤ gift G w := by
      apply (gift_bounds G w).2.2.2
      by_contra! sm
      have : w ∈ P.filter (fun w => gift G w = 0) :=
        mem_filter.mpr ⟨mw,(gift_bounds G w).2.2.1.mpr sm⟩
      simp [e] at this
    have sub : ({v,w} : Finset (Fin n)) ⊆ P := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact m
      · exact mw
    have := sum_le_sum_of_subset_of_nonneg (f := fun w => gift G w) sub
      (fun w _ _ => (gift_bounds G w).1)
    rw [sum_pair wv.symm] at this
    change _ ≤ T at this
    linarith
  · have no : v ∉ P.filter (fun w => gift G w = 0) :=
      fun m => (ne_of_gt (show 0 < gift G v by linarith)) (mem_filter.mp m).2
    simp [e,share,no]

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G) (cov : Covered G)
include hn c h cov

theorem full_link (dv : 7 ≤ G.degree v) (o : ordinary G a) (f : fullPayer G a v) :
    2 ≤ (G.neighborFinset a ∩ G.neighborFinset v).card ∧
      ∀ x, G.Adj a x → G.Adj v x → Nonpayer G x := by
  refine ⟨?_,fun x ax vx => cov a o x ax (full_miss f ax vx)⟩
  have av := payer_adj (full_mem f)
  have away : ∀ S, Octa G S → a ∉ S := fun S r k => o.2.1 S r (mem_union_left _ k)
  rcases f with e|⟨_,q,dq,e,k⟩
  · exact F2 hn c h o.1 away (noT o.2.2.1) av fun x ax xv =>
      cov a o x ax (by simp [e,xv])
  have mq : q ∈ payers G a := by simp [e]
  have miss : ¬ G.Adj q v := by
    intro qv
    exact full_miss (.inr ⟨dv,q,dq,e,k⟩) (payer_adj mq) qv.symm mq
  have adj := F3 hn c h o.1 away (noT o.2.2.1) av dv (payer_adj mq) dq
    (noT (five_payer dq mq).2) miss fun x ax xq xv => cov a o x ax (by simp [e,xq,xv])
  have sub : G.neighborFinset a \ {q,v} ⊆ G.neighborFinset a ∩ G.neighborFinset v := by
    intro x hx
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or,mem_neighborFinset] at hx
    exact mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hx.1,
      (mem_neighborFinset ..).mpr (adj x hx.1 hx.2.1 hx.2.2).symm⟩
  refine le_trans ?_ (card_le_card sub)
  have qv : q ≠ v := by grind
  have s : ({q,v} : Finset _).card = 2 := by simp [qv]
  have t : (G.neighborFinset a).card ≤ (G.neighborFinset a \ {q,v}).card + ({q,v} : Finset _).card := card_le_card_sdiff_add_card
  rw [card_neighborFinset_eq_degree,o.1,s] at t
  omega

theorem heavy_four (bad : 1/2 < four G v q) :
    G.degree q = 5 ∧ (asking G q).card = 4 ∧
      ∀ a ∈ asking G q, G.Adj a v ∧ ¬ fullPayer G a v := by
  unfold four at bad
  split at bad
  swap
  · norm_num at bad
  rename_i k
  unfold share at bad
  split at bad
  swap
  · norm_num at bad
  rename_i m
  have one : (1:ℚ) ≤ (eligibleTop G q).card := by
    exact_mod_cast (show 1 ≤ (eligibleTop G q).card from card_pos.mpr ⟨v,m⟩)
  rw [lt_div_iff₀ (by linarith)] at bad
  obtain ⟨_,sz,_,links⟩ := C2 hn c h cov k.2.1 (mem_filter.mp m).1 (by linarith)
  refine ⟨k.2.1,sz,fun a ma => ⟨links a ma,fun f => ?_⟩⟩
  have ne := ((payer_adj (mem_filter.mp (mem_filter.mp m).1).1)).ne
  have nf : ¬ fullPayer G a q := fun g => ne (full_unique g f)
  have e : ∃ p, fullPayer G a p := ⟨v,f⟩
  have pos := ask_mem.mp ma
  simp [three,e,nf] at pos

end NineQuarters.Rule
