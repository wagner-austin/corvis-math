import problems.nine_quarters.Forbid
open SimpleGraph Finset
open scoped Classical
noncomputable section
namespace NineQuarters.Rule
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable {v a t s x y : Fin n}

theorem D.low {k} (d : D G t k) : L G t := by
  obtain ⟨x,_,e,f,_⟩ := d
  exact ⟨_,e,f⟩

theorem J.disc {k} (d : J G t k) : B G t := by
  obtain ⟨x,_,_,m,_⟩ := d
  exact ⟨_,m⟩

theorem Rate.more (r : Rate G v t) (e : 2 < price G v t) :
    D G t 5 ∨ D G t 6 ∨ D G t 7 :=
  (r.two e).imp_right (Or.imp (fun x => x.2.1) And.right)

theorem Rate.very (r : Rate G v t) (e : 5/2 < price G v t) : D G t 5 ∨ D G t 6 :=
  (r.high e).imp_right And.right

theorem Rate.sharp6 (r : Rate G v t) (dv : G.degree v = 6) (l : ¬ L G t) (e : 3/2 ≤ price G v t) :
    C G t ∨ J G t 5 := by
  rcases r.sharp e with f|f|f|⟨e,_⟩|e <;> first | exact .inl f | exact .inr f | contradiction | omega

theorem Rate.sharp7 (r : Rate G v t) (dv : G.degree v = 7) (e : 3/2 ≤ price G v t) :
    C G t ∨ L G t ∨ J G t 5 ∨ J G t 6 := by
  rcases r.sharp e with c|l|j|⟨_,k⟩|d
  · exact .inl c
  · exact .inr (.inl l)
  · exact .inr (.inr (.inl j))
  · exact .inr (.inr (.inr k))
  · omega

theorem ordered_prices (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ t ∈ l, t ∈ ts G v) ∧
      l.length = (ts G v).card ∧
      (l.map (price G v)).sum = ∑ t ∈ ts G v, price G v t ∧
      l.Pairwise (fun x y => price G v y ≤ price G v x) := by
  let R (x y) := decide (price G v y ≤ price G v x)
  let l := (ts G v).toList.mergeSort R
  have p : l.Perm (ts G v).toList := List.mergeSort_perm _ _
  have nd := p.nodup_iff.mpr (nodup_toList _)
  have mem (t) : t ∈ l ↔ t ∈ ts G v := by rw [p.mem_iff,mem_toList]
  have eq : l.toFinset = ts G v := by ext; simp only [List.mem_toFinset,mem]
  refine ⟨l,nd,fun t => (mem t).mp,by simp [p.length_eq],?_,?_⟩
  · rw [← List.sum_toFinset _ nd,eq]
  · have k := List.pairwise_mergeSort (le := R)
      (by simp only [R,decide_eq_true_eq]; intros; exact le_trans (by assumption) (by assumption))
      (by simp only [R,Bool.or_eq_true,decide_eq_true_eq]; exact fun x y => le_total _ _)
      (ts G v).toList
    simpa only [R,decide_eq_true_eq] using k

theorem C.disc (b : C G t) : B G t := by
  obtain ⟨x,_,_,d,_⟩ := b
  exact ⟨x,d⟩

variable (hn : 10 ≤ n) (c : ThreeConnected G) (h : TwoCyclic G)
include hn c h

theorem twin_price (dv : G.degree v = 7) (o : ordinary G a) (va : G.Adj v a)
    (mt : t ∈ ts G v) (ms : s ∈ ts G v) (ne : t ≠ s)
    (rt : Rate G v t) (rs : Rate G v s)
    (pt : 2 < price G v t) (ps : 2 < price G v s) : False := by
  have da := o.1
  have build {t} (m : t ∈ ts G v) (r : Rate G v t) (p : 2 < price G v t) :
      D G t 5 ∨ (¬ twin G v ∧ ∃ b y, arm G v t b y ∧ b ≠ a) := by
    rcases r.two p with k|⟨_,⟨b,y,tb,db,ty,dy⟩,no⟩|⟨high,_⟩
    · exact .inl k
    · obtain ⟨vt,dt⟩ := mem_filter.mp m
      refine .inr ⟨no dv,b,y,⟨dt,db,dy,((mem_neighborFinset ..).mp vt).symm,tb,ty⟩,?_⟩
      rintro rfl
      have := in_ts tb.symm dt
      simp [o.2.2.1] at this
    · omega
  have l : L G t := by
    rcases build mt rt pt with d|⟨_,b,y,g,_⟩
    · exact d.low
    · exact ⟨_,g.2.2.2.2.1,g.2.1⟩
  rcases build mt rt pt with k|⟨no,b,y,g,ba⟩
  · have l' : L G s := by
      rcases build ms rs ps with d|⟨_,u,x,f,_⟩
      · exact d.low
      · exact ⟨_,f.2.2.2.2.1,f.2.1⟩
    exact barSpent7LD hn c h dv o va ms mt (by simp [ne.symm]) l' k
  rcases build ms rs ps with k|⟨_,d,x,f,da'⟩
  · exact barSpent7LD hn c h dv o va mt ms (by simp [ne]) l k
  have dt := g.1
  have ds := f.1
  exact no (twin_forced hn c h dv g f ne va ba.symm da'.symm
    (by grind) (by grind) (by omega)).2.2.2.2

end NineQuarters.Rule
