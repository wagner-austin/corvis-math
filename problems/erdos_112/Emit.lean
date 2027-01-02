import problems.erdos_112.Formula

namespace Ramsey112

structure World where
  last : Nat
  value : Nat → Bool

def Ext (W V : World) : Prop := W.last ≤ V.last ∧ ∀ k ≤ W.last, V.value k = W.value k

theorem Ext.refl (W : World) : Ext W W := ⟨le_refl _, fun _ _ => rfl⟩

theorem Ext.trans {U V W : World} (h : Ext U V) (k : Ext V W) : Ext U W :=
  ⟨h.1.trans k.1, fun i hi => (k.2 i (hi.trans h.1)).trans (h.2 i hi)⟩

def Lit (n : Nat) (x : Int) : Prop := x ≠ 0 ∧ x.natAbs ≤ n

def Val (W : World) (x : Int) (b : Bool) : Prop := Lit W.last x ∧ holds W.value x = b

theorem Val.mono {W V : World} {x : Int} {b : Bool} (h : Val W x b) (e : Ext W V) : Val V x b := by
  refine ⟨⟨h.1.1, h.1.2.trans e.1⟩, ?_⟩
  rw [← h.2]
  unfold holds
  rw [e.2 _ h.1.2]

theorem Val.neg {W : World} {x : Int} {b : Bool} (h : Val W x b) : Val W (-x) (!b) := by
  refine ⟨⟨by simpa using h.1.1, by simpa using h.1.2⟩, ?_⟩
  rw [← h.2]
  have := h.1.1
  unfold holds
  rw [Int.natAbs_neg]
  by_cases h₁ : 0 < x
  · rw [ite_eq_left h₁, ite_eq_right (by omega)]
  · rw [ite_eq_right h₁, ite_eq_left (by omega), Bool.not_not]

def Meets (W : World) (c : List Int) : Prop :=
  (∀ x ∈ c, Lit W.last x) ∧ ∃ x ∈ c, holds W.value x = true

structure Good (W : World) (cs : List (List Int)) : Prop where
  one : W.value 1 = true
  pos : 1 ≤ W.last
  all : ∀ c ∈ cs, Meets W c

theorem Meets.mono {W V : World} {c : List Int} (h : Meets W c) (e : Ext W V) : Meets V c := by
  refine ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans e.1⟩, ?_⟩
  obtain ⟨x, hx, hv⟩ := h.2
  exact ⟨x, hx, (Val.mono ⟨h.1 x hx, hv⟩ e).2⟩

theorem Good.mono {W V : World} {cs : List (List Int)} (h : Good W cs) (e : Ext W V) : Good V cs :=
  ⟨(e.2 1 h.pos).trans h.one, h.pos.trans e.1, fun c hc => (h.all c hc).mono e⟩

def Base (W : World) : Prop := W.value 1 = true ∧ 1 ≤ W.last

theorem Base.mono {W V : World} (h : Base W) (e : Ext W V) : Base V :=
  ⟨(e.2 1 h.2).trans h.1, h.2.trans e.1⟩

theorem Base.yes {W : World} (h : Base W) : Val W 1 true :=
  ⟨⟨by decide, h.2⟩, by simpa [holds] using h.1⟩

theorem Base.no {W : World} (h : Base W) : Val W (-1) false := h.yes.neg

def Wp {β : Type} (m : Emit β) (W : World) (Q : β → World → Prop) : Prop :=
  ∀ cs, Good W cs → ∃ V, Ext W V ∧ (m ⟨W.last, cs⟩).2.last = V.last ∧
    Good V (m ⟨W.last, cs⟩).2.clauses ∧ Q (m ⟨W.last, cs⟩).1 V

theorem Wp.pure {β : Type} {b : β} {W : World} {Q : β → World → Prop} (h : Q b W) :
    Wp (pure b) W Q := fun _ hc => ⟨W, Ext.refl W, rfl, hc, h⟩

theorem Wp.bind {β γ : Type} {m : Emit β} {f : β → Emit γ} {W : World} {P : β → World → Prop}
    {Q : γ → World → Prop} (h : Wp m W P) (k : ∀ b V, Ext W V → P b V → Wp (f b) V Q) :
    Wp (m >>= f) W Q := by
  intro cs hc
  obtain ⟨V, e, hl, hg, hp⟩ := h cs hc
  obtain ⟨U, e', hl', hg', hq⟩ := k _ V e hp _ hg
  have : (m >>= f) ⟨W.last, cs⟩ =
      f (m ⟨W.last, cs⟩).1 ⟨V.last, (m ⟨W.last, cs⟩).2.clauses⟩ := by rw [← hl]; rfl
  rw [this]
  exact ⟨U, e.trans e', hl', hg', hq⟩

theorem Wp.weaken {β : Type} {m : Emit β} {W : World} {P Q : β → World → Prop} (h : Wp m W P)
    (k : ∀ b V, Ext W V → P b V → Q b V) : Wp m W Q := by
  intro cs hc
  obtain ⟨V, e, hl, hg, hp⟩ := h cs hc
  exact ⟨V, e, hl, hg, k _ V e hp⟩

theorem Wp.withBase {β : Type} {m : Emit β} {W : World} {Q : β → World → Prop}
    (h : Base W → Wp m W Q) : Wp m W Q := fun cs hc => h ⟨hc.one, hc.pos⟩ cs hc

def Any : Unit → World → Prop := fun _ _ => True

theorem Wp.optional {β : Type} {c : Prop} [Decidable c] {m : Emit Unit} {k : Unit → Emit β}
    {W : World} {Q : β → World → Prop} (h : c → Wp m W Any) (r : ∀ V, Ext W V → Wp (k ()) V Q) :
    Wp (if c then (do let u ← m; k u) else k ()) W Q := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact (h hc).bind fun _ V e _ => r V e
  · rw [ite_eq_right hc]
    exact r W (Ext.refl W)

theorem wp_fresh (W : World) (b : Bool) : Wp fresh W fun x V => Val V x b := by
  intro cs hc
  let V : World := ⟨W.last + 1, fun k => if k = W.last + 1 then b else W.value k⟩
  have e : Ext W V := ⟨Nat.le_succ _, fun k hk => ite_eq_right (by omega)⟩
  refine ⟨V, e, rfl, hc.mono e, ⟨?_, ?_⟩, ?_⟩
  · show ((W.last + 1 : Nat) : Int) ≠ 0
    omega
  · show ((W.last + 1 : Nat) : Int).natAbs ≤ W.last + 1
    omega
  · show holds V.value ((W.last + 1 : Nat) : Int) = b
    unfold holds
    rw [ite_eq_left (by omega), Int.natAbs_natCast]
    exact ite_eq_left rfl

theorem wp_clause {W : World} {row : List Int} (h : ∀ x ∈ row, Lit W.last x)
    (t : ∃ x ∈ row, Val W x true) : Wp (clause row) W Any := by
  intro cs hc
  unfold clause
  by_cases h₁ : 1 ∈ row
  · simp only [h₁, ite_true]
    exact ⟨W, Ext.refl W, rfl, hc, trivial⟩
  · simp only [h₁, ite_false]
    refine ⟨W, Ext.refl W, rfl, ⟨hc.one, hc.pos, fun c hm => ?_⟩, trivial⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨x, hx, hv⟩ := t
      refine ⟨fun y hy => h y (List.mem_filter.mp hy).1, x, List.mem_filter.mpr ⟨hx, ?_⟩, hv.2⟩
      refine decide_eq_true fun e => ?_
      have := (Base.no ⟨hc.one, hc.pos⟩).2
      rw [← e, hv.2] at this
      exact Bool.false_ne_true this.symm
    · exact hc.all c hm

theorem wp_or {W : World} {l : List (Int × Bool)} (h : ∀ p ∈ l, Val W p.1 p.2)
    (t : ∃ p ∈ l, p.2 = true) : Wp (clause (l.map Prod.fst)) W Any := by
  refine wp_clause (fun x hx => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (h p hp).1
  · obtain ⟨p, hp, ht⟩ := t
    exact ⟨p.1, List.mem_map_of_mem hp, ht ▸ h p hp⟩

theorem wp_one {W : World} {x : Int} (h : Val W x true) : Wp (clause [x]) W Any :=
  wp_or (l := [(x, true)]) (by simpa using h) (by simp)

theorem wp_two {W : World} {x y : Int} {a b : Bool} (hx : Val W x a) (hy : Val W y b)
    (h : (a || b) = true) : Wp (clause [x, y]) W Any :=
  wp_or (l := [(x, a), (y, b)]) (by simp [hx, hy]) (by simpa using h)

theorem wp_three {W : World} {x y z : Int} {a b c : Bool} (hx : Val W x a) (hy : Val W y b)
    (hz : Val W z c) (h : (a || b || c) = true) : Wp (clause [x, y, z]) W Any :=
  wp_or (l := [(x, a), (y, b), (z, c)]) (by simp [hx, hy, hz]) (by simpa [or_assoc] using h)

theorem Val.unique {W : World} {x : Int} {a b : Bool} (h : Val W x a) (k : Val W x b) : a = b :=
  h.2.symm.trans k.2

theorem wp_both {W : World} {x y : Int} {a b : Bool} (hx : Val W x a) (hy : Val W y b) :
    Wp (both x y) W fun z V => Val V z (a && b) := by
  refine Wp.withBase fun base => ?_
  unfold both
  split_ifs with h₁ h₂ h₃
  · refine Wp.pure ?_
    rcases h₁ with rfl | rfl
    · rw [hx.unique base.no]
      exact base.no
    · rw [hy.unique base.no, Bool.and_false]
      exact base.no
  · subst h₂
    rw [hx.unique base.yes]
    exact Wp.pure hy
  · subst h₃
    rw [hy.unique base.yes, Bool.and_true]
    exact Wp.pure hx
  · refine (wp_fresh W (a && b)).bind fun p V e hp => ?_
    refine (wp_two hp.neg (hx.mono e) (by cases a <;> cases b <;> rfl)).bind fun _ V₁ e₁ _ => ?_
    refine (wp_two (hp.neg.mono e₁) (hy.mono (e.trans e₁))
      (by cases a <;> cases b <;> rfl)).bind fun _ V₂ e₂ _ => ?_
    have f := e.trans (e₁.trans e₂)
    refine (wp_three (hp.mono (e₁.trans e₂)) (hx.mono f).neg (hy.mono f).neg
      (by cases a <;> cases b <;> rfl)).bind fun _ V₃ e₃ _ => ?_
    exact Wp.pure (hp.mono (e₁.trans (e₂.trans e₃)))

theorem wp_either {W : World} {x y : Int} {a b : Bool} (hx : Val W x a) (hy : Val W y b) :
    Wp (either x y) W fun z V => Val V z (a || b) := by
  refine (wp_both hx.neg hy.neg).bind fun p V _ hp => Wp.pure ?_
  have := hp.neg
  rwa [show (!(!a && !b)) = (a || b) by cases a <;> cases b <;> rfl] at this

theorem wp_each {α : Type} {f : α → Emit Unit} (l : List α) {W : World}
    (h : ∀ a ∈ l, ∀ V, Ext W V → Wp (f a) V Any) : Wp (each l f) W Any := by
  induction l generalizing W with
  | nil => exact Wp.pure trivial
  | cons a r ih =>
    refine (h a List.mem_cons_self W (Ext.refl W)).bind fun _ V e _ => ?_
    exact ih fun b hb U k => h b (List.mem_cons_of_mem _ hb) U (e.trans k)

theorem wp_gather {α β : Type} {f : α → Emit β} (P : α → β → World → Prop)
    (mono : ∀ a b V U, Ext V U → P a b V → P a b U) (l : List α) {W : World}
    (h : ∀ a ∈ l, ∀ V, Ext W V → Wp (f a) V (P a)) :
    Wp (gather l f) W fun r V => List.Forall₂ (fun a b => P a b V) l r := by
  induction l generalizing W with
  | nil => exact Wp.pure .nil
  | cons a r ih =>
    refine (h a List.mem_cons_self W (Ext.refl W)).bind fun b V e hb => ?_
    refine (ih fun c hc U k => h c (List.mem_cons_of_mem _ hc) U (e.trans k)).bind
      fun s U k hs => Wp.pure (.cons (mono _ _ _ _ k hb) hs)

theorem wp_along {α β : Type} {f : β → α → Emit β} (P : List α → β → World → Prop) (l : List α)
    {b : β} {W : World} (h₀ : P l b W)
    (h : ∀ a r c V, Ext W V → P (a :: r) c V → Wp (f c a) V (P r)) :
    Wp (along l b f) W (P []) := by
  induction l generalizing b W with
  | nil => exact Wp.pure h₀
  | cons a r ih =>
    refine (h a r b W (Ext.refl W) h₀).bind fun c V e hc => ?_
    exact ih hc fun a' r' c' U k => h a' r' c' U (e.trans k)

def Vals (W : World) (l : List Int) (b : List Bool) : Prop := List.Forall₂ (Val W) l b

theorem Vals.mono {W V : World} {l : List Int} {b : List Bool} (h : Vals W l b) (e : Ext W V) :
    Vals V l b := List.Forall₂.imp (fun _ _ k => k.mono e) h

theorem Vals.append {W : World} {l m : List Int} {b c : List Bool} (h : Vals W l b)
    (k : Vals W m c) : Vals W (l ++ m) (b ++ c) := List.rel_append h k

theorem vals_map {α : Type} {W : World} {l : List α} {f : α → Int} {g : α → Bool}
    (h : ∀ a ∈ l, Val W (f a) (g a)) : Vals W (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a r ih => exact .cons (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

def ones (b : List Bool) : Nat := b.count true

def ramp (c : Nat) : Nat → List Bool
  | 0 => [true]
  | k + 1 => decide (k + 1 ≤ c) :: ramp c k

theorem wp_raise {x : Int} {b : Bool} {c : Nat} : ∀ (k : Nat) {W : World} {p : List Int},
    Vals W p (ramp c k) → Val W x b →
      Wp (raise x p) W fun q V => Vals V q (ramp (c + if b then 1 else 0) k)
  | 0, W, p, hp, hx => by
    cases hp with
    | cons h r =>
      cases r
      exact Wp.pure (.cons h .nil)
  | k + 1, W, p, hp, hx => by
    cases hp with
    | @cons a _ q _ ha hr =>
      have hb : ∃ d r, q = d :: r ∧ Val W d (decide (k ≤ c)) := by
        cases k with
        | zero => cases hr with | cons h s => exact ⟨_, _, rfl, by simpa using h⟩
        | succ k => cases hr with | cons h s => exact ⟨_, _, rfl, h⟩
      obtain ⟨d, r, rfl, hd⟩ := hb
      refine (wp_both hd hx).bind fun t V e ht => ?_
      refine (wp_either (ha.mono e) ht).bind fun u V₁ e₁ hu => ?_
      refine (wp_raise k (Vals.mono hr (e.trans e₁)) (hx.mono (e.trans e₁))).bind fun s V₂ e₂ hs => ?_
      refine Wp.pure (.cons ?_ hs)
      have : decide (k + 1 ≤ c + if b then 1 else 0) =
          (decide (k + 1 ≤ c) || decide (k ≤ c) && b) := by
        rw [Bool.eq_iff_iff]
        cases b <;> simp; omega
      rw [this]
      exact hu.mono e₂

theorem vals_start {W : World} (h : Base W) (top : Nat) :
    Vals W (List.replicate top (-1) ++ [1]) (ramp 0 top) := by
  induction top with
  | zero => exact .cons h.yes .nil
  | succ k ih => exact .cons (by simpa using h.no) ih

theorem wp_thresholds {row : List Int} {b : List Bool} (top : Nat) {W : World}
    (h : Vals W row b) : Wp (thresholds row top) W fun p V => Vals V p (ramp (ones b) top) := by
  have key : ∀ (row : List Int) (b : List Bool) (c : Nat) (p : List Int) (W : World),
      Vals W row b → Vals W p (ramp c top) →
        Wp (along row p fun p x => raise x p) W fun q V => Vals V q (ramp (c + ones b) top) := by
    intro row
    induction row with
    | nil =>
      intro b c p W hr hp
      cases hr
      exact Wp.pure hp
    | cons x r ih =>
      intro b c p W hr hp
      cases hr with
      | @cons _ d _ s hx hs =>
        refine (wp_raise top hp hx).bind fun q V e hq => ?_
        refine (ih s _ q V (Vals.mono hs e) hq).weaken fun q' V' _ h => ?_
        have : c + (if d then 1 else 0) + ones s = c + ones (d :: s) := by
          cases d <;> simp [ones] ; omega
        rwa [this] at h
  refine Wp.withBase fun base => ?_
  have := key row b 0 _ W h (vals_start base top)
  rwa [Nat.zero_add] at this

theorem ramp_get {W : World} {c : Nat} : ∀ {top : Nat} {p : List Int}, Vals W p (ramp c top) →
    ∀ {j : Nat}, j ≤ top → Val W (threshold p top j) (decide (j ≤ c))
  | 0, _, h, j, hj => by
    cases h with
    | cons h _ =>
      obtain rfl : j = 0 := by omega
      simpa [threshold] using h
  | top + 1, _, h, j, hj => by
    cases h with
    | cons h r =>
      by_cases e : j = top + 1
      · subst e
        simpa [threshold] using h
      · have := ramp_get r (j := j) (by omega)
        unfold threshold at this ⊢
        rw [show top + 1 - j = (top - j) + 1 by omega, List.getD_cons_succ]
        exact this

theorem count_free {W : World} (base : Base W) {row : List Int} {b : List Bool}
    (h : Vals W row b) : ∃ f, Vals W (row.filter fun x => x ≠ 1 ∧ x ≠ -1) f ∧
      ones b = (row.filter fun x => x = 1).length + ones f := by
  induction h with
  | nil => exact ⟨[], .nil, rfl⟩
  | @cons x a r s hx _ ih =>
    obtain ⟨f, hf, hc⟩ := ih
    by_cases h₁ : x = 1
    · subst h₁
      obtain rfl := hx.unique base.yes
      refine ⟨f, by simpa using hf, ?_⟩
      simp only [ones, List.count_cons_self, decide_true, List.filter_cons_of_pos,
        List.length_cons] at hc ⊢
      omega
    · by_cases h₂ : x = -1
      · subst h₂
        obtain rfl := hx.unique base.no
        refine ⟨f, by simpa using hf, ?_⟩
        simpa [ones] using hc
      · refine ⟨a :: f, ?_, ?_⟩
        · rw [List.filter_cons_of_pos (by simp [h₁, h₂])]
          exact .cons hx hf
        · rw [List.filter_cons_of_neg (by simpa using h₁)]
          cases a <;> simp [ones] at hc ⊢ <;> omega

theorem ones_le {b : List Bool} : ones b ≤ b.length := List.count_le_length

theorem all_false {W : World} {l : List Int} {b : List Bool} (h : Vals W l b) (z : ones b = 0) :
    ∀ x ∈ l, Val W x false := by
  induction h with
  | nil => simp
  | @cons x a r s hx _ ih =>
    cases a
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ih (by simpa [ones] using z) y hy
    · simp [ones] at z

theorem all_true {W : World} {l : List Int} {b : List Bool} (h : Vals W l b)
    (z : ones b = l.length) : ∀ x ∈ l, Val W x true := by
  induction h with
  | nil => simp
  | @cons x a r s hx hr ih =>
    have := ones_le (b := s)
    have hl := List.Forall₂.length_eq hr
    cases a
    · simp [ones] at z this
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact ih (by simpa [ones] using z) y hy

theorem wp_between {row : List Int} {b : List Bool} {low high : Int} {W : World}
    (h : Vals W row b) (hl : low ≤ ones b) (hu : (ones b : Int) ≤ high) :
    Wp (between row low high) W Any := by
  refine Wp.withBase fun base => ?_
  obtain ⟨f, hf, hc⟩ := count_free base h
  have hn := List.Forall₂.length_eq hf
  have hb := ones_le (b := f)
  unfold between
  extract_lets sure free l u
  have hfree : free.length = f.length := hn
  have hsure : (ones b : Int) = sure + ones f := by
    simp only [sure]
    rw [hc]
    push_cast
    rfl
  split_ifs with h₁ h₂ h₃ h₄
  · omega
  · refine wp_each _ fun x hx V e => wp_one ?_
    exact ((all_false hf (by omega) x hx).mono e).neg
  · refine wp_each _ fun x hx V e => wp_one ?_
    exact (all_true hf (by
      show ones f = free.length
      omega) x hx).mono e
  · exact Wp.pure trivial
  · refine (wp_thresholds (u.toNat + 1) hf).bind fun p V e hp => ?_
    refine (wp_one ?_).bind fun _ V₁ e₁ _ => wp_one ?_
    · have := ramp_get hp (j := l.toNat) (by omega)
      rwa [decide_eq_true (by omega)] at this
    · have := ((ramp_get hp (j := u.toNat + 1) le_rfl).mono e₁).neg
      rwa [decide_eq_false (by omega)] at this
  · refine (wp_thresholds (u.toNat + 1) hf).bind fun p V e hp => wp_one ?_
    have := (ramp_get hp (j := u.toNat + 1) le_rfl).neg
    rwa [decide_eq_false (by omega)] at this

end Ramsey112
