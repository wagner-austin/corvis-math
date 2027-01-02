import problems.erdos_112.RemovedStatement

namespace Ramsey112.Small

inductive Tree
  | short (x y z : Nat)
  | four (a b c d : Nat)
  | far (v : Nat)
  | close (v : Nat)
  | known (x y : Nat)
  | split (x y : Nat) (none forth back : Tree)

namespace Tree

def at' (x y : Nat) : Nat := 15 * x + y

def set' (m x y : Nat) : Nat := m ||| 1 <<< at' x y

def check : Tree → Nat → Nat → Bool
  | short x y z, a, _ => x < 15 && y < 15 && z < 15 &&
      a.testBit (at' x y) && a.testBit (at' y z) && a.testBit (at' x z)
  | four p q r s, _, n => p < q && q < r && r < s && s < 15 &&
      n.testBit (at' p q) && n.testBit (at' p r) && n.testBit (at' p s) &&
      n.testBit (at' q r) && n.testBit (at' q s) && n.testBit (at' r s)
  | far v, _, n => v < 15 && 8 < (List.range 15).countP fun y => n.testBit (at' v y)
  | close v, a, _ => v < 15 &&
      6 < (List.range 15).countP fun y => a.testBit (at' v y) || a.testBit (at' y v)
  | known x y, _, n => ((x == 1 && y == 7) || (x == 4 && y == 7)) && n.testBit (at' x y)
  | split x y t u v, a, n => x < 15 && y < 15 && x != y &&
      t.check a (set' (set' n x y) y x) && u.check (set' a x y) n && v.check (set' a y x) n

end Tree

open Tree

structure Facts (g : Nat → Nat → Bool) : Prop where
  short : ∀ x < 15, ∀ y < 15, ∀ z < 15, g x y = true → g y z = true → g x z = false
  four : ∀ p q r s, p < q → q < r → r < s → s < 15 →
    ¬ ((g p q = false ∧ g q p = false) ∧ (g p r = false ∧ g r p = false) ∧
      (g p s = false ∧ g s p = false) ∧ (g q r = false ∧ g r q = false) ∧
      (g q s = false ∧ g s q = false) ∧ (g r s = false ∧ g s r = false))
  far : ∀ v < 15, ((List.range 15).countP fun y => y != v && !g v y && !g y v) ≤ 8
  close : ∀ v < 15, ((List.range 15).countP fun y => g v y || g y v) ≤ 6
  first : g 1 7 = true ∨ g 7 1 = true
  second : g 4 7 = true ∨ g 7 4 = true

structure Holds (g : Nat → Nat → Bool) (a n : Nat) : Prop where
  arcs : ∀ x < 15, ∀ y < 15, a.testBit (at' x y) = true → g x y = true
  gaps : ∀ x < 15, ∀ y < 15, n.testBit (at' x y) = true → x ≠ y ∧ g x y = false ∧ g y x = false

theorem bit_set {m x y u v : Nat} (hy : y < 15) (hv : v < 15)
    (h : (set' m x y).testBit (at' u v) = true) : m.testBit (at' u v) = true ∨ (u = x ∧ v = y) := by
  rw [set', Nat.testBit_or, Bool.or_eq_true] at h
  refine h.imp id fun h => ?_
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
  have h : at' x y = at' u v := by simpa using h
  unfold at' at h
  omega

theorem Holds.arc {g : Nat → Nat → Bool} {a n x y : Nat} (h : Holds g a n) (hy : y < 15)
    (e : g x y = true) : Holds g (set' a x y) n :=
  ⟨fun u hu v hv b => (bit_set hy hv b).elim (h.arcs u hu v hv) fun ⟨p, q⟩ => p ▸ q ▸ e, h.gaps⟩

theorem Holds.gap {g : Nat → Nat → Bool} {a n x y : Nat} (h : Holds g a n) (hy : y < 15)
    (ne : x ≠ y) (e : g x y = false) (e' : g y x = false) : Holds g a (set' n x y) :=
  ⟨h.arcs, fun u hu v hv b => (bit_set hy hv b).elim (h.gaps u hu v hv)
    fun ⟨p, q⟩ => by subst p; subst q; exact ⟨ne, e, e'⟩⟩

theorem check_sound {g : Nat → Nat → Bool} (f : Facts g) :
    ∀ (t : Tree) (a n : Nat), Holds g a n → t.check a n = true → False := by
  intro t
  induction t with
  | short x y z =>
    intro a n h c
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, hz⟩, h₁⟩, h₂⟩, h₃⟩ := c
    have := f.short x hx y hy z hz (h.arcs _ hx _ hy h₁) (h.arcs _ hy _ hz h₂)
    rw [h.arcs _ hx _ hz h₃] at this
    exact Bool.noConfusion this
  | four p q r s =>
    intro a n h c
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, c₁⟩, c₂⟩, c₃⟩, c₄⟩, c₅⟩, c₆⟩ := c
    have hr : r < 15 := by omega
    have hq : q < 15 := by omega
    have hp : p < 15 := by omega
    exact f.four p q r s h₁ h₂ h₃ h₄ ⟨(h.gaps _ hp _ hq c₁).2, (h.gaps _ hp _ hr c₂).2,
      (h.gaps _ hp _ h₄ c₃).2, (h.gaps _ hq _ hr c₄).2, (h.gaps _ hq _ h₄ c₅).2,
      (h.gaps _ hr _ h₄ c₆).2⟩
  | far v =>
    intro a n h c
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at c
    have le := List.countP_mono_left (l := List.range 15)
      (p := fun y => n.testBit (at' v y)) (q := fun y => y != v && !g v y && !g y v)
      fun y hy b => by
        obtain ⟨ne, e, e'⟩ := h.gaps v c.1 y (List.mem_range.mp hy) b
        simp [e, e', ne.symm]
    have := f.far v c.1
    omega
  | close v =>
    intro a n h c
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at c
    have le := List.countP_mono_left (l := List.range 15)
      (p := fun y => a.testBit (at' v y) || a.testBit (at' y v)) (q := fun y => g v y || g y v)
      fun y hy b => by
        have hy := List.mem_range.mp hy
        rw [Bool.or_eq_true] at b ⊢
        exact b.imp (h.arcs v c.1 y hy) (h.arcs y hy v c.1)
    have := f.close v c.1
    omega
  | known x y =>
    intro a n h c
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at c
    obtain ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, b⟩ := c
    · obtain ⟨_, e, e'⟩ := h.gaps 1 (by omega) 7 (by omega) b
      rcases f.first with k | k <;> simp_all
    · obtain ⟨_, e, e'⟩ := h.gaps 4 (by omega) 7 (by omega) b
      rcases f.second with k | k <;> simp_all
  | split x y t u v it iu iv =>
    intro a n h c
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at c
    obtain ⟨⟨⟨⟨⟨hx, hy⟩, ne⟩, ct⟩, cu⟩, cv⟩ := c
    rcases e : g x y with _ | _
    · rcases e' : g y x with _ | _
      · exact it _ _ ((h.gap hy ne e e').gap hx ne.symm e' e) ct
      · exact iv _ _ (h.arc hx e') cv
    · exact iu _ _ (h.arc hy e) cu

def knownArcs : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(4,0),(5,0),(6,0),(7,8),(7,9),(10,7),(11,7),(12,13),(13,14),(14,12)]

def knownGaps : List (Nat × Nat) :=
  [(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(0,14),(1,2),(1,3),(2,3),(4,5),(4,6),(5,6),
    (7,12),(7,13),(7,14),(8,9),(10,11)]

def startArcs : Nat := knownArcs.foldl (fun m p => set' m p.1 p.2) 0
def startGaps : Nat := knownGaps.foldl (fun m p => set' (set' m p.1 p.2) p.2 p.1) 0

theorem start {g : Nat → Nat → Bool} (h₁ : ∀ p ∈ knownArcs, g p.1 p.2 = true)
    (h₂ : ∀ p ∈ knownGaps, g p.1 p.2 = false ∧ g p.2 p.1 = false) :
    Holds g startArcs startGaps := by
  have one : ∀ (l : List (Nat × Nat)) (a n : Nat), (∀ p ∈ l, p.2 < 15 ∧ g p.1 p.2 = true) →
      Holds g a n → Holds g (l.foldl (fun m p => set' m p.1 p.2) a) n := by
    intro l
    induction l with
    | nil => intro a n _ h; exact h
    | cons p l ih =>
      intro a n hl h
      have hp := hl p List.mem_cons_self
      exact ih _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (h.arc hp.1 hp.2)
  have two : ∀ (l : List (Nat × Nat)) (a n : Nat),
      (∀ p ∈ l, (p.1 < 15 ∧ p.2 < 15 ∧ p.1 ≠ p.2) ∧ g p.1 p.2 = false ∧ g p.2 p.1 = false) →
      Holds g a n → Holds g a (l.foldl (fun m p => set' (set' m p.1 p.2) p.2 p.1) n) := by
    intro l
    induction l with
    | nil => intro a n _ h; exact h
    | cons p l ih =>
      intro a n hl h
      obtain ⟨⟨hx, hy, ne⟩, e, e'⟩ := hl p List.mem_cons_self
      exact ih _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        ((h.gap hy ne e e').gap hx ne.symm e' e)
  have low : ∀ p ∈ knownArcs, p.2 < 15 := by decide
  have low' : ∀ p ∈ knownGaps, p.1 < 15 ∧ p.2 < 15 ∧ p.1 ≠ p.2 := by decide
  exact two _ _ _ (fun p hp => ⟨low' p hp, h₂ p hp⟩)
    (one _ _ _ (fun p hp => ⟨low p hp, h₁ p hp⟩)
      ⟨fun _ _ _ _ b => by simp at b, fun _ _ _ _ b => by simp at b⟩)

end Ramsey112.Small
