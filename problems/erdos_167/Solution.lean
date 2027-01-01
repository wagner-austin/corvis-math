module

public import problems.erdos_167.Statement

namespace Erdos167
namespace Graph

variable {V : Type} [DecidableEq V] {G : Graph V} {P Q R : Family V}
  {A B C D : Finset (Sym2 V)} {x y z a b c w v : V}

theorem rot (x y z : V) : tri x y z = tri y z x := by
  ext e
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem flip (x y z : V) : tri x y z = tri y x z := by
  ext e
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  rw [Sym2.eq_swap (a := x) (b := y), Sym2.eq_swap (a := z) (b := x),
    Sym2.eq_swap (a := y) (b := z)]
  grind

omit [DecidableEq V] in
theorem free.rev (h : G.free P x y) : G.free P y x :=
  ⟨G.symm h.1, by rw [Sym2.eq_swap]; exact h.2⟩

theorem free.drop (h : G.free P x y) : G.free (P \ R) x y :=
  ⟨h.1, fun T ht => h.2 T (Finset.mem_sdiff.mp ht).1⟩

theorem packing.edge (hp : G.packing P) (ha : A ∈ P) (e : s(x,y) ∈ A) :
    G.edge x y := by
  obtain ⟨u, t, r, ⟨i, j, k⟩, rfl⟩ := hp.1 A ha
  have := G.symm i
  have := G.symm j
  have := G.symm k
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at e
  grind

theorem packing.sides (hp : G.packing P) (ha : tri x y z ∈ P) : G.triangle x y z :=
  ⟨hp.edge ha (by simp [tri]), hp.edge ha (by simp [tri]), hp.edge ha (by simp [tri])⟩

theorem packing.release (hp : G.packing P) (ha : A ∈ P) (hr : A ∈ R)
    (he : s(x,y) ∈ A) : G.free (P \ R) x y := by
  refine ⟨hp.edge ha he, fun T ht e => ?_⟩
  obtain ⟨h, n⟩ := Finset.mem_sdiff.mp ht
  exact n (hp.2 A ha T h _ he e ▸ hr)

def Fit (G : Graph V) (Q : Family V) (A : Finset (Sym2 V)) :=
  ∃ x y z, A = tri x y z ∧ G.free Q x y ∧ G.free Q y z ∧ G.free Q z x

theorem fit (h : G.free Q x y) (k : G.free Q y z) (l : G.free Q z x) :
    G.Fit Q (tri x y z) := ⟨_, _, _, rfl, h, k, l⟩

theorem Fit.extend (h : G.Fit Q A) (d : Disjoint A B) : G.Fit (insert B Q) A := by
  obtain ⟨x, y, z, rfl, i, j, k⟩ := h
  have lift : ∀ {u v}, G.free Q u v → s(u,v) ∈ tri x y z → G.free (insert B Q) u v := by
    intro u v f e
    refine ⟨f.1, fun T ht => ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | m
    · exact Finset.disjoint_left.mp d e
    exact f.2 T m
  exact fit (lift i (by simp [tri])) (lift j (by simp [tri])) (lift k (by simp [tri]))

def Gain (G : Graph V) (Q : Family V) (n : ℕ) := G.packing Q ∧ n ≤ Q.card

theorem Gain.push {n : ℕ} (h : G.Gain Q n) (f : G.Fit Q A) :
    G.Gain (insert A Q) (n + 1) := by
  obtain ⟨x, y, z, rfl, i, j, k⟩ := f
  have sep : ∀ T ∈ Q, ∀ e ∈ tri x y z, e ∉ T := by
    intro T ht e he
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact i.2 T ht
    · exact j.2 T ht
    · exact k.2 T ht
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T ht
    rcases Finset.mem_insert.mp ht with rfl | m
    · exact ⟨_, _, _, ⟨i.1, j.1, k.1⟩, rfl⟩
    exact h.1.1 T m
  · intro S hs T ht e es et
    rcases Finset.mem_insert.mp hs with rfl | s <;>
      rcases Finset.mem_insert.mp ht with rfl | t
    · rfl
    · exact (sep _ t _ es et).elim
    · exact (sep _ s _ et es).elim
    exact h.1.2 S s T t e es et
  · rw [Finset.card_insert_of_notMem (fun m => i.2 _ m (by simp [tri]))]
    exact Nat.add_le_add_right h.2 1

theorem packing.cut (h : G.packing P) (R : Family V) :
    G.Gain (P \ R) (P.card - R.card) :=
  ⟨⟨fun T t => h.1 T (Finset.mem_sdiff.mp t).1,
    fun S s T t => h.2 S (Finset.mem_sdiff.mp s).1 T (Finset.mem_sdiff.mp t).1⟩,
    Finset.le_card_sdiff _ _⟩

theorem maximum.ban2 (m : G.maximum P) {T : Finset (Sym2 V)}
    (a : G.Fit (P \ {T}) A) (b : G.Fit (P \ {T}) B) (ba : Disjoint B A) : False := by
  have g := ((m.1.cut _).push a).push (b.extend ba)
  have h := g.2.trans (m.2 _ g.1)
  rw [Finset.card_singleton] at h
  omega

theorem maximum.ban3 (m : G.maximum P) {T U : Finset (Sym2 V)}
    (a : G.Fit (P \ {T, U}) A) (b : G.Fit (P \ {T, U}) B) (c : G.Fit (P \ {T, U}) C)
    (ba : Disjoint B A) (ca : Disjoint C A) (cb : Disjoint C B) : False := by
  have g := (((m.1.cut _).push a).push (b.extend ba)).push ((c.extend ca).extend cb)
  have h := g.2.trans (m.2 _ g.1)
  have h' := Finset.card_insert_le T {U}
  rw [Finset.card_singleton] at h'
  omega

theorem maximum.ban4 (m : G.maximum P) {T U W : Finset (Sym2 V)}
    (a : G.Fit (P \ {T, U, W}) A) (b : G.Fit (P \ {T, U, W}) B)
    (c : G.Fit (P \ {T, U, W}) C) (d : G.Fit (P \ {T, U, W}) D)
    (ba : Disjoint B A) (ca : Disjoint C A) (cb : Disjoint C B)
    (da : Disjoint D A) (db : Disjoint D B) (dc : Disjoint D C) : False := by
  have g := (((m.1.cut _).push a).push (b.extend ba)).push ((c.extend ca).extend cb)
  have k := g.push (((d.extend da).extend db).extend dc)
  have h := k.2.trans (m.2 _ k.1)
  have h' := Finset.card_insert_le T {U, W}
  have h'' := Finset.card_insert_le U {W}
  rw [Finset.card_singleton] at h''
  omega

omit [DecidableEq V] in
theorem free.excludes (h : G.free P x w) (t : A ∈ P) (e : s(x,y) ∈ A) : w ≠ y :=
  fun he => h.2 A t (he.symm ▸ e)

theorem distinct (k : G.fourFree) (m : G.maximum P) (t : tri x y a ∈ P)
    (i : G.free P x w) (j : G.free P a w) (r : G.privateAt P x y) : False := by
  obtain ⟨v, f, g⟩ := r
  have h := m.1.sides t
  have := G.loopless h.2.1
  have := G.loopless h.1
  have := G.loopless h.2.2
  have := i.excludes (y := y) t (by simp [tri])
  have := f.excludes (y := a) t (by rw [Sym2.eq_swap]; simp [tri])
  have := G.loopless i.1
  have := G.loopless f.1
  have n : w ≠ v := by
    rintro rfl
    exact k _ _ _ _ h i.1 g.1 j.1
  have e := m.1.release t (Finset.mem_singleton_self _) (x := a) (y := x) (by simp [tri])
  have l := m.1.release t (Finset.mem_singleton_self _) (x := x) (y := y) (by simp [tri])
  apply m.ban2 (fit e i.drop j.rev.drop) (fit l g.drop f.rev.drop)
  simp only [tri, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
    Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  grind only

theorem outer (k : G.fourFree) (hp : G.packing P) (t : tri x y a ∈ P)
    (i : c = x ∨ c = y) (j : G.free P c w) (l : G.free P a w)
    (u : A ∈ P) (e : s(x,z) ∈ A) : w ≠ z := by
  rintro rfl
  rcases i with rfl | rfl
  · exact j.2 A u e
  exact k _ _ _ _ (hp.sides t) (hp.edge u e) j.1 l.1

theorem far (hp : G.packing P) (t : tri x y a ∈ P) (u : tri x z b ∈ P)
    (f : G.free P y z) : a ≠ b := by
  rintro rfl
  have e := hp.2 _ t _ u s(a,x) (by simp [tri]) (by simp [tri])
  have i : s(y,a) ∈ tri x z a := e ▸ (show s(y,a) ∈ tri x y a by simp [tri])
  have := G.loopless (hp.sides t).1
  have := G.loopless (hp.sides t).2.2
  have := G.loopless f.1
  have := f.rev.excludes (y := a) u (by simp [tri])
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at i
  grind only

theorem replace (hp : G.packing P) (t : tri x y a ∈ P) (hr : tri x y a ∈ R)
    (i : c = x ∨ c = y) (j : G.free P c w) (l : G.free P a w) :
    G.Fit (P \ R) (tri a c w) := by
  apply fit _ j.drop l.rev.drop
  apply hp.release t hr
  rcases i with rfl | rfl
  · simp [tri]
  rw [Sym2.eq_swap]
  simp [tri]

theorem contact {r : V} (k : G.fourFree) (m : G.maximum P)
    (t : tri x y a ∈ P) (u : tri x z b ∈ P) (f : G.free P y z)
    (i : c = x ∨ c = y) (j : G.free P c w) (l : G.free P a w)
    (p : r = x ∨ r = z) (q : G.free P r v) (s : G.free P b v) :
    c = x ∧ r = x ∧ w = v := by
  by_contra bad
  have h := m.1.sides t
  have g := m.1.sides u
  have := G.loopless h.1
  have := G.loopless h.2.1
  have := G.loopless h.2.2
  have := G.loopless g.1
  have := G.loopless g.2.1
  have := G.loopless g.2.2
  have := G.loopless f.1
  have := f.excludes (y := a) t (by simp [tri])
  have := f.rev.excludes (y := b) u (by simp [tri])
  have := far m.1 t u f
  have := l.excludes (y := x) t (by simp [tri])
  have := s.excludes (y := x) u (by simp [tri])
  have := l.excludes (y := y) t (by rw [Sym2.eq_swap]; simp [tri])
  have := s.excludes (y := z) u (by rw [Sym2.eq_swap]; simp [tri])
  have := outer k m.1 t i j l (z := z) u (by simp [tri])
  have := outer k m.1 t i j l (z := b) u (by rw [Sym2.eq_swap]; simp [tri])
  have := outer k m.1 u p q s (z := y) t (by simp [tri])
  have := outer k m.1 u p q s (z := a) t (by rw [Sym2.eq_swap]; simp [tri])
  let R : Family V := {tri x y a, tri x z b}
  have ht : tri x y a ∈ R := by simp [R]
  have hu : tri x z b ∈ R := by simp [R]
  have d : G.Fit (P \ R) (tri x y z) :=
    fit (m.1.release t ht (by simp [tri])) f.drop
      (m.1.release u hu (by rw [Sym2.eq_swap]; simp [tri]))
  apply m.ban3 d (replace m.1 t ht i j l) (replace m.1 u hu p q s) <;>
    simp only [tri, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] <;> grind only

theorem force (k : G.fourFree) (m : G.maximum P) (t : tri x y a ∈ P)
    (i : c = x ∨ c = y) (j : G.free P c w) (l : G.free P a w)
    (h : G.doubles P x y) :
    c = x ∧ ∃ z b, tri x z b ∈ P ∧ G.free P y z ∧ G.free P b w := by
  obtain ⟨z, b, u, f, o⟩ := h
  obtain ⟨r, p, v, q, s⟩ : ∃ r, (r = x ∨ r = z) ∧ G.privateAt P r b := by
    rcases o with o | o
    · exact ⟨x, .inl rfl, o⟩
    exact ⟨z, .inr rfl, o⟩
  obtain ⟨e, _, rfl⟩ := contact k m t u f i j l p q s
  exact ⟨e, z, b, u, f, s⟩

theorem demand (k : G.fourFree) (m : G.maximum P) (t : tri x y a ∈ P)
    (i : G.free P x w) (j : G.free P a w) (h : G.needed P x y) :
    ∃ z b, tri x z b ∈ P ∧ G.free P y z ∧ G.free P b w := by
  rcases h with h | h | h
  · exact (distinct k m t i j h).elim
  · exact (force k m t (.inl rfl) i j h).2
  have t' : tri y x a ∈ P := by rw [flip]; exact t
  exact (G.loopless (m.1.sides t).1 (force k m t' (.inr rfl) i j h).1).elim

theorem conflict (k : G.fourFree) (m : G.maximum P) (t : tri x y a ∈ P)
    (i : G.free P x w) (j : G.free P a w)
    (h : G.needed P x y) (g : G.needed P a y) : False := by
  have t' : tri a y x ∈ P := by rw [flip, rot, rot]; exact t
  obtain ⟨z, b, u, f, e⟩ := demand k m t i j h
  obtain ⟨v, c, o, l, r⟩ := demand k m t' j i g
  have H := m.1.sides t
  have I := m.1.sides u
  have J := m.1.sides o
  have := G.loopless H.1
  have := G.loopless H.2.1
  have := G.loopless H.2.2
  have := G.loopless I.1
  have := G.loopless I.2.1
  have := G.loopless I.2.2
  have := G.loopless J.1
  have := G.loopless J.2.1
  have := G.loopless J.2.2
  have := G.loopless i.1
  have := G.loopless j.1
  have := G.loopless f.1
  have := G.loopless l.1
  have := far m.1 t u f
  have := far m.1 t' o l
  have := i.excludes (y := y) t (by simp [tri])
  have := i.excludes (y := z) u (by simp [tri])
  have := j.excludes (y := v) o (by simp [tri])
  have := f.excludes (y := a) t (by simp [tri])
  have := l.excludes (y := x) t' (by simp [tri])
  have := f.rev.excludes (y := b) u (by simp [tri])
  have := l.rev.excludes (y := c) o (by simp [tri])
  have zv : z ≠ v := by
    rintro rfl
    exact k _ _ _ _ H I.1 f.1 J.1
  have bc : b ≠ c := by
    rintro rfl
    exact k x a w b ⟨G.symm H.2.2, j.1, G.symm i.1⟩
      (G.symm I.2.2) (G.symm J.2.2) (G.symm e.1)
  let R : Family V := {tri x y a, tri x z b, tri a v c}
  have ht : tri x y a ∈ R := by simp [R]
  have hu : tri x z b ∈ R := by simp [R]
  have ho : tri a v c ∈ R := by simp [R]
  have d : G.Fit (P \ R) (tri x y z) :=
    fit (m.1.release t ht (by simp [tri])) f.drop
      (m.1.release u hu (by rw [Sym2.eq_swap]; simp [tri]))
  have d' : G.Fit (P \ R) (tri a y v) :=
    fit (m.1.release t ht (by rw [Sym2.eq_swap]; simp [tri])) l.drop
      (m.1.release o ho (by rw [Sym2.eq_swap]; simp [tri]))
  apply m.ban4 d d' (replace m.1 u hu (.inl rfl) i e) (replace m.1 o ho (.inl rfl) j r) <;>
    simp only [tri, Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] <;> grind only

end Graph

public theorem local_choice : LocalChoice := by
  intro V _ _ G P k m x a y t h
  obtain ⟨w, i, j⟩ := h
  have t' : tri x y a ∈ P := by rw [Graph.flip, Graph.rot]; exact t
  exact or_iff_not_imp_left.mpr fun hx hy => Graph.conflict k m t' i j (not_not.mp hx) hy

namespace Graph

variable {V : Type} [DecidableEq V] {G : Graph V} {P : Family V}
  {A C : Finset (Sym2 V)} {x y z a : V}

omit [DecidableEq V] in
theorem privateAt.rev (h : G.privateAt P x y) : G.privateAt P y x := by
  obtain ⟨w, i, j⟩ := h
  exact ⟨w, j, i⟩

theorem needed.rev (h : G.needed P x y) : G.needed P y x := by
  rcases h with i | j | k
  · exact .inl i.rev
  · exact .inr (.inr j)
  exact .inr (.inl k)

def Protect (G : Graph V) (P : Family V) (C T : Finset (Sym2 V)) :=
  (∃ e ∈ T, e ∈ C) ∧ ∀ x y, s(x,y) ∈ T → G.needed P x y → s(x,y) ∈ C

theorem protect (n : ¬ G.needed P x y) :
    G.Protect P {s(x,a), s(a,y)} (tri x a y) := by
  refine ⟨⟨s(x,a), by simp [tri], by simp⟩, ?_⟩
  intro u v e h
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at e ⊢
  rcases e with e | e | e
  · exact .inl e
  · exact .inr e
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (n h.rev).elim
  exact (n h).elim

theorem pair (n : ¬ G.needed P x y) :
    ∃ C ⊆ tri x a y, C.card ≤ 2 ∧ G.Protect P C (tri x a y) := by
  refine ⟨_, ?_, ?_, protect n⟩
  · simp [tri]
  have h := Finset.card_insert_le s(x,a) {s(a,y)}
  rw [Finset.card_singleton] at h
  exact h

def Bases (G : Graph V) (P : Family V) :=
  ∀ T ∈ P, ∃ x a y, T = tri x a y ∧ G.privateAt P x a

theorem choosePair [Fintype V] (k : G.fourFree) (m : G.maximum P) (b : G.Bases P)
    (t : A ∈ P) : ∃ C ⊆ A, C.card ≤ 2 ∧ G.Protect P C A := by
  obtain ⟨x, a, y, rfl, f⟩ := b _ t
  rcases local_choice V G P k m x a y t f with i | j
  · exact pair i
  rw [flip]
  exact pair j

theorem packing.valid (hp : G.packing P) (t : A ∈ P) (e : Sym2 V) (he : e ∈ A) :
    ∃ x y, G.edge x y ∧ e = s(x,y) := by
  obtain ⟨x, y, z, ⟨i, j, k⟩, rfl⟩ := hp.1 _ t
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with h | h | h
  · exact ⟨_, _, i, h⟩
  · exact ⟨_, _, j, h⟩
  exact ⟨_, _, k, h⟩

theorem Protect.mono {D : Finset (Sym2 V)} (h : G.Protect P C A) (s : C ⊆ D) :
    G.Protect P D A := by
  obtain ⟨⟨e, t, u⟩, f⟩ := h
  exact ⟨⟨e, t, s u⟩, fun x y t n => s (f x y t n)⟩

theorem assemble [Fintype V] (k : G.fourFree) (m : G.maximum P) (b : G.Bases P)
    (Q : Family V) (sub : Q ⊆ P) :
    ∃ C : Finset (Sym2 V), C.card ≤ 2 * Q.card ∧
      (∀ e ∈ C, ∃ x y, G.edge x y ∧ e = s(x,y)) ∧ ∀ T ∈ Q, G.Protect P C T := by
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | @insert T Q nt ih =>
    have t := sub (Finset.mem_insert_self T Q)
    obtain ⟨D, dt, size, p⟩ := choosePair k m b t
    obtain ⟨C, bound, valid, hit⟩ := ih (fun _ a => sub (Finset.mem_insert_of_mem a))
    refine ⟨D ∪ C, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem nt]
      have := Finset.card_union_le D C
      omega
    · intro e he
      rcases Finset.mem_union.mp he with u | v
      · exact m.1.valid t e (dt u)
      exact valid e v
    intro U hu
    rcases Finset.mem_insert.mp hu with rfl | u
    · exact p.mono Finset.subset_union_left
    exact (hit U u).mono Finset.subset_union_right

theorem owner (b : G.Bases P) (t : A ∈ P) (e : s(x,y) ∈ A)
    (n : ¬ G.privateAt P x y) :
    ∃ z, tri x y z ∈ P ∧ (G.privateAt P x z ∨ G.privateAt P y z) := by
  obtain ⟨u, a, v, rfl, h⟩ := b A t
  simp only [tri, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at e
  rcases e with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
    (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
  · exact (n h).elim
  · exact (n h.rev).elim
  · exact ⟨_, by rw [rot] at t; exact t, .inl h.rev⟩
  · exact ⟨_, by rw [rot] at t; rw [flip]; exact t, .inr h.rev⟩
  · exact ⟨_, by rw [rot, rot] at t; exact t, .inr h⟩
  exact ⟨_, by rw [rot, rot] at t; rw [flip]; exact t, .inl h⟩

theorem splitEdge (P : Family V) (h : G.edge x y) :
    G.free P x y ∨ ∃ A ∈ P, s(x,y) ∈ A := by
  by_cases e : ∃ A ∈ P, s(x,y) ∈ A
  · exact .inr e
  exact .inl ⟨h, fun A t u => e ⟨A, t, u⟩⟩

theorem hit (m : G.maximum P) (b : G.Bases P) (p : ∀ T ∈ P, G.Protect P C T)
    (h : G.triangle x y z) (f : G.free P y z) : ∃ e ∈ tri x y z, e ∈ C := by
  have xy : s(x,y) ∈ tri x y z := by simp [tri]
  have xz : s(x,z) ∈ tri x y z := by rw [Sym2.eq_swap]; simp [tri]
  rcases splitEdge P h.1 with i | ⟨T, t, u⟩
  · rcases splitEdge P (G.symm h.2.2) with j | ⟨U, v, w⟩
    · have g := (show G.Gain P P.card from ⟨m.1, le_rfl⟩).push (fit i f j.rev)
      exact (Nat.not_succ_le_self _ (g.2.trans (m.2 _ g.1))).elim
    exact ⟨_, xz, (p U v).2 _ _ w (.inl ⟨y, i, f.rev⟩)⟩
  rcases splitEdge P (G.symm h.2.2) with j | ⟨U, v, w⟩
  · exact ⟨_, xy, (p T t).2 _ _ u (.inl ⟨z, j, f⟩)⟩
  by_cases r : G.privateAt P x z
  · exact ⟨_, xz, (p U v).2 _ _ w (.inl r)⟩
  obtain ⟨a, o, l⟩ := owner b v w r
  exact ⟨_, xy, (p T t).2 _ _ u (.inr (.inl ⟨z, a, o, f, l⟩))⟩

end Graph

public theorem cover_bound : CoverBound := by
  intro V _ _ G P k m b r
  obtain ⟨C, size, valid, p⟩ := Graph.assemble k m b P (by exact fun _ t => t)
  refine ⟨C, ⟨valid, ?_⟩, size⟩
  intro x y z h
  rcases r x y z h with t | i | j | l
  · exact (p _ t).1
  · rw [Graph.rot, Graph.rot]
    exact Graph.hit m b p ⟨h.2.2, h.1, h.2.1⟩ i
  · exact Graph.hit m b p h j
  rw [Graph.rot]
  exact Graph.hit m b p ⟨h.2.1, h.2.2, h.1⟩ l

end Erdos167
