import Statement

/-!
# Path-Decomposition CNF Bridge for Erdős #583

Once-for-all-inputs Lean 4.33.1 soundness bridge connecting the E3 per-graph path-decomposition
SAT encoding (`encodePathDecompCnf`) to `FCExtracted.Erdos583.IsPathSubgraph` and
`SimpleGraph.IsDecomposition` in the locked #583 vocabulary.

Handles all edge cases directly inside the theorem:
- edgeless graphs (`edges = []`, where the CNF is trivially SAT so `Unsat` is vacuously false),
- isolated vertices (absent from `activeVerts`),
- 1-vertex paths (`Walk.nil` in `D`, which have empty `adjPairs`),
- unused path colors (`D.card < k`).

Universe-polymorphic via `ULift.{u}` so concrete `Fin n` refutations directly prove
`¬ canonicalProp.{u}` across all universes `u`.
-/

namespace PathDecompBridge

open SimpleGraph

/- ## 1. Pure Computable Per-Graph Path-Decomposition CNF Encoder -/

def insertSortedDedup (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x < y then x :: y :: ys
      else if x == y then y :: ys
      else y :: insertSortedDedup x ys

def activeVerts (edges : List (Nat × Nat)) : List Nat :=
  edges.foldl (fun acc e => insertSortedDedup e.2 (insertSortedDedup e.1 acc)) []

def adjList (edges : List (Nat × Nat)) (v : Nat) : List Nat :=
  edges.foldl
    (fun acc e =>
      if e.1 == v then insertSortedDedup e.2 acc
      else if e.2 == v then insertSortedDedup e.1 acc
      else acc)
    []

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

def idxOfNat (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else idxOfNat x ys + 1

def edgeIdxOf (u v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (a, b) :: rest =>
      if (a == u && b == v) || (a == v && b == u) then 0
      else edgeIdxOf u v rest + 1

def arcVar (m c : Nat) (edges : List (Nat × Nat)) (src dst : Nat) : Nat :=
  let eIdx := edgeIdxOf src dst edges
  let rev := if src < dst then 0 else 1
  2 * (c * m + eIdx) + rev

def rankVar (n k m a c vIdx t : Nat) : Nat :=
  2 * k * m + (c * a + vIdx) * (n - 1) + (t - 1)

def hasOutVar (n k m a c vIdx : Nat) : Nat :=
  2 * k * m + k * a * (n - 1) + 3 * (c * a + vIdx)

def hasInVar (n k m a c vIdx : Nat) : Nat :=
  2 * k * m + k * a * (n - 1) + 3 * (c * a + vIdx) + 1

def isStartVar (n k m a c vIdx : Nat) : Nat :=
  2 * k * m + k * a * (n - 1) + 3 * (c * a + vIdx) + 2

abbrev posLit (v : Nat) : Nat × Bool := (v, true)
abbrev negLit (v : Nat) : Nat × Bool := (v, false)

def rangeFrom (start count : Nat) : List Nat :=
  (List.range count).map (fun i => start + i)

def encodeEdgeCoverClauses (k m : Nat) (edges : List (Nat × Nat)) :
    List (Std.Sat.CNF.Clause Nat) :=
  edges.flatMap fun (u, v) =>
    let lits := (List.range k).flatMap fun c =>
      [arcVar m c edges u v, arcVar m c edges v u]
    [lits.map posLit] ++ (pairs lits).map fun (a, b) => [negLit a, negLit b]

abbrev encodeDegClauses (m c : Nat) (edges : List (Nat × Nat)) (av : List Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  av.flatMap fun v =>
    (pairs (adjList edges v)).flatMap fun (u1, u2) =>
      [ [negLit (arcVar m c edges u1 v), negLit (arcVar m c edges u2 v)],
        [negLit (arcVar m c edges v u1), negLit (arcVar m c edges v u2)] ]

abbrev encodeMonoClauses (n k m a c : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  (List.range a).flatMap fun vIdx =>
    (rangeFrom 1 ((n - 1) - 1)).map fun t =>
      [negLit (rankVar n k m a c vIdx (t + 1)), posLit (rankVar n k m a c vIdx t)]

abbrev encodeProgClauses (n k m a c : Nat) (edges : List (Nat × Nat)) (av : List Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  edges.flatMap fun (u, v) =>
    [(u, v), (v, u)].flatMap fun (src, dst) =>
      let avLit := negLit (arcVar m c edges src dst)
      let srcIdx := idxOfNat src av
      let dstIdx := idxOfNat dst av
      [ [avLit, posLit (rankVar n k m a c dstIdx 1)],
        [avLit, negLit (rankVar n k m a c srcIdx (n - 1))] ] ++
      (rangeFrom 1 ((n - 1) - 1)).map fun t =>
        [avLit, negLit (rankVar n k m a c srcIdx t), posLit (rankVar n k m a c dstIdx (t + 1))]

abbrev encodeStartDefClauses (n k m a c : Nat) (edges : List (Nat × Nat)) (av : List Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  av.flatMap fun v =>
    let vIdx := idxOfNat v av
    let nbrs := adjList edges v
    let outArcs := nbrs.map fun w => arcVar m c edges v w
    let inArcs := nbrs.map fun u => arcVar m c edges u v
    let ho := hasOutVar n k m a c vIdx
    let hi := hasInVar n k m a c vIdx
    let st := isStartVar n k m a c vIdx
    (outArcs.map fun x => [negLit x, posLit ho]) ++
    [negLit ho :: outArcs.map posLit] ++
    (inArcs.map fun x => [negLit x, posLit hi]) ++
    [negLit hi :: inArcs.map posLit] ++
    [[negLit ho, posLit hi, posLit st]]

abbrev encodeStartAmoClauses (n k m a c : Nat) : List (Std.Sat.CNF.Clause Nat) :=
  (pairs (List.range a)).map fun (v1, v2) =>
    [negLit (isStartVar n k m a c v1), negLit (isStartVar n k m a c v2)]

def encodeColorClauses (n k m a : Nat) (edges : List (Nat × Nat)) (av : List Nat) (c : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  encodeDegClauses m c edges av ++
  encodeMonoClauses n k m a c ++
  encodeProgClauses n k m a c edges av ++
  encodeStartDefClauses n k m a c edges av ++
  encodeStartAmoClauses n k m a c

def encodePathDecompClauses (n : Nat) (edges : List (Nat × Nat)) (k : Nat) :
    List (Std.Sat.CNF.Clause Nat) :=
  if edges.isEmpty then
    [[(0, true), (0, false)]]
  else
    let av := activeVerts edges
    let m := edges.length
    let a := av.length
    encodeEdgeCoverClauses k m edges ++
      (List.range k).flatMap (encodeColorClauses n k m a edges av)

def encodePathDecompCnf (n : Nat) (edges : List (Nat × Nat)) (k : Nat) : Std.Sat.CNF Nat :=
  ⟨(encodePathDecompClauses n edges k).toArray⟩

/- ## 2. Concrete Graph & Well-Formed Edge List Predicate -/

abbrev ValidEdges (n : Nat) (edges : List (Nat × Nat)) : Prop :=
  edges.Nodup ∧ ∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n

def edgeGraph (n : Nat) (edges : List (Nat × Nat)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/- ## 3. Pure List-Combinatorics Lemmas for Encoder Indices & Path Supports -/

private theorem mem_insertSortedDedup {x y : Nat} {l : List Nat} :
    y ∈ insertSortedDedup x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertSortedDedup]
  | cons z zs ih =>
      unfold insertSortedDedup
      split_ifs with h1 h2
      · simp
      · have hzx : x = z := beq_iff_eq.mp h2
        subst hzx
        simp
      · simp only [List.mem_cons, ih]
        tauto

private theorem pairwise_lt_insertSortedDedup {x : Nat} {l : List Nat}
    (hl : l.Pairwise (· < ·)) : (insertSortedDedup x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertSortedDedup]
  | cons z zs ih =>
      rcases List.pairwise_cons.mp hl with ⟨hz, hzs⟩
      unfold insertSortedDedup
      split_ifs with h1 h2
      · refine List.pairwise_cons.mpr ⟨?_, hl⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h1
        · exact Nat.lt_trans h1 (hz y hy')
      · exact hl
      · refine List.pairwise_cons.mpr ⟨?_, ih hzs⟩
        intro y hy
        rw [mem_insertSortedDedup] at hy
        rcases hy with rfl | hy'
        · have hne : y ≠ z := fun h => h2 (beq_iff_eq.mpr h)
          omega
        · exact hz y hy'

private theorem pairwise_lt_activeVerts (edges : List (Nat × Nat)) :
    (activeVerts edges).Pairwise (· < ·) := by
  unfold activeVerts
  suffices ∀ (es : List (Nat × Nat)) (acc : List Nat),
      acc.Pairwise (· < ·) →
      (es.foldl (fun a e => insertSortedDedup e.2 (insertSortedDedup e.1 a)) acc).Pairwise (· < ·)
    from this edges [] List.Pairwise.nil
  intro es
  induction es with
  | nil => intro acc h; exact h
  | cons e rest ih =>
      intro acc h
      exact ih _ (pairwise_lt_insertSortedDedup (pairwise_lt_insertSortedDedup h))

private theorem nodup_activeVerts (edges : List (Nat × Nat)) : (activeVerts edges).Nodup :=
  (pairwise_lt_activeVerts edges).imp fun h => Nat.ne_of_lt h

private theorem mem_activeVerts (edges : List (Nat × Nat)) (v : Nat) :
    v ∈ activeVerts edges ↔ ∃ e ∈ edges, v = e.1 ∨ v = e.2 := by
  unfold activeVerts
  suffices ∀ (es : List (Nat × Nat)) (acc : List Nat),
      v ∈ es.foldl (fun a e => insertSortedDedup e.2 (insertSortedDedup e.1 a)) acc ↔
      v ∈ acc ∨ ∃ e ∈ es, v = e.1 ∨ v = e.2 by
    simpa using this edges []
  intro es
  induction es with
  | nil => intro acc; simp
  | cons e rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, mem_insertSortedDedup, List.mem_cons, exists_eq_or_imp]
      constructor
      · rintro ((rfl | rfl | ha) | hr)
        · exact Or.inr (Or.inl (Or.inr rfl))
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inl ha
        · exact Or.inr (Or.inr hr)
      · rintro (ha | (rfl | rfl) | hr)
        · exact Or.inl (Or.inr (Or.inr ha))
        · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hr

private theorem pairwise_lt_adjList (edges : List (Nat × Nat)) (v : Nat) :
    (adjList edges v).Pairwise (· < ·) := by
  unfold adjList
  suffices ∀ (es : List (Nat × Nat)) (acc : List Nat),
      acc.Pairwise (· < ·) →
      (es.foldl
        (fun a e =>
          if e.1 == v then insertSortedDedup e.2 a
          else if e.2 == v then insertSortedDedup e.1 a
          else a) acc).Pairwise (· < ·)
    from this edges [] List.Pairwise.nil
  intro es
  induction es with
  | nil => intro acc h; exact h
  | cons e rest ih =>
      intro acc h
      simp only [List.foldl_cons]
      split_ifs
      · exact ih _ (pairwise_lt_insertSortedDedup h)
      · exact ih _ (pairwise_lt_insertSortedDedup h)
      · exact ih _ h

private theorem nodup_adjList (edges : List (Nat × Nat)) (v : Nat) : (adjList edges v).Nodup :=
  (pairwise_lt_adjList edges v).imp fun h => Nat.ne_of_lt h

private theorem mem_adjList {n : Nat} {edges : List (Nat × Nat)} (hE : ValidEdges n edges)
    (v w : Nat) : w ∈ adjList edges v ↔ (v, w) ∈ edges ∨ (w, v) ∈ edges := by
  unfold adjList
  suffices ∀ (es : List (Nat × Nat)) (acc : List Nat),
      (∀ e ∈ es, e.1 < e.2) →
      (w ∈ es.foldl
        (fun a e =>
          if e.1 == v then insertSortedDedup e.2 a
          else if e.2 == v then insertSortedDedup e.1 a
          else a) acc ↔
      w ∈ acc ∨ (v, w) ∈ es ∨ (w, v) ∈ es) by
    simpa using this edges [] (fun e he => (hE.2 e he).1)
  intro es
  induction es with
  | nil => intro acc _; simp
  | cons e rest ih =>
      intro acc hlt
      rcases e with ⟨a, b⟩
      have hab : a < b := hlt (a, b) (List.mem_cons_self ..)
      have hrest : ∀ e' ∈ rest, e'.1 < e'.2 := fun e' he' => hlt e' (List.mem_cons_of_mem _ he')
      simp only [List.foldl_cons]
      split_ifs with h1 h2
      · have hav : a = v := beq_iff_eq.mp h1
        subst hav
        rw [ih _ hrest, mem_insertSortedDedup]
        simp only [List.mem_cons, Prod.mk.injEq, true_and]
        constructor
        · rintro ((rfl | hw) | hr)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inl hw
          · rcases hr with hr | hr
            · exact Or.inr (Or.inl (Or.inr hr))
            · exact Or.inr (Or.inr (Or.inr hr))
        · rintro (hw | (rfl | hr) | (⟨rfl, rfl⟩ | hr))
          · exact Or.inl (Or.inr hw)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl hr)
          · omega
          · exact Or.inr (Or.inr hr)
      · have hbv : b = v := beq_iff_eq.mp h2
        subst hbv
        rw [ih _ hrest, mem_insertSortedDedup]
        simp only [List.mem_cons, Prod.mk.injEq, and_true]
        constructor
        · rintro ((rfl | hw) | hr)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl hw
          · rcases hr with hr | hr
            · exact Or.inr (Or.inl (Or.inr hr))
            · exact Or.inr (Or.inr (Or.inr hr))
        · rintro (hw | (⟨rfl, rfl⟩ | hr) | (rfl | hr))
          · exact Or.inl (Or.inr hw)
          · omega
          · exact Or.inr (Or.inl hr)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr hr)
      · rw [ih _ hrest]
        have ha : a ≠ v := fun h => h1 (beq_iff_eq.mpr h)
        have hb : b ≠ v := fun h => h2 (beq_iff_eq.mpr h)
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (hw | hr | hr)
          · left; exact hw
          · right; left; right; exact hr
          · right; right; right; exact hr
        · rintro (hw | (⟨rfl, rfl⟩ | hr) | (⟨rfl, rfl⟩ | hr))
          · left; exact hw
          · exact absurd rfl ha
          · right; left; exact hr
          · exact absurd rfl hb
          · right; right; exact hr

private theorem mem_pairs {α : Type} {l : List α} {a b : α} (h : (a, b) ∈ pairs l) :
    a ∈ l ∧ b ∈ l ∧ (l.Nodup → a ≠ b) := by
  induction l with
  | nil => simp [pairs] at h
  | cons x xs ih =>
      simp only [pairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h
      rcases h with ⟨y, hy, rfl, rfl⟩ | h'
      · refine ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy, ?_⟩
        intro hnd hab
        subst hab
        exact (List.nodup_cons.mp hnd).1 hy
      · rcases ih h' with ⟨ha, hb, hne⟩
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb,
          fun hnd => hne (List.nodup_cons.mp hnd).2⟩

private theorem mem_rangeFrom {s c t : Nat} : t ∈ rangeFrom s c ↔ s ≤ t ∧ t < s + c := by
  simp only [rangeFrom, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨t - s, by omega, by omega⟩

private theorem idxOfNat_lt {x : Nat} {l : List Nat} (hx : x ∈ l) : idxOfNat x l < l.length := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      unfold idxOfNat
      split_ifs with h
      · exact Nat.zero_lt_succ _
      · have hne : x ≠ y := fun heq => h (beq_iff_eq.mpr heq)
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne
        · exact Nat.succ_lt_succ (ih hx')

private theorem getElem?_idxOfNat {x : Nat} {l : List Nat} (hx : x ∈ l) :
    l[idxOfNat x l]? = some x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
      unfold idxOfNat
      split_ifs with h
      · have hxy : x = y := beq_iff_eq.mp h
        subst hxy
        rfl
      · have hne : x ≠ y := fun heq => h (beq_iff_eq.mpr heq)
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne
        · simpa using ih hx'

private theorem edgeIdxOf_lt {edges : List (Nat × Nat)} {u v : Nat}
    (h : (u, v) ∈ edges ∨ (v, u) ∈ edges) : edgeIdxOf u v edges < edges.length := by
  induction edges with
  | nil => simp at h
  | cons e rest ih =>
      rcases e with ⟨a, b⟩
      unfold edgeIdxOf
      split_ifs with hm
      · exact Nat.zero_lt_succ _
      · rcases h with h | h <;> rcases List.mem_cons.mp h with heq | hr
        · injection heq with h1 h2; subst h1 h2; simp at hm
        · exact Nat.succ_lt_succ (ih (Or.inl hr))
        · injection heq with h1 h2; subst h1 h2; simp at hm
        · exact Nat.succ_lt_succ (ih (Or.inr hr))

private theorem getElem?_edgeIdxOf {n : Nat} {edges : List (Nat × Nat)}
    (hE : ValidEdges n edges) {u v : Nat} (h : (u, v) ∈ edges ∨ (v, u) ∈ edges) :
    edges[edgeIdxOf u v edges]? = some (if u < v then (u, v) else (v, u)) := by
  suffices ∀ es : List (Nat × Nat), (∀ e ∈ es, e.1 < e.2) →
      ((u, v) ∈ es ∨ (v, u) ∈ es) →
      es[edgeIdxOf u v es]? = some (if u < v then (u, v) else (v, u)) from
    this edges (fun e he => (hE.2 e he).1) h
  intro es
  induction es with
  | nil => intro _ hm; simp at hm
  | cons e rest ih =>
      intro hlt hm
      rcases e with ⟨a, b⟩
      have hab : a < b := hlt (a, b) (List.mem_cons_self ..)
      have hrest : ∀ e' ∈ rest, e'.1 < e'.2 := fun e' he' => hlt e' (List.mem_cons_of_mem _ he')
      unfold edgeIdxOf
      by_cases hc : ((a == u && b == v) || (a == v && b == u)) = true
      · rw [if_pos hc]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hab]
        · have hnot : ¬ (b < a) := by omega
          simp [hnot]
      · rw [if_neg hc]
        rcases hm with hm | hm <;> rcases List.mem_cons.mp hm with heq | hr
        · injection heq with h1 h2; subst h1 h2; simp at hc
        · simpa using ih hrest (Or.inl hr)
        · injection heq with h1 h2; subst h1 h2; simp at hc
        · simpa using ih hrest (Or.inr hr)

/- ## 4. Directed Adjacent Pairs of a Simple-Path Support List -/

def adjPairs : List Nat → List (Nat × Nat)
  | x :: y :: rest => (x, y) :: adjPairs (y :: rest)
  | _ => []

private theorem mem_adjPairs_mem {l : List Nat} {x y : Nat} (h : (x, y) ∈ adjPairs l) :
    x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp [adjPairs] at h
  | cons a rest ih =>
      cases rest with
      | nil => simp [adjPairs] at h
      | cons b bs =>
          simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | hr
          · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
          · rcases ih hr with ⟨hx, hy⟩
            exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private theorem idxOfNat_succ_of_mem_adjPairs {l : List Nat} (hnd : l.Nodup) {x y : Nat}
    (h : (x, y) ∈ adjPairs l) : idxOfNat y l = idxOfNat x l + 1 := by
  induction l with
  | nil => simp [adjPairs] at h
  | cons a rest ih =>
      cases rest with
      | nil => simp [adjPairs] at h
      | cons b bs =>
          rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
          simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | hr
          · have hba : y ≠ x := fun heq => ha (heq ▸ List.mem_cons_self ..)
            simp [idxOfNat, hba]
          · rcases mem_adjPairs_mem hr with ⟨hx, hy⟩
            have hxa : x ≠ a := fun heq => ha (heq ▸ hx)
            have hya : y ≠ a := fun heq => ha (heq ▸ hy)
            simp only [idxOfNat, beq_eq_false_iff_ne.mpr hxa, beq_eq_false_iff_ne.mpr hya,
              Bool.false_eq_true, ↓reduceIte]
            exact congrArg Nat.succ (ih hrest hr)

private theorem adjPairs_antisymm {l : List Nat} (hnd : l.Nodup) {x y : Nat}
    (h1 : (x, y) ∈ adjPairs l) (h2 : (y, x) ∈ adjPairs l) : False := by
  have hi1 := idxOfNat_succ_of_mem_adjPairs hnd h1
  have hi2 := idxOfNat_succ_of_mem_adjPairs hnd h2
  omega

private theorem adjPairs_out_unique {l : List Nat} (hnd : l.Nodup) {v u1 u2 : Nat}
    (h1 : (v, u1) ∈ adjPairs l) (h2 : (v, u2) ∈ adjPairs l) : u1 = u2 := by
  have hi1 := idxOfNat_succ_of_mem_adjPairs hnd h1
  have hi2 := idxOfNat_succ_of_mem_adjPairs hnd h2
  have hu1 := (mem_adjPairs_mem h1).2
  have hu2 := (mem_adjPairs_mem h2).2
  have hg1 := getElem?_idxOfNat hu1
  have hg2 := getElem?_idxOfNat hu2
  rw [hi1, ← hi2, hg2] at hg1
  exact Option.some.inj hg1.symm

private theorem adjPairs_in_unique {l : List Nat} (hnd : l.Nodup) {u1 u2 v : Nat}
    (h1 : (u1, v) ∈ adjPairs l) (h2 : (u2, v) ∈ adjPairs l) : u1 = u2 := by
  have hi1 := idxOfNat_succ_of_mem_adjPairs hnd h1
  have hi2 := idxOfNat_succ_of_mem_adjPairs hnd h2
  have heq : idxOfNat u1 l = idxOfNat u2 l := by omega
  have hu1 := (mem_adjPairs_mem h1).1
  have hu2 := (mem_adjPairs_mem h2).1
  have hg1 := getElem?_idxOfNat hu1
  have hg2 := getElem?_idxOfNat hu2
  rw [heq, hg2] at hg1
  exact Option.some.inj hg1.symm

private theorem adjPairs_head_of_no_in {l : List Nat} (hnd : l.Nodup) {v w : Nat}
    (hout : (v, w) ∈ adjPairs l) (hnoin : ∀ u, (u, v) ∉ adjPairs l) : idxOfNat v l = 0 := by
  induction l with
  | nil => simp [adjPairs] at hout
  | cons a rest ih =>
      cases rest with
      | nil => simp [adjPairs] at hout
      | cons b bs =>
          rcases List.nodup_cons.mp hnd with ⟨ha, hrest⟩
          simp only [adjPairs, List.mem_cons, Prod.mk.injEq] at hout
          rcases hout with ⟨rfl, rfl⟩ | hr
          · simp [idxOfNat]
          · have hv_ne_b : v ≠ b := by
              rintro rfl
              exact hnoin a (by simp [adjPairs])
            have h0 := ih hrest hr (fun u hu => hnoin u (by simp [adjPairs, hu]))
            have hv_mem := (mem_adjPairs_mem hr).1
            have hvb_eq : idxOfNat v (b :: bs) = 0 := h0
            simp only [idxOfNat] at hvb_eq
            split_ifs at hvb_eq with hbv
            · exact absurd (beq_iff_eq.mp hbv) hv_ne_b

private theorem adjPairs_unique_start {l : List Nat} (hnd : l.Nodup) {v1 w1 v2 w2 : Nat}
    (h1 : (v1, w1) ∈ adjPairs l) (hn1 : ∀ u, (u, v1) ∉ adjPairs l)
    (h2 : (v2, w2) ∈ adjPairs l) (hn2 : ∀ u, (u, v2) ∉ adjPairs l) : v1 = v2 := by
  have hi1 := adjPairs_head_of_no_in hnd h1 hn1
  have hi2 := adjPairs_head_of_no_in hnd h2 hn2
  have hg1 := getElem?_idxOfNat (mem_adjPairs_mem h1).1
  have hg2 := getElem?_idxOfNat (mem_adjPairs_mem h2).1
  rw [hi1] at hg1
  rw [hi2] at hg2
  rw [hg1] at hg2
  exact Option.some.inj hg2

private theorem mem_edgeSet_walk_iff_adjPairs {n : Nat} {G : SimpleGraph (Fin n)}
    {s t : Fin n} (p : G.Walk s t) (x y : Fin n) :
    Sym2.mk x y ∈ p.edgeSet ↔
      (x.val, y.val) ∈ adjPairs (p.support.map Fin.val) ∨
      (y.val, x.val) ∈ adjPairs (p.support.map Fin.val) := by
  induction p with
  | nil => simp [adjPairs, SimpleGraph.Walk.edgeSet]
  | @cons a b c hadj rest ih =>
      have hsup : (SimpleGraph.Walk.cons hadj rest).support.map Fin.val =
          a.val :: b.val :: (rest.support.tail.map Fin.val) := by
        cases rest <;> rfl
      have hrest_sup : rest.support.map Fin.val = b.val :: (rest.support.tail.map Fin.val) := by
        cases rest <;> rfl
      rw [SimpleGraph.Walk.edgeSet_cons, Set.mem_insert_iff, ih, hsup, adjPairs, ← hrest_sup]
      simp only [List.mem_cons, Prod.mk.injEq, Sym2.eq_iff, Fin.ext_iff]
      tauto

/- ## 5. Satisfying Assignment Construction from Any `≤ k` Path Decomposition -/

private theorem eval_clause_of_mem {a : Nat → Bool} {cl : Std.Sat.CNF.Clause Nat}
    {lit : Nat × Bool} (hmem : lit ∈ cl) (heval : a lit.1 = lit.2) : cl.eval a = true := by
  rw [Std.Sat.CNF.Clause.eval, List.any_eq_true]
  exact ⟨lit, hmem, beq_iff_eq.mpr heval⟩

private theorem eval_cnf_of_forall {a : Nat → Bool} {cs : List (Std.Sat.CNF.Clause Nat)}
    (h : ∀ cl ∈ cs, cl.eval a = true) : (Std.Sat.CNF.mk cs.toArray).eval a = true := by
  rw [Std.Sat.CNF.eval, Array.all_eq_true]
  intro i hi
  have hmem : cs.toArray[i] ∈ cs := List.mem_toArray.mp (Array.getElem_mem hi)
  exact h _ hmem

/-- Once-for-all-inputs soundness of the E3 per-graph path-decomposition CNF on `Fin n`. -/
theorem no_path_decomp_of_cnf_unsat
    (n k : Nat)
    (edges : List (Nat × Nat))
    (hEdges : ValidEdges n edges)
    (hUnsat : (encodePathDecompCnf n edges k).Unsat) :
    ¬ ∃ D : Finset (edgeGraph n edges).Subgraph,
        (∀ H ∈ D, FCExtracted.Erdos583.IsPathSubgraph H) ∧
        SimpleGraph.IsDecomposition (edgeGraph n edges) D ∧
        D.card ≤ k := by
  classical
  rintro ⟨D, hPaths, hDecomp, hCard⟩
  by_cases hempty : edges.isEmpty
  · have hsat : (encodePathDecompCnf n edges k).eval (fun _ => true) = true := by
      simp [encodePathDecompCnf, encodePathDecompClauses, hempty, Std.Sat.CNF.eval,
        Std.Sat.CNF.Clause.eval]
    have hfalse := hUnsat (fun _ => true)
    rw [hsat] at hfalse
    cases hfalse
  · have hEdgesNE : edges ≠ [] := by
      intro hnil
      subst hnil
      simp at hempty
    have hNge2 : 2 ≤ n := by
      cases edges with
      | nil => exact absurd rfl hEdgesNE
      | cons e _ =>
          have he := hEdges.2 e (List.mem_cons_self ..)
          omega
    let av := activeVerts edges
    let m := edges.length
    let a := av.length
    let rl := n - 1
    have hrl : 1 ≤ rl := by omega
    have hm_pos : 0 < m := List.length_pos_of_ne_nil hEdgesNE
    have ha_pos : 0 < a := by
      cases edges with
      | nil => exact absurd rfl hEdgesNE
      | cons e _ =>
          have hmem : e.1 ∈ av := (mem_activeVerts _ _).mpr ⟨e, List.mem_cons_self .., Or.inl rfl⟩
          exact List.length_pos_of_mem hmem
    -- Extract one concrete path support list per color `c : Nat` (empty for unused colors `c ≥ D.card`).
    let colorSubgraph (c : Nat) : Option { H // H ∈ D } :=
      if hc : c < D.card then some (D.equivFin.symm ⟨c, hc⟩) else none
    let pathList (c : Nat) : List Nat :=
      match colorSubgraph c with
      | none => []
      | some Hs =>
          let ex := hPaths Hs.1 Hs.2
          let u := Classical.choose ex
          let ex1 := Classical.choose_spec ex
          let v := Classical.choose ex1
          let ex2 := Classical.choose_spec ex1
          let p := Classical.choose ex2
          p.support.map Fin.val
    have hPathNodup : ∀ c, (pathList c).Nodup := by
      intro c
      dsimp only [pathList]
      cases hcs : colorSubgraph c with
      | none => exact List.nodup_nil
      | some Hs =>
          have hp := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hPaths Hs.1 Hs.2)))).1
          exact hp.support_nodup.map Fin.val_injective
    have hPathLen : ∀ c, (pathList c).length ≤ n := by
      intro c
      dsimp only [pathList]
      cases hcs : colorSubgraph c with
      | none => exact Nat.zero_le n
      | some Hs =>
          have hp := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hPaths Hs.1 Hs.2)))).1
          let p := Classical.choose (Classical.choose_spec (Classical.choose_spec (hPaths Hs.1 Hs.2)))
          calc (p.support.map Fin.val).length
              = p.support.length := List.length_map _
            _ = p.support.toFinset.card := (List.toFinset_card_of_nodup hp.support_nodup).symm
            _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
    have hPathEdgeIff : ∀ (c : Nat) (hc : c < D.card) (x y : Fin n),
        Sym2.mk x y ∈ (D.equivFin.symm ⟨c, hc⟩).1.edgeSet ↔
          (x.val, y.val) ∈ adjPairs (pathList c) ∨ (y.val, x.val) ∈ adjPairs (pathList c) := by
      intro c hc x y
      dsimp only [pathList, colorSubgraph]
      rw [dif_pos hc]
      let Hs := D.equivFin.symm ⟨c, hc⟩
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hPaths Hs.1 Hs.2)))
      rw [hspec.2, SimpleGraph.Walk.edgeSet_toSubgraph]
      exact mem_edgeSet_walk_iff_adjPairs _ x y
    have hPathArcImpliesEdge : ∀ c x y, (x, y) ∈ adjPairs (pathList c) →
        (x, y) ∈ edges ∨ (y, x) ∈ edges := by
      intro c x y hxy
      by_cases hc : c < D.card
      · have hxlt : x < n := by
          dsimp only [pathList, colorSubgraph] at hxy
          rw [dif_pos hc] at hxy
          have hm := (mem_adjPairs_mem hxy).1
          rcases List.mem_map.mp hm with ⟨fx, _, rfl⟩
          exact fx.isLt
        have hylt : y < n := by
          dsimp only [pathList, colorSubgraph] at hxy
          rw [dif_pos hc] at hxy
          have hm := (mem_adjPairs_mem hxy).2
          rcases List.mem_map.mp hm with ⟨fy, _, rfl⟩
          exact fy.isLt
        have hinH : Sym2.mk ⟨x, hxlt⟩ ⟨y, hylt⟩ ∈ (D.equivFin.symm ⟨c, hc⟩).1.edgeSet :=
          (hPathEdgeIff c hc ⟨x, hxlt⟩ ⟨y, hylt⟩).mpr (Or.inl hxy)
        have hinG : Sym2.mk ⟨x, hxlt⟩ ⟨y, hylt⟩ ∈ (edgeGraph n edges).edgeSet :=
          (D.equivFin.symm ⟨c, hc⟩).1.edgeSet_subset hinH
        rw [SimpleGraph.mem_edgeSet] at hinG
        exact hinG.2
      · dsimp only [pathList, colorSubgraph] at hxy
        rw [dif_neg hc] at hxy
        simp [adjPairs] at hxy
    have hPathNoneEmpty : ∀ c, ¬ (c < D.card) → adjPairs (pathList c) = [] := by
      intro c hc
      dsimp only [pathList, colorSubgraph]
      rw [dif_neg hc]
      rfl
    -- Construct the satisfying assignment by decoding the 3 disjoint variable blocks.
    let hasDirEdge (c src dst : Nat) : Bool := decide ((src, dst) ∈ adjPairs (pathList c))
    let hasOutB (c v : Nat) : Bool := decide (∃ w, (v, w) ∈ adjPairs (pathList c))
    let hasInB (c v : Nat) : Bool := decide (∃ u, (u, v) ∈ adjPairs (pathList c))
    let baseRank := 2 * k * m
    let baseDeg := baseRank + k * a * rl
    let assign (var : Nat) : Bool :=
      if var < baseRank then
        let pairIdx := var / 2
        let dir := var % 2
        let c := pairIdx / m
        let eIdx := pairIdx % m
        match edges[eIdx]? with
        | some (u, v) => if dir == 0 then hasDirEdge c u v else hasDirEdge c v u
        | none => false
      else if var < baseDeg then
        let off := var - baseRank
        let cv := off / rl
        let t := off % rl + 1
        let c := cv / a
        let vIdx := cv % a
        match av[vIdx]? with
        | some v => decide (t ≤ idxOfNat v (pathList c))
        | none => false
      else
        let off := var - baseDeg
        let cv := off / 3
        let kind := off % 3
        let c := cv / a
        let vIdx := cv % a
        match av[vIdx]? with
        | some v =>
            if kind == 0 then hasOutB c v
            else if kind == 1 then hasInB c v
            else hasOutB c v && !hasInB c v
        | none => false
    -- Exact arithmetic inversion lemmas for the 5 variable constructors.
    have hAssignArc : ∀ {c src dst : Nat}, c < k →
        ((src, dst) ∈ edges ∨ (dst, src) ∈ edges) →
        assign (arcVar m c edges src dst) = hasDirEdge c src dst := by
      intro c src dst hc hmem
      have heIdx : edgeIdxOf src dst edges < m := edgeIdxOf_lt hmem
      have hget := getElem?_edgeIdxOf hEdges hmem
      have hlt_src_dst_ne : src ≠ dst := by
        rcases hmem with h1 | h2
        · exact Nat.ne_of_lt (hEdges.2 (src, dst) h1).1
        · exact Nat.ne_of_gt (hEdges.2 (dst, src) h2).1
      unfold arcVar
      by_cases hsd : src < dst
      · have hvar_lt : 2 * (c * m + edgeIdxOf src dst edges) + 0 < baseRank := by
          have hbr : baseRank = 2 * (k * m) := Nat.mul_assoc 2 k m
          have : c * m + edgeIdxOf src dst edges < k * m := by
            calc c * m + edgeIdxOf src dst edges
                < c * m + m := Nat.add_lt_add_left heIdx _
              _ = (c + 1) * m := by rw [Nat.succ_mul]
              _ ≤ k * m := Nat.mul_le_mul_right m hc
          omega
        simp only [assign, hsd, ↓reduceIte, hvar_lt]
        have hdiv2 : (2 * (c * m + edgeIdxOf src dst edges) + 0) / 2 = c * m + edgeIdxOf src dst edges := by omega
        have hmod2 : (2 * (c * m + edgeIdxOf src dst edges) + 0) % 2 = 0 := by omega
        have hdivm : (c * m + edgeIdxOf src dst edges) / m = c := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt heIdx, Nat.zero_add]
        have hmodm : (c * m + edgeIdxOf src dst edges) % m = edgeIdxOf src dst edges := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt heIdx]
        rw [hdiv2, hmod2, hdivm, hmodm, hget]
        simp [hsd]
      · have hvar_lt : 2 * (c * m + edgeIdxOf src dst edges) + 1 < baseRank := by
          have hbr : baseRank = 2 * (k * m) := Nat.mul_assoc 2 k m
          have : c * m + edgeIdxOf src dst edges < k * m := by
            calc c * m + edgeIdxOf src dst edges
                < c * m + m := Nat.add_lt_add_left heIdx _
              _ = (c + 1) * m := by rw [Nat.succ_mul]
              _ ≤ k * m := Nat.mul_le_mul_right m hc
          omega
        simp only [assign, hsd, ↓reduceIte, hvar_lt]
        have hdiv2 : (2 * (c * m + edgeIdxOf src dst edges) + 1) / 2 = c * m + edgeIdxOf src dst edges := by omega
        have hmod2 : (2 * (c * m + edgeIdxOf src dst edges) + 1) % 2 = 1 := by omega
        have hdivm : (c * m + edgeIdxOf src dst edges) / m = c := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt heIdx, Nat.zero_add]
        have hmodm : (c * m + edgeIdxOf src dst edges) % m = edgeIdxOf src dst edges := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt heIdx]
        rw [hdiv2, hmod2, hdivm, hmodm, hget]
        simp [hsd]
    have hAssignRank : ∀ {c vIdx t : Nat} {v : Nat}, c < k → vIdx < a →
        av[vIdx]? = some v → 1 ≤ t → t ≤ rl →
        assign (rankVar n k m a c vIdx t) = decide (t ≤ idxOfNat v (pathList c)) := by
      intro c vIdx t v hc hvIdx hget ht1 htrl
      have hcv_lt : c * a + vIdx < k * a := by
        calc c * a + vIdx
            < c * a + a := Nat.add_lt_add_left hvIdx _
          _ = (c + 1) * a := by rw [Nat.succ_mul]
          _ ≤ k * a := Nat.mul_le_mul_right a hc
      have hoff_lt : (c * a + vIdx) * rl + (t - 1) < k * a * rl := by
        calc (c * a + vIdx) * rl + (t - 1)
            < (c * a + vIdx) * rl + rl := Nat.add_lt_add_left (by omega) _
          _ = (c * a + vIdx + 1) * rl := by rw [Nat.succ_mul]
          _ ≤ (k * a) * rl := Nat.mul_le_mul_right rl hcv_lt
      have hge_br : ¬ (rankVar n k m a c vIdx t < baseRank) := by
        unfold rankVar; dsimp only [baseRank]; omega
      have hlt_bd : rankVar n k m a c vIdx t < baseDeg := by
        unfold rankVar; dsimp only [baseDeg, baseRank, rl] at *; omega
      simp only [assign, hge_br, hlt_bd, ↓reduceIte]
      have hoff : rankVar n k m a c vIdx t - baseRank = (c * a + vIdx) * rl + (t - 1) := by
        unfold rankVar; dsimp only [baseRank, rl]; omega
      rw [hoff]
      have hdiv_rl : ((c * a + vIdx) * rl + (t - 1)) / rl = c * a + vIdx := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hrl,
          Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmod_rl : ((c * a + vIdx) * rl + (t - 1)) % rl = t - 1 := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv_a : (c * a + vIdx) / a = c := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ ha_pos,
          Nat.div_eq_of_lt hvIdx, Nat.zero_add]
      have hmod_a : (c * a + vIdx) % a = vIdx := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvIdx]
      rw [hdiv_rl, hmod_rl, hdiv_a, hmod_a, hget]
      have ht_eq : t - 1 + 1 = t := by omega
      rw [ht_eq]
    have hAssignDeg : ∀ {c vIdx kind : Nat} {v : Nat}, c < k → vIdx < a →
        av[vIdx]? = some v → kind < 3 →
        assign (baseDeg + 3 * (c * a + vIdx) + kind) =
          (if kind == 0 then hasOutB c v
           else if kind == 1 then hasInB c v
           else hasOutB c v && !hasInB c v) := by
      intro c vIdx kind v hc hvIdx hget hk3
      have hge1 : ¬ (baseDeg + 3 * (c * a + vIdx) + kind < baseRank) := by
        dsimp only [baseDeg, baseRank]; omega
      have hge2 : ¬ (baseDeg + 3 * (c * a + vIdx) + kind < baseDeg) := by omega
      simp only [assign, hge1, hge2, ↓reduceIte]
      have hoff : baseDeg + 3 * (c * a + vIdx) + kind - baseDeg = 3 * (c * a + vIdx) + kind := by omega
      rw [hoff]
      have hdiv3 : (3 * (c * a + vIdx) + kind) / 3 = c * a + vIdx := by omega
      have hmod3 : (3 * (c * a + vIdx) + kind) % 3 = kind := by omega
      have hdiv_a : (c * a + vIdx) / a = c := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ ha_pos,
          Nat.div_eq_of_lt hvIdx, Nat.zero_add]
      have hmod_a : (c * a + vIdx) % a = vIdx := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hvIdx]
      rw [hdiv3, hmod3, hdiv_a, hmod_a, hget]
    -- Show every clause of `encodePathDecompClauses n edges k` evaluates to `true` under `assign`.
    have hAllSat : ∀ cl ∈ encodePathDecompClauses n edges k, cl.eval assign = true := by
      intro cl hcl
      simp only [encodePathDecompClauses, hempty, Bool.false_eq_true, ↓reduceIte] at hcl
      change cl ∈ encodeEdgeCoverClauses k m edges ++
        (List.range k).flatMap (encodeColorClauses n k m a edges av) at hcl
      simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hcl
      rcases hcl with hCover | ⟨c, hc_lt, hColor⟩
      · -- 1. Edge cover and at-most-one clauses
        simp only [encodeEdgeCoverClauses, List.mem_flatMap, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map] at hCover
        rcases hCover with ⟨⟨u, v⟩, huv_mem, rfl | ⟨⟨la, lb⟩, hpair, rfl⟩⟩
        · -- At-least-one: concrete edge `(u, v)` belongs to some `H ∈ D`
          have huv_lt := hEdges.2 (u, v) huv_mem
          have hfu : u < n := Nat.lt_trans huv_lt.1 huv_lt.2
          have hfv : v < n := huv_lt.2
          have hinG : Sym2.mk ⟨u, hfu⟩ ⟨v, hfv⟩ ∈ (edgeGraph n edges).edgeSet := by
            rw [SimpleGraph.mem_edgeSet]
            exact ⟨by simp [Fin.ext_iff]; omega, Or.inl huv_mem⟩
          rw [← hDecomp.2, Set.mem_iUnion₂] at hinG
          rcases hinG with ⟨H, hHD, hinH⟩
          let ci := D.equivFin ⟨H, hHD⟩
          have hc_lt : ci.val < k := Nat.lt_of_lt_of_le ci.isLt hCard
          have hsymm : D.equivFin.symm ⟨ci.val, ci.isLt⟩ = ⟨H, hHD⟩ := by
            exact D.equivFin.symm_apply_apply ⟨H, hHD⟩
          have hmem_adj := (hPathEdgeIff ci.val ci.isLt ⟨u, hfu⟩ ⟨v, hfv⟩).mp (hsymm ▸ hinH)
          rcases hmem_adj with hdir | hdir
          · refine eval_clause_of_mem (lit := posLit (arcVar m ci.val edges u v)) ?_ ?_
            · exact List.mem_map.mpr ⟨arcVar m ci.val edges u v,
                List.mem_flatMap.mpr ⟨ci.val, List.mem_range.mpr hc_lt, by simp [m]⟩, rfl⟩
            · simp only [hAssignArc hc_lt (Or.inl huv_mem), hasDirEdge, decide_eq_true_eq]
              exact hdir
          · refine eval_clause_of_mem (lit := posLit (arcVar m ci.val edges v u)) ?_ ?_
            · exact List.mem_map.mpr ⟨arcVar m ci.val edges v u,
                List.mem_flatMap.mpr ⟨ci.val, List.mem_range.mpr hc_lt, by simp [m]⟩, rfl⟩
            · simp only [hAssignArc hc_lt (Or.inr huv_mem), hasDirEdge, decide_eq_true_eq]
              exact hdir
        · -- At-most-one: two distinct `(c, dir)` entries for edge `(u, v)` cannot both be true
          have hLitsNodup : ((List.range k).flatMap fun c =>
              [arcVar m c edges u v, arcVar m c edges v u]).Nodup := by
            have huv_lt := (hEdges.2 (u, v) huv_mem).1
            have hvu_not : ¬ (v < u) := by omega
            rw [List.nodup_flatMap]
            refine ⟨?_, ?_⟩
            · intro c _
              simp [arcVar, huv_lt, hvu_not]; omega
            · refine (List.nodup_range).imp_of_mem ?_
              intro c1 c2 _ _ hne x hx1 hx2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
              have heq_idx : edgeIdxOf u v edges = edgeIdxOf v u edges := by
                have h1 := getElem?_edgeIdxOf hEdges (Or.inl huv_mem)
                have h2 := getElem?_edgeIdxOf hEdges (Or.inr huv_mem)
                have h_e1 : edgeIdxOf u v edges < m := edgeIdxOf_lt (Or.inl huv_mem)
                have h_e2 : edgeIdxOf v u edges < m := edgeIdxOf_lt (Or.inr huv_mem)
                have hv_lt : edges[edgeIdxOf u v edges] = edges[edgeIdxOf v u edges] := by
                  have h1' : some edges[edgeIdxOf u v edges] = some (u, v) := by
                    simpa [huv_lt, List.getElem?_eq_getElem h_e1] using h1
                  have h2' : some edges[edgeIdxOf v u edges] = some (u, v) := by
                    simpa [hvu_not, List.getElem?_eq_getElem h_e2] using h2
                  exact Option.some.inj (h1'.trans h2'.symm)
                exact (List.Nodup.getElem_inj_iff hEdges.1).mp hv_lt
              rcases hx1 with rfl | rfl <;> rcases hx2 with hx2 | hx2 <;>
                simp only [arcVar, huv_lt, hvu_not, ↓reduceIte, heq_idx] at hx2
              · have : c1 * m = c2 * m := by omega
                exact hne (Nat.eq_of_mul_eq_mul_right hm_pos this)
              · omega
              · omega
              · have : c1 * m = c2 * m := by omega
                exact hne (Nat.eq_of_mul_eq_mul_right hm_pos this)
          rcases mem_pairs hpair with ⟨hla, hlb, hne_fn⟩
          have hne_ab : la ≠ lb := hne_fn hLitsNodup
          by_cases hta : assign la = false
          · exact eval_clause_of_mem (lit := negLit la) (by simp) hta
          · have hta_t : assign la = true := Bool.eq_true_of_not_eq_false hta
            refine eval_clause_of_mem (lit := negLit lb) (by simp) ?_
            by_contra htb
            have htb_t : assign lb = true := Bool.eq_true_of_not_eq_false htb
            rcases List.mem_flatMap.mp hla with ⟨c1, hc1, hma⟩
            rcases List.mem_flatMap.mp hlb with ⟨c2, hc2, hmb⟩
            rw [List.mem_range] at hc1 hc2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hma hmb
            have hdir1 : (u, v) ∈ adjPairs (pathList c1) ∨ (v, u) ∈ adjPairs (pathList c1) := by
              rcases hma with rfl | rfl
              · rw [hAssignArc hc1 (Or.inl huv_mem)] at hta_t
                exact Or.inl (decide_eq_true_eq.mp hta_t)
              · rw [hAssignArc hc1 (Or.inr huv_mem)] at hta_t
                exact Or.inr (decide_eq_true_eq.mp hta_t)
            have hdir2 : (u, v) ∈ adjPairs (pathList c2) ∨ (v, u) ∈ adjPairs (pathList c2) := by
              rcases hmb with rfl | rfl
              · rw [hAssignArc hc2 (Or.inl huv_mem)] at htb_t
                exact Or.inl (decide_eq_true_eq.mp htb_t)
              · rw [hAssignArc hc2 (Or.inr huv_mem)] at htb_t
                exact Or.inr (decide_eq_true_eq.mp htb_t)
            by_cases hc_eq : c1 = c2
            · subst hc_eq
              rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl
              · exact hne_ab rfl
              · rw [hAssignArc hc1 (Or.inl huv_mem)] at hta_t
                rw [hAssignArc hc1 (Or.inr huv_mem)] at htb_t
                exact adjPairs_antisymm (hPathNodup c1) (decide_eq_true_eq.mp hta_t)
                  (decide_eq_true_eq.mp htb_t)
              · rw [hAssignArc hc1 (Or.inr huv_mem)] at hta_t
                rw [hAssignArc hc1 (Or.inl huv_mem)] at htb_t
                exact adjPairs_antisymm (hPathNodup c1) (decide_eq_true_eq.mp htb_t)
                  (decide_eq_true_eq.mp hta_t)
              · exact hne_ab rfl
            · have hc1_d : c1 < D.card := by
                by_contra hge
                rw [hPathNoneEmpty c1 hge] at hdir1; simp at hdir1
              have hc2_d : c2 < D.card := by
                by_contra hge
                rw [hPathNoneEmpty c2 hge] at hdir2; simp at hdir2
              have huv_lt := hEdges.2 (u, v) huv_mem
              have hfu : u < n := Nat.lt_trans huv_lt.1 huv_lt.2
              have hfv : v < n := huv_lt.2
              have hin1 := (hPathEdgeIff c1 hc1_d ⟨u, hfu⟩ ⟨v, hfv⟩).mpr hdir1
              have hin2 := (hPathEdgeIff c2 hc2_d ⟨u, hfu⟩ ⟨v, hfv⟩).mpr hdir2
              have hH_ne : (D.equivFin.symm ⟨c1, hc1_d⟩).1 ≠ (D.equivFin.symm ⟨c2, hc2_d⟩).1 := by
                intro heq
                have hsub : D.equivFin.symm ⟨c1, hc1_d⟩ = D.equivFin.symm ⟨c2, hc2_d⟩ :=
                  Subtype.ext heq
                have hfin := D.equivFin.symm.injective hsub
                exact hc_eq (congrArg Fin.val hfin)
              have hdisj := hDecomp.1 (D.equivFin.symm ⟨c1, hc1_d⟩).2
                (D.equivFin.symm ⟨c2, hc2_d⟩).2 hH_ne
              exact Set.disjoint_left.mp hdisj hin1 hin2
      · -- 2. Per-color path constraints
        dsimp only [encodeColorClauses] at hColor
        simp only [List.mem_append] at hColor
        rcases hColor with (((hDeg | hMono) | hProg) | hStartDef) | hStartAmo
        · -- 2a. In-degree <= 1 and out-degree <= 1
          simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hDeg
          rcases hDeg with ⟨v, _hv, ⟨u1, u2⟩, hpair, rfl | rfl⟩
          · rcases mem_pairs hpair with ⟨hu1, hu2, hne_fn⟩
            have hne := hne_fn (nodup_adjList edges v)
            have he1 := (mem_adjList hEdges v u1).mp hu1
            have he2 := (mem_adjList hEdges v u2).mp hu2
            by_cases h1 : (u1, v) ∈ adjPairs (pathList c)
            · refine eval_clause_of_mem (lit := negLit (arcVar m c edges u2 v)) (by simp) ?_
              rw [hAssignArc hc_lt he2.symm]
              simp only [hasDirEdge, decide_eq_false_iff_not]
              intro h2
              exact hne (adjPairs_in_unique (hPathNodup c) h1 h2)
            · refine eval_clause_of_mem (lit := negLit (arcVar m c edges u1 v)) (by simp) ?_
              rw [hAssignArc hc_lt he1.symm]
              simp [hasDirEdge, h1]
          · rcases mem_pairs hpair with ⟨hu1, hu2, hne_fn⟩
            have hne := hne_fn (nodup_adjList edges v)
            have he1 := (mem_adjList hEdges v u1).mp hu1
            have he2 := (mem_adjList hEdges v u2).mp hu2
            by_cases h1 : (v, u1) ∈ adjPairs (pathList c)
            · refine eval_clause_of_mem (lit := negLit (arcVar m c edges v u2)) (by simp) ?_
              rw [hAssignArc hc_lt he2]
              simp only [hasDirEdge, decide_eq_false_iff_not]
              intro h2
              exact hne (adjPairs_out_unique (hPathNodup c) h1 h2)
            · refine eval_clause_of_mem (lit := negLit (arcVar m c edges v u1)) (by simp) ?_
              rw [hAssignArc hc_lt he1]
              simp [hasDirEdge, h1]
        · -- 2b. Rank monotonicity: rank >= t+1 -> rank >= t
          simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hMono
          rcases hMono with ⟨vIdx, hvIdx, t, ht, rfl⟩
          rw [mem_rangeFrom] at ht
          have hget : av[vIdx]? = some av[vIdx] := List.getElem?_eq_getElem hvIdx
          by_cases hge : t + 1 ≤ idxOfNat av[vIdx] (pathList c)
          · refine eval_clause_of_mem (lit := posLit (rankVar n k m a c vIdx t)) (by simp) ?_
            rw [hAssignRank hc_lt hvIdx hget (by omega) (by omega)]
            simp [decide_eq_true_eq]; omega
          · refine eval_clause_of_mem (lit := negLit (rankVar n k m a c vIdx (t + 1))) (by simp) ?_
            rw [hAssignRank hc_lt hvIdx hget (by omega) (by omega)]
            simp [hge]
        · -- 2c. Strict rank progression along every directed arc
          simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_append, List.mem_map] at hProg
          rcases hProg with ⟨⟨u, v⟩, huv_mem, ⟨src, dst⟩, hdir_pair, hcl_p⟩
          -- Derive `src ∈ av` and `dst ∈ av` cleanly
          have hsrc_av : src ∈ av := by
            rcases hdir_pair with h | h
            · injection h with h1 h2; rw [h1]
              exact (mem_activeVerts _ _).mpr ⟨(u, v), huv_mem, Or.inl rfl⟩
            · injection h with h1 h2; rw [h1]
              exact (mem_activeVerts _ _).mpr ⟨(u, v), huv_mem, Or.inr rfl⟩
          have hdst_av : dst ∈ av := by
            rcases hdir_pair with h | h
            · injection h with h1 h2; rw [h2]
              exact (mem_activeVerts _ _).mpr ⟨(u, v), huv_mem, Or.inr rfl⟩
            · injection h with h1 h2; rw [h2]
              exact (mem_activeVerts _ _).mpr ⟨(u, v), huv_mem, Or.inl rfl⟩
          have hsrc_lt : idxOfNat src av < a := idxOfNat_lt hsrc_av
          have hdst_lt : idxOfNat dst av < a := idxOfNat_lt hdst_av
          have hsrc_get : av[idxOfNat src av]? = some src := getElem?_idxOfNat hsrc_av
          have hdst_get : av[idxOfNat dst av]? = some dst := getElem?_idxOfNat hdst_av
          have hsd_mem : (src, dst) ∈ edges ∨ (dst, src) ∈ edges := by
            rcases hdir_pair with h | h
            · injection h with h1 h2; subst h1 h2; exact Or.inl huv_mem
            · injection h with h1 h2; subst h1 h2; exact Or.inr huv_mem
          by_cases harc : (src, dst) ∈ adjPairs (pathList c)
          · have hsucc := idxOfNat_succ_of_mem_adjPairs (hPathNodup c) harc
            have hdst_idx_lt : idxOfNat dst (pathList c) < n :=
              Nat.lt_of_lt_of_le (idxOfNat_lt (mem_adjPairs_mem harc).2) (hPathLen c)
            rcases hcl_p with (rfl | rfl) | ⟨t, ht, rfl⟩
            · refine eval_clause_of_mem (lit := posLit (rankVar n k m a c (idxOfNat dst av) 1))
                (by simp) ?_
              rw [hAssignRank hc_lt hdst_lt hdst_get (Nat.le_refl 1) hrl]
              simp [decide_eq_true_eq]; omega
            · refine eval_clause_of_mem (lit := negLit (rankVar n k m a c (idxOfNat src av) rl))
                (by simp [rl]) ?_
              rw [hAssignRank hc_lt hsrc_lt hsrc_get hrl (Nat.le_refl rl)]
              simp [decide_eq_false_iff_not]; omega
            · rw [mem_rangeFrom] at ht
              by_cases hge : t ≤ idxOfNat src (pathList c)
              · refine eval_clause_of_mem
                  (lit := posLit (rankVar n k m a c (idxOfNat dst av) (t + 1))) (by simp) ?_
                rw [hAssignRank hc_lt hdst_lt hdst_get (by omega) (by omega)]
                simp [decide_eq_true_eq]; omega
              · refine eval_clause_of_mem
                  (lit := negLit (rankVar n k m a c (idxOfNat src av) t)) (by simp) ?_
                rw [hAssignRank hc_lt hsrc_lt hsrc_get (by omega) (by omega)]
                simp [hge]
          · have harc_false : assign (arcVar m c edges src dst) = false := by
              rw [hAssignArc hc_lt hsd_mem]
              simp [hasDirEdge, harc]
            rcases hcl_p with (rfl | rfl) | ⟨t, _, rfl⟩
            · exact eval_clause_of_mem (lit := negLit (arcVar m c edges src dst)) (by simp) harc_false
            · exact eval_clause_of_mem (lit := negLit (arcVar m c edges src dst)) (by simp) harc_false
            · exact eval_clause_of_mem (lit := negLit (arcVar m c edges src dst)) (by simp) harc_false
        · -- 2d. Start-vertex definition clauses (`has_out`, `has_in`, `is_start`)
          simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_cons,
            List.not_mem_nil, or_false] at hStartDef
          rcases hStartDef with ⟨v, hv_av, hcl_s⟩
          have hv_lt : idxOfNat v av < a := idxOfNat_lt hv_av
          have hv_get : av[idxOfNat v av]? = some v := getElem?_idxOfNat hv_av
          have hho : assign (hasOutVar n k m a c (idxOfNat v av)) = hasOutB c v := by
            have := hAssignDeg (kind := 0) hc_lt hv_lt hv_get (by omega)
            simpa [hasOutVar, baseDeg, baseRank, rl] using this
          have hhi : assign (hasInVar n k m a c (idxOfNat v av)) = hasInB c v := by
            have := hAssignDeg (kind := 1) hc_lt hv_lt hv_get (by omega)
            simpa [hasInVar, baseDeg, baseRank, rl] using this
          have hst : assign (isStartVar n k m a c (idxOfNat v av)) =
              (hasOutB c v && !hasInB c v) := by
            have := hAssignDeg (kind := 2) hc_lt hv_lt hv_get (by omega)
            simpa [isStartVar, baseDeg, baseRank, rl] using this
          rcases hcl_s with (((⟨x, ⟨w, hw, rfl⟩, rfl⟩ | rfl) | ⟨x, ⟨u, hu, rfl⟩, rfl⟩) | rfl) | rfl
          · have hvw := (mem_adjList hEdges v w).mp hw
            by_cases hout : (v, w) ∈ adjPairs (pathList c)
            · refine eval_clause_of_mem (lit := posLit (hasOutVar n k m a c (idxOfNat v av)))
                (by simp) ?_
              rw [hho]; exact decide_eq_true ⟨w, hout⟩
            · refine eval_clause_of_mem (lit := negLit (arcVar m c edges v w)) (by simp) ?_
              rw [hAssignArc hc_lt hvw]; simp [hasDirEdge, hout]
          · by_cases hout : ∃ w, (v, w) ∈ adjPairs (pathList c)
            · rcases hout with ⟨w, hvw_p⟩
              have hw_adj : w ∈ adjList edges v :=
                (mem_adjList hEdges v w).mpr (hPathArcImpliesEdge c v w hvw_p)
              refine eval_clause_of_mem (lit := posLit (arcVar m c edges v w)) ?_ ?_
              · exact List.mem_cons_of_mem _ (List.mem_map.mpr
                  ⟨arcVar m c edges v w, List.mem_map.mpr ⟨w, hw_adj, rfl⟩, rfl⟩)
              · rw [hAssignArc hc_lt (hPathArcImpliesEdge c v w hvw_p)]
                exact decide_eq_true hvw_p
            · refine eval_clause_of_mem (lit := negLit (hasOutVar n k m a c (idxOfNat v av)))
                (by simp) ?_
              rw [hho]; simp [hasOutB, hout]
          · have huv := (mem_adjList hEdges v u).mp hu
            by_cases hin : (u, v) ∈ adjPairs (pathList c)
            · refine eval_clause_of_mem (lit := posLit (hasInVar n k m a c (idxOfNat v av)))
                (by simp) ?_
              rw [hhi]; exact decide_eq_true ⟨u, hin⟩
            · refine eval_clause_of_mem (lit := negLit (arcVar m c edges u v)) (by simp) ?_
              rw [hAssignArc hc_lt huv.symm]; simp [hasDirEdge, hin]
          · by_cases hin : ∃ u, (u, v) ∈ adjPairs (pathList c)
            · rcases hin with ⟨u, huv_p⟩
              have hu_adj : u ∈ adjList edges v :=
                (mem_adjList hEdges v u).mpr (hPathArcImpliesEdge c u v huv_p).symm
              refine eval_clause_of_mem (lit := posLit (arcVar m c edges u v)) ?_ ?_
              · exact List.mem_cons_of_mem _ (List.mem_map.mpr
                  ⟨arcVar m c edges u v, List.mem_map.mpr ⟨u, hu_adj, rfl⟩, rfl⟩)
              · rw [hAssignArc hc_lt (hPathArcImpliesEdge c u v huv_p)]
                exact decide_eq_true huv_p
            · refine eval_clause_of_mem (lit := negLit (hasInVar n k m a c (idxOfNat v av)))
                (by simp) ?_
              rw [hhi]; simp [hasInB, hin]
          · cases ho_val : hasOutB c v
            · refine eval_clause_of_mem (lit := negLit (hasOutVar n k m a c (idxOfNat v av)))
                (by simp) ?_
              rw [hho, ho_val]
            · cases hi_val : hasInB c v
              · refine eval_clause_of_mem (lit := posLit (isStartVar n k m a c (idxOfNat v av)))
                  (by simp) ?_
                rw [hst, ho_val, hi_val]; rfl
              · refine eval_clause_of_mem (lit := posLit (hasInVar n k m a c (idxOfNat v av)))
                  (by simp) ?_
                rw [hhi, hi_val]
        · -- 2e. At most one start vertex per path color `c`
          simp only [List.mem_map] at hStartAmo
          rcases hStartAmo with ⟨⟨v1, v2⟩, hpair, rfl⟩
          rcases mem_pairs hpair with ⟨hv1, hv2, hne_fn⟩
          rw [List.mem_range] at hv1 hv2
          have hne_idx : v1 ≠ v2 := hne_fn List.nodup_range
          have hg1 : av[v1]? = some av[v1] := List.getElem?_eq_getElem hv1
          have hg2 : av[v2]? = some av[v2] := List.getElem?_eq_getElem hv2
          have hst1 : assign (isStartVar n k m a c v1) = (hasOutB c av[v1] && !hasInB c av[v1]) := by
            have := hAssignDeg (kind := 2) hc_lt hv1 hg1 (by omega)
            simpa [isStartVar, baseDeg, baseRank, rl] using this
          have hst2 : assign (isStartVar n k m a c v2) = (hasOutB c av[v2] && !hasInB c av[v2]) := by
            have := hAssignDeg (kind := 2) hc_lt hv2 hg2 (by omega)
            simpa [isStartVar, baseDeg, baseRank, rl] using this
          by_cases h1 : (hasOutB c av[v1] && !hasInB c av[v1]) = false
          · exact eval_clause_of_mem (lit := negLit (isStartVar n k m a c v1)) (by simp)
              (hst1.trans h1)
          · refine eval_clause_of_mem (lit := negLit (isStartVar n k m a c v2)) (by simp) ?_
            rw [hst2]
            by_contra h2
            have h1t : (hasOutB c av[v1] && !hasInB c av[v1]) = true :=
              Bool.eq_true_of_not_eq_false h1
            have h2t : (hasOutB c av[v2] && !hasInB c av[v2]) = true :=
              Bool.eq_true_of_not_eq_false h2
            simp only [Bool.and_eq_true, Bool.not_eq_true', hasOutB, hasInB, decide_eq_true_eq,
              decide_eq_false_iff_not, not_exists] at h1t h2t
            rcases h1t with ⟨⟨w1, hw1⟩, hn1⟩
            rcases h2t with ⟨⟨w2, hw2⟩, hn2⟩
            have hv_eq : av[v1] = av[v2] :=
              adjPairs_unique_start (hPathNodup c) hw1 hn1 hw2 hn2
            exact hne_idx ((List.Nodup.getElem_inj_iff (nodup_activeVerts edges)).mp hv_eq)
    have hEvalTrue : (encodePathDecompCnf n edges k).eval assign = true :=
      eval_cnf_of_forall hAllSat
    have hEvalFalse := hUnsat assign
    rw [hEvalTrue] at hEvalFalse
    cases hEvalFalse

/- ## 6. Universe-Polymorphic `ULift.{u}` Bridge -/

/-- Graph isomorphism `G.comap ULift.down ≃g G` transporting decompositions across universes. -/
def uliftGraphIso.{u} {n : Nat} (G : SimpleGraph (Fin n)) :
    G.comap ULift.down.{u} ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

/-- Universe-polymorphic bridge: CNF UNSAT implies `G.comap ULift.down.{u}` has no `≤ k`
edge-disjoint simple-path decomposition in `FCExtracted.Erdos583` vocabulary. -/
theorem no_path_decomp_ulift_of_cnf_unsat.{u}
    (n k : Nat)
    (edges : List (Nat × Nat))
    (hEdges : ValidEdges n edges)
    (hUnsat : (encodePathDecompCnf n edges k).Unsat) :
    ¬ ∃ D : Finset ((edgeGraph n edges).comap ULift.down.{u}).Subgraph,
        (∀ H ∈ D, FCExtracted.Erdos583.IsPathSubgraph H) ∧
        SimpleGraph.IsDecomposition ((edgeGraph n edges).comap ULift.down.{u}) D ∧
        D.card ≤ k := by
  classical
  rintro ⟨D, hPaths, hDecomp, hCard⟩
  let iso := uliftGraphIso.{u} (edgeGraph n edges)
  let f : ((edgeGraph n edges).comap ULift.down.{u}).Subgraph → (edgeGraph n edges).Subgraph :=
    SimpleGraph.Subgraph.map iso.toHom
  let D' : Finset (edgeGraph n edges).Subgraph := D.image f
  have hPaths' : ∀ H' ∈ D', FCExtracted.Erdos583.IsPathSubgraph H' := by
    intro H' hH'
    rcases Finset.mem_image.mp hH' with ⟨H, hHD, rfl⟩
    rcases hPaths H hHD with ⟨a, b, p, hp, rfl⟩
    exact ⟨iso a, iso b, p.map iso.toHom, hp.map iso.injective,
      (SimpleGraph.Walk.toSubgraph_map iso.toHom p).symm⟩
  have hDisj' : Set.PairwiseDisjoint (D' : Set (edgeGraph n edges).Subgraph)
      (fun H => H.edgeSet) := by
    intro H1' h1' H2' h2' hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h1') with ⟨H1, h1, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp h2') with ⟨H2, h2, rfl⟩
    have hne12 : H1 ≠ H2 := fun heq => hne (heq ▸ rfl)
    have hdisj12 := hDecomp.1 h1 h2 hne12
    dsimp only [Function.onFun, f]
    rw [SimpleGraph.Subgraph.edgeSet_map, SimpleGraph.Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective iso.injective) hdisj12
  have hUnion' : (⋃ H' ∈ D', H'.edgeSet) = (edgeGraph n edges).edgeSet := by
    ext e
    simp only [Set.mem_iUnion, D', Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨H', ⟨H, hHD, rfl⟩, he⟩
      rw [SimpleGraph.Subgraph.edgeSet_map] at he
      rcases he with ⟨e0, he0, rfl⟩
      have he0G : e0 ∈ ((edgeGraph n edges).comap ULift.down.{u}).edgeSet := H.edgeSet_subset he0
      induction e0 using Sym2.ind with
      | _ x y =>
          simpa [SimpleGraph.mem_edgeSet, iso, uliftGraphIso] using he0G
    · intro heG
      induction e using Sym2.ind with
      | _ x y =>
          have hup : Sym2.mk (ULift.up.{u} x) (ULift.up.{u} y) ∈
              ((edgeGraph n edges).comap ULift.down.{u}).edgeSet := by
            simpa [SimpleGraph.mem_edgeSet] using heG
          rw [← hDecomp.2, Set.mem_iUnion₂] at hup
          rcases hup with ⟨H, hHD, hinH⟩
          refine ⟨f H, ⟨H, hHD, rfl⟩, ?_⟩
          rw [SimpleGraph.Subgraph.edgeSet_map]
          exact ⟨Sym2.mk (ULift.up.{u} x) (ULift.up.{u} y), hinH, rfl⟩
  have hCard' : D'.card ≤ k := (Finset.card_image_le).trans hCard
  exact no_path_decomp_of_cnf_unsat n k edges hEdges hUnsat ⟨D', hPaths', ⟨hDisj', hUnion'⟩, hCard'⟩

/-- Congruence for list append, keeping kernel clause-equality proofs shallow per encoder block. -/
theorem append_eq_of_eq {α : Type} {a a' b b' : List α} (h1 : a = a') (h2 : b = b') :
    a ++ b = a' ++ b' := by
  rw [h1, h2]

/-- Lift clause-list equality into `Std.Sat.CNF` with `Array.mk` on the LHS for O(1) `toList`. -/
theorem cnf_mk_eq_of_clauses_eq {cs1 cs2 : List (Std.Sat.CNF.Clause Nat)} (h : cs1 = cs2) :
    (Std.Sat.CNF.mk (Array.mk cs1)) = (Std.Sat.CNF.mk cs2.toArray) := by
  rw [h]

end PathDecompBridge

private def w_ec : List (Std.Sat.CNF.Clause Nat) := [[(0, true), (1, true), (12, true), (13, true), (24, true), (25, true)], [(0, false), (1, false)], [(0, false), (12, false)], [(0, false), (13, false)], [(0, false), (24, false)], [(0, false), (25, false)], [(1, false), (12, false)], [(1, false), (13, false)], [(1, false), (24, false)], [(1, false), (25, false)], [(12, false), (13, false)], [(12, false), (24, false)], [(12, false), (25, false)], [(13, false), (24, false)], [(13, false), (25, false)], [(24, false), (25, false)], [(2, true), (3, true), (14, true), (15, true), (26, true), (27, true)], [(2, false), (3, false)], [(2, false), (14, false)], [(2, false), (15, false)], [(2, false), (26, false)], [(2, false), (27, false)], [(3, false), (14, false)], [(3, false), (15, false)], [(3, false), (26, false)], [(3, false), (27, false)], [(14, false), (15, false)], [(14, false), (26, false)], [(14, false), (27, false)], [(15, false), (26, false)], [(15, false), (27, false)], [(26, false), (27, false)], [(4, true), (5, true), (16, true), (17, true), (28, true), (29, true)], [(4, false), (5, false)], [(4, false), (16, false)], [(4, false), (17, false)], [(4, false), (28, false)], [(4, false), (29, false)], [(5, false), (16, false)], [(5, false), (17, false)], [(5, false), (28, false)], [(5, false), (29, false)], [(16, false), (17, false)], [(16, false), (28, false)], [(16, false), (29, false)], [(17, false), (28, false)], [(17, false), (29, false)], [(28, false), (29, false)], [(6, true), (7, true), (18, true), (19, true), (30, true), (31, true)], [(6, false), (7, false)], [(6, false), (18, false)], [(6, false), (19, false)], [(6, false), (30, false)], [(6, false), (31, false)], [(7, false), (18, false)], [(7, false), (19, false)], [(7, false), (30, false)], [(7, false), (31, false)], [(18, false), (19, false)], [(18, false), (30, false)], [(18, false), (31, false)], [(19, false), (30, false)], [(19, false), (31, false)], [(30, false), (31, false)], [(8, true), (9, true), (20, true), (21, true), (32, true), (33, true)], [(8, false), (9, false)], [(8, false), (20, false)], [(8, false), (21, false)], [(8, false), (32, false)], [(8, false), (33, false)], [(9, false), (20, false)], [(9, false), (21, false)], [(9, false), (32, false)], [(9, false), (33, false)], [(20, false), (21, false)], [(20, false), (32, false)], [(20, false), (33, false)], [(21, false), (32, false)], [(21, false), (33, false)], [(32, false), (33, false)], [(10, true), (11, true), (22, true), (23, true), (34, true), (35, true)], [(10, false), (11, false)], [(10, false), (22, false)], [(10, false), (23, false)], [(10, false), (34, false)], [(10, false), (35, false)], [(11, false), (22, false)], [(11, false), (23, false)], [(11, false), (34, false)], [(11, false), (35, false)], [(22, false), (23, false)], [(22, false), (34, false)], [(22, false), (35, false)], [(23, false), (34, false)], [(23, false), (35, false)], [(34, false), (35, false)]]
private theorem w_ec_eq : w_ec = PathDecompBridge.encodeEdgeCoverClauses 3 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] := rfl
private def w_c0_deg : List (Std.Sat.CNF.Clause Nat) := [[(1, false), (3, false)], [(0, false), (2, false)], [(0, false), (5, false)], [(1, false), (4, false)], [(2, false), (4, false)], [(3, false), (5, false)], [(7, false), (9, false)], [(6, false), (8, false)], [(6, false), (11, false)], [(7, false), (10, false)], [(8, false), (10, false)], [(9, false), (11, false)]]
private def w_c0_mono : List (Std.Sat.CNF.Clause Nat) := [[(37, false), (36, true)], [(38, false), (37, true)], [(39, false), (38, true)], [(40, false), (39, true)], [(42, false), (41, true)], [(43, false), (42, true)], [(44, false), (43, true)], [(45, false), (44, true)], [(47, false), (46, true)], [(48, false), (47, true)], [(49, false), (48, true)], [(50, false), (49, true)], [(52, false), (51, true)], [(53, false), (52, true)], [(54, false), (53, true)], [(55, false), (54, true)], [(57, false), (56, true)], [(58, false), (57, true)], [(59, false), (58, true)], [(60, false), (59, true)], [(62, false), (61, true)], [(63, false), (62, true)], [(64, false), (63, true)], [(65, false), (64, true)]]
private def w_c0_prog : List (Std.Sat.CNF.Clause Nat) := [[(0, false), (41, true)], [(0, false), (40, false)], [(0, false), (36, false), (42, true)], [(0, false), (37, false), (43, true)], [(0, false), (38, false), (44, true)], [(0, false), (39, false), (45, true)], [(1, false), (36, true)], [(1, false), (45, false)], [(1, false), (41, false), (37, true)], [(1, false), (42, false), (38, true)], [(1, false), (43, false), (39, true)], [(1, false), (44, false), (40, true)], [(2, false), (46, true)], [(2, false), (40, false)], [(2, false), (36, false), (47, true)], [(2, false), (37, false), (48, true)], [(2, false), (38, false), (49, true)], [(2, false), (39, false), (50, true)], [(3, false), (36, true)], [(3, false), (50, false)], [(3, false), (46, false), (37, true)], [(3, false), (47, false), (38, true)], [(3, false), (48, false), (39, true)], [(3, false), (49, false), (40, true)], [(4, false), (46, true)], [(4, false), (45, false)], [(4, false), (41, false), (47, true)], [(4, false), (42, false), (48, true)], [(4, false), (43, false), (49, true)], [(4, false), (44, false), (50, true)], [(5, false), (41, true)], [(5, false), (50, false)], [(5, false), (46, false), (42, true)], [(5, false), (47, false), (43, true)], [(5, false), (48, false), (44, true)], [(5, false), (49, false), (45, true)], [(6, false), (56, true)], [(6, false), (55, false)], [(6, false), (51, false), (57, true)], [(6, false), (52, false), (58, true)], [(6, false), (53, false), (59, true)], [(6, false), (54, false), (60, true)], [(7, false), (51, true)], [(7, false), (60, false)], [(7, false), (56, false), (52, true)], [(7, false), (57, false), (53, true)], [(7, false), (58, false), (54, true)], [(7, false), (59, false), (55, true)], [(8, false), (61, true)], [(8, false), (55, false)], [(8, false), (51, false), (62, true)], [(8, false), (52, false), (63, true)], [(8, false), (53, false), (64, true)], [(8, false), (54, false), (65, true)], [(9, false), (51, true)], [(9, false), (65, false)], [(9, false), (61, false), (52, true)], [(9, false), (62, false), (53, true)], [(9, false), (63, false), (54, true)], [(9, false), (64, false), (55, true)], [(10, false), (61, true)], [(10, false), (60, false)], [(10, false), (56, false), (62, true)], [(10, false), (57, false), (63, true)], [(10, false), (58, false), (64, true)], [(10, false), (59, false), (65, true)], [(11, false), (56, true)], [(11, false), (65, false)], [(11, false), (61, false), (57, true)], [(11, false), (62, false), (58, true)], [(11, false), (63, false), (59, true)], [(11, false), (64, false), (60, true)]]
private def w_c0_sd : List (Std.Sat.CNF.Clause Nat) := [[(0, false), (126, true)], [(2, false), (126, true)], [(126, false), (0, true), (2, true)], [(1, false), (127, true)], [(3, false), (127, true)], [(127, false), (1, true), (3, true)], [(126, false), (127, true), (128, true)], [(1, false), (129, true)], [(4, false), (129, true)], [(129, false), (1, true), (4, true)], [(0, false), (130, true)], [(5, false), (130, true)], [(130, false), (0, true), (5, true)], [(129, false), (130, true), (131, true)], [(3, false), (132, true)], [(5, false), (132, true)], [(132, false), (3, true), (5, true)], [(2, false), (133, true)], [(4, false), (133, true)], [(133, false), (2, true), (4, true)], [(132, false), (133, true), (134, true)], [(6, false), (135, true)], [(8, false), (135, true)], [(135, false), (6, true), (8, true)], [(7, false), (136, true)], [(9, false), (136, true)], [(136, false), (7, true), (9, true)], [(135, false), (136, true), (137, true)], [(7, false), (138, true)], [(10, false), (138, true)], [(138, false), (7, true), (10, true)], [(6, false), (139, true)], [(11, false), (139, true)], [(139, false), (6, true), (11, true)], [(138, false), (139, true), (140, true)], [(9, false), (141, true)], [(11, false), (141, true)], [(141, false), (9, true), (11, true)], [(8, false), (142, true)], [(10, false), (142, true)], [(142, false), (8, true), (10, true)], [(141, false), (142, true), (143, true)]]
private def w_c0_amo : List (Std.Sat.CNF.Clause Nat) := [[(128, false), (131, false)], [(128, false), (134, false)], [(128, false), (137, false)], [(128, false), (140, false)], [(128, false), (143, false)], [(131, false), (134, false)], [(131, false), (137, false)], [(131, false), (140, false)], [(131, false), (143, false)], [(134, false), (137, false)], [(134, false), (140, false)], [(134, false), (143, false)], [(137, false), (140, false)], [(137, false), (143, false)], [(140, false), (143, false)]]
private def w_c0 : List (Std.Sat.CNF.Clause Nat) := w_c0_deg ++ w_c0_mono ++ w_c0_prog ++ w_c0_sd ++ w_c0_amo
private theorem w_c0_deg_eq : w_c0_deg = PathDecompBridge.encodeDegClauses 6 0 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c0_mono_eq : w_c0_mono = PathDecompBridge.encodeMonoClauses 6 3 6 6 0 := rfl
private theorem w_c0_prog_eq : w_c0_prog = PathDecompBridge.encodeProgClauses 6 3 6 6 0 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c0_sd_eq : w_c0_sd = PathDecompBridge.encodeStartDefClauses 6 3 6 6 0 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c0_amo_eq : w_c0_amo = PathDecompBridge.encodeStartAmoClauses 6 3 6 6 0 := rfl
private theorem w_c0_eq : w_c0 = PathDecompBridge.encodeColorClauses 6 3 6 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] 0 :=
  PathDecompBridge.append_eq_of_eq
    (PathDecompBridge.append_eq_of_eq
      (PathDecompBridge.append_eq_of_eq
        (PathDecompBridge.append_eq_of_eq w_c0_deg_eq w_c0_mono_eq)
        w_c0_prog_eq)
      w_c0_sd_eq)
    w_c0_amo_eq
private def w_c1_deg : List (Std.Sat.CNF.Clause Nat) := [[(13, false), (15, false)], [(12, false), (14, false)], [(12, false), (17, false)], [(13, false), (16, false)], [(14, false), (16, false)], [(15, false), (17, false)], [(19, false), (21, false)], [(18, false), (20, false)], [(18, false), (23, false)], [(19, false), (22, false)], [(20, false), (22, false)], [(21, false), (23, false)]]
private def w_c1_mono : List (Std.Sat.CNF.Clause Nat) := [[(67, false), (66, true)], [(68, false), (67, true)], [(69, false), (68, true)], [(70, false), (69, true)], [(72, false), (71, true)], [(73, false), (72, true)], [(74, false), (73, true)], [(75, false), (74, true)], [(77, false), (76, true)], [(78, false), (77, true)], [(79, false), (78, true)], [(80, false), (79, true)], [(82, false), (81, true)], [(83, false), (82, true)], [(84, false), (83, true)], [(85, false), (84, true)], [(87, false), (86, true)], [(88, false), (87, true)], [(89, false), (88, true)], [(90, false), (89, true)], [(92, false), (91, true)], [(93, false), (92, true)], [(94, false), (93, true)], [(95, false), (94, true)]]
private def w_c1_prog : List (Std.Sat.CNF.Clause Nat) := [[(12, false), (71, true)], [(12, false), (70, false)], [(12, false), (66, false), (72, true)], [(12, false), (67, false), (73, true)], [(12, false), (68, false), (74, true)], [(12, false), (69, false), (75, true)], [(13, false), (66, true)], [(13, false), (75, false)], [(13, false), (71, false), (67, true)], [(13, false), (72, false), (68, true)], [(13, false), (73, false), (69, true)], [(13, false), (74, false), (70, true)], [(14, false), (76, true)], [(14, false), (70, false)], [(14, false), (66, false), (77, true)], [(14, false), (67, false), (78, true)], [(14, false), (68, false), (79, true)], [(14, false), (69, false), (80, true)], [(15, false), (66, true)], [(15, false), (80, false)], [(15, false), (76, false), (67, true)], [(15, false), (77, false), (68, true)], [(15, false), (78, false), (69, true)], [(15, false), (79, false), (70, true)], [(16, false), (76, true)], [(16, false), (75, false)], [(16, false), (71, false), (77, true)], [(16, false), (72, false), (78, true)], [(16, false), (73, false), (79, true)], [(16, false), (74, false), (80, true)], [(17, false), (71, true)], [(17, false), (80, false)], [(17, false), (76, false), (72, true)], [(17, false), (77, false), (73, true)], [(17, false), (78, false), (74, true)], [(17, false), (79, false), (75, true)], [(18, false), (86, true)], [(18, false), (85, false)], [(18, false), (81, false), (87, true)], [(18, false), (82, false), (88, true)], [(18, false), (83, false), (89, true)], [(18, false), (84, false), (90, true)], [(19, false), (81, true)], [(19, false), (90, false)], [(19, false), (86, false), (82, true)], [(19, false), (87, false), (83, true)], [(19, false), (88, false), (84, true)], [(19, false), (89, false), (85, true)], [(20, false), (91, true)], [(20, false), (85, false)], [(20, false), (81, false), (92, true)], [(20, false), (82, false), (93, true)], [(20, false), (83, false), (94, true)], [(20, false), (84, false), (95, true)], [(21, false), (81, true)], [(21, false), (95, false)], [(21, false), (91, false), (82, true)], [(21, false), (92, false), (83, true)], [(21, false), (93, false), (84, true)], [(21, false), (94, false), (85, true)], [(22, false), (91, true)], [(22, false), (90, false)], [(22, false), (86, false), (92, true)], [(22, false), (87, false), (93, true)], [(22, false), (88, false), (94, true)], [(22, false), (89, false), (95, true)], [(23, false), (86, true)], [(23, false), (95, false)], [(23, false), (91, false), (87, true)], [(23, false), (92, false), (88, true)], [(23, false), (93, false), (89, true)], [(23, false), (94, false), (90, true)]]
private def w_c1_sd : List (Std.Sat.CNF.Clause Nat) := [[(12, false), (144, true)], [(14, false), (144, true)], [(144, false), (12, true), (14, true)], [(13, false), (145, true)], [(15, false), (145, true)], [(145, false), (13, true), (15, true)], [(144, false), (145, true), (146, true)], [(13, false), (147, true)], [(16, false), (147, true)], [(147, false), (13, true), (16, true)], [(12, false), (148, true)], [(17, false), (148, true)], [(148, false), (12, true), (17, true)], [(147, false), (148, true), (149, true)], [(15, false), (150, true)], [(17, false), (150, true)], [(150, false), (15, true), (17, true)], [(14, false), (151, true)], [(16, false), (151, true)], [(151, false), (14, true), (16, true)], [(150, false), (151, true), (152, true)], [(18, false), (153, true)], [(20, false), (153, true)], [(153, false), (18, true), (20, true)], [(19, false), (154, true)], [(21, false), (154, true)], [(154, false), (19, true), (21, true)], [(153, false), (154, true), (155, true)], [(19, false), (156, true)], [(22, false), (156, true)], [(156, false), (19, true), (22, true)], [(18, false), (157, true)], [(23, false), (157, true)], [(157, false), (18, true), (23, true)], [(156, false), (157, true), (158, true)], [(21, false), (159, true)], [(23, false), (159, true)], [(159, false), (21, true), (23, true)], [(20, false), (160, true)], [(22, false), (160, true)], [(160, false), (20, true), (22, true)], [(159, false), (160, true), (161, true)]]
private def w_c1_amo : List (Std.Sat.CNF.Clause Nat) := [[(146, false), (149, false)], [(146, false), (152, false)], [(146, false), (155, false)], [(146, false), (158, false)], [(146, false), (161, false)], [(149, false), (152, false)], [(149, false), (155, false)], [(149, false), (158, false)], [(149, false), (161, false)], [(152, false), (155, false)], [(152, false), (158, false)], [(152, false), (161, false)], [(155, false), (158, false)], [(155, false), (161, false)], [(158, false), (161, false)]]
private def w_c1 : List (Std.Sat.CNF.Clause Nat) := w_c1_deg ++ w_c1_mono ++ w_c1_prog ++ w_c1_sd ++ w_c1_amo
private theorem w_c1_deg_eq : w_c1_deg = PathDecompBridge.encodeDegClauses 6 1 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c1_mono_eq : w_c1_mono = PathDecompBridge.encodeMonoClauses 6 3 6 6 1 := rfl
private theorem w_c1_prog_eq : w_c1_prog = PathDecompBridge.encodeProgClauses 6 3 6 6 1 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c1_sd_eq : w_c1_sd = PathDecompBridge.encodeStartDefClauses 6 3 6 6 1 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c1_amo_eq : w_c1_amo = PathDecompBridge.encodeStartAmoClauses 6 3 6 6 1 := rfl
private theorem w_c1_eq : w_c1 = PathDecompBridge.encodeColorClauses 6 3 6 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] 1 :=
  PathDecompBridge.append_eq_of_eq
    (PathDecompBridge.append_eq_of_eq
      (PathDecompBridge.append_eq_of_eq
        (PathDecompBridge.append_eq_of_eq w_c1_deg_eq w_c1_mono_eq)
        w_c1_prog_eq)
      w_c1_sd_eq)
    w_c1_amo_eq
private def w_c2_deg : List (Std.Sat.CNF.Clause Nat) := [[(25, false), (27, false)], [(24, false), (26, false)], [(24, false), (29, false)], [(25, false), (28, false)], [(26, false), (28, false)], [(27, false), (29, false)], [(31, false), (33, false)], [(30, false), (32, false)], [(30, false), (35, false)], [(31, false), (34, false)], [(32, false), (34, false)], [(33, false), (35, false)]]
private def w_c2_mono : List (Std.Sat.CNF.Clause Nat) := [[(97, false), (96, true)], [(98, false), (97, true)], [(99, false), (98, true)], [(100, false), (99, true)], [(102, false), (101, true)], [(103, false), (102, true)], [(104, false), (103, true)], [(105, false), (104, true)], [(107, false), (106, true)], [(108, false), (107, true)], [(109, false), (108, true)], [(110, false), (109, true)], [(112, false), (111, true)], [(113, false), (112, true)], [(114, false), (113, true)], [(115, false), (114, true)], [(117, false), (116, true)], [(118, false), (117, true)], [(119, false), (118, true)], [(120, false), (119, true)], [(122, false), (121, true)], [(123, false), (122, true)], [(124, false), (123, true)], [(125, false), (124, true)]]
private def w_c2_prog : List (Std.Sat.CNF.Clause Nat) := [[(24, false), (101, true)], [(24, false), (100, false)], [(24, false), (96, false), (102, true)], [(24, false), (97, false), (103, true)], [(24, false), (98, false), (104, true)], [(24, false), (99, false), (105, true)], [(25, false), (96, true)], [(25, false), (105, false)], [(25, false), (101, false), (97, true)], [(25, false), (102, false), (98, true)], [(25, false), (103, false), (99, true)], [(25, false), (104, false), (100, true)], [(26, false), (106, true)], [(26, false), (100, false)], [(26, false), (96, false), (107, true)], [(26, false), (97, false), (108, true)], [(26, false), (98, false), (109, true)], [(26, false), (99, false), (110, true)], [(27, false), (96, true)], [(27, false), (110, false)], [(27, false), (106, false), (97, true)], [(27, false), (107, false), (98, true)], [(27, false), (108, false), (99, true)], [(27, false), (109, false), (100, true)], [(28, false), (106, true)], [(28, false), (105, false)], [(28, false), (101, false), (107, true)], [(28, false), (102, false), (108, true)], [(28, false), (103, false), (109, true)], [(28, false), (104, false), (110, true)], [(29, false), (101, true)], [(29, false), (110, false)], [(29, false), (106, false), (102, true)], [(29, false), (107, false), (103, true)], [(29, false), (108, false), (104, true)], [(29, false), (109, false), (105, true)], [(30, false), (116, true)], [(30, false), (115, false)], [(30, false), (111, false), (117, true)], [(30, false), (112, false), (118, true)], [(30, false), (113, false), (119, true)], [(30, false), (114, false), (120, true)], [(31, false), (111, true)], [(31, false), (120, false)], [(31, false), (116, false), (112, true)], [(31, false), (117, false), (113, true)], [(31, false), (118, false), (114, true)], [(31, false), (119, false), (115, true)], [(32, false), (121, true)], [(32, false), (115, false)], [(32, false), (111, false), (122, true)], [(32, false), (112, false), (123, true)], [(32, false), (113, false), (124, true)], [(32, false), (114, false), (125, true)], [(33, false), (111, true)], [(33, false), (125, false)], [(33, false), (121, false), (112, true)], [(33, false), (122, false), (113, true)], [(33, false), (123, false), (114, true)], [(33, false), (124, false), (115, true)], [(34, false), (121, true)], [(34, false), (120, false)], [(34, false), (116, false), (122, true)], [(34, false), (117, false), (123, true)], [(34, false), (118, false), (124, true)], [(34, false), (119, false), (125, true)], [(35, false), (116, true)], [(35, false), (125, false)], [(35, false), (121, false), (117, true)], [(35, false), (122, false), (118, true)], [(35, false), (123, false), (119, true)], [(35, false), (124, false), (120, true)]]
private def w_c2_sd : List (Std.Sat.CNF.Clause Nat) := [[(24, false), (162, true)], [(26, false), (162, true)], [(162, false), (24, true), (26, true)], [(25, false), (163, true)], [(27, false), (163, true)], [(163, false), (25, true), (27, true)], [(162, false), (163, true), (164, true)], [(25, false), (165, true)], [(28, false), (165, true)], [(165, false), (25, true), (28, true)], [(24, false), (166, true)], [(29, false), (166, true)], [(166, false), (24, true), (29, true)], [(165, false), (166, true), (167, true)], [(27, false), (168, true)], [(29, false), (168, true)], [(168, false), (27, true), (29, true)], [(26, false), (169, true)], [(28, false), (169, true)], [(169, false), (26, true), (28, true)], [(168, false), (169, true), (170, true)], [(30, false), (171, true)], [(32, false), (171, true)], [(171, false), (30, true), (32, true)], [(31, false), (172, true)], [(33, false), (172, true)], [(172, false), (31, true), (33, true)], [(171, false), (172, true), (173, true)], [(31, false), (174, true)], [(34, false), (174, true)], [(174, false), (31, true), (34, true)], [(30, false), (175, true)], [(35, false), (175, true)], [(175, false), (30, true), (35, true)], [(174, false), (175, true), (176, true)], [(33, false), (177, true)], [(35, false), (177, true)], [(177, false), (33, true), (35, true)], [(32, false), (178, true)], [(34, false), (178, true)], [(178, false), (32, true), (34, true)], [(177, false), (178, true), (179, true)]]
private def w_c2_amo : List (Std.Sat.CNF.Clause Nat) := [[(164, false), (167, false)], [(164, false), (170, false)], [(164, false), (173, false)], [(164, false), (176, false)], [(164, false), (179, false)], [(167, false), (170, false)], [(167, false), (173, false)], [(167, false), (176, false)], [(167, false), (179, false)], [(170, false), (173, false)], [(170, false), (176, false)], [(170, false), (179, false)], [(173, false), (176, false)], [(173, false), (179, false)], [(176, false), (179, false)]]
private def w_c2 : List (Std.Sat.CNF.Clause Nat) := w_c2_deg ++ w_c2_mono ++ w_c2_prog ++ w_c2_sd ++ w_c2_amo
private theorem w_c2_deg_eq : w_c2_deg = PathDecompBridge.encodeDegClauses 6 2 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c2_mono_eq : w_c2_mono = PathDecompBridge.encodeMonoClauses 6 3 6 6 2 := rfl
private theorem w_c2_prog_eq : w_c2_prog = PathDecompBridge.encodeProgClauses 6 3 6 6 2 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c2_sd_eq : w_c2_sd = PathDecompBridge.encodeStartDefClauses 6 3 6 6 2 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] := rfl
private theorem w_c2_amo_eq : w_c2_amo = PathDecompBridge.encodeStartAmoClauses 6 3 6 6 2 := rfl
private theorem w_c2_eq : w_c2 = PathDecompBridge.encodeColorClauses 6 3 6 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] [0, 1, 2, 3, 4, 5] 2 :=
  PathDecompBridge.append_eq_of_eq
    (PathDecompBridge.append_eq_of_eq
      (PathDecompBridge.append_eq_of_eq
        (PathDecompBridge.append_eq_of_eq w_c2_deg_eq w_c2_mono_eq)
        w_c2_prog_eq)
      w_c2_sd_eq)
    w_c2_amo_eq
private def w_py : List (Std.Sat.CNF.Clause Nat) := w_ec ++ (w_c0 ++ (w_c1 ++ (w_c2 ++ [])))
private theorem w_eq_list : w_py = PathDecompBridge.encodePathDecompClauses 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] 3 :=
  PathDecompBridge.append_eq_of_eq w_ec_eq (PathDecompBridge.append_eq_of_eq w_c0_eq (PathDecompBridge.append_eq_of_eq w_c1_eq (PathDecompBridge.append_eq_of_eq w_c2_eq rfl)))
private theorem w_cnf_eq : Std.Sat.CNF.mk (Array.mk w_py) = PathDecompBridge.encodePathDecompCnf 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] 3 :=
  PathDecompBridge.cnf_mk_eq_of_clauses_eq w_eq_list
private def witnessCnf : Std.Sat.CNF Nat := Std.Sat.CNF.mk (Array.mk w_py)
private theorem cnf_matches_encoder : witnessCnf = PathDecompBridge.encodePathDecompCnf 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] 3 := w_cnf_eq


namespace RupTerm
def litsSat (a : Nat -> Bool) : List (Prod Nat Bool) -> Prop
  | [] => False
  | (v, b) :: rest => Or (a v = b) (litsSat a rest)

theorem litsSat_of_eval {a : Nat -> Bool} {cl : Std.Sat.CNF.Clause Nat}
    (h : cl.eval a = true) : litsSat a cl := by
  induction cl with
  | nil => simp [Std.Sat.CNF.Clause.eval] at h
  | cons hd tl ih =>
    simp only [Std.Sat.CNF.Clause.eval, List.any_cons, Bool.or_eq_true, beq_iff_eq] at h
    exact h.imp id ih

theorem contra {a : Nat -> Bool} {v : Nat} {b : Bool}
    (h1 : a v = b) (h2 : a v = !b) : False := by
  rw [h1] at h2; cases b <;> contradiction

theorem elimL {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}
    (h : litsSat a ((v, b) :: r)) (hf : a v = !b) : litsSat a r :=
  h.elim (fun ht => False.elim (contra ht hf)) id

theorem elimR {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}
    (h : litsSat a ((v, b) :: r)) (hr : litsSat a r -> False) : a v = b :=
  h.elim id (fun hrest => False.elim (hr hrest))

theorem elimSame {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}
    (h : litsSat a ((v, b) :: r)) (hr : litsSat a r -> a v = b) : a v = b :=
  h.elim id hr

theorem ofUnit {a : Nat -> Bool} {v : Nat} {b : Bool}
    (h : litsSat a [(v, b)]) : a v = b :=
  h.elim id False.elim

theorem rupCons {a : Nat -> Bool} {v : Nat} {b : Bool} {r : List (Prod Nat Bool)}
    (h : a v = !b -> litsSat a r) : litsSat a ((v, b) :: r) := by
  cases hv : a v <;> cases b <;> simp_all [litsSat]

theorem cnf_list_all {a : Nat -> Bool} {cs : Array (Std.Sat.CNF.Clause Nat)}
    (h : (Std.Sat.CNF.mk cs).eval a = true) : cs.toList.all (fun c => c.eval a) = true := by
  simpa [Std.Sat.CNF.eval, Array.all_eq_true, List.all_eq_true] using h

theorem dropAll {a : Nat -> Bool} {l : List (Std.Sat.CNF.Clause Nat)} (k : Nat)
    (h : l.all (fun c => c.eval a) = true) : (l.drop k).all (fun c => c.eval a) = true := by
  rw [List.all_eq_true] at h ⊢
  intro x hx; exact h x (List.mem_of_mem_drop hx)

theorem getOpt {a : Nat -> Bool} {l : List (Std.Sat.CNF.Clause Nat)}
    (h : l.all (fun c => c.eval a) = true) (i : Nat) {c : Std.Sat.CNF.Clause Nat}
    (hi : l[i]? = some c) : litsSat a c := by
  rw [List.all_eq_true] at h
  exact litsSat_of_eval (h c (List.mem_of_getElem? hi))
end RupTerm

private def blkList_0 : List (Std.Sat.CNF.Clause Nat) := witnessCnf.clauses.toList
private theorem blk_0 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_0.all (fun c => c.eval a) = true := RupTerm.cnf_list_all h
private def blkList_1 : List (Std.Sat.CNF.Clause Nat) := blkList_0.drop 16
private theorem blk_1 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_1.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_0 a h)
private def blkList_2 : List (Std.Sat.CNF.Clause Nat) := blkList_1.drop 16
private theorem blk_2 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_2.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_1 a h)
private def blkList_3 : List (Std.Sat.CNF.Clause Nat) := blkList_2.drop 16
private theorem blk_3 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_3.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_2 a h)
private def blkList_4 : List (Std.Sat.CNF.Clause Nat) := blkList_3.drop 16
private theorem blk_4 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_4.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_3 a h)
private def blkList_5 : List (Std.Sat.CNF.Clause Nat) := blkList_4.drop 16
private theorem blk_5 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_5.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_4 a h)
private def blkList_6 : List (Std.Sat.CNF.Clause Nat) := blkList_5.drop 16
private theorem blk_6 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_6.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_5 a h)
private def blkList_7 : List (Std.Sat.CNF.Clause Nat) := blkList_6.drop 16
private theorem blk_7 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_7.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_6 a h)
private def blkList_8 : List (Std.Sat.CNF.Clause Nat) := blkList_7.drop 16
private theorem blk_8 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_8.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_7 a h)
private def blkList_9 : List (Std.Sat.CNF.Clause Nat) := blkList_8.drop 16
private theorem blk_9 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_9.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_8 a h)
private def blkList_10 : List (Std.Sat.CNF.Clause Nat) := blkList_9.drop 16
private theorem blk_10 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_10.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_9 a h)
private def blkList_11 : List (Std.Sat.CNF.Clause Nat) := blkList_10.drop 16
private theorem blk_11 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_11.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_10 a h)
private def blkList_12 : List (Std.Sat.CNF.Clause Nat) := blkList_11.drop 16
private theorem blk_12 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_12.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_11 a h)
private def blkList_13 : List (Std.Sat.CNF.Clause Nat) := blkList_12.drop 16
private theorem blk_13 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_13.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_12 a h)
private def blkList_14 : List (Std.Sat.CNF.Clause Nat) := blkList_13.drop 16
private theorem blk_14 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_14.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_13 a h)
private def blkList_15 : List (Std.Sat.CNF.Clause Nat) := blkList_14.drop 16
private theorem blk_15 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_15.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_14 a h)
private def blkList_16 : List (Std.Sat.CNF.Clause Nat) := blkList_15.drop 16
private theorem blk_16 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_16.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_15 a h)
private def blkList_17 : List (Std.Sat.CNF.Clause Nat) := blkList_16.drop 16
private theorem blk_17 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_17.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_16 a h)
private def blkList_18 : List (Std.Sat.CNF.Clause Nat) := blkList_17.drop 16
private theorem blk_18 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_18.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_17 a h)
private def blkList_19 : List (Std.Sat.CNF.Clause Nat) := blkList_18.drop 16
private theorem blk_19 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_19.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_18 a h)
private def blkList_20 : List (Std.Sat.CNF.Clause Nat) := blkList_19.drop 16
private theorem blk_20 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_20.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_19 a h)
private def blkList_21 : List (Std.Sat.CNF.Clause Nat) := blkList_20.drop 16
private theorem blk_21 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_21.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_20 a h)
private def blkList_22 : List (Std.Sat.CNF.Clause Nat) := blkList_21.drop 16
private theorem blk_22 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_22.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_21 a h)
private def blkList_23 : List (Std.Sat.CNF.Clause Nat) := blkList_22.drop 16
private theorem blk_23 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_23.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_22 a h)
private def blkList_24 : List (Std.Sat.CNF.Clause Nat) := blkList_23.drop 16
private theorem blk_24 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_24.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_23 a h)
private def blkList_25 : List (Std.Sat.CNF.Clause Nat) := blkList_24.drop 16
private theorem blk_25 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_25.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_24 a h)
private def blkList_26 : List (Std.Sat.CNF.Clause Nat) := blkList_25.drop 16
private theorem blk_26 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_26.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_25 a h)
private def blkList_27 : List (Std.Sat.CNF.Clause Nat) := blkList_26.drop 16
private theorem blk_27 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_27.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_26 a h)
private def blkList_28 : List (Std.Sat.CNF.Clause Nat) := blkList_27.drop 16
private theorem blk_28 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_28.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_27 a h)
private def blkList_29 : List (Std.Sat.CNF.Clause Nat) := blkList_28.drop 16
private theorem blk_29 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_29.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_28 a h)
private def blkList_30 : List (Std.Sat.CNF.Clause Nat) := blkList_29.drop 16
private theorem blk_30 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_30.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_29 a h)
private def blkList_31 : List (Std.Sat.CNF.Clause Nat) := blkList_30.drop 16
private theorem blk_31 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_31.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_30 a h)
private def blkList_32 : List (Std.Sat.CNF.Clause Nat) := blkList_31.drop 16
private theorem blk_32 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_32.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_31 a h)
private def blkList_33 : List (Std.Sat.CNF.Clause Nat) := blkList_32.drop 16
private theorem blk_33 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_33.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_32 a h)
private def blkList_34 : List (Std.Sat.CNF.Clause Nat) := blkList_33.drop 16
private theorem blk_34 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_34.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_33 a h)
private def blkList_35 : List (Std.Sat.CNF.Clause Nat) := blkList_34.drop 16
private theorem blk_35 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_35.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_34 a h)
private def blkList_36 : List (Std.Sat.CNF.Clause Nat) := blkList_35.drop 16
private theorem blk_36 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : blkList_36.all (fun c => c.eval a) = true := RupTerm.dropAll 16 (blk_35 a h)
private theorem orig_1 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, true), (1, true), (12, true), (13, true), (24, true), (25, true)] :=
  RupTerm.getOpt (blk_0 a h) 0 rfl
private theorem orig_2 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (1, false)] :=
  RupTerm.getOpt (blk_0 a h) 1 rfl
private theorem orig_3 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (12, false)] :=
  RupTerm.getOpt (blk_0 a h) 2 rfl
private theorem orig_4 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (13, false)] :=
  RupTerm.getOpt (blk_0 a h) 3 rfl
private theorem orig_5 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (24, false)] :=
  RupTerm.getOpt (blk_0 a h) 4 rfl
private theorem orig_6 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (25, false)] :=
  RupTerm.getOpt (blk_0 a h) 5 rfl
private theorem orig_7 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (12, false)] :=
  RupTerm.getOpt (blk_0 a h) 6 rfl
private theorem orig_9 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (24, false)] :=
  RupTerm.getOpt (blk_0 a h) 8 rfl
private theorem orig_10 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (25, false)] :=
  RupTerm.getOpt (blk_0 a h) 9 rfl
private theorem orig_11 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (13, false)] :=
  RupTerm.getOpt (blk_0 a h) 10 rfl
private theorem orig_12 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (24, false)] :=
  RupTerm.getOpt (blk_0 a h) 11 rfl
private theorem orig_13 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (25, false)] :=
  RupTerm.getOpt (blk_0 a h) 12 rfl
private theorem orig_14 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (24, false)] :=
  RupTerm.getOpt (blk_0 a h) 13 rfl
private theorem orig_15 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (25, false)] :=
  RupTerm.getOpt (blk_0 a h) 14 rfl
private theorem orig_16 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(24, false), (25, false)] :=
  RupTerm.getOpt (blk_0 a h) 15 rfl
private theorem orig_17 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, true), (3, true), (14, true), (15, true), (26, true), (27, true)] :=
  RupTerm.getOpt (blk_1 a h) 0 rfl
private theorem orig_18 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (3, false)] :=
  RupTerm.getOpt (blk_1 a h) 1 rfl
private theorem orig_19 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (14, false)] :=
  RupTerm.getOpt (blk_1 a h) 2 rfl
private theorem orig_20 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (15, false)] :=
  RupTerm.getOpt (blk_1 a h) 3 rfl
private theorem orig_21 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (26, false)] :=
  RupTerm.getOpt (blk_1 a h) 4 rfl
private theorem orig_22 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (27, false)] :=
  RupTerm.getOpt (blk_1 a h) 5 rfl
private theorem orig_25 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (26, false)] :=
  RupTerm.getOpt (blk_1 a h) 8 rfl
private theorem orig_26 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (27, false)] :=
  RupTerm.getOpt (blk_1 a h) 9 rfl
private theorem orig_27 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (15, false)] :=
  RupTerm.getOpt (blk_1 a h) 10 rfl
private theorem orig_29 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (27, false)] :=
  RupTerm.getOpt (blk_1 a h) 12 rfl
private theorem orig_30 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, false), (26, false)] :=
  RupTerm.getOpt (blk_1 a h) 13 rfl
private theorem orig_31 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, false), (27, false)] :=
  RupTerm.getOpt (blk_1 a h) 14 rfl
private theorem orig_32 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, false), (27, false)] :=
  RupTerm.getOpt (blk_1 a h) 15 rfl
private theorem orig_33 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, true), (5, true), (16, true), (17, true), (28, true), (29, true)] :=
  RupTerm.getOpt (blk_2 a h) 0 rfl
private theorem orig_34 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (5, false)] :=
  RupTerm.getOpt (blk_2 a h) 1 rfl
private theorem orig_35 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (16, false)] :=
  RupTerm.getOpt (blk_2 a h) 2 rfl
private theorem orig_36 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (17, false)] :=
  RupTerm.getOpt (blk_2 a h) 3 rfl
private theorem orig_37 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (28, false)] :=
  RupTerm.getOpt (blk_2 a h) 4 rfl
private theorem orig_38 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (29, false)] :=
  RupTerm.getOpt (blk_2 a h) 5 rfl
private theorem orig_39 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (16, false)] :=
  RupTerm.getOpt (blk_2 a h) 6 rfl
private theorem orig_40 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (17, false)] :=
  RupTerm.getOpt (blk_2 a h) 7 rfl
private theorem orig_41 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (28, false)] :=
  RupTerm.getOpt (blk_2 a h) 8 rfl
private theorem orig_42 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (29, false)] :=
  RupTerm.getOpt (blk_2 a h) 9 rfl
private theorem orig_43 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(16, false), (17, false)] :=
  RupTerm.getOpt (blk_2 a h) 10 rfl
private theorem orig_48 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, false), (29, false)] :=
  RupTerm.getOpt (blk_2 a h) 15 rfl
private theorem orig_49 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, true), (7, true), (18, true), (19, true), (30, true), (31, true)] :=
  RupTerm.getOpt (blk_3 a h) 0 rfl
private theorem orig_50 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (7, false)] :=
  RupTerm.getOpt (blk_3 a h) 1 rfl
private theorem orig_51 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (18, false)] :=
  RupTerm.getOpt (blk_3 a h) 2 rfl
private theorem orig_52 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (19, false)] :=
  RupTerm.getOpt (blk_3 a h) 3 rfl
private theorem orig_53 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (30, false)] :=
  RupTerm.getOpt (blk_3 a h) 4 rfl
private theorem orig_54 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (31, false)] :=
  RupTerm.getOpt (blk_3 a h) 5 rfl
private theorem orig_55 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (18, false)] :=
  RupTerm.getOpt (blk_3 a h) 6 rfl
private theorem orig_56 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (19, false)] :=
  RupTerm.getOpt (blk_3 a h) 7 rfl
private theorem orig_57 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (30, false)] :=
  RupTerm.getOpt (blk_3 a h) 8 rfl
private theorem orig_58 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (31, false)] :=
  RupTerm.getOpt (blk_3 a h) 9 rfl
private theorem orig_59 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (19, false)] :=
  RupTerm.getOpt (blk_3 a h) 10 rfl
private theorem orig_60 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (30, false)] :=
  RupTerm.getOpt (blk_3 a h) 11 rfl
private theorem orig_61 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (31, false)] :=
  RupTerm.getOpt (blk_3 a h) 12 rfl
private theorem orig_62 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (30, false)] :=
  RupTerm.getOpt (blk_3 a h) 13 rfl
private theorem orig_63 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (31, false)] :=
  RupTerm.getOpt (blk_3 a h) 14 rfl
private theorem orig_64 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(30, false), (31, false)] :=
  RupTerm.getOpt (blk_3 a h) 15 rfl
private theorem orig_65 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, true), (9, true), (20, true), (21, true), (32, true), (33, true)] :=
  RupTerm.getOpt (blk_4 a h) 0 rfl
private theorem orig_66 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (9, false)] :=
  RupTerm.getOpt (blk_4 a h) 1 rfl
private theorem orig_74 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(9, false), (33, false)] :=
  RupTerm.getOpt (blk_4 a h) 9 rfl
private theorem orig_75 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(20, false), (21, false)] :=
  RupTerm.getOpt (blk_4 a h) 10 rfl
private theorem orig_79 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (33, false)] :=
  RupTerm.getOpt (blk_4 a h) 14 rfl
private theorem orig_80 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(32, false), (33, false)] :=
  RupTerm.getOpt (blk_4 a h) 15 rfl
private theorem orig_81 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, true), (11, true), (22, true), (23, true), (34, true), (35, true)] :=
  RupTerm.getOpt (blk_5 a h) 0 rfl
private theorem orig_82 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (11, false)] :=
  RupTerm.getOpt (blk_5 a h) 1 rfl
private theorem orig_83 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (22, false)] :=
  RupTerm.getOpt (blk_5 a h) 2 rfl
private theorem orig_84 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (23, false)] :=
  RupTerm.getOpt (blk_5 a h) 3 rfl
private theorem orig_85 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (34, false)] :=
  RupTerm.getOpt (blk_5 a h) 4 rfl
private theorem orig_86 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (35, false)] :=
  RupTerm.getOpt (blk_5 a h) 5 rfl
private theorem orig_87 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, false), (22, false)] :=
  RupTerm.getOpt (blk_5 a h) 6 rfl
private theorem orig_88 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, false), (23, false)] :=
  RupTerm.getOpt (blk_5 a h) 7 rfl
private theorem orig_89 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, false), (34, false)] :=
  RupTerm.getOpt (blk_5 a h) 8 rfl
private theorem orig_90 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, false), (35, false)] :=
  RupTerm.getOpt (blk_5 a h) 9 rfl
private theorem orig_91 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, false), (23, false)] :=
  RupTerm.getOpt (blk_5 a h) 10 rfl
private theorem orig_93 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, false), (35, false)] :=
  RupTerm.getOpt (blk_5 a h) 12 rfl
private theorem orig_94 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (34, false)] :=
  RupTerm.getOpt (blk_5 a h) 13 rfl
private theorem orig_95 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (35, false)] :=
  RupTerm.getOpt (blk_5 a h) 14 rfl
private theorem orig_96 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(34, false), (35, false)] :=
  RupTerm.getOpt (blk_5 a h) 15 rfl
private theorem orig_98 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (2, false)] :=
  RupTerm.getOpt (blk_6 a h) 1 rfl
private theorem orig_100 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (4, false)] :=
  RupTerm.getOpt (blk_6 a h) 3 rfl
private theorem orig_101 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (4, false)] :=
  RupTerm.getOpt (blk_6 a h) 4 rfl
private theorem orig_102 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (5, false)] :=
  RupTerm.getOpt (blk_6 a h) 5 rfl
private theorem orig_105 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (11, false)] :=
  RupTerm.getOpt (blk_6 a h) 8 rfl
private theorem orig_106 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (10, false)] :=
  RupTerm.getOpt (blk_6 a h) 9 rfl
private theorem orig_107 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (10, false)] :=
  RupTerm.getOpt (blk_6 a h) 10 rfl
private theorem orig_108 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(9, false), (11, false)] :=
  RupTerm.getOpt (blk_6 a h) 11 rfl
private theorem orig_134 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (40, false)] :=
  RupTerm.getOpt (blk_8 a h) 5 rfl
private theorem orig_136 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (37, false), (43, true)] :=
  RupTerm.getOpt (blk_8 a h) 7 rfl
private theorem orig_139 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (36, true)] :=
  RupTerm.getOpt (blk_8 a h) 10 rfl
private theorem orig_143 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (43, false), (39, true)] :=
  RupTerm.getOpt (blk_8 a h) 14 rfl
private theorem orig_147 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (36, false), (47, true)] :=
  RupTerm.getOpt (blk_9 a h) 2 rfl
private theorem orig_150 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (39, false), (50, true)] :=
  RupTerm.getOpt (blk_9 a h) 5 rfl
private theorem orig_153 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (46, false), (37, true)] :=
  RupTerm.getOpt (blk_9 a h) 8 rfl
private theorem orig_156 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (49, false), (40, true)] :=
  RupTerm.getOpt (blk_9 a h) 11 rfl
private theorem orig_157 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (46, true)] :=
  RupTerm.getOpt (blk_9 a h) 12 rfl
private theorem orig_161 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (43, false), (49, true)] :=
  RupTerm.getOpt (blk_10 a h) 0 rfl
private theorem orig_164 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (50, false)] :=
  RupTerm.getOpt (blk_10 a h) 3 rfl
private theorem orig_166 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (47, false), (43, true)] :=
  RupTerm.getOpt (blk_10 a h) 5 rfl
private theorem orig_170 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (55, false)] :=
  RupTerm.getOpt (blk_10 a h) 9 rfl
private theorem orig_172 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (52, false), (58, true)] :=
  RupTerm.getOpt (blk_10 a h) 11 rfl
private theorem orig_176 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (60, false)] :=
  RupTerm.getOpt (blk_10 a h) 15 rfl
private theorem orig_178 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (57, false), (53, true)] :=
  RupTerm.getOpt (blk_11 a h) 1 rfl
private theorem orig_181 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (61, true)] :=
  RupTerm.getOpt (blk_11 a h) 4 rfl
private theorem orig_185 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (53, false), (64, true)] :=
  RupTerm.getOpt (blk_11 a h) 8 rfl
private theorem orig_189 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(9, false), (61, false), (52, true)] :=
  RupTerm.getOpt (blk_11 a h) 12 rfl
private theorem orig_192 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(9, false), (64, false), (55, true)] :=
  RupTerm.getOpt (blk_11 a h) 15 rfl
private theorem orig_193 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (61, true)] :=
  RupTerm.getOpt (blk_12 a h) 0 rfl
private theorem orig_197 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (58, false), (64, true)] :=
  RupTerm.getOpt (blk_12 a h) 4 rfl
private theorem orig_201 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, false), (61, false), (57, true)] :=
  RupTerm.getOpt (blk_12 a h) 8 rfl
private theorem orig_204 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, false), (64, false), (60, true)] :=
  RupTerm.getOpt (blk_12 a h) 11 rfl
private theorem orig_205 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (126, true)] :=
  RupTerm.getOpt (blk_12 a h) 12 rfl
private theorem orig_206 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(2, false), (126, true)] :=
  RupTerm.getOpt (blk_12 a h) 13 rfl
private theorem orig_208 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (127, true)] :=
  RupTerm.getOpt (blk_12 a h) 15 rfl
private theorem orig_209 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (127, true)] :=
  RupTerm.getOpt (blk_13 a h) 0 rfl
private theorem orig_210 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(127, false), (1, true), (3, true)] :=
  RupTerm.getOpt (blk_13 a h) 1 rfl
private theorem orig_211 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(126, false), (127, true), (128, true)] :=
  RupTerm.getOpt (blk_13 a h) 2 rfl
private theorem orig_212 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (129, true)] :=
  RupTerm.getOpt (blk_13 a h) 3 rfl
private theorem orig_213 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (129, true)] :=
  RupTerm.getOpt (blk_13 a h) 4 rfl
private theorem orig_215 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (130, true)] :=
  RupTerm.getOpt (blk_13 a h) 6 rfl
private theorem orig_216 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (130, true)] :=
  RupTerm.getOpt (blk_13 a h) 7 rfl
private theorem orig_217 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(130, false), (0, true), (5, true)] :=
  RupTerm.getOpt (blk_13 a h) 8 rfl
private theorem orig_218 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(129, false), (130, true), (131, true)] :=
  RupTerm.getOpt (blk_13 a h) 9 rfl
private theorem orig_219 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (132, true)] :=
  RupTerm.getOpt (blk_13 a h) 10 rfl
private theorem orig_220 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, false), (132, true)] :=
  RupTerm.getOpt (blk_13 a h) 11 rfl
private theorem orig_221 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(132, false), (3, true), (5, true)] :=
  RupTerm.getOpt (blk_13 a h) 12 rfl
private theorem orig_223 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, false), (133, true)] :=
  RupTerm.getOpt (blk_13 a h) 14 rfl
private theorem orig_224 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(133, false), (2, true), (4, true)] :=
  RupTerm.getOpt (blk_13 a h) 15 rfl
private theorem orig_225 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(132, false), (133, true), (134, true)] :=
  RupTerm.getOpt (blk_14 a h) 0 rfl
private theorem orig_226 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (135, true)] :=
  RupTerm.getOpt (blk_14 a h) 1 rfl
private theorem orig_227 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (135, true)] :=
  RupTerm.getOpt (blk_14 a h) 2 rfl
private theorem orig_228 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(135, false), (6, true), (8, true)] :=
  RupTerm.getOpt (blk_14 a h) 3 rfl
private theorem orig_229 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (136, true)] :=
  RupTerm.getOpt (blk_14 a h) 4 rfl
private theorem orig_231 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(136, false), (7, true), (9, true)] :=
  RupTerm.getOpt (blk_14 a h) 6 rfl
private theorem orig_232 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(135, false), (136, true), (137, true)] :=
  RupTerm.getOpt (blk_14 a h) 7 rfl
private theorem orig_233 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (138, true)] :=
  RupTerm.getOpt (blk_14 a h) 8 rfl
private theorem orig_234 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (138, true)] :=
  RupTerm.getOpt (blk_14 a h) 9 rfl
private theorem orig_235 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(138, false), (7, true), (10, true)] :=
  RupTerm.getOpt (blk_14 a h) 10 rfl
private theorem orig_236 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(6, false), (139, true)] :=
  RupTerm.getOpt (blk_14 a h) 11 rfl
private theorem orig_238 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(139, false), (6, true), (11, true)] :=
  RupTerm.getOpt (blk_14 a h) 13 rfl
private theorem orig_239 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(138, false), (139, true), (140, true)] :=
  RupTerm.getOpt (blk_14 a h) 14 rfl
private theorem orig_240 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(9, false), (141, true)] :=
  RupTerm.getOpt (blk_14 a h) 15 rfl
private theorem orig_241 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, false), (141, true)] :=
  RupTerm.getOpt (blk_15 a h) 0 rfl
private theorem orig_242 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(141, false), (9, true), (11, true)] :=
  RupTerm.getOpt (blk_15 a h) 1 rfl
private theorem orig_243 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (142, true)] :=
  RupTerm.getOpt (blk_15 a h) 2 rfl
private theorem orig_244 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (142, true)] :=
  RupTerm.getOpt (blk_15 a h) 3 rfl
private theorem orig_245 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(142, false), (8, true), (10, true)] :=
  RupTerm.getOpt (blk_15 a h) 4 rfl
private theorem orig_246 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(141, false), (142, true), (143, true)] :=
  RupTerm.getOpt (blk_15 a h) 5 rfl
private theorem orig_249 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (137, false)] :=
  RupTerm.getOpt (blk_15 a h) 8 rfl
private theorem orig_250 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (140, false)] :=
  RupTerm.getOpt (blk_15 a h) 9 rfl
private theorem orig_251 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (143, false)] :=
  RupTerm.getOpt (blk_15 a h) 10 rfl
private theorem orig_253 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (137, false)] :=
  RupTerm.getOpt (blk_15 a h) 12 rfl
private theorem orig_254 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (140, false)] :=
  RupTerm.getOpt (blk_15 a h) 13 rfl
private theorem orig_255 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (143, false)] :=
  RupTerm.getOpt (blk_15 a h) 14 rfl
private theorem orig_256 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (137, false)] :=
  RupTerm.getOpt (blk_15 a h) 15 rfl
private theorem orig_257 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (140, false)] :=
  RupTerm.getOpt (blk_16 a h) 0 rfl
private theorem orig_258 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (143, false)] :=
  RupTerm.getOpt (blk_16 a h) 1 rfl
private theorem orig_263 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (14, false)] :=
  RupTerm.getOpt (blk_16 a h) 6 rfl
private theorem orig_264 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (17, false)] :=
  RupTerm.getOpt (blk_16 a h) 7 rfl
private theorem orig_265 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (16, false)] :=
  RupTerm.getOpt (blk_16 a h) 8 rfl
private theorem orig_266 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (16, false)] :=
  RupTerm.getOpt (blk_16 a h) 9 rfl
private theorem orig_267 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, false), (17, false)] :=
  RupTerm.getOpt (blk_16 a h) 10 rfl
private theorem orig_268 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (21, false)] :=
  RupTerm.getOpt (blk_16 a h) 11 rfl
private theorem orig_269 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (20, false)] :=
  RupTerm.getOpt (blk_16 a h) 12 rfl
private theorem orig_270 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (23, false)] :=
  RupTerm.getOpt (blk_16 a h) 13 rfl
private theorem orig_271 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (22, false)] :=
  RupTerm.getOpt (blk_16 a h) 14 rfl
private theorem orig_273 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (23, false)] :=
  RupTerm.getOpt (blk_17 a h) 0 rfl
private theorem orig_298 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (71, true)] :=
  RupTerm.getOpt (blk_18 a h) 9 rfl
private theorem orig_302 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (68, false), (74, true)] :=
  RupTerm.getOpt (blk_18 a h) 13 rfl
private theorem orig_304 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (66, true)] :=
  RupTerm.getOpt (blk_18 a h) 15 rfl
private theorem orig_308 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (73, false), (69, true)] :=
  RupTerm.getOpt (blk_19 a h) 3 rfl
private theorem orig_312 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (66, false), (77, true)] :=
  RupTerm.getOpt (blk_19 a h) 7 rfl
private theorem orig_315 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (69, false), (80, true)] :=
  RupTerm.getOpt (blk_19 a h) 10 rfl
private theorem orig_317 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, false), (80, false)] :=
  RupTerm.getOpt (blk_19 a h) 12 rfl
private theorem orig_319 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, false), (77, false), (68, true)] :=
  RupTerm.getOpt (blk_19 a h) 14 rfl
private theorem orig_324 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(16, false), (71, false), (77, true)] :=
  RupTerm.getOpt (blk_20 a h) 3 rfl
private theorem orig_327 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(16, false), (74, false), (80, true)] :=
  RupTerm.getOpt (blk_20 a h) 6 rfl
private theorem orig_329 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, false), (80, false)] :=
  RupTerm.getOpt (blk_20 a h) 8 rfl
private theorem orig_331 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, false), (77, false), (73, true)] :=
  RupTerm.getOpt (blk_20 a h) 10 rfl
private theorem orig_336 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (81, false), (87, true)] :=
  RupTerm.getOpt (blk_20 a h) 15 rfl
private theorem orig_339 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (84, false), (90, true)] :=
  RupTerm.getOpt (blk_21 a h) 2 rfl
private theorem orig_341 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (90, false)] :=
  RupTerm.getOpt (blk_21 a h) 4 rfl
private theorem orig_343 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (87, false), (83, true)] :=
  RupTerm.getOpt (blk_21 a h) 6 rfl
private theorem orig_346 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(20, false), (91, true)] :=
  RupTerm.getOpt (blk_21 a h) 9 rfl
private theorem orig_350 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(20, false), (83, false), (94, true)] :=
  RupTerm.getOpt (blk_21 a h) 13 rfl
private theorem orig_352 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (81, true)] :=
  RupTerm.getOpt (blk_21 a h) 15 rfl
private theorem orig_356 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (93, false), (84, true)] :=
  RupTerm.getOpt (blk_22 a h) 3 rfl
private theorem orig_359 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, false), (90, false)] :=
  RupTerm.getOpt (blk_22 a h) 6 rfl
private theorem orig_361 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, false), (87, false), (93, true)] :=
  RupTerm.getOpt (blk_22 a h) 8 rfl
private theorem orig_366 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (91, false), (87, true)] :=
  RupTerm.getOpt (blk_22 a h) 13 rfl
private theorem orig_369 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (94, false), (90, true)] :=
  RupTerm.getOpt (blk_23 a h) 0 rfl
private theorem orig_370 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (144, true)] :=
  RupTerm.getOpt (blk_23 a h) 1 rfl
private theorem orig_371 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (144, true)] :=
  RupTerm.getOpt (blk_23 a h) 2 rfl
private theorem orig_375 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(145, false), (13, true), (15, true)] :=
  RupTerm.getOpt (blk_23 a h) 6 rfl
private theorem orig_376 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(144, false), (145, true), (146, true)] :=
  RupTerm.getOpt (blk_23 a h) 7 rfl
private theorem orig_377 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (147, true)] :=
  RupTerm.getOpt (blk_23 a h) 8 rfl
private theorem orig_378 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(16, false), (147, true)] :=
  RupTerm.getOpt (blk_23 a h) 9 rfl
private theorem orig_380 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(12, false), (148, true)] :=
  RupTerm.getOpt (blk_23 a h) 11 rfl
private theorem orig_382 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(148, false), (12, true), (17, true)] :=
  RupTerm.getOpt (blk_23 a h) 13 rfl
private theorem orig_383 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(147, false), (148, true), (149, true)] :=
  RupTerm.getOpt (blk_23 a h) 14 rfl
private theorem orig_384 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, false), (150, true)] :=
  RupTerm.getOpt (blk_23 a h) 15 rfl
private theorem orig_385 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, false), (150, true)] :=
  RupTerm.getOpt (blk_24 a h) 0 rfl
private theorem orig_386 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(150, false), (15, true), (17, true)] :=
  RupTerm.getOpt (blk_24 a h) 1 rfl
private theorem orig_389 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(151, false), (14, true), (16, true)] :=
  RupTerm.getOpt (blk_24 a h) 4 rfl
private theorem orig_390 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(150, false), (151, true), (152, true)] :=
  RupTerm.getOpt (blk_24 a h) 5 rfl
private theorem orig_391 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (153, true)] :=
  RupTerm.getOpt (blk_24 a h) 6 rfl
private theorem orig_392 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(20, false), (153, true)] :=
  RupTerm.getOpt (blk_24 a h) 7 rfl
private theorem orig_396 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(154, false), (19, true), (21, true)] :=
  RupTerm.getOpt (blk_24 a h) 11 rfl
private theorem orig_397 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(153, false), (154, true), (155, true)] :=
  RupTerm.getOpt (blk_24 a h) 12 rfl
private theorem orig_398 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (156, true)] :=
  RupTerm.getOpt (blk_24 a h) 13 rfl
private theorem orig_399 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, false), (156, true)] :=
  RupTerm.getOpt (blk_24 a h) 14 rfl
private theorem orig_401 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (157, true)] :=
  RupTerm.getOpt (blk_25 a h) 0 rfl
private theorem orig_402 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (157, true)] :=
  RupTerm.getOpt (blk_25 a h) 1 rfl
private theorem orig_403 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, false), (18, true), (23, true)] :=
  RupTerm.getOpt (blk_25 a h) 2 rfl
private theorem orig_404 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(156, false), (157, true), (158, true)] :=
  RupTerm.getOpt (blk_25 a h) 3 rfl
private theorem orig_405 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (159, true)] :=
  RupTerm.getOpt (blk_25 a h) 4 rfl
private theorem orig_406 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (159, true)] :=
  RupTerm.getOpt (blk_25 a h) 5 rfl
private theorem orig_410 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(160, false), (20, true), (22, true)] :=
  RupTerm.getOpt (blk_25 a h) 9 rfl
private theorem orig_411 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(159, false), (160, true), (161, true)] :=
  RupTerm.getOpt (blk_25 a h) 10 rfl
private theorem orig_414 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(146, false), (155, false)] :=
  RupTerm.getOpt (blk_25 a h) 13 rfl
private theorem orig_415 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(146, false), (158, false)] :=
  RupTerm.getOpt (blk_25 a h) 14 rfl
private theorem orig_416 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(146, false), (161, false)] :=
  RupTerm.getOpt (blk_25 a h) 15 rfl
private theorem orig_418 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(149, false), (155, false)] :=
  RupTerm.getOpt (blk_26 a h) 1 rfl
private theorem orig_419 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(149, false), (158, false)] :=
  RupTerm.getOpt (blk_26 a h) 2 rfl
private theorem orig_420 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(149, false), (161, false)] :=
  RupTerm.getOpt (blk_26 a h) 3 rfl
private theorem orig_421 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, false), (155, false)] :=
  RupTerm.getOpt (blk_26 a h) 4 rfl
private theorem orig_422 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, false), (158, false)] :=
  RupTerm.getOpt (blk_26 a h) 5 rfl
private theorem orig_423 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, false), (161, false)] :=
  RupTerm.getOpt (blk_26 a h) 6 rfl
private theorem orig_427 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(25, false), (27, false)] :=
  RupTerm.getOpt (blk_26 a h) 10 rfl
private theorem orig_428 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(24, false), (26, false)] :=
  RupTerm.getOpt (blk_26 a h) 11 rfl
private theorem orig_429 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(24, false), (29, false)] :=
  RupTerm.getOpt (blk_26 a h) 12 rfl
private theorem orig_430 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(25, false), (28, false)] :=
  RupTerm.getOpt (blk_26 a h) 13 rfl
private theorem orig_431 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, false), (28, false)] :=
  RupTerm.getOpt (blk_26 a h) 14 rfl
private theorem orig_432 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (29, false)] :=
  RupTerm.getOpt (blk_26 a h) 15 rfl
private theorem orig_433 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(31, false), (33, false)] :=
  RupTerm.getOpt (blk_27 a h) 0 rfl
private theorem orig_434 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(30, false), (32, false)] :=
  RupTerm.getOpt (blk_27 a h) 1 rfl
private theorem orig_435 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(30, false), (35, false)] :=
  RupTerm.getOpt (blk_27 a h) 2 rfl
private theorem orig_437 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(32, false), (34, false)] :=
  RupTerm.getOpt (blk_27 a h) 4 rfl
private theorem orig_438 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(33, false), (35, false)] :=
  RupTerm.getOpt (blk_27 a h) 5 rfl
private theorem orig_464 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(24, false), (100, false)] :=
  RupTerm.getOpt (blk_28 a h) 15 rfl
private theorem orig_466 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(24, false), (97, false), (103, true)] :=
  RupTerm.getOpt (blk_29 a h) 1 rfl
private theorem orig_469 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(25, false), (96, true)] :=
  RupTerm.getOpt (blk_29 a h) 4 rfl
private theorem orig_473 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(25, false), (103, false), (99, true)] :=
  RupTerm.getOpt (blk_29 a h) 8 rfl
private theorem orig_477 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, false), (96, false), (107, true)] :=
  RupTerm.getOpt (blk_29 a h) 12 rfl
private theorem orig_480 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, false), (99, false), (110, true)] :=
  RupTerm.getOpt (blk_29 a h) 15 rfl
private theorem orig_483 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (106, false), (97, true)] :=
  RupTerm.getOpt (blk_30 a h) 2 rfl
private theorem orig_486 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (109, false), (100, true)] :=
  RupTerm.getOpt (blk_30 a h) 5 rfl
private theorem orig_487 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, false), (106, true)] :=
  RupTerm.getOpt (blk_30 a h) 6 rfl
private theorem orig_491 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, false), (103, false), (109, true)] :=
  RupTerm.getOpt (blk_30 a h) 10 rfl
private theorem orig_494 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, false), (110, false)] :=
  RupTerm.getOpt (blk_30 a h) 13 rfl
private theorem orig_496 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, false), (107, false), (103, true)] :=
  RupTerm.getOpt (blk_30 a h) 15 rfl
private theorem orig_501 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(30, false), (111, false), (117, true)] :=
  RupTerm.getOpt (blk_31 a h) 4 rfl
private theorem orig_504 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(30, false), (114, false), (120, true)] :=
  RupTerm.getOpt (blk_31 a h) 7 rfl
private theorem orig_505 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(31, false), (111, true)] :=
  RupTerm.getOpt (blk_31 a h) 8 rfl
private theorem orig_509 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(31, false), (118, false), (114, true)] :=
  RupTerm.getOpt (blk_31 a h) 12 rfl
private theorem orig_513 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(32, false), (111, false), (122, true)] :=
  RupTerm.getOpt (blk_32 a h) 0 rfl
private theorem orig_516 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(32, false), (114, false), (125, true)] :=
  RupTerm.getOpt (blk_32 a h) 3 rfl
private theorem orig_517 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(33, false), (111, true)] :=
  RupTerm.getOpt (blk_32 a h) 4 rfl
private theorem orig_521 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(33, false), (123, false), (114, true)] :=
  RupTerm.getOpt (blk_32 a h) 8 rfl
private theorem orig_524 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(34, false), (120, false)] :=
  RupTerm.getOpt (blk_32 a h) 11 rfl
private theorem orig_526 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(34, false), (117, false), (123, true)] :=
  RupTerm.getOpt (blk_32 a h) 13 rfl
private theorem orig_530 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(35, false), (125, false)] :=
  RupTerm.getOpt (blk_33 a h) 1 rfl
private theorem orig_532 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(35, false), (122, false), (118, true)] :=
  RupTerm.getOpt (blk_33 a h) 3 rfl
private theorem orig_535 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(24, false), (162, true)] :=
  RupTerm.getOpt (blk_33 a h) 6 rfl
private theorem orig_536 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, false), (162, true)] :=
  RupTerm.getOpt (blk_33 a h) 7 rfl
private theorem orig_537 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(162, false), (24, true), (26, true)] :=
  RupTerm.getOpt (blk_33 a h) 8 rfl
private theorem orig_538 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(25, false), (163, true)] :=
  RupTerm.getOpt (blk_33 a h) 9 rfl
private theorem orig_539 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (163, true)] :=
  RupTerm.getOpt (blk_33 a h) 10 rfl
private theorem orig_540 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(163, false), (25, true), (27, true)] :=
  RupTerm.getOpt (blk_33 a h) 11 rfl
private theorem orig_541 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(162, false), (163, true), (164, true)] :=
  RupTerm.getOpt (blk_33 a h) 12 rfl
private theorem orig_542 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(25, false), (165, true)] :=
  RupTerm.getOpt (blk_33 a h) 13 rfl
private theorem orig_543 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, false), (165, true)] :=
  RupTerm.getOpt (blk_33 a h) 14 rfl
private theorem orig_544 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(165, false), (25, true), (28, true)] :=
  RupTerm.getOpt (blk_33 a h) 15 rfl
private theorem orig_545 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(24, false), (166, true)] :=
  RupTerm.getOpt (blk_34 a h) 0 rfl
private theorem orig_547 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(166, false), (24, true), (29, true)] :=
  RupTerm.getOpt (blk_34 a h) 2 rfl
private theorem orig_548 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(165, false), (166, true), (167, true)] :=
  RupTerm.getOpt (blk_34 a h) 3 rfl
private theorem orig_549 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (168, true)] :=
  RupTerm.getOpt (blk_34 a h) 4 rfl
private theorem orig_550 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, false), (168, true)] :=
  RupTerm.getOpt (blk_34 a h) 5 rfl
private theorem orig_552 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, false), (169, true)] :=
  RupTerm.getOpt (blk_34 a h) 7 rfl
private theorem orig_553 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, false), (169, true)] :=
  RupTerm.getOpt (blk_34 a h) 8 rfl
private theorem orig_554 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(169, false), (26, true), (28, true)] :=
  RupTerm.getOpt (blk_34 a h) 9 rfl
private theorem orig_555 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(168, false), (169, true), (170, true)] :=
  RupTerm.getOpt (blk_34 a h) 10 rfl
private theorem orig_556 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(30, false), (171, true)] :=
  RupTerm.getOpt (blk_34 a h) 11 rfl
private theorem orig_557 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(32, false), (171, true)] :=
  RupTerm.getOpt (blk_34 a h) 12 rfl
private theorem orig_558 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(171, false), (30, true), (32, true)] :=
  RupTerm.getOpt (blk_34 a h) 13 rfl
private theorem orig_561 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(172, false), (31, true), (33, true)] :=
  RupTerm.getOpt (blk_35 a h) 0 rfl
private theorem orig_562 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(171, false), (172, true), (173, true)] :=
  RupTerm.getOpt (blk_35 a h) 1 rfl
private theorem orig_563 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(31, false), (174, true)] :=
  RupTerm.getOpt (blk_35 a h) 2 rfl
private theorem orig_564 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(34, false), (174, true)] :=
  RupTerm.getOpt (blk_35 a h) 3 rfl
private theorem orig_568 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(175, false), (30, true), (35, true)] :=
  RupTerm.getOpt (blk_35 a h) 7 rfl
private theorem orig_569 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(174, false), (175, true), (176, true)] :=
  RupTerm.getOpt (blk_35 a h) 8 rfl
private theorem orig_570 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(33, false), (177, true)] :=
  RupTerm.getOpt (blk_35 a h) 9 rfl
private theorem orig_571 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(35, false), (177, true)] :=
  RupTerm.getOpt (blk_35 a h) 10 rfl
private theorem orig_573 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(32, false), (178, true)] :=
  RupTerm.getOpt (blk_35 a h) 12 rfl
private theorem orig_575 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(178, false), (32, true), (34, true)] :=
  RupTerm.getOpt (blk_35 a h) 14 rfl
private theorem orig_576 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(177, false), (178, true), (179, true)] :=
  RupTerm.getOpt (blk_35 a h) 15 rfl
private theorem orig_578 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(164, false), (170, false)] :=
  RupTerm.getOpt (blk_36 a h) 1 rfl
private theorem orig_579 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(164, false), (173, false)] :=
  RupTerm.getOpt (blk_36 a h) 2 rfl
private theorem orig_580 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(164, false), (176, false)] :=
  RupTerm.getOpt (blk_36 a h) 3 rfl
private theorem orig_581 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(164, false), (179, false)] :=
  RupTerm.getOpt (blk_36 a h) 4 rfl
private theorem orig_582 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false), (170, false)] :=
  RupTerm.getOpt (blk_36 a h) 5 rfl
private theorem orig_583 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false), (173, false)] :=
  RupTerm.getOpt (blk_36 a h) 6 rfl
private theorem orig_584 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false), (176, false)] :=
  RupTerm.getOpt (blk_36 a h) 7 rfl
private theorem orig_585 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false), (179, false)] :=
  RupTerm.getOpt (blk_36 a h) 8 rfl
private theorem orig_586 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(170, false), (173, false)] :=
  RupTerm.getOpt (blk_36 a h) 9 rfl
private theorem orig_587 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(170, false), (176, false)] :=
  RupTerm.getOpt (blk_36 a h) 10 rfl
private theorem orig_588 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(170, false), (179, false)] :=
  RupTerm.getOpt (blk_36 a h) 11 rfl
private theorem der_592 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(142, true), (22, true), (23, true), (34, true), (35, true), (143, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (orig_246 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a5)))
    let u1 := (RupTerm.elimR (orig_241 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_81 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a1) _a2) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (orig_244 a h) u2) _a0)
  )
private theorem der_593 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(141, true), (20, true), (21, true), (22, true), (23, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_240 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_241 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_65 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a1) _a2) _a5) _a6)))
    let u3 := (RupTerm.elimR (orig_81 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a3) _a4) _a7) _a8)))
    (RupTerm.elimL (RupTerm.elimL (orig_107 a h) u2) u3)
  )
private theorem der_594 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(11, true), (18, true), (19, true), (22, true), (23, true), (30, true), (31, true), (34, true), (35, true), (141, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_81 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a3) _a4) _a7) _a8)))
    let u1 := (RupTerm.elimR (orig_106 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a1) _a2) _a5) _a6)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_242 a h) _a9) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_193 a h) u0))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_170 a h) u2))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_192 a h) u3) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_189 a h) u3) u4))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_197 a h) u0) (fun ht => (RupTerm.elimL ht u6)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_172 a h) u2) u7) u8)
  )
private theorem der_595 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (7, false), (11, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_181 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_176 a h) _a1))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_204 a h) _a2) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_201 a h) _a2) u0))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_185 a h) _a0) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_178 a h) _a1) u3) u4)
  )
private theorem der_596 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, true), (20, true), (21, true), (22, true), (23, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (158, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => False.elim (
    let u0 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a11)))
    let u2 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (der_593 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a7) _a8) _a9) _a10)))
    let u4 := (RupTerm.elimR (der_594 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u2) _a3) _a4) _a5) _a6) _a9) _a10) u3)))
    let u5 := (RupTerm.elimR (orig_105 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_49 a h) u5) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u2) _a5) _a6)))
    let u7 := (RupTerm.elimR (der_595 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u4)))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_65 a h) u7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a7) _a8)))
    (RupTerm.elimL (RupTerm.elimL (orig_108 a h) u8) u4)
  )
private theorem der_597 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(133, true), (16, true), (17, true), (28, true), (29, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (orig_225 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a5)))
    let u1 := (RupTerm.elimR (orig_220 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_33 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a1) _a2) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (orig_223 a h) u2) _a0)
  )
private theorem der_598 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(132, true), (14, true), (15, true), (16, true), (17, true), (26, true), (27, true), (28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_219 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_220 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_17 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a1) _a2) _a5) _a6)))
    let u3 := (RupTerm.elimR (orig_33 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a3) _a4) _a7) _a8)))
    (RupTerm.elimL (RupTerm.elimL (orig_101 a h) u2) u3)
  )
private theorem der_599 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(5, true), (12, true), (13, true), (16, true), (17, true), (24, true), (25, true), (28, true), (29, true), (132, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_33 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a3) _a4) _a7) _a8)))
    let u1 := (RupTerm.elimR (orig_100 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_1 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a1) _a2) _a5) _a6)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_221 a h) _a9) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_157 a h) u0))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_134 a h) u2))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_153 a h) u3) u4))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_156 a h) u3) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_136 a h) u2) u6))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_161 a h) u0) u8) u7)
  )
private theorem der_600 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(148, true), (16, true), (17, true), (24, true), (25, true), (28, true), (29, true), (132, false), (133, false), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_380 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a9)))
    let u2 := (RupTerm.elimR (orig_377 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (der_599 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u2) _a1) _a2) _a3) _a4) _a5) _a6) _a7)))
    let u4 := (RupTerm.elimR (orig_34 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_164 a h) u3))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_224 a h) _a8) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_150 a h) u6) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_98 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_1 a h) u8) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u2) _a3) _a4)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_139 a h) u9))
    let u11 := (RupTerm.elimR (RupTerm.elimL (orig_143 a h) u9) (fun ht => (RupTerm.elimL ht u7)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_147 a h) u6) u10))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_166 a h) u3) u12) u11)
  )
private theorem der_601 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(16, false), (150, true), (155, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_43 a h) _a0))
    let u1 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_378 a h) _a0))
    let u3 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (orig_414 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u5 := (RupTerm.elimR (orig_418 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u6 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u3)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_383 a h) u2) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u4)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_382 a h) u7) (fun ht => (RupTerm.elimL ht u0)))
    (RupTerm.elimL (RupTerm.elimL (orig_370 a h) u9) u8)
  )
private theorem der_602 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(150, true), (151, false), (155, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_385 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_414 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u3 := (RupTerm.elimR (orig_418 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u4 := (RupTerm.elimR (der_601 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a2)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_389 a h) _a1) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_263 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_371 a h) u5))
    let u8 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u1)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_376 a h) u7) (fun ht => (RupTerm.elimL ht u2)))
    let u10 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u3)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (orig_375 a h) u9) (fun ht => (RupTerm.elimL ht u0)))
    (RupTerm.elimL (RupTerm.elimL (orig_377 a h) u11) u10)
  )
private theorem der_603 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, true), (149, true), (150, false), (151, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (orig_386 a h) _a2) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_317 a h) u0))
    let u2 := (RupTerm.elimR (orig_27 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_389 a h) _a3) u2))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_378 a h) u3))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_327 a h) u3) (fun ht => (RupTerm.elimL ht u1)))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_383 a h) u4) (fun ht => (RupTerm.elimL ht _a1)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_382 a h) u6) (fun ht => (RupTerm.elimL ht _a0)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_298 a h) u7))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_302 a h) u7) (fun ht => (RupTerm.elimL ht u5)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_324 a h) u3) u8))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_319 a h) u0) u10) u9)
  )
private theorem der_604 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(151, false), (155, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (orig_414 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u1 := (RupTerm.elimR (orig_418 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u2 := (RupTerm.elimR (der_602 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a1)))
    let u3 := (RupTerm.elimR (der_603 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) u2) _a0)))
    let u4 := (RupTerm.elimR (orig_43 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_267 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_329 a h) u3))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_389 a h) _a0) (fun ht => (RupTerm.elimL ht u4)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_371 a h) u7))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_315 a h) u7) (fun ht => (RupTerm.elimL ht u6)))
    let u10 := (RupTerm.elimR (RupTerm.elimL (orig_376 a h) u8) (fun ht => (RupTerm.elimL ht u0)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (orig_375 a h) u10) (fun ht => (RupTerm.elimL ht u5)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_304 a h) u11))
    let u13 := (RupTerm.elimR (RupTerm.elimL (orig_308 a h) u11) (fun ht => (RupTerm.elimL ht u9)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_312 a h) u7) u12))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_331 a h) u3) u14) u13)
  )
private theorem der_605 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (155, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (orig_11 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_377 a h) _a0))
    let u2 := (RupTerm.elimR (orig_418 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u3 := (RupTerm.elimR (orig_421 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (der_604 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_383 a h) u1) (fun ht => (RupTerm.elimL ht u2)))
    let u6 := (RupTerm.elimR (orig_390 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u3)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_382 a h) u5) u0))
    (RupTerm.elimL (RupTerm.elimL (orig_385 a h) u7) u6)
  )
private theorem der_606 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(155, false), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_414 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_418 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_421 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (der_605 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.elimR (der_604 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u5 := (RupTerm.elimR (orig_390 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u2)))
    let u6 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_385 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u6)))
    let u9 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u0)))
    let u10 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u7)))
    let u13 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u1)))
    let u14 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.elimR (der_598 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) u6) u14) u7) _a3) _a4) _a5) _a6)))
    let u16 := (RupTerm.elimR (der_599 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u10) u3) u14) u7) _a1) _a2) _a5) _a6) u15)))
    let u17 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (orig_164 a h) u16))
    let u19 := (RupTerm.elimR (orig_17 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u17) u11) u6) _a3) _a4)))
    let u20 := (RupTerm.elimR (RupTerm.elimL (orig_150 a h) u19) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_98 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u22 := (RupTerm.elimR (RupTerm.elimL (orig_1 a h) u21) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u10) u3) _a1) _a2)))
    let u23 := (RupTerm.ofUnit (RupTerm.elimL (orig_139 a h) u22))
    let u24 := (RupTerm.elimR (RupTerm.elimL (orig_143 a h) u22) (fun ht => (RupTerm.elimL ht u20)))
    let u25 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_147 a h) u19) u23))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_166 a h) u16) u25) u24)
  )
private theorem der_607 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(148, true), (13, true), (17, true), (24, true), (25, true), (28, true), (29, true), (137, false), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_249 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u1 := (RupTerm.elimR (orig_256 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u2 := (RupTerm.elimR (orig_380 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a8)))
    let u4 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (der_597 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) _a2) _a5) _a6) u1)))
    let u6 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_600 a h) _a0) u4) _a2) _a3) _a4) _a5) _a6) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) _a8)))
    let u7 := (RupTerm.elimR (orig_219 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_220 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.elimR (orig_33 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u4) _a2) _a5) _a6)))
    let u10 := (RupTerm.elimR (orig_100 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (orig_1 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u10) u2) _a1) _a3) _a4)))
    let u12 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u7)))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u11))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_211 a h) u13) u12) u0)
  )
private theorem der_608 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(150, false), (17, true), (149, true), (152, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (orig_390 a h) _a0) (fun ht => (RupTerm.elimL ht _a3)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_603 a h) _a1) _a2) _a0) u0)
  )
private theorem der_609 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, true), (15, true), (17, true), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a1)))
    let u1 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a9)))
    let u2 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) _a2)))
    let u5 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a10)))
    let u6 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (der_598 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) _a1) u6) _a2) _a5) _a6) _a7) _a8)))
    let u8 := (RupTerm.elimR (der_599 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a0) u6) _a2) _a3) _a4) _a7) _a8) u7)))
    let u9 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_164 a h) u8))
    let u11 := (RupTerm.elimR (orig_17 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) u3) _a1) _a5) _a6)))
    let u12 := (RupTerm.elimR (RupTerm.elimL (orig_150 a h) u11) (fun ht => (RupTerm.elimL ht u10)))
    let u13 := (RupTerm.elimR (orig_98 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u14 := (RupTerm.elimR (RupTerm.elimL (orig_1 a h) u13) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a0) _a3) _a4)))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (orig_139 a h) u14))
    let u16 := (RupTerm.elimR (RupTerm.elimL (orig_143 a h) u14) (fun ht => (RupTerm.elimL ht u12)))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_147 a h) u11) u15))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_166 a h) u8) u17) u16)
  )
private theorem der_610 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, true), (17, true), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (der_609 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9)))
    let u1 := (RupTerm.elimR (orig_11 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_377 a h) u0))
    let u3 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_383 a h) u2) u3) _a9)
  )
private theorem der_611 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(149, true), (17, true), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true), (158, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_415 a h) (fun ht => (RupTerm.elimL ht _a8)))
    let u1 := (RupTerm.elimR (orig_422 a h) (fun ht => (RupTerm.elimL ht _a8)))
    let u2 := (RupTerm.elimR (der_610 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) u0) _a0)))
    let u3 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a0) u1)))
    (RupTerm.elimL (RupTerm.elimL (orig_384 a h) u2) u3)
  )
private theorem der_612 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(158, false), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_415 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_419 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_422 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (der_611 a h) u1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a0)))
    let u4 := (RupTerm.elimR (orig_43 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_267 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_329 a h) u3))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_385 a h) u3))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_390 a h) u7) (fun ht => (RupTerm.elimL ht u2)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_389 a h) u8) (fun ht => (RupTerm.elimL ht u4)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_371 a h) u9))
    let u11 := (RupTerm.elimR (RupTerm.elimL (orig_315 a h) u9) (fun ht => (RupTerm.elimL ht u6)))
    let u12 := (RupTerm.elimR (RupTerm.elimL (orig_376 a h) u10) (fun ht => (RupTerm.elimL ht u0)))
    let u13 := (RupTerm.elimR (RupTerm.elimL (orig_375 a h) u12) (fun ht => (RupTerm.elimL ht u5)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_304 a h) u13))
    let u15 := (RupTerm.elimR (RupTerm.elimL (orig_308 a h) u13) (fun ht => (RupTerm.elimL ht u11)))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_312 a h) u9) u14))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_331 a h) u3) u16) u15)
  )
private theorem der_613 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (17, false), (146, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_371 a h) _a0))
    let u1 := (RupTerm.elimR (orig_267 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_329 a h) _a1))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_376 a h) u0) (fun ht => (RupTerm.elimL ht _a2)))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_315 a h) _a0) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_375 a h) u3) (fun ht => (RupTerm.elimL ht u1)))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_308 a h) u5) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_304 a h) u5))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_331 a h) _a1) (fun ht => (RupTerm.elimL ht u6)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_312 a h) _a0) u7) u8)
  )
private theorem der_614 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(136, true), (18, true), (19, true), (30, true), (31, true), (137, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (orig_232 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a5)))
    let u1 := (RupTerm.elimR (orig_226 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_49 a h) u1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (orig_229 a h) u2) _a0)
  )
private theorem der_615 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(135, true), (18, true), (19, true), (30, true), (31, true), (142, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (orig_227 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) _a5) u0))
    let u2 := (RupTerm.elimR (orig_106 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a1) _a2) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (orig_226 a h) u3) _a0)
  )
private theorem der_616 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (22, true), (23, true), (34, true), (35, true), (135, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (orig_50 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_106 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_228 a h) _a5) u0))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_81 a h) u1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_595 a h) u2) _a0) u3)
  )
private theorem der_617 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (18, true), (19, true), (22, true), (23, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) _a0))
    let u2 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a5) _a6) u0)))
    let u3 := (RupTerm.elimR (der_592 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a7) _a8) u1)))
    let u4 := (RupTerm.elimR (der_615 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a5) _a6) u3)))
    let u5 := (RupTerm.elimR (der_616 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a7) _a8) u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u2) u5))
    let u7 := (RupTerm.elimR (orig_66 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_240 a h) u6))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) u3) u7))
    let u10 := (RupTerm.elimR (der_594 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) u8)))
    (RupTerm.elimL (RupTerm.elimL (orig_82 a h) u9) u10)
  )
private theorem der_618 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(127, true), (14, true), (15, true), (26, true), (27, true), (128, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (orig_211 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a5)))
    let u1 := (RupTerm.elimR (orig_209 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_17 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a1) _a2) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (orig_206 a h) u2) u0)
  )
private theorem der_619 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, true), (1, true), (14, true), (17, false), (26, true), (27, true), (30, true), (31, true), (34, true), (35, true), (158, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (orig_36 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u1 := (RupTerm.elimR (orig_267 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u2 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a10)))
    let u5 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (der_617 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) u6) u3) _a6) _a7) _a8) _a9)))
    let u8 := (RupTerm.elimR (der_618 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) u1) _a4) _a5) u7)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u8) _a1))
    let u10 := (RupTerm.elimR (orig_18 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_219 a h) u9))
    let u12 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u0)))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_225 a h) u11) u12))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) u13))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) u13))
    let u16 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) _a6) _a7) u14)))
    let u17 := (RupTerm.elimR (der_592 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u3) _a8) _a9) u15)))
    let u18 := (RupTerm.elimR (der_615 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) _a6) _a7) u17)))
    let u19 := (RupTerm.elimR (der_616 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u3) _a8) _a9) u18)))
    let u20 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u16) u19))
    let u21 := (RupTerm.elimR (orig_66 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u22 := (RupTerm.ofUnit (RupTerm.elimL (orig_240 a h) u20))
    let u23 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) u17) u21))
    let u24 := (RupTerm.elimR (der_594 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) u6) u3) _a6) _a7) _a8) _a9) u22)))
    (RupTerm.elimL (RupTerm.elimL (orig_82 a h) u23) u24)
  )
private theorem der_620 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (19, true), (155, true), (161, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (orig_91 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_273 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_406 a h) _a0))
    let u3 := (RupTerm.elimR (orig_396 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u1)))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_411 a h) u2) (fun ht => (RupTerm.elimL ht _a3)))
    let u5 := (RupTerm.elimR (orig_397 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a2)))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_410 a h) u4) (fun ht => (RupTerm.elimL ht u0)))
    (RupTerm.elimL (RupTerm.elimL (orig_392 a h) u6) u5)
  )
private theorem der_621 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, true), (155, true), (157, false), (161, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (der_620 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a3)))
    let u1 := (RupTerm.elimR (RupTerm.elimL (orig_403 a h) _a2) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_269 a h) u1))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_391 a h) u1))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_397 a h) u3) (fun ht => (RupTerm.elimL ht _a1)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_396 a h) u4) _a0))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_352 a h) u5))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_405 a h) u5))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_336 a h) u1) u6))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_411 a h) u7) (fun ht => (RupTerm.elimL ht _a3)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_410 a h) u9) u2))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_359 a h) u10))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_361 a h) u10) u8))
    let u13 := (RupTerm.elimR (RupTerm.elimL (orig_339 a h) u1) (fun ht => (RupTerm.elimL ht u11)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_356 a h) u5) u12) u13)
  )
private theorem der_622 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, false), (155, true), (161, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (der_621 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a0) _a2)))
    let u1 := (RupTerm.elimR (orig_59 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_271 a h) u0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_341 a h) u0))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_403 a h) _a0) u1))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_369 a h) u4) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_406 a h) u4))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_411 a h) u6) (fun ht => (RupTerm.elimL ht _a2)))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_410 a h) u7) (fun ht => (RupTerm.elimL ht u2)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_346 a h) u8))
    let u10 := (RupTerm.elimR (RupTerm.elimL (orig_350 a h) u8) (fun ht => (RupTerm.elimL ht u5)))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_366 a h) u4) u9))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_343 a h) u0) u11) u10)
  )
private theorem der_623 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (18, true), (19, true), (22, true), (23, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) _a0))
    let u2 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a5) _a6) u0)))
    let u3 := (RupTerm.elimR (der_592 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a7) _a8) u1)))
    let u4 := (RupTerm.elimR (der_615 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a5) _a6) u3)))
    let u5 := (RupTerm.elimR (der_616 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a7) _a8) u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u2) u5))
    let u7 := (RupTerm.elimR (orig_66 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_240 a h) u6))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) u3) u7))
    let u10 := (RupTerm.elimR (der_594 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) u8)))
    (RupTerm.elimL (RupTerm.elimL (orig_82 a h) u9) u10)
  )
private theorem der_624 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(130, true), (17, false), (24, true), (25, true), (26, true), (27, true), (30, true), (31, true), (34, true), (35, true), (157, true), (158, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => False.elim (
    let u0 := (RupTerm.elimR (orig_215 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_264 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_329 a h) _a1))
    let u3 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a10)))
    let u4 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a10)))
    let u5 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a10) _a11)))
    let u6 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (der_623 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u6) u7) u4) _a6) _a7) _a8) _a9)))
    let u9 := (RupTerm.elimR (orig_218 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u8)))
    let u10 := (RupTerm.elimR (orig_212 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u0) u10) u1) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) _a3)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_304 a h) u11))
    let u13 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_619 a h) _a10) u10) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a4) _a5) _a6) _a7) _a8) _a9) _a11)))
    let u14 := (RupTerm.elimR (RupTerm.elimL (orig_315 a h) u13) (fun ht => (RupTerm.elimL ht u2)))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_312 a h) u13) u12))
    let u16 := (RupTerm.elimR (RupTerm.elimL (orig_308 a h) u11) (fun ht => (RupTerm.elimL ht u14)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_331 a h) _a1) u15) u16)
  )
private theorem der_625 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, false), (24, true), (25, true), (26, true), (27, true), (30, true), (31, true), (34, true), (35, true), (157, true), (158, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (orig_36 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_40 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u3 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u4 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a9) _a10)))
    let u5 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (der_617 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) u6) u3) _a5) _a6) _a7) _a8)))
    let u8 := (RupTerm.elimR (der_624 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_217 a h) u8) (fun ht => (RupTerm.elimL ht u1)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_2 a h) u9))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_98 a h) u9))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u9))
    let u13 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u0)))
    let u14 := (RupTerm.elimR (RupTerm.elimL (orig_211 a h) u12) (fun ht => (RupTerm.elimL ht u7)))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u14) u10))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (orig_219 a h) u15))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_225 a h) u16) u13))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) u17))
    let u19 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) u17))
    let u20 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) _a5) _a6) u18)))
    let u21 := (RupTerm.elimR (der_592 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u3) _a7) _a8) u19)))
    let u22 := (RupTerm.elimR (der_615 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) _a5) _a6) u21)))
    let u23 := (RupTerm.elimR (der_616 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u3) _a7) _a8) u22)))
    let u24 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u20) u23))
    let u25 := (RupTerm.elimR (orig_66 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u26 := (RupTerm.ofUnit (RupTerm.elimL (orig_240 a h) u24))
    let u27 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) u21) u25))
    let u28 := (RupTerm.elimR (der_594 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u5) u6) u3) _a5) _a6) _a7) _a8) u26)))
    (RupTerm.elimL (RupTerm.elimL (orig_82 a h) u27) u28)
  )
private theorem der_626 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (18, true), (19, true), (22, true), (23, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) _a0))
    let u2 := (RupTerm.elimR (der_592 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a7) _a8) u1)))
    let u3 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a5) _a6) u0)))
    let u4 := (RupTerm.elimR (der_615 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a5) _a6) u2)))
    let u5 := (RupTerm.elimR (der_616 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a7) _a8) u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u3) u5))
    let u7 := (RupTerm.elimR (orig_66 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_240 a h) u6))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) u2) u7))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_82 a h) u9))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_594 a h) u10) _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) u8)
  )
private theorem der_627 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (17, true), (28, true), (29, true), (128, true), (130, false), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_19 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_263 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_266 a h) _a0))
    let u3 := (RupTerm.elimR (der_597 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a1) _a2) _a3) _a6)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_224 a h) u3) u0))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_34 a h) u4))
    let u6 := (RupTerm.elimR (orig_100 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_217 a h) _a5) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_4 a h) u7))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_5 a h) u7))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_6 a h) u7))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u7))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_599 a h) u5) u1) u8) u2) _a1) u9) u10) _a2) _a3))
    let u13 := (RupTerm.elimR (RupTerm.elimL (orig_211 a h) u11) (fun ht => (RupTerm.elimL ht _a4)))
    let u14 := (RupTerm.elimR (orig_219 a h) (fun ht => (RupTerm.elimL ht u12)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u13) u6) u14)
  )
private theorem der_628 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (1, true), (17, true), (24, true), (25, true), (28, true), (29, true), (128, true), (133, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_98 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_224 a h) _a8) u0))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_211 a h) u1) (fun ht => (RupTerm.elimL ht _a7)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_34 a h) u2))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_35 a h) u2))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u3) _a1))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_219 a h) u6))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_3 a h) _a0))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_4 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_599 a h) u4) u8) u9) u5) _a2) _a3) _a4) _a5) _a6) u7)
  )
private theorem der_629 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, true), (17, true), (24, true), (25, true), (28, true), (29, true), (128, true), (130, false), (133, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (der_628 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3) _a4) _a5) _a6) _a8)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) _a7) u0))
    let u2 := (RupTerm.elimR (orig_34 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_224 a h) _a8) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u3)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_20 a h) u4))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_21 a h) u4))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_22 a h) u4))
    let u9 := (RupTerm.elimR (RupTerm.elimL (der_618 a h) u5) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u7) u8) _a6)))
    (RupTerm.elimL (RupTerm.elimL (orig_19 a h) u4) u9)
  )
private theorem der_630 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(133, false), (17, true), (24, true), (25, true), (28, true), (29, true), (128, true), (130, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.elimR (der_629 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a0)))
    let u1 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_100 a h) u0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) _a7) u1))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_224 a h) _a0) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_139 a h) u0))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_164 a h) u3))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_147 a h) u4) u5))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_150 a h) u4) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_166 a h) u3) u7))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_143 a h) u0) u9) u8)
  )
private theorem der_631 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(130, false), (17, true), (24, true), (25, true), (28, true), (29, true), (128, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.elimR (der_630 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a0)))
    let u1 := (RupTerm.elimR (RupTerm.elimL (der_597 a h) u0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a4) _a5) _a7)))
    let u2 := (RupTerm.elimR (orig_225 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a7)))
    let u3 := (RupTerm.elimR (orig_219 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_39 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_217 a h) _a0) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_2 a h) u5))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u5))
    let u8 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u3)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_211 a h) u7) u8) _a6)
  )
private theorem der_632 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(15, false), (12, false), (16, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_317 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_298 a h) _a1))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_327 a h) _a2) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_324 a h) _a2) u1))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_302 a h) _a1) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_319 a h) _a0) u3) u4)
  )
private theorem der_633 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, true), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_612 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u3 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u2)))
    let u4 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.elimR (der_617 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u4) u5) u1) _a7) _a8) _a9) _a10)))
    let u7 := (RupTerm.elimR (der_623 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u4) u5) u1) _a7) _a8) _a9) _a10)))
    let u8 := (RupTerm.elimR (der_626 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u4) u5) u1) _a7) _a8) _a9) _a10)))
    let u9 := (RupTerm.elimR (der_625 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a7) _a8) _a9) _a10) _a0) u2)))
    let u10 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) _a1) _a2) _a5) _a6) u6) u8)))
    let u11 := (RupTerm.elimR (orig_215 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.elimR (orig_216 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u13 := (RupTerm.elimR (orig_218 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u7)))
    let u14 := (RupTerm.elimR (orig_212 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.elimR (orig_213 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u16 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_33 a h) u15) u12) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) _a5) _a6)))
    let u17 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u18 := (RupTerm.elimR (orig_266 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u19 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u11) u14) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u17) _a1) _a2)))
    let u20 := (RupTerm.elimR (der_632 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u16)))
    let u21 := (RupTerm.elimR (der_618 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u18) u20) _a3) _a4) u6)))
    let u22 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u21) u14))
    let u23 := (RupTerm.elimR (orig_18 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.ofUnit (RupTerm.elimL (orig_219 a h) u22))
    let u25 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u23) u15)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_225 a h) u24) u25) u8)
  )
private theorem der_634 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, true), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true), (146, true), (149, true), (152, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a8) _a9)))
    let u1 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_610 a h) u1) _a0) _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8)
  )
private theorem der_635 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, true), (24, true), (25, true), (26, true), (27, true), (28, true), (29, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (der_634 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a0)))
    let u1 := (RupTerm.elimR (orig_43 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_385 a h) u0))
    let u3 := (RupTerm.elimR (der_613 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a7)))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_390 a h) u2) (fun ht => (RupTerm.elimL ht _a0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_389 a h) u4) u3) u1)
  )
private theorem der_636 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(166, true), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (34, true), (35, true), (167, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a9)))
    let u1 := (RupTerm.elimR (orig_542 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_545 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (der_606 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u1) _a1) _a2) _a3) _a4)))
    let u4 := (RupTerm.elimR (der_633 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u1) _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_622 a h) u4) u3))
    let u6 := (RupTerm.elimR (orig_416 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_420 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_423 a h) (fun ht => (RupTerm.elimL ht u5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_635 a h) u8) u2) u1) _a1) _a2) _a3) _a4) u6) u7)
  )
private theorem der_637 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, false), (146, true), (152, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_43 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_385 a h) _a0))
    let u2 := (RupTerm.elimR (der_613 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a1)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_390 a h) u1) (fun ht => (RupTerm.elimL ht _a2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_389 a h) u3) u2) u0)
  )
private theorem der_638 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, true), (10, true), (18, true), (19, true), (30, true), (31, true), (136, false), (143, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_231 a h) _a6) _a0))
    let u1 := (RupTerm.elimR (orig_66 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_240 a h) u0))
    let u3 := (RupTerm.elimR (orig_245 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_246 a h) u2) u3) _a7)
  )
private theorem der_639 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, false), (18, false), (21, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_352 a h) _a2))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_359 a h) _a0))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_339 a h) _a1) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_336 a h) _a1) u0))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_356 a h) _a2) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_361 a h) _a0) u3) u4)
  )
private theorem der_640 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(8, false), (7, true), (137, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_66 a h) _a0))
    let u1 := (RupTerm.elimR (orig_231 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_227 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_232 a h) u2) u1) _a2)
  )
private theorem der_641 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(20, false), (19, false), (23, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_346 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_341 a h) _a1))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_369 a h) _a2) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_366 a h) _a2) u0))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_350 a h) _a0) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_343 a h) _a1) u3) u4)
  )
private theorem der_642 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(130, true), (16, true), (17, true), (28, true), (29, true), (131, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (orig_216 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_218 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a5)))
    let u2 := (RupTerm.elimR (orig_33 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a1) _a2) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (orig_213 a h) u2) u1)
  )
private theorem der_643 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (10, true), (11, true), (32, true), (33, true), (34, true), (35, true), (142, true), (143, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_246 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a7) _a8)))
    let u1 := (RupTerm.elimR (orig_240 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_269 a h) _a0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_270 a h) _a0))
    let u4 := (RupTerm.elimR (RupTerm.elimL (der_592 a h) _a7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) _a5) _a6) _a8)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_639 a h) u4) _a0))
    let u6 := (RupTerm.elimR (orig_65 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) u2) u5) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (orig_243 a h) u6) _a7)
  )
private theorem der_644 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(139, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (137, true), (140, true), (143, true), (157, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (orig_239 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a8)))
    let u1 := (RupTerm.elimR (orig_233 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_234 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a7)))
    let u4 := (RupTerm.elimR (orig_245 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u2)))
    let u5 := (RupTerm.elimR (orig_246 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a9)))
    let u6 := (RupTerm.elimR (orig_240 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_241 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_231 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u6)))
    let u9 := (RupTerm.elimR (der_643 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u7) _a3) _a4) _a5) _a6) u4) _a9)))
    let u10 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_614 a h) u8) u9) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a7)))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_403 a h) _a10) u9))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_268 a h) u10))
    let u13 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_65 a h) u3) u6) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) _a3) _a4)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_641 a h) u13) u10) u11)
  )
private theorem der_645 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(138, true), (137, true), (139, false), (143, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (orig_233 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_234 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a1)))
    let u3 := (RupTerm.elimR (orig_245 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u1)))
    let u4 := (RupTerm.elimR (orig_246 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a3)))
    let u5 := (RupTerm.elimR (orig_240 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_231 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u5)))
    let u7 := (RupTerm.elimR (orig_241 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_238 a h) _a2) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_51 a h) u8))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_52 a h) u8))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_53 a h) u8))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_54 a h) u8))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_614 a h) u6) u9) u10) u11) u12) _a1)
  )
private theorem der_646 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (139, false), (157, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_82 a h) _a0))
    let u1 := (RupTerm.elimR (RupTerm.elimL (orig_238 a h) _a1) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_84 a h) _a0))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_403 a h) _a2) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (orig_51 a h) u1) u3)
  )
private theorem der_647 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(140, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (137, true), (143, true), (157, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (der_644 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a0) _a8) _a9)))
    let u1 := (RupTerm.elimR (der_645 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a7) u0) _a8)))
    let u2 := (RupTerm.elimR (der_646 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a9)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_235 a h) u1) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_50 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_238 a h) u0) u4))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_55 a h) u3))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_403 a h) _a9) u6))
    (RupTerm.elimL (RupTerm.elimL (orig_88 a h) u5) u7)
  )
private theorem der_648 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, true), (30, true), (31, true), (34, true), (35, true), (128, false), (137, true), (140, true), (143, true), (157, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u1 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u2 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a0) _a1) _a2) _a6)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_617 a h) _a5) u0) _a0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a1) _a2) _a3) _a4)))
    let u4 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.elimR (der_638 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u0) _a0) _a1) _a2) u2) _a8)))
    let u7 := (RupTerm.elimR (orig_50 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_233 a h) u6))
    let u9 := (RupTerm.elimR (orig_238 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_239 a h) u8) u9) _a7)
  )
private theorem der_649 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, true), (14, true), (15, true), (16, true), (17, true), (24, false), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (34, true), (35, true), (157, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => RupTerm.rupCons fun _a13 => RupTerm.rupCons fun _a14 => False.elim (
    let u0 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a8) _a9) _a0)))
    let u1 := (RupTerm.elimR (orig_5 a h) (fun ht => (RupTerm.elimL ht _a5)))
    let u2 := (RupTerm.elimR (orig_9 a h) (fun ht => (RupTerm.elimL ht _a5)))
    let u3 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a14)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u0) u1))
    let u5 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u5)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u6) _a1) _a2) _a6) _a7))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u7))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u7))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u7))
    let u11 := (RupTerm.elimR (der_648 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a10) _a11) _a12) _a13) u7) u8) u9) u10) _a14)))
    let u12 := (RupTerm.elimR (orig_52 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u13 := (RupTerm.elimR (orig_56 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_271 a h) u11))
    let u15 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u8)))
    let u16 := (RupTerm.elimR (der_592 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u3) _a12) _a13) u10)))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) u16) u15))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (orig_82 a h) u17))
    let u19 := (RupTerm.ofUnit (RupTerm.elimL (orig_234 a h) u17))
    let u20 := (RupTerm.elimR (orig_238 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u18)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_239 a h) u19) u20) u9)
  )
private theorem der_650 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, false), (23, true), (34, true), (35, true), (137, true), (140, true), (143, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_271 a h) _a0))
    let u1 := (RupTerm.elimR (der_592 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a1) _a2) _a3) _a6)))
    let u2 := (RupTerm.elimR (orig_52 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (orig_56 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a4)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_245 a h) u1) u4))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_82 a h) u5))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_234 a h) u5))
    let u8 := (RupTerm.elimR (orig_238 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u6)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_239 a h) u7) u8) _a5)
  )
private theorem der_651 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, true), (14, true), (15, true), (16, true), (17, true), (24, false), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => RupTerm.rupCons fun _a13 => False.elim (
    let u0 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_649 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10) _a11) _a12) _a13) _a0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) u2))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) u2))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) u2))
    let u6 := (RupTerm.elimR (der_650 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a12) _a13) u3) u4) u5)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_623 a h) u2) u0) u6) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a10) _a11) _a12) _a13)))
    let u8 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u6) _a10) _a11) u3)))
    let u9 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u10 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u11 := (RupTerm.elimR (der_638 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) u0) u6) _a10) _a11) u8) u5)))
    let u12 := (RupTerm.elimR (orig_50 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_233 a h) u11))
    let u14 := (RupTerm.elimR (orig_238 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u10)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_239 a h) u13) u14) u4)
  )
private theorem der_652 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (157, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u1) _a1) _a2) _a3) _a4) _a5) _a6) u0) u2) _a7)
  )
private theorem der_653 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, true), (24, false), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => RupTerm.rupCons fun _a13 => False.elim (
    let u0 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a12) _a0)))
    let u1 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a13) _a0)))
    let u2 := (RupTerm.elimR (orig_5 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u3 := (RupTerm.elimR (orig_9 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (orig_12 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u5 := (RupTerm.elimR (orig_14 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u6 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u7 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u0)))
    let u8 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u6)))
    let u9 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) _a13)))
    let u10 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) _a12)))
    let u11 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u13 := (RupTerm.elimR (der_651 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) u6) u11) u0) _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a10) _a11)))
    let u14 := (RupTerm.elimR (der_652 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) _a8) _a9) _a10) _a11) u13)))
    let u15 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) u0) _a4) _a5) u14)))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u15) u2))
    let u17 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u18 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u17)))
    let u19 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u18) u12) u6) _a2) _a3))
    let u20 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u19))
    let u21 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u19))
    let u22 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u19))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u21) _a6) _a7) _a8) _a9) _a10) _a11) u20) u22) u13)
  )
private theorem der_654 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, true), (24, false), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (34, true), (35, true), (128, true), (131, true), (134, true), (149, true), (157, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => RupTerm.rupCons fun _a13 => RupTerm.rupCons fun _a14 => False.elim (
    let u0 := (RupTerm.elimR (orig_5 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u1 := (RupTerm.elimR (orig_9 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u2 := (RupTerm.elimR (orig_12 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u3 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) _a0)))
    let u4 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a13)))
    let u5 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) _a0) _a4) _a5) _a11)))
    let u7 := (RupTerm.elimR (der_597 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) _a0) _a4) _a5) _a12)))
    let u8 := (RupTerm.elimR (der_627 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a4) _a5) _a10) u6) _a12)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u6) u0))
    let u10 := (RupTerm.elimR (orig_34 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (RupTerm.elimL (orig_224 a h) u7) (fun ht => (RupTerm.elimL ht u10)))
    let u13 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u11)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_20 a h) u12))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u13) u8) u14) _a2) _a3) _a10)
  )
private theorem der_655 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(149, true), (24, false), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (146, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => False.elim (
    let u0 := (RupTerm.elimR (orig_9 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u1 := (RupTerm.elimR (orig_14 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u2 := (RupTerm.elimR (der_653 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10) _a11) _a12) _a0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_421 a h) u2))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_422 a h) u2))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_423 a h) u2))
    let u6 := (RupTerm.elimR (der_622 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u5)))
    let u7 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u4)))
    let u10 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (der_623 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u10) u11) u8) _a6) _a7) _a10) _a11)))
    let u13 := (RupTerm.elimR (der_626 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u10) u11) u8) _a6) _a7) _a10) _a11)))
    let u14 := (RupTerm.elimR (der_617 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u10) u11) u8) _a6) _a7) _a10) _a11)))
    let u15 := (RupTerm.elimR (der_654 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a10) _a11) u14) u12) u13) _a0) u6)))
    let u16 := (RupTerm.elimR (orig_36 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u17 := (RupTerm.elimR (orig_267 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u18 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u17)))
    let u19 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) _a12)))
    let u20 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u21 := (RupTerm.elimR (der_618 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u17) _a2) _a3) u14)))
    let u22 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u21) u0))
    let u23 := (RupTerm.elimR (orig_18 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.ofUnit (RupTerm.elimL (orig_219 a h) u22))
    let u25 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u23) u16)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_225 a h) u24) u25) u13)
  )
private theorem der_656 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (149, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (orig_75 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_405 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_418 a h) _a1))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_419 a h) _a1))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_420 a h) _a1))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_411 a h) u1) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (der_622 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u4)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_410 a h) u5) u0))
    let u8 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u3)))
    (RupTerm.elimL (RupTerm.elimL (orig_399 a h) u7) u8)
  )
private theorem der_657 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(149, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_419 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_420 a h) _a0))
    let u2 := (RupTerm.elimR (der_656 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_418 a h) _a0))
    let u4 := (RupTerm.elimR (der_622 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u1)))
    let u5 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u0)))
    let u7 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.elimR (orig_396 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u2)))
    let u10 := (RupTerm.elimR (RupTerm.elimL (der_596 a h) u4) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u8) u5) _a1) _a2) _a3) _a4) _a5) _a6) u0)))
    let u11 := (RupTerm.elimR (orig_397 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) u3)))
    (RupTerm.elimL (RupTerm.elimL (orig_392 a h) u10) u11)
  )
private theorem der_658 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (146, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_414 a h) _a7))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_415 a h) _a7))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_416 a h) _a7))
    let u3 := (RupTerm.elimR (der_622 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u2)))
    let u4 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u1)))
    let u6 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_396 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) _a0)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (der_596 a h) u3) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) u7) u4) _a1) _a2) _a3) _a4) _a5) _a6) u1)))
    let u10 := (RupTerm.elimR (orig_397 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u0)))
    (RupTerm.elimL (RupTerm.elimL (orig_392 a h) u9) u10)
  )
private theorem der_659 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(146, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_415 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_416 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_414 a h) _a0))
    let u3 := (RupTerm.elimR (der_622 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u1)))
    let u4 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u0)))
    let u5 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (der_658 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a0)))
    let u7 := (RupTerm.elimR (orig_75 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_405 a h) u6))
    let u9 := (RupTerm.elimR (orig_410 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_411 a h) u8) u9) u1)
  )
private theorem der_660 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, true), (0, true), (1, true), (14, true), (15, true), (16, true), (17, true), (19, true), (22, true), (23, true), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => RupTerm.rupCons fun _a13 => RupTerm.rupCons fun _a14 => RupTerm.rupCons fun _a15 => RupTerm.rupCons fun _a16 => RupTerm.rupCons fun _a17 => False.elim (
    let u0 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a9)))
    let u1 := (RupTerm.elimR (der_623 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a7) _a8) _a9) _a14) _a15) _a16) _a17)))
    let u2 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a12) _a13) u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u2) _a1))
    let u4 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u5) _a3) _a4) _a10) _a11))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u6))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u6))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u6))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_648 a h) _a7) _a14) _a15) _a16) _a17) u6) u7) u8) u9) u0)
  )
private theorem der_661 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (22, true), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => False.elim (
    let u0 := (RupTerm.elimR (orig_75 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (der_656 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_405 a h) _a0))
    let u3 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) _a8) _a9) _a10) _a11)))
    let u4 := (RupTerm.elimR (orig_410 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a1)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (der_655 a h) u1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10) _a11) u3)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_411 a h) u2) u4))
    let u7 := (RupTerm.elimR (orig_423 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u7)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_635 a h) u7) u5) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) _a4) _a5) u3) u1)))
    let u10 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u1) u7)))
    let u11 := (RupTerm.elimR (orig_6 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (orig_10 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u13 := (RupTerm.elimR (orig_13 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u14 := (RupTerm.elimR (orig_15 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u15 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u16 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u8)))
    let u17 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u15)))
    let u18 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u1)))
    let u19 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u3)))
    let u20 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u22 := (RupTerm.elimR (orig_268 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u23 := (RupTerm.ofUnit (RupTerm.elimL (orig_273 a h) _a0))
    let u24 := (RupTerm.elimR (der_660 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) u12) u21) u15) u20) u8) u22) _a1) u23) _a2) _a3) _a4) _a5) _a6) _a7) _a10) _a11)))
    let u25 := (RupTerm.ofUnit (RupTerm.elimL (orig_401 a h) u24))
    let u26 := (RupTerm.elimR (der_652 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) _a8) _a9) _a10) _a11) u25)))
    let u27 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u8) _a4) _a5) u26)))
    let u28 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u27) u11))
    let u29 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u28)))
    let u30 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u29)))
    let u31 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u30) u21) u15) _a2) _a3))
    let u32 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u31))
    let u33 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u31))
    let u34 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u31))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u33) _a6) _a7) _a8) _a9) _a10) _a11) u32) u34) u25)
  )
private theorem der_662 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (157, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u1) _a1) _a2) _a3) _a4) _a5) _a6) u0) u2) _a7)
  )
private theorem der_663 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, false), (157, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_421 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_423 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_622 a h) _a1) u0) u1)
  )
private theorem der_664 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, false), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (der_663 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (der_662 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a7) _a8) _a9) _a10) _a0)))
    let u2 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a7) _a8) _a9) _a10)))
    let u3 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a7) _a8) _a9) _a10)))
    let u4 := (RupTerm.elimR (der_652 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a7) _a8) _a9) _a10) _a0)))
    let u5 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u0)))
    let u6 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) u3) u0)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (der_655 a h) u3) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10) u2)))
    let u8 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_635 a h) u0) u7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) u2) u3)))
    let u10 := (RupTerm.elimR (orig_6 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (orig_10 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (orig_13 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u13 := (RupTerm.elimR (orig_15 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u14 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u5)))
    let u15 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u8)))
    let u16 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u3)))
    let u17 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u2)))
    let u18 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u19 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u17)))
    let u20 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u18) u5) _a3) _a4) u4)))
    let u21 := (RupTerm.elimR (der_618 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u19) u8) _a1) _a2) u1)))
    let u22 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u20) u10))
    let u23 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u21) u11))
    (RupTerm.elimL (RupTerm.elimL (orig_102 a h) u23) u22)
  )
private theorem der_665 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (19, false), (23, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_650 a h) _a1) _a2) _a3) _a4) u0) u1) u2)
  )
private theorem der_666 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, true), (0, true), (1, true), (15, true), (16, true), (17, true), (18, true), (22, true), (23, true), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => RupTerm.rupCons fun _a13 => RupTerm.rupCons fun _a14 => RupTerm.rupCons fun _a15 => RupTerm.rupCons fun _a16 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_660 a h) _a6) _a1) _a2) _a0) _a3) _a4) _a5) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a7) _a8) _a9) _a10) _a11) _a12) _a13) _a14) _a15) _a16)))
    let u1 := (RupTerm.elimR (der_665 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a8) _a15) _a16)))
    let u2 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a4) _a5) _a11) _a12) u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u2) _a1))
    let u4 := (RupTerm.elimR (orig_102 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u5) _a0) _a3) _a9) _a10))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u6))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u6))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u6))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_650 a h) u0) _a8) _a15) _a16) u7) u8) u9)
  )
private theorem der_667 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, false), (21, true), (22, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (157, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_422 a h) _a0))
    let u1 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u2 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a9) u0)))
    let u3 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_396 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a1)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_421 a h) _a0))
    let u6 := (RupTerm.elimR (orig_397 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u5)))
    let u7 := (RupTerm.elimR (orig_392 a h) (fun ht => (RupTerm.elimL ht u6)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_596 a h) _a9) u7) _a1) _a2) u1) _a3) _a4) _a5) _a6) _a7) _a8) u0)
  )
private theorem der_668 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, true), (26, true), (27, true), (28, true), (29, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a7) _a8) _a9) _a10)))
    let u1 := (RupTerm.elimR (der_664 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10)))
    let u2 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a7) _a8) _a9) _a10)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (der_655 a h) u2) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10) u0)))
    let u4 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u5 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u6 := (RupTerm.elimR (der_661 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a10)))
    let u7 := (RupTerm.elimR (der_667 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) _a0) _a5) _a6) _a7) _a8) _a9) _a10) u1)))
    let u8 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u7)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_635 a h) u7) u3) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) u0) u2)))
    let u10 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u2) u7)))
    let u11 := (RupTerm.elimR (orig_6 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (orig_10 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u13 := (RupTerm.elimR (orig_13 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u14 := (RupTerm.elimR (orig_15 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u15 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u16 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u8)))
    let u17 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u15)))
    let u18 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u2)))
    let u19 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u0)))
    let u20 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u19)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_666 a h) u21) u11) u12) u15) u20) u8) u4) _a0) u5) _a1) _a2) _a3) _a4) _a5) _a6) _a9) _a10)
  )
private theorem der_669 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (19, true), (30, true), (31, true), (34, true), (35, true), (157, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_648 a h) _a1) _a2) _a3) _a4) _a5) _a0) u0) u1) u2) _a6)
  )
private theorem der_670 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, true), (26, true), (27, true), (28, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (der_655 a h) _a11) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5) _a6) _a7) _a8) _a9) _a10)))
    let u1 := (RupTerm.elimR (der_668 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5) _a6) _a7) _a8) _a9)))
    let u2 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (orig_271 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_399 a h) u1))
    let u6 := (RupTerm.elimR (der_664 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5) _a6) _a7) _a8) _a9)))
    let u7 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (der_669 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) _a4) _a5) _a8) _a9) u6)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_404 a h) u5) u6))
    let u10 := (RupTerm.elimR (orig_422 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_612 a h) u9) u0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0)))
    let u12 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a10) u10)))
    let u13 := (RupTerm.elimR (orig_6 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u14 := (RupTerm.elimR (orig_10 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u15 := (RupTerm.elimR (orig_13 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u16 := (RupTerm.elimR (orig_15 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u17 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) _a11) u10)))
    let u18 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u12)))
    let u19 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u17)))
    let u20 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) _a11)))
    let u21 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u19)))
    let u22 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u23 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) _a10)))
    let u24 := (RupTerm.elimR (orig_371 a h) (fun ht => (RupTerm.elimL ht u23)))
    let u25 := (RupTerm.elimR (der_618 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u24) u19) _a1) _a2) u8)))
    let u26 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u25) u14))
    let u27 := (RupTerm.ofUnit (RupTerm.elimL (orig_102 a h) u26))
    let u28 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u27)))
    let u29 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_642 a h) u28) u22) u12) _a3) _a0))
    let u30 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) u29))
    let u31 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) u29))
    let u32 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) u29))
    let u33 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u4) _a4) _a5) u30)))
    let u34 := (RupTerm.elimR (der_638 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u7) u4) _a4) _a5) u33) u32)))
    let u35 := (RupTerm.elimR (orig_50 a h) (fun ht => (RupTerm.elimL ht u34)))
    let u36 := (RupTerm.ofUnit (RupTerm.elimL (orig_233 a h) u34))
    let u37 := (RupTerm.elimR (orig_238 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u35) u3)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_239 a h) u36) u37) u31)
  )
private theorem der_671 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(7, false), (11, true), (140, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_50 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_238 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a1)))
    let u2 := (RupTerm.elimR (orig_239 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a2)))
    (RupTerm.elimL (RupTerm.elimL (orig_233 a h) _a0) u2)
  )
private theorem der_672 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(3, false), (4, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_18 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a1)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_219 a h) _a0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_225 a h) u2) u1) _a2)
  )
private theorem der_673 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(137, false), (28, false), (127, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_253 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_256 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_37 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u3 := (RupTerm.elimR (orig_41 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u1)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_210 a h) _a2) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u5))
    let u8 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u3)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u7) u8) u0)
  )
private theorem der_674 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(140, false), (28, false), (127, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_254 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_257 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_37 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u3 := (RupTerm.elimR (orig_41 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u1)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_210 a h) _a2) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u5))
    let u8 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u3)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u7) u8) u0)
  )
private theorem der_675 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, false), (28, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (127, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_37 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u1 := (RupTerm.elimR (orig_41 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u2 := (RupTerm.elimR (der_673 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) _a8)))
    let u3 := (RupTerm.elimR (der_674 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) _a8)))
    let u4 := (RupTerm.elimR (der_652 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) _a4) _a5) _a6) _a7) _a0)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u3) _a2) _a3) _a4) _a5) _a6) _a7) u2) (fun ht => (RupTerm.elimL ht _a0)))
    let u6 := (RupTerm.elimR (orig_258 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u6)))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_210 a h) _a8) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u8))
    let u11 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) u1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u10) u11) u4)
  )
private theorem der_676 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(19, true), (4, true), (5, true), (18, true), (22, true), (23, true), (30, true), (31, true), (34, true), (35, true), (127, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (der_626 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a0) _a4) _a5) _a6) _a7) _a8) _a9)))
    let u1 := (RupTerm.elimR (der_623 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a0) _a4) _a5) _a6) _a7) _a8) _a9)))
    let u2 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u0)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_210 a h) _a10) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u3))
    let u6 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u5) u6) u1)
  )
private theorem der_677 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(127, false), (22, true), (28, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_37 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u1 := (RupTerm.elimR (orig_41 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u2 := (RupTerm.elimR (der_675 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a0)))
    let u3 := (RupTerm.elimR (der_673 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) _a0)))
    let u4 := (RupTerm.elimR (der_674 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) _a0)))
    let u5 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u6 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u7 := (RupTerm.elimR (der_676 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) u1) u5) _a1) u6) _a3) _a4) _a7) _a8) _a0)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_650 a h) u7) u6) _a7) _a8) u3) u4))
    let u9 := (RupTerm.elimR (der_665 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u6) _a7) _a8)))
    let u10 := (RupTerm.elimR (orig_258 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u11 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u10)))
    let u12 := (RupTerm.elimR (RupTerm.elimL (orig_210 a h) _a0) (fun ht => (RupTerm.elimL ht u11)))
    let u13 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u12))
    let u15 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u14) u15) u9)
  )
private theorem der_678 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(14, false), (15, true), (17, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.elimR (orig_263 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a2)))
    let u2 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a4)))
    let u3 := (RupTerm.elimR (orig_377 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a1)))
    let u5 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a3)))
    (RupTerm.elimL (RupTerm.elimL (orig_371 a h) _a0) u5)
  )
private theorem der_679 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, false), (25, false), (26, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_494 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_469 a h) _a1))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_480 a h) _a2) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_477 a h) _a2) u1))
    let u4 := (RupTerm.elimR (RupTerm.elimL (orig_473 a h) _a1) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_496 a h) _a0) u3) u4)
  )
private theorem der_680 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, true), (0, true), (1, true), (17, true), (26, false), (131, true), (134, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_21 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u1 := (RupTerm.elimR (orig_30 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u2 := (RupTerm.elimR (orig_428 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_431 a h) _a4))
    let u4 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u1)))
    let u5 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a7)))
    let u6 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) _a3)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_1 a h) _a1) _a2) u6) _a0) u2))
    let u9 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) _a8)))
    let u10 := (RupTerm.elimR (der_679 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) _a4)))
    let u11 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) _a3) u3) u10) _a5)))
    let u13 := (RupTerm.elimR (der_597 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) _a3) u3) u10) _a6)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u12) _a1))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_224 a h) u13) u0))
    (RupTerm.elimL (RupTerm.elimL (orig_34 a h) u15) u14)
  )
private theorem der_681 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (17, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_11 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_377 a h) _a0))
    let u2 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_383 a h) u1) u2) _a2)
  )
private theorem der_682 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (18, true), (22, true), (23, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (der_665 a h) _a0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a6) _a7)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_623 a h) _a0) _a1) u0) _a2) _a3) _a4) _a5) _a6) _a7)
  )
private theorem der_683 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (18, true), (22, true), (23, true), (30, true), (31, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) _a0))
    let u3 := (RupTerm.elimR (der_650 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a6) _a7) u0) u1) u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_626 a h) _a0) _a1) u3) _a2) _a3) _a4) _a5) _a6) _a7)
  )
private theorem der_684 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, true), (17, true), (18, true), (22, true), (26, false), (30, true), (31, true), (34, true), (35, true), (127, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => False.elim (
    let u0 := (RupTerm.elimR (orig_208 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u1 := (RupTerm.elimR (der_681 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) _a11)))
    let u2 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (der_683 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) u2) _a5) _a6) _a7) _a8)))
    let u4 := (RupTerm.elimR (der_682 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) u2) _a5) _a6) _a7) _a8)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (der_680 a h) u1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u0) _a1) _a4) u4) u3) _a10) _a11)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u5))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_211 a h) u6) _a9))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u7))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u7))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u7))
    let u11 := (RupTerm.elimR (RupTerm.elimL (der_669 a h) u7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a7) _a8) _a0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_650 a h) u11) u2) _a7) _a8) u8) u9) u10)
  )
private theorem der_685 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, false), (17, true), (26, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (127, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_21 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u1 := (RupTerm.elimR (orig_30 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u2 := (RupTerm.elimR (orig_428 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_431 a h) _a2))
    let u4 := (RupTerm.elimR (der_652 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a5) _a6) _a7) _a8) _a0)))
    let u5 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a5) _a6) _a7) _a8)))
    let u6 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a5) _a6) _a7) _a8)))
    let u7 := (RupTerm.elimR (der_681 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u5)))
    let u8 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u1)))
    let u9 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u6)))
    let u10 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) _a1)))
    let u12 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u5)))
    let u13 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (orig_208 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u15 := (RupTerm.elimR (der_662 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a5) _a6) _a7) _a8) _a0)))
    let u16 := (RupTerm.elimR (orig_211 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a9) u15)))
    let u17 := (RupTerm.elimR (orig_205 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u17) u14) u10) u7) u2))
    let u19 := (RupTerm.elimR (der_679 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) _a2)))
    let u20 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u13) _a1) u3) u19) u4)))
    let u21 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u20) u17))
    let u22 := (RupTerm.elimR (orig_34 a h) (fun ht => (RupTerm.elimL ht u21)))
    let u23 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u22)))
    let u24 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_597 a h) u23) u13) _a1) u3) u19))
    let u25 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) u24))
    let u26 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) u24))
    let u27 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) u24))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u26) _a3) _a4) _a5) _a6) _a7) _a8) u25) u27) _a0)
  )
private theorem der_686 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (18, true), (22, false), (30, true), (31, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) _a0))
    let u3 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u4 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u5 := (RupTerm.elimR (orig_271 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u6 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u1)))
    let u7 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) _a1) u5) _a3) _a4)))
    let u8 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u3)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u7))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u8) u0) u9) u2)
  )
private theorem der_687 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, true), (17, true), (26, false), (128, true), (131, true), (134, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.elimR (orig_21 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u1 := (RupTerm.elimR (orig_25 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u2 := (RupTerm.elimR (orig_30 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u3 := (RupTerm.elimR (orig_428 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_431 a h) _a2))
    let u5 := (RupTerm.elimR (der_681 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) _a7)))
    let u6 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u1)))
    let u7 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u2)))
    let u8 := (RupTerm.elimR (orig_211 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) _a3)))
    let u9 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) _a6)))
    let u10 := (RupTerm.elimR (orig_205 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u11 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u10) _a0) u11) u5) u3))
    let u13 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) _a1)))
    let u14 := (RupTerm.elimR (der_679 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) _a2)))
    let u15 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) _a7)))
    let u16 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u17 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u16) _a1) u4) u14) _a4)))
    let u18 := (RupTerm.elimR (der_597 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u16) _a1) u4) u14) _a5)))
    let u19 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u17) u10))
    let u20 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_224 a h) u18) u0))
    (RupTerm.elimL (RupTerm.elimL (orig_34 a h) u20) u19)
  )
private theorem der_688 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, false), (16, true), (17, true), (128, true), (131, true), (134, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.elimR (orig_21 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_431 a h) _a0))
    let u2 := (RupTerm.elimR (der_687 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a0) _a3) _a4) _a5) _a6) _a7)))
    let u3 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_100 a h) u2))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u2))
    let u6 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u4)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_218 a h) u5) (fun ht => (RupTerm.elimL ht _a4)))
    let u8 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_597 a h) u6) _a1) _a2) u1) (fun ht => (RupTerm.elimL ht _a5)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u7) u3))
    (RupTerm.elimL (RupTerm.elimL (orig_42 a h) u9) u8)
  )
private theorem der_689 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (18, true), (22, false), (30, true), (31, true), (128, true), (131, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_9 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_10 a h) _a0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) _a0))
    let u4 := (RupTerm.elimR (der_686 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_218 a h) u3) (fun ht => (RupTerm.elimL ht _a6)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u5) u0))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_40 a h) u6))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_41 a h) u6))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_42 a h) u6))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_631 a h) u5) u7) u1) u2) u8) u9) _a5) u4)
  )
private theorem der_690 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, false), (1, true), (15, true), (17, true), (26, true), (128, true), (134, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (orig_38 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_432 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_678 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) _a7) _a8)))
    let u3 := (RupTerm.elimR (der_618 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a2) _a4) u1) _a5)))
    let u4 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a6)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u3) _a1) u4)
  )
private theorem der_691 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, true), (0, true), (1, true), (16, true), (17, true), (29, true), (128, true), (131, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.elimR (der_642 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a0) _a5) _a7)))
    let u1 := (RupTerm.elimR (der_597 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a0) _a5) _a8)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_217 a h) u0) _a1))
    let u3 := (RupTerm.elimR (der_627 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a4) _a0) _a5) _a6) u0) _a8)))
    let u4 := (RupTerm.elimR (orig_34 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a8)))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_224 a h) u1) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u5)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_22 a h) u6))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_20 a h) u6))
    let u10 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u7) u3) u9) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) _a6)))
    (RupTerm.elimL (RupTerm.elimL (orig_21 a h) u6) u10)
  )
private theorem der_692 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, true), (18, true), (22, false), (30, true), (31, true), (34, true), (35, true), (131, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_91 a h) _a2))
    let u1 := (RupTerm.elimR (orig_271 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u2 := (RupTerm.elimR (der_686 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_399 a h) _a2))
    let u4 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u0)))
    let u5 := (RupTerm.elimR (der_669 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a3) _a4) _a5) _a6) u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_404 a h) u3) u4))
    let u7 := (RupTerm.elimR (orig_415 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_419 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.elimR (orig_422 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u10 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u9)))
    let u11 := (RupTerm.elimR (der_681 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u8)))
    let u12 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u10) u8) u9)))
    let u13 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (der_678 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u13) u10) u7) u8)))
    let u15 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u13)))
    let u16 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u7)))
    let u17 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u18 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u10)))
    let u19 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) u8)))
    let u20 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u21 := (RupTerm.elimR (der_688 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u10) u5) _a7) u2) u7) u8)))
    let u22 := (RupTerm.elimR (der_689 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) u5) _a7)))
    let u23 := (RupTerm.elimR (der_690 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u22) u13) u10) u21) u5) u2) u7) u8)))
    let u24 := (RupTerm.elimR (der_691 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) u22) u20) u10) u23) u5) _a7) u2)))
    let u25 := (RupTerm.elimR (orig_37 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u26 := (RupTerm.elimR (orig_430 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u27 := (RupTerm.ofUnit (RupTerm.elimL (orig_487 a h) u24))
    let u28 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u25) u2)))
    let u29 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_1 a h) _a0) u22) u17) u11) (fun ht => (RupTerm.elimL ht u26)))
    let u30 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u22) u28)))
    let u31 := (RupTerm.ofUnit (RupTerm.elimL (orig_464 a h) u29))
    let u32 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u30) u14) u13) u21) (fun ht => (RupTerm.elimL ht u5)))
    let u33 := (RupTerm.elimR (RupTerm.elimL (orig_486 a h) u32) (fun ht => (RupTerm.elimL ht u31)))
    let u34 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_483 a h) u32) u27))
    let u35 := (RupTerm.elimR (RupTerm.elimL (orig_491 a h) u24) (fun ht => (RupTerm.elimL ht u33)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_466 a h) u29) u34) u35)
  )
private theorem der_693 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, true), (22, false), (30, true), (31, true), (34, true), (35, true), (131, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_399 a h) _a1))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_91 a h) _a1))
    let u2 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_404 a h) u0) u2))
    let u4 := (RupTerm.elimR (orig_422 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_271 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u6 := (RupTerm.elimR (der_686 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3)))
    let u7 := (RupTerm.elimR (der_692 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3) _a4) _a5) _a6)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_2 a h) u7))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_5 a h) u7))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_6 a h) u7))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_215 a h) u7))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u7))
    let u13 := (RupTerm.elimR (orig_415 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u14 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u4)))
    let u15 := (RupTerm.elimR (orig_419 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u16 := (RupTerm.elimR (der_681 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u15)))
    let u17 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u15) u4)))
    let u18 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u17)))
    let u19 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u18)))
    let u20 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u13)))
    let u21 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u22 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u14)))
    let u23 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u22) u15)))
    let u24 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u23)))
    let u25 := (RupTerm.elimR (der_669 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) _a2) _a3) _a4) _a5) u2)))
    let u26 := (RupTerm.elimR (der_688 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u24) u14) u25) _a6) u6) u13) u15)))
    let u27 := (RupTerm.elimR (RupTerm.elimL (orig_211 a h) u12) (fun ht => (RupTerm.elimL ht u25)))
    let u28 := (RupTerm.elimR (der_690 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u18) u14) u26) u25) u6) u13) u15)))
    let u29 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u27) u8))
    let u30 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_631 a h) u11) u14) u9) u10) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u28) u25) u6)))
    let u31 := (RupTerm.elimR (RupTerm.elimL (der_672 a h) u29) (fun ht => (RupTerm.elimL ht u6)))
    (RupTerm.elimL (RupTerm.elimL (orig_37 a h) u31) u30)
  )
private theorem der_694 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(0, false), (1, true), (17, true), (29, true), (128, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_5 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) _a0))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_211 a h) u1) (fun ht => (RupTerm.elimL ht _a4)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u2) _a1))
    let u4 := (RupTerm.elimR (RupTerm.elimL (der_672 a h) u3) (fun ht => (RupTerm.elimL ht _a5)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_37 a h) u4))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_6 a h) _a0))
    let u7 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) u0) u6) u5) _a3) _a4) _a5)))
    (RupTerm.elimL (RupTerm.elimL (orig_215 a h) _a0) u7)
  )
private theorem der_695 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, true), (1, true), (13, true), (14, true), (15, true), (16, true), (17, true), (131, true), (134, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) _a4)))
    let u1 := (RupTerm.elimR (der_688 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a5) _a6) _a0) _a7) _a8) _a9) _a10)))
    let u2 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a9)))
    let u3 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (der_690 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a4) _a6) u1) _a0) _a8) _a9) _a10)))
    let u5 := (RupTerm.elimR (der_694 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a6) u4) _a0) _a8)))
    let u6 := (RupTerm.elimR (der_691 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) _a1) _a5) _a6) u4) _a0) _a7) _a8)))
    let u7 := (RupTerm.elimR (orig_37 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_430 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_487 a h) u6))
    let u10 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) _a8)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u5) _a1) u3) _a2) (fun ht => (RupTerm.elimL ht u8)))
    let u12 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u10)))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_464 a h) u11))
    let u14 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u12) _a3) _a4) u1) (fun ht => (RupTerm.elimL ht _a0)))
    let u15 := (RupTerm.elimR (RupTerm.elimL (orig_486 a h) u14) (fun ht => (RupTerm.elimL ht u13)))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_483 a h) u14) u9))
    let u17 := (RupTerm.elimR (RupTerm.elimL (orig_491 a h) u6) (fun ht => (RupTerm.elimL ht u15)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_466 a h) u11) u16) u17)
  )
private theorem der_696 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (24, false), (28, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_487 a h) _a2))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_464 a h) _a1))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_483 a h) _a0) u0))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_486 a h) _a0) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_466 a h) _a1) u2))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_491 a h) _a2) u4) u3)
  )
private theorem der_697 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(178, true), (30, true), (31, true), (34, true), (35, true), (128, false), (157, false), (179, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) _a5))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) _a5))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) _a5))
    let u3 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a7)))
    let u4 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u1) _a1) _a2) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) _a3) _a4) u0) u2) _a6)))
    (RupTerm.elimL (RupTerm.elimL (orig_573 a h) u5) _a0)
  )
private theorem der_698 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(163, true), (1, true), (13, true), (14, true), (15, true), (134, true), (146, true), (149, true), (152, true), (164, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_541 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a9)))
    let u3 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) _a4)))
    let u4 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u6 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a6)))
    let u7 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_1 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) u7) _a2) u4) u0)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_98 a h) u8))
    let u10 := (RupTerm.elimR (RupTerm.elimL (orig_17 a h) u9) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) u5) u1)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (der_672 a h) u10) (fun ht => (RupTerm.elimL ht _a5)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_38 a h) u11))
    let u13 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_635 a h) _a8) u4) u0) u5) u1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) _a6) _a7)))
    (RupTerm.elimL (RupTerm.elimL (orig_37 a h) u11) u13)
  )
private theorem der_699 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (162, true), (173, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_32 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_432 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_549 a h) _a0))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (orig_583 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u5 := (RupTerm.elimR (orig_586 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u6 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u1)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_555 a h) u2) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u4)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_554 a h) u7) u0))
    (RupTerm.elimL (RupTerm.elimL (orig_543 a h) u9) u8)
  )
private theorem der_700 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(162, true), (163, false), (173, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_583 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u1 := (RupTerm.elimR (orig_586 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u2 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.elimR (der_699 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a2)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_540 a h) _a1) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_430 a h) u5))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_542 a h) u5))
    let u8 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u6)))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_548 a h) u7) (fun ht => (RupTerm.elimL ht u0)))
    let u10 := (RupTerm.elimR (orig_555 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u1)))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_547 a h) u9) u2))
    (RupTerm.elimL (RupTerm.elimL (orig_550 a h) u11) u10)
  )
private theorem der_701 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(35, false), (32, true), (179, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_96 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u0)))
    let u2 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a2)))
    (RupTerm.elimL (RupTerm.elimL (orig_571 a h) _a0) u2)
  )
private theorem der_702 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(152, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_423 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (der_663 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_422 a h) _a0))
    let u3 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u2)))
    let u4 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (der_667 a h) _a0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) _a1) _a2) _a3) _a4) _a5) _a6) u1)))
    let u6 := (RupTerm.elimR (orig_75 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_405 a h) u5))
    let u8 := (RupTerm.elimR (orig_410 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u4)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_411 a h) u7) u8) u0)
  )
private theorem der_703 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(171, true), (172, false), (176, true), (179, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a3)))
    let u3 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u2)))
    let u4 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a2)))
    let u5 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_561 a h) _a1) u5))
    let u8 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u6)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_570 a h) u7))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_576 a h) u9) u8) _a3)
  )
private theorem der_704 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(33, false), (171, false), (179, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_517 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_570 a h) _a0))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_576 a h) u1) (fun ht => (RupTerm.elimL ht _a2)))
    let u3 := (RupTerm.elimR (orig_80 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_575 a h) u2) u3))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_524 a h) u4))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_558 a h) _a1) (fun ht => (RupTerm.elimL ht u3)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_504 a h) u6) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_501 a h) u6) u0))
    let u9 := (RupTerm.elimR (RupTerm.elimL (orig_521 a h) _a0) (fun ht => (RupTerm.elimL ht u7)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_526 a h) u4) u8) u9)
  )
private theorem der_705 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(172, false), (176, true), (179, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (der_703 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2)))
    let u1 := (RupTerm.elimR (der_704 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a2)))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_561 a h) _a0) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (orig_64 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_505 a h) u2))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_563 a h) u2))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_569 a h) u5) (fun ht => (RupTerm.elimL ht _a1)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_568 a h) u6) u3))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_530 a h) u7))
    let u9 := (RupTerm.elimR (RupTerm.elimL (der_701 a h) u7) (fun ht => (RupTerm.elimL ht _a2)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_513 a h) u9) u4))
    let u11 := (RupTerm.elimR (RupTerm.elimL (orig_516 a h) u9) (fun ht => (RupTerm.elimL ht u8)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_532 a h) u7) u10))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_509 a h) u2) u12) u11)
  )
private theorem der_706 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(25, false), (162, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (orig_10 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_542 a h) _a0))
    let u2 := (RupTerm.elimR (orig_16 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_537 a h) _a1) u2))
    let u4 := (RupTerm.elimR (orig_25 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u4)))
    let u6 := (RupTerm.elimR (der_679 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u3)))
    let u7 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u6)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_548 a h) u1) u7))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_583 a h) u8))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_584 a h) u8))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_585 a h) u8))
    let u12 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u11)))
    let u13 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u9)))
    let u14 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u16 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u11)))
    let u17 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u16)))
    let u18 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u10)))
    let u19 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u20 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u20)))
    let u22 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u11)))
    let u23 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u19) u15) u23) u20) u16)))
    let u25 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u19) u15) u23) u20) u16)))
    let u26 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u19) u15) u23) u20) u16)))
    let u27 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u24) u26)))
    let u28 := (RupTerm.elimR (der_685 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u27) u3) u14) u19) u15) u23) u20) u16) u5)))
    let u29 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u28)))
    let u30 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u28)))
    let u31 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_684 a h) u28) u27) u29) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u14) u19) u20) u16) u5) u24) u25)))
    let u32 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u31)))
    let u33 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u31)))
    let u34 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_693 a h) u29) u31) u14) u19) u20) u16))
    let u35 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) u34))
    let u36 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) u34))
    let u37 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) u34))
    let u38 := (RupTerm.elimR (RupTerm.elimL (der_665 a h) u34) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u30) u20) u16)))
    let u39 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u33) u36)))
    let u40 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u39) u29) u38) u14) u19)))
    let u41 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u39) u32)))
    let u42 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u40))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u41) u35) u42) u37)
  )
private theorem der_707 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (18, true), (19, true), (23, true), (170, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) _a0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_586 a h) _a4))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) _a4))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) _a4))
    let u6 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u5)))
    let u7 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u3)))
    let u8 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u10 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) u5)))
    let u11 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u10)))
    let u12 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u4)))
    let u13 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u15 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_683 a h) _a0) _a1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) u8) u13) u14) u10)))
    let u16 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u17 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u18 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u1)))
    let u19 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u18) _a1) _a2) u8) u13)))
    let u20 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) u16)))
    let u21 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u19))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u20) u0) u21) u2)
  )
private theorem der_708 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(143, true), (1, true), (13, true), (14, true), (15, true), (16, true), (137, true), (140, true), (170, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_586 a h) _a8))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) _a8))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) _a8))
    let u3 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u2)))
    let u4 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u0)))
    let u5 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u2)))
    let u8 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u7)))
    let u9 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u1)))
    let u10 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u12 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u11)))
    let u13 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u2)))
    let u14 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) u10) u6) u14) u11) u7)))
    let u16 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) u10) u6) u14) u11) u7)))
    let u17 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) u10) u6) u14) u11) u7)))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) _a7) u5) u10) u6) u14) u11) u7) _a6) _a0))
    let u19 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u17)))
    let u20 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u22 := (RupTerm.elimR (der_650 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u21) u11) u7) _a6) _a7) _a0)))
    let u23 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_648 a h) u22) u5) u10) u11) u7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) _a0) u18)))
    let u24 := (RupTerm.elimR (der_707 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u22) u21) _a8)))
    let u25 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_695 a h) u23) _a1) _a2) _a3) _a4) _a5) u19) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u24) u15) u16)))
    let u26 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_682 a h) u25) u20) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u21) u5) u10) u11) u7)))
    let u27 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u26)))
    let u28 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u26)))
    let u29 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u28) _a7)))
    let u30 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u29) u20) u22) u5) u10)))
    let u31 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u29) u27)))
    let u32 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u30))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u31) _a6) u32) _a0)
  )
private theorem der_709 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(143, false), (0, true), (1, true), (16, true), (17, true), (28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_251 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_255 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_258 a h) (fun ht => (RupTerm.elimL ht _a0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_691 a h) _a5) _a1) _a2) _a3) _a4) _a6) u0) u1) u2)
  )
private theorem der_710 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(137, false), (0, true), (1, true), (16, true), (17, true), (28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_249 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_253 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_256 a h) (fun ht => (RupTerm.elimL ht _a0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_691 a h) _a5) _a1) _a2) _a3) _a4) _a6) u0) u1) u2)
  )
private theorem der_711 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, true), (0, true), (1, true), (12, true), (13, true), (14, true), (15, true), (26, true), (29, true), (168, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a7) _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) _a9) u0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_586 a h) u1))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) u1))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) u1))
    let u5 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u4)))
    let u6 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u2)))
    let u7 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u9 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u4)))
    let u10 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u9)))
    let u11 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u3)))
    let u12 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u13 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u14 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u13)))
    let u15 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u4)))
    let u16 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u17 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u12) u8) u16) u13) u9)))
    let u18 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u12) u8) u16) u13) u9)))
    let u19 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u12) u8) u16) u13) u9)))
    let u20 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u19)))
    let u21 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) u20)))
    let u22 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u18)))
    let u23 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.elimR (der_710 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) u23) u20) _a0) _a8)))
    let u25 := (RupTerm.elimR (der_709 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) u23) u20) _a0) _a8)))
    let u26 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_708 a h) u25) _a2) _a4) _a5) _a6) u23) u24) (fun ht => (RupTerm.elimL ht u1)))
    let u27 := (RupTerm.elimR (orig_250 a h) (fun ht => (RupTerm.elimL ht u26)))
    let u28 := (RupTerm.elimR (orig_254 a h) (fun ht => (RupTerm.elimL ht u26)))
    let u29 := (RupTerm.elimR (orig_257 a h) (fun ht => (RupTerm.elimL ht u26)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_695 a h) u27) _a2) _a4) _a5) _a6) u23) u20) u28) u29) u17) u18)
  )
private theorem der_712 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(162, false), (163, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (der_706 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_540 a h) _a1) u0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_432 a h) u1))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_549 a h) u1))
    let u4 := (RupTerm.elimR (orig_29 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u5 := (RupTerm.elimR (orig_31 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u6 := (RupTerm.elimR (orig_32 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_537 a h) _a0) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_5 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (orig_9 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u10 := (RupTerm.elimR (orig_12 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u11 := (RupTerm.elimR (orig_14 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_696 a h) u1) u7))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_711 a h) u12) u8) u9) u10) u11) u4) u5) u6) u2) u3)
  )
private theorem der_713 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false), (146, false), (173, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_584 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_585 a h) _a0))
    let u2 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u1)))
    let u3 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) _a2)))
    let u4 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u1)))
    let u7 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u6)))
    let u8 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u0)))
    let u9 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_659 a h) _a1) u4) u9) u5) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u6)))
    let u12 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u10)))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_570 a h) u11))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_576 a h) u13) u12) u1)
  )
private theorem der_714 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(146, false), (27, false), (163, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_432 a h) _a1))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_549 a h) _a1))
    let u2 := (RupTerm.elimR (der_712 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_700 a h) u2) _a2))
    let u6 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u0)))
    let u7 := (RupTerm.elimR (der_713 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u5)))
    let u8 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u7)))
    let u9 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u9)))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u1) u10))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) u11))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) u11))
    let u14 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u13)))
    let u15 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u5)))
    let u16 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u17 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u18 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u13)))
    let u19 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u18)))
    let u20 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u12)))
    let u21 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u22 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u23 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_659 a h) _a0) u16) u21) u17) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u22) u18)))
    let u24 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u22)))
    let u25 := (RupTerm.ofUnit (RupTerm.elimL (orig_570 a h) u23))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_576 a h) u25) u24) u13)
  )
private theorem der_715 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(176, false), (26, true), (166, true), (168, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (orig_584 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_587 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u0)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_555 a h) _a3) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_554 a h) u3) _a1) u4)
  )
private theorem der_716 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(170, false), (1, true), (12, true), (13, true), (14, true), (15, true), (30, true), (31, true), (35, true), (137, true), (140, true), (143, true), (173, true), (176, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => RupTerm.rupCons fun _a13 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) _a0))
    let u1 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a6) _a8)))
    let u2 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a13) u0)))
    let u3 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a13)))
    let u4 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) _a12)))
    let u5 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u5)))
    let u8 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u0)))
    let u9 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) u6) u9) u5) _a8)))
    let u11 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) u6) u9) u5) _a8)))
    let u12 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) u6) u9) u5) _a8)))
    let u13 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u12)))
    let u14 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u13)))
    let u15 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u11)))
    let u16 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u15)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_708 a h) _a11) _a1) _a3) _a4) _a5) u16) _a9) _a10) _a0)
  )
private theorem der_717 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(179, false), (26, true), (166, true), (168, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (orig_585 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_588 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u0)))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_555 a h) _a3) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_554 a h) u3) _a1) u4)
  )
private theorem der_718 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(27, false), (1, true), (13, true), (163, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_432 a h) _a0))
    let u1 := (RupTerm.elimR (der_714 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a3)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_549 a h) _a0))
    let u3 := (RupTerm.elimR (der_712 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u4 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_700 a h) u3) _a3))
    let u7 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u0)))
    let u8 := (RupTerm.elimR (der_717 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) u7) u2)))
    let u9 := (RupTerm.elimR (der_715 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) u7) u2)))
    let u10 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) u8)))
    let u11 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u6)))
    let u12 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u13 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u14 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u8)))
    let u15 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u14)))
    let u16 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u9)))
    let u17 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u18 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u19 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u18)))
    let u20 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u8)))
    let u21 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u22 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) u17) u13) u21) u18) u14)))
    let u23 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) u17) u13) u21) u18) u14)))
    let u24 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u23)))
    let u25 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u24) u22) u23)))
    let u26 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u25)))
    let u27 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u26)))
    let u28 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u27) u1)))
    let u29 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u28)))
    let u30 := (RupTerm.elimR (orig_26 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u31 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u30)))
    let u32 := (RupTerm.elimR (orig_427 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u33 := (RupTerm.elimR (orig_1 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) u29) _a2) u4) u32)))
    let u34 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u33))
    let u35 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_211 a h) u34) u31))
    let u36 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u35))
    let u37 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u35))
    let u38 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u35))
    let u39 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_697 a h) u19) u12) u17) u18) u14) u35) (fun ht => (RupTerm.elimL ht u8)))
    let u40 := (RupTerm.elimR (der_648 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) u17) u18) u14) u35) u36) u37) u38) u39)))
    let u41 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u39)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_650 a h) u40) u41) u18) u14) u36) u37) u38)
  )
private theorem der_719 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false), (169, true), (173, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_584 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_585 a h) _a0))
    let u2 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u1)))
    let u3 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) _a2)))
    let u4 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u1)))
    let u7 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u6)))
    let u8 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u0)))
    let u9 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u11 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u10)))
    let u12 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u1)))
    let u13 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u9) u5) u13) u10) u6)))
    let u15 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u9) u5) u13) u10) u6)))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (orig_582 a h) _a0))
    let u17 := (RupTerm.elimR (orig_555 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u16)))
    let u18 := (RupTerm.elimR (orig_549 a h) (fun ht => (RupTerm.elimL ht u17)))
    let u19 := (RupTerm.elimR (orig_550 a h) (fun ht => (RupTerm.elimL ht u17)))
    let u20 := (RupTerm.elimR (orig_552 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u21 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_670 a h) u19) u20) u18) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u9) u5) u13) u10) u6) u14) u15)))
    (RupTerm.elimL (RupTerm.elimL (orig_553 a h) u21) _a1)
  )
private theorem der_720 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(143, false), (1, true), (15, true), (26, true), (29, false), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_251 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_258 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_38 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u3 := (RupTerm.elimR (orig_48 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u4 := (RupTerm.elimR (orig_432 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) _a4))
    let u6 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u1)))
    let u7 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) u3)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u5) u7))
    let u9 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u6)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_586 a h) u8))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) u8))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) u8))
    let u13 := (RupTerm.elimR (RupTerm.elimL (der_618 a h) u9) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) u4) u0)))
    let u14 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u12)))
    let u15 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_678 a h) u13) _a2) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a5) _a6)))
    let u16 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u10)))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_637 a h) u15) _a5))
    let u18 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u19 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u20 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u12)))
    let u21 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) u20)))
    let u22 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u11)))
    let u23 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u25 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_702 a h) u17) u18) u23) u19) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u24) u20)))
    let u26 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u24)))
    let u27 := (RupTerm.ofUnit (RupTerm.elimL (orig_570 a h) u25))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_576 a h) u27) u26) u12)
  )
private theorem der_721 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(137, false), (1, true), (15, true), (26, true), (29, false), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (orig_249 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_256 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (orig_38 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u3 := (RupTerm.elimR (orig_48 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u4 := (RupTerm.elimR (orig_432 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) _a4))
    let u6 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u1)))
    let u7 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) u3)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u5) u7))
    let u9 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u6)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_586 a h) u8))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) u8))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) u8))
    let u13 := (RupTerm.elimR (RupTerm.elimL (der_618 a h) u9) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) u4) u0)))
    let u14 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u12)))
    let u15 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_678 a h) u13) _a2) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a5) _a6)))
    let u16 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u10)))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_637 a h) u15) _a5))
    let u18 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u19 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u20 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u12)))
    let u21 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) u20)))
    let u22 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u11)))
    let u23 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u25 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_702 a h) u17) u18) u23) u19) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u24) u20)))
    let u26 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u24)))
    let u27 := (RupTerm.ofUnit (RupTerm.elimL (orig_570 a h) u25))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_576 a h) u27) u26) u12)
  )
private theorem der_722 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, true), (1, true), (163, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (der_712 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u1 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_700 a h) u0) _a2))
    let u4 := (RupTerm.elimR (der_718 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a0) _a2)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (orig_540 a h) _a2) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_13 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_430 a h) u5))
    let u8 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u7)))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_542 a h) u5))
    let u10 := (RupTerm.elimR (der_719 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u3)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (orig_548 a h) u9) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_547 a h) u11) u1))
    let u13 := (RupTerm.elimR (orig_38 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) u12))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u14) u8))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) u15))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) u15))
    let u18 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u17)))
    let u19 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) u3)))
    let u20 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u21 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u22 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u17)))
    let u23 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u20) u22)))
    let u24 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u23) u16)))
    let u25 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u26 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u27 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u26)))
    let u28 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u27) u17)))
    let u29 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u28)))
    let u30 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u25) u21) u29) u26) u22)))
    let u31 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u25) u21) u29) u26) u22)))
    let u32 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u25) u21) u29) u26) u22)))
    let u33 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u30) u32)))
    let u34 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u33) u31) u32)))
    let u35 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u34)))
    let u36 := (RupTerm.elimR (der_678 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u35) u33) u30) u31)))
    let u37 := (RupTerm.elimR (der_720 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) u35) u2) u12) u30) u31)))
    let u38 := (RupTerm.elimR (der_721 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) u35) u2) u12) u30) u31)))
    let u39 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_716 a h) u15) _a1) u6) _a0) u36) u35) u20) u25) u22) u38) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u37) u3) u16)))
    let u40 := (RupTerm.elimR (orig_250 a h) (fun ht => (RupTerm.elimL ht u39)))
    let u41 := (RupTerm.elimR (orig_257 a h) (fun ht => (RupTerm.elimL ht u39)))
    let u42 := (RupTerm.elimR (der_618 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u36) u35) u2) u4) u40)))
    let u43 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u41)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u42) _a1) u43)
  )
private theorem der_723 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(13, false), (163, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (der_712 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u1 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_700 a h) u0) _a1))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_15 a h) _a0))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_540 a h) _a1) u4))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_432 a h) u5))
    let u7 := (RupTerm.elimR (der_714 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) _a1)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_549 a h) u5))
    let u9 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u6)))
    let u10 := (RupTerm.elimR (der_715 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u9) u8)))
    let u11 := (RupTerm.elimR (der_717 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u9) u8)))
    let u12 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u11)))
    let u13 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u3)))
    let u14 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u16 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u11)))
    let u17 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u16)))
    let u18 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u10)))
    let u19 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u20 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u20)))
    let u22 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u11)))
    let u23 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u19) u15) u23) u20) u16)))
    let u25 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u19) u15) u23) u20) u16)))
    let u26 := (RupTerm.elimR (RupTerm.elimL (der_681 a h) _a0) (fun ht => (RupTerm.elimL ht u24)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_637 a h) u26) u7) u25)
  )
private theorem der_724 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, true), (163, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (der_723 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u1 := (RupTerm.elimR (der_712 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u2 := (RupTerm.elimR (RupTerm.elimL (der_722 a h) u0) (fun ht => (RupTerm.elimL ht _a1)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u5 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a0)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_700 a h) u1) _a1))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_7 a h) u2))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_10 a h) u2))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_100 a h) u2))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_540 a h) _a1) u8))
    let u11 := (RupTerm.elimR (orig_22 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_432 a h) u10))
    let u13 := (RupTerm.elimR (der_714 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) _a1)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_549 a h) u10))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u14) u5))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) u15))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) u15))
    let u18 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u17)))
    let u19 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u18) u6)))
    let u20 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u21 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u22 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u17)))
    let u23 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u20) u22)))
    let u24 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u23) u16)))
    let u25 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u26 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u27 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u26)))
    let u28 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u27) u17)))
    let u29 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u28)))
    let u30 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u25) u21) u29) u26) u22)))
    let u31 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u25) u21) u29) u26) u22)))
    let u32 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u31)))
    let u33 := (RupTerm.elimR (orig_382 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u32)))
    let u34 := (RupTerm.elimR (orig_383 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u33) u30)))
    let u35 := (RupTerm.elimR (orig_378 a h) (fun ht => (RupTerm.elimL ht u34)))
    let u36 := (RupTerm.elimR (orig_224 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u9)))
    let u37 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_607 a h) u33) u0) u32) u3) u8) _a0) u12) (fun ht => (RupTerm.elimL ht u30)))
    let u38 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_597 a h) u36) u35) u32) _a0) u12))
    let u39 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) u38))
    let u40 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) u38))
    let u41 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u39) u20) u25) u21) u29) u26) u22) u37) u40))
    let u42 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u41)))
    let u43 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u41)))
    let u44 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_683 a h) u38) u42) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u43) u20) u25) u26) u22)))
    let u45 := (RupTerm.elimR (der_650 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u43) u26) u22) u37) u39) u40)))
    let u46 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u44)))
    let u47 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u44)))
    let u48 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u47) u39)))
    let u49 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u48) u42) u45) u20) u25)))
    let u50 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u48) u46)))
    let u51 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u49))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u50) u37) u51) u40)
  )
private theorem der_725 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true), (127, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.elimR (der_675 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3) _a4) _a5) _a6) _a7)))
    let u1 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (der_674 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a7)))
    let u4 := (RupTerm.elimR (der_673 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a7)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (der_677 a h) _a7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3) _a4) _a5) _a6)))
    let u6 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_693 a h) u1) u5) _a1) _a2) _a5) _a6))
    let u9 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u3)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) u8))
    let u11 := (RupTerm.elimR (RupTerm.elimL (der_665 a h) u8) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a5) _a6)))
    let u12 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) u1) u11) _a1) _a2)))
    let u13 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) u6)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u12))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u13) u4) u14) u10)
  )
private theorem der_726 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(163, false)] :=
  RupTerm.rupCons fun _a0 => False.elim (
    let u0 := (RupTerm.elimR (der_724 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_41 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_48 a h) u0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_543 a h) u0))
    let u4 := (RupTerm.elimR (der_723 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u5 := (RupTerm.elimR (der_712 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u6 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u2)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_548 a h) u3) u7))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_583 a h) u8))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_584 a h) u8))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_585 a h) u8))
    let u12 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u11)))
    let u13 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u9)))
    let u14 := (RupTerm.elimR (orig_556 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.elimR (orig_557 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u16 := (RupTerm.elimR (der_701 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u11)))
    let u17 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u16)))
    let u18 := (RupTerm.elimR (orig_569 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u10)))
    let u19 := (RupTerm.elimR (orig_563 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u20 := (RupTerm.elimR (orig_564 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u20)))
    let u22 := (RupTerm.elimR (orig_576 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u11)))
    let u23 := (RupTerm.elimR (orig_570 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.elimR (RupTerm.elimL (der_722 a h) u4) (fun ht => (RupTerm.elimL ht _a0)))
    let u25 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u24)))
    let u26 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u24))
    let u27 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u25) u1)))
    let u28 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u26) u27))
    let u29 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) u28))
    let u30 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) u28))
    let u31 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) u28))
    let u32 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_652 a h) u28) u14) u19) u15) u23) u20) u16))
    let u33 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u32)))
    let u34 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u32)))
    let u35 := (RupTerm.elimR (der_650 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u34) u20) u16) u29) u30) u31)))
    let u36 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_682 a h) u28) u33) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u34) u14) u19) u20) u16)))
    let u37 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u36)))
    let u38 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u36)))
    let u39 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u38) u30)))
    let u40 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u39) u33) u35) u14) u19)))
    let u41 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u39) u37)))
    let u42 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u40))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u41) u29) u42) u31)
  )
private theorem der_727 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u3 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u4 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u5 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u3)))
    let u6 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u5) u2) u3)))
    let u7 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (der_678 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u5) u4) u2)))
    let u9 := (RupTerm.elimR (orig_431 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_725 a h) _a0) _a1) _a2) _a3) _a4) _a5) _a6))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u10) u8) u7) u9) u1))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) u11))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) u11))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) u11))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u13) _a1) _a2) _a3) _a4) _a5) _a6) u12) u14))
    let u16 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u17 := (RupTerm.elimR (der_648 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a5) _a6) u11) u12) u13) u14) u15)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_650 a h) u17) u16) _a5) _a6) u12) u13) u14)
  )
private theorem der_728 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(22, true), (5, true), (30, true), (31, true), (34, true), (35, true), (146, true), (149, true), (152, true), (157, true), (164, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a6) _a8)))
    let u2 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u3 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a9)))
    let u4 := (RupTerm.elimR (der_681 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a7)))
    let u5 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a7) _a8)))
    let u6 := (RupTerm.elimR (der_683 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a0) u3) _a2) _a3) _a4) _a5)))
    let u7 := (RupTerm.elimR (der_682 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) _a0) u3) _a2) _a3) _a4) _a5)))
    let u8 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u9 := (RupTerm.elimR (der_678 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u1) _a6) _a7)))
    let u10 := (RupTerm.elimR (RupTerm.elimL (der_698 a h) u0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u9) u8) u6) _a6) _a7) _a8) _a10)))
    let u11 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) u10))
    let u13 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) _a1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u12) u13) u7)
  )
private theorem der_729 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, true), (5, true), (30, true), (31, true), (34, true), (35, true), (146, true), (149, true), (152, true), (164, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => False.elim (
    let u0 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_728 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a0) _a9)))
    let u3 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_693 a h) u0) u2) _a2) _a3) _a4) _a5))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) u5))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) u5))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) u5))
    let u9 := (RupTerm.elimR (RupTerm.elimL (der_665 a h) u5) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a4) _a5)))
    let u10 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u7)))
    let u11 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u10) u0) u9) _a2) _a3)))
    let u12 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u3)))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u11))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u12) u6) u13) u8)
  )
private theorem der_730 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (5, true), (131, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.elimR (orig_2 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_212 a h) _a0))
    let u2 := (RupTerm.elimR (orig_217 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_218 a h) u1) u2) _a2)
  )
private theorem der_731 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(26, true), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) _a5)))
    let u4 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u5 := (RupTerm.elimR (der_727 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u6 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u7 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u8 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u7)))
    let u9 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u5)))
    let u10 := (RupTerm.elimR (der_670 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) u2) u5) _a1) _a2) _a3) _a4) _a5) _a6) u4) u6)))
    let u11 := (RupTerm.elimR (orig_42 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) u10))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u12) u9))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (orig_588 a h) u13))
    let u15 := (RupTerm.elimR (der_681 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u6)))
    let u16 := (RupTerm.elimR (der_608 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u6) u7)))
    let u17 := (RupTerm.elimR (orig_38 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u18 := (RupTerm.elimR (orig_429 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u19 := (RupTerm.elimR (orig_578 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u20 := (RupTerm.elimR (orig_384 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u21 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u20)))
    let u22 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u4)))
    let u23 := (RupTerm.elimR (orig_370 a h) (fun ht => (RupTerm.elimL ht u22)))
    let u24 := (RupTerm.elimR (der_729 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) _a1) _a2) _a5) _a6) u4) u6) u7) u19)))
    let u25 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_697 a h) u3) _a1) _a2) _a5) _a6) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u24) u14)))
    let u26 := (RupTerm.elimR (der_652 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) u24)))
    let u27 := (RupTerm.elimR (der_730 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u26)))
    let u28 := (RupTerm.elimR (orig_1 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u27) u23) u15) u18) u1)))
    let u29 := (RupTerm.ofUnit (RupTerm.elimL (orig_205 a h) u28))
    let u30 := (RupTerm.elimR (RupTerm.elimL (orig_211 a h) u29) (fun ht => (RupTerm.elimL ht u25)))
    let u31 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_210 a h) u30) u27))
    let u32 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_672 a h) u31) u17))
    let u33 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) u32))
    let u34 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) u32))
    let u35 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) u32))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u34) _a1) _a2) _a3) _a4) _a5) _a6) u33) u35) u24)
  )
private theorem der_732 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(157, false), (30, true), (31, true), (32, true), (33, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (der_663 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u3 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) _a5)))
    let u4 := (RupTerm.elimR (der_731 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u5 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_536 a h) u4))
    let u7 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u2)))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_541 a h) u6) u0))
    let u9 := (RupTerm.ofUnit (RupTerm.elimL (orig_581 a h) u8))
    let u10 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_697 a h) u3) _a1) _a2) _a5) _a6) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) u9)))
    let u11 := (RupTerm.elimR (der_652 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a0)))
    let u12 := (RupTerm.elimR (der_727 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6)))
    let u13 := (RupTerm.elimR (orig_25 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u14 := (RupTerm.elimR (orig_428 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_685 a h) _a0) u7) u4) _a1) _a2) _a3) _a4) _a5) _a6))
    let u16 := (RupTerm.elimR (RupTerm.elimL (orig_210 a h) u15) (fun ht => (RupTerm.elimL ht u13)))
    let u17 := (RupTerm.elimR (RupTerm.elimL (der_730 a h) u16) (fun ht => (RupTerm.elimL ht u11)))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (orig_42 a h) u17))
    let u19 := (RupTerm.ofUnit (RupTerm.elimL (orig_216 a h) u17))
    let u20 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_631 a h) u19) u7) u14) u1) u12) u18) u10))
    let u21 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) u20))
    let u22 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) u20))
    let u23 := (RupTerm.ofUnit (RupTerm.elimL (orig_258 a h) u20))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_647 a h) u22) _a1) _a2) _a3) _a4) _a5) _a6) u21) u23) _a0)
  )
private theorem der_733 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (30, true), (31, true), (34, true), (35, true), (157, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_251 a h) _a0))
    let u3 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht _a5)))
    let u4 := (RupTerm.elimR (der_648 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a0) u0) u1) u2) _a5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_650 a h) u4) u3) _a3) _a4) u0) u1) u2)
  )
private theorem der_734 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, true), (16, true), (17, true), (18, true), (23, true), (26, false), (30, true), (31, true), (34, true), (35, true), (128, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => RupTerm.rupCons fun _a12 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_688 a h) _a5) _a1) _a2) _a10) _a0) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a11) _a12)))
    let u1 := (RupTerm.elimR (RupTerm.elimL (der_693 a h) _a3) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a6) _a7) _a8) _a9) _a0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_683 a h) u0) _a3) u1) _a4) _a6) _a7) _a8) _a9)
  )
private theorem der_735 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, true), (16, true), (17, true), (18, true), (23, true), (26, false), (30, true), (31, true), (34, true), (35, true), (146, true), (149, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => RupTerm.rupCons fun _a9 => RupTerm.rupCons fun _a10 => RupTerm.rupCons fun _a11 => False.elim (
    let u0 := (RupTerm.elimR (der_734 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4) _a5) _a6) _a7) _a8) _a9) _a0) _a10) _a11)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) u0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) u0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_255 a h) u0))
    let u4 := (RupTerm.elimR (RupTerm.elimL (der_665 a h) u0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a4) _a8) _a9)))
    let u5 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_682 a h) u0) _a3) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a4) _a6) _a7) _a8) _a9)))
    let u6 := (RupTerm.elimR (orig_83 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u7 := (RupTerm.elimR (orig_87 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u2)))
    let u9 := (RupTerm.elimR (orig_49 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) _a3) u4) _a6) _a7)))
    let u10 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u6)))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_236 a h) u9))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_645 a h) u10) u1) u11) u3)
  )
private theorem der_736 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(33, true), (30, true), (31, true), (32, true), (34, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.elimR (der_657 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5)))
    let u1 := (RupTerm.elimR (der_732 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5)))
    let u2 := (RupTerm.elimR (orig_401 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (orig_402 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (der_702 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5)))
    let u5 := (RupTerm.elimR (der_731 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5)))
    let u6 := (RupTerm.elimR (der_659 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4) _a5)))
    let u7 := (RupTerm.elimR (der_733 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a4) _a5) u1)))
    let u8 := (RupTerm.elimR (orig_30 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u9 := (RupTerm.elimR (der_637 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u4)))
    let u10 := (RupTerm.elimR (RupTerm.elimL (der_735 a h) u7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) u2) u3) u5) _a1) _a2) _a4) _a5) u6) u0)))
    let u11 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_378 a h) u10))
    let u13 := (RupTerm.elimR (orig_375 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u11) u8)))
    let u14 := (RupTerm.elimR (RupTerm.elimL (orig_383 a h) u12) (fun ht => (RupTerm.elimL ht u0)))
    let u15 := (RupTerm.elimR (orig_376 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u6)))
    let u16 := (RupTerm.elimR (RupTerm.elimL (orig_382 a h) u14) (fun ht => (RupTerm.elimL ht u9)))
    (RupTerm.elimL (RupTerm.elimL (orig_370 a h) u16) u15)
  )
private theorem der_737 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (17, true), (24, true), (128, true), (131, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (RupTerm.elimL (der_730 a h) _a0) (fun ht => (RupTerm.elimL ht _a4)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_216 a h) u2))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_41 a h) u2))
    let u5 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_631 a h) u3) _a1) _a2) u1) u4) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) _a5)))
    (RupTerm.elimL (RupTerm.elimL (orig_42 a h) u2) u5)
  )
private theorem der_738 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, false), (179, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_48 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) _a0))
    let u3 := (RupTerm.elimR (orig_581 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (orig_588 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u5 := (RupTerm.elimR (orig_541 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u3)))
    let u6 := (RupTerm.elimR (RupTerm.elimL (orig_555 a h) u2) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_554 a h) u6) u7) u1)
  )
private theorem der_739 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(166, true), (26, true), (29, true), (30, true), (31, true), (34, true), (35, true), (167, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a7)))
    let u3 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u2)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_636 a h) _a0) _a1) u1) u3) _a2) _a3) _a4) _a5) _a6) _a7)
  )
private theorem der_740 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(34, true), (30, true), (31, true), (32, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_575 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) _a0)))
    let u2 := (RupTerm.elimR (der_736 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a0) _a4)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_570 a h) u2))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_576 a h) u3) u1))
    let u5 := (RupTerm.elimR (orig_581 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u6 := (RupTerm.elimR (orig_585 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (der_738 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u8 := (RupTerm.elimR (orig_541 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u5)))
    let u9 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u11 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) u7)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_739 a h) u11) u10) u7) _a1) _a2) _a0) _a4) u6)
  )
private theorem der_741 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, false), (21, true), (155, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_59 a h) _a0))
    let u1 := (RupTerm.elimR (orig_396 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) _a1)))
    let u2 := (RupTerm.elimR (orig_397 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) _a2)))
    (RupTerm.elimL (RupTerm.elimL (orig_391 a h) _a0) u2)
  )
private theorem der_742 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(134, false), (9, true), (11, true), (18, true), (19, true), (30, true), (31, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_256 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_257 a h) _a0))
    let u2 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a5) _a6) u0)))
    let u3 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u2) u3) _a1)
  )
private theorem der_743 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(128, false), (9, true), (11, true), (18, true), (19, true), (30, true), (31, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_249 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_250 a h) _a0))
    let u2 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a5) _a6) u0)))
    let u3 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u1)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u2) u3) _a1)
  )
private theorem der_744 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(131, false), (9, true), (11, true), (18, true), (19, true), (30, true), (31, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_253 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_254 a h) _a0))
    let u2 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u1)))
    let u3 := (RupTerm.elimR (der_614 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a3) _a4) _a5) _a6) u0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_231 a h) u3) u2) _a1)
  )
private theorem der_745 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(1, false), (24, true), (128, true), (131, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (der_737 a h) _a0) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3) _a4)))
    let u1 := (RupTerm.elimR (RupTerm.elimL (der_730 a h) _a0) (fun ht => (RupTerm.elimL ht _a3)))
    (RupTerm.elimL (RupTerm.elimL (orig_40 a h) u1) u0)
  )
private theorem der_746 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(17, false), (1, true), (128, true), (134, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a4)))
    let u5 := (RupTerm.elimR (orig_36 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u6 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) _a3)))
    let u7 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u6)))
    let u8 := (RupTerm.elimR (orig_264 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u9 := (RupTerm.elimR (orig_267 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u10 := (RupTerm.elimR (RupTerm.elimL (der_618 a h) u7) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) u4) u2) _a2)))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (orig_329 a h) _a0))
    let u12 := (RupTerm.elimR (orig_211 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) _a2)))
    let u13 := (RupTerm.elimR (RupTerm.elimL (orig_315 a h) u10) (fun ht => (RupTerm.elimL ht u11)))
    let u14 := (RupTerm.elimR (orig_205 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u15 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u14) _a1) u8) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u1)))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (orig_304 a h) u15))
    let u17 := (RupTerm.elimR (RupTerm.elimL (orig_308 a h) u15) (fun ht => (RupTerm.elimL ht u13)))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_312 a h) u10) u16))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_331 a h) _a0) u18) u17)
  )
private theorem der_747 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(33, false), (11, true), (23, true), (28, true), (29, true), (30, true), (31, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u5 := (RupTerm.elimR (der_612 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u1) u4) u2) _a3) _a4)))
    let u6 := (RupTerm.elimR (der_606 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u1) u4) u2) _a3) _a4)))
    let u7 := (RupTerm.elimR (orig_74 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u8 := (RupTerm.elimR (orig_79 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u9 := (RupTerm.elimR (der_741 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u6)))
    let u10 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) _a2)))
    let u11 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u5)))
    let u12 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u13 := (RupTerm.elimR (der_743 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) _a1) u9) u12) _a5) _a6)))
    let u14 := (RupTerm.elimR (der_742 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) _a1) u9) u12) _a5) _a6)))
    let u15 := (RupTerm.elimR (der_744 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) _a1) u9) u12) _a5) _a6)))
    let u16 := (RupTerm.elimR (der_745 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u13) u15) u14)))
    let u17 := (RupTerm.elimR (der_746 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u16) u13) u14) _a7)))
    let u18 := (RupTerm.elimR (der_694 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u16) u17) _a4) u13) u14)))
    let u19 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u17) u3) u1) _a3) _a4) u13) u14)))
    let u20 := (RupTerm.elimR (RupTerm.elimL (der_642 a h) u19) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u17) _a3) _a4) u15)))
    let u21 := (RupTerm.elimR (orig_35 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u22 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u23 := (RupTerm.elimR (orig_266 a h) (fun ht => (RupTerm.elimL ht u20)))
    let u24 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u14)))
    let u25 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u18) u16) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u22) u3) u1)))
    let u26 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u24)))
    let u27 := (RupTerm.elimR (der_632 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u25) u20)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u26) u23) u27) u4) u2) u13)
  )
private theorem der_748 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(143, false), (28, true), (29, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u5 := (RupTerm.elimR (orig_251 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u6 := (RupTerm.elimR (orig_255 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u7 := (RupTerm.elimR (orig_258 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u8 := (RupTerm.elimR (der_745 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u5) u6) u7)))
    let u9 := (RupTerm.elimR (der_746 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u5) u7) _a3)))
    let u10 := (RupTerm.elimR (der_694 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u9) _a2) u5) u7)))
    let u11 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) u3) u1) _a1) _a2) u5) u7)))
    let u12 := (RupTerm.elimR (RupTerm.elimL (der_642 a h) u11) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) _a1) _a2) u6)))
    let u13 := (RupTerm.elimR (orig_35 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u15 := (RupTerm.elimR (orig_266 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u16 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u7)))
    let u17 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u10) u8) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u3) u1)))
    let u18 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u16)))
    let u19 := (RupTerm.elimR (der_632 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u12)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u18) u15) u19) u4) u2) u5)
  )
private theorem der_749 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(9, false), (10, true), (32, true), (33, true), (143, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_240 a h) _a0))
    let u1 := (RupTerm.elimR (RupTerm.elimL (orig_246 a h) u0) (fun ht => (RupTerm.elimL ht _a4)))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_245 a h) u1) (fun ht => (RupTerm.elimL ht _a1)))
    (RupTerm.elimL (RupTerm.elimL (orig_66 a h) u2) _a0)
  )
private theorem der_750 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(18, true), (9, true), (11, true), (23, true), (28, true), (29, true), (30, true), (31, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a3)))
    let u4 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a8)))
    let u5 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a8)))
    let u6 := (RupTerm.elimR (der_612 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u1) u5) u2) _a4) _a5)))
    let u7 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) u6)))
    let u8 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (der_743 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a0) u8) _a6) _a7)))
    let u10 := (RupTerm.elimR (der_742 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a0) u8) _a6) _a7)))
    let u11 := (RupTerm.elimR (der_744 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a0) u8) _a6) _a7)))
    let u12 := (RupTerm.elimR (der_745 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u9) u11) u10)))
    let u13 := (RupTerm.elimR (der_746 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) u9) u10) _a8)))
    let u14 := (RupTerm.elimR (der_694 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u12) u13) _a5) u9) u10)))
    let u15 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u13) u4) u1) _a4) _a5) u9) u10)))
    let u16 := (RupTerm.elimR (RupTerm.elimL (der_642 a h) u15) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u13) _a4) _a5) u11)))
    let u17 := (RupTerm.elimR (orig_35 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u18 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u19 := (RupTerm.elimR (orig_266 a h) (fun ht => (RupTerm.elimL ht u16)))
    let u20 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u10)))
    let u21 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u14) u12) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u18) u4) u1)))
    let u22 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u20)))
    let u23 := (RupTerm.elimR (der_632 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u16)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u22) u19) u23) u5) u2) u9)
  )
private theorem der_751 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, true), (10, true), (11, true), (23, true), (30, true), (31, true), (32, true), (162, true), (167, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u5 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a0)))
    let u6 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) _a8)))
    let u7 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (der_748 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) _a0) _a7)))
    let u9 := (RupTerm.elimR (der_606 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u1) u4) u2) u7) _a0)))
    let u10 := (RupTerm.elimR (der_747 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) u7) _a0) _a4) _a5) _a7)))
    let u11 := (RupTerm.elimR (der_749 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a6) u10) u8)))
    let u12 := (RupTerm.elimR (der_750 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) _a2) _a3) u7) _a0) _a4) _a5) _a7)))
    let u13 := (RupTerm.elimR (RupTerm.elimL (der_741 a h) u12) (fun ht => (RupTerm.elimL ht u9)))
    let u14 := (RupTerm.elimR (orig_75 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (der_656 a h) u13))
    let u16 := (RupTerm.ofUnit (RupTerm.elimL (orig_405 a h) u13))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (orig_401 a h) u12))
    let u18 := (RupTerm.elimR (der_663 a h) (fun ht => (RupTerm.elimL ht u17)))
    let u19 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_635 a h) u18) u3) u1) u4) u2) u7) _a0) (fun ht => (RupTerm.elimL ht u15)))
    let u20 := (RupTerm.ofUnit (RupTerm.elimL (orig_416 a h) u19))
    let u21 := (RupTerm.elimR (RupTerm.elimL (orig_411 a h) u16) (fun ht => (RupTerm.elimL ht u20)))
    let u22 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_410 a h) u21) u14))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_639 a h) u22) u12) u13)
  )
private theorem der_752 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(30, true), (31, true), (32, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a3)))
    let u2 := (RupTerm.elimR (der_740 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2) _a3)))
    let u3 := (RupTerm.elimR (orig_85 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u4 := (RupTerm.elimR (orig_89 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u5 := (RupTerm.elimR (orig_94 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_564 a h) u2))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_569 a h) u6) u1))
    let u8 := (RupTerm.elimR (orig_580 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (orig_584 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u10 := (RupTerm.elimR (orig_587 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u11 := (RupTerm.elimR (orig_541 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u8)))
    let u12 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u11)))
    let u13 := (RupTerm.elimR (der_751 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u4) u5) _a0) _a1) _a2) u11) u9)))
    let u14 := (RupTerm.elimR (orig_48 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) u13))
    let u16 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u14)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u15) u16) u10)
  )
private theorem der_753 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(29, false), (26, true), (31, true), (171, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (orig_48 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (der_738 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) _a0))
    let u3 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u0)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u2) u3))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_586 a h) u4))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) u4))
    let u7 := (RupTerm.elimR (RupTerm.elimL (orig_562 a h) _a3) (fun ht => (RupTerm.elimL ht u5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_705 a h) u7) u6) u1)
  )
private theorem der_754 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(170, false), (171, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_587 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_586 a h) _a0))
    let u2 := (RupTerm.elimR (RupTerm.elimL (orig_562 a h) _a1) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (der_705 a h) u2) u0))
    (RupTerm.elimL (RupTerm.elimL (orig_588 a h) _a0) u3)
  )
private theorem der_755 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, false), (22, true), (24, true), (26, true), (28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_75 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (der_656 a h) _a0))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_405 a h) _a0))
    let u6 := (RupTerm.elimR (orig_410 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u3) _a1)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_411 a h) u5) u6))
    let u8 := (RupTerm.elimR (orig_416 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (der_635 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) u1) _a3) u2) _a4) _a5) u8) u4)))
    (RupTerm.elimL (RupTerm.elimL (orig_423 a h) u9) u7)
  )
private theorem der_756 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(137, false), (28, true), (29, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u5 := (RupTerm.elimR (orig_249 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u6 := (RupTerm.elimR (orig_253 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u7 := (RupTerm.elimR (orig_256 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u8 := (RupTerm.elimR (der_745 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u5) u6) u7)))
    let u9 := (RupTerm.elimR (der_746 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u5) u7) _a3)))
    let u10 := (RupTerm.elimR (der_694 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u9) _a2) u5) u7)))
    let u11 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) u3) u1) _a1) _a2) u5) u7)))
    let u12 := (RupTerm.elimR (RupTerm.elimL (der_642 a h) u11) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) _a1) _a2) u6)))
    let u13 := (RupTerm.elimR (orig_35 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u15 := (RupTerm.elimR (orig_266 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u16 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u7)))
    let u17 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u10) u8) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u14) u3) u1)))
    let u18 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u16)))
    let u19 := (RupTerm.elimR (der_632 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u12)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_618 a h) u18) u15) u19) u4) u2) u5)
  )
private theorem der_757 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(4, true), (1, true), (17, true), (24, true), (26, true), (28, true), (29, true), (128, true), (134, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a3) u1) _a5) _a6) _a7) _a8)))
    let u4 := (RupTerm.elimR (der_672 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a8)))
    let u5 := (RupTerm.elimR (der_694 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a6) _a7) _a8)))
    let u6 := (RupTerm.elimR (orig_216 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u7 := (RupTerm.elimR (orig_210 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u4)))
    let u8 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_33 a h) _a0) u6) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) _a5) _a6)))
    let u9 := (RupTerm.elimR (orig_265 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u10 := (RupTerm.elimR (orig_266 a h) (fun ht => (RupTerm.elimL ht u8)))
    let u11 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_1 a h) u5) _a1) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u9) _a3) u1)))
    let u12 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_618 a h) u7) u10) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a4) u2) _a7)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_632 a h) u12) u11) u8)
  )
private theorem der_758 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(21, true), (8, true), (9, true), (19, true), (32, true), (33, true), (155, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => False.elim (
    let u0 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (orig_65 a h) _a1) _a2) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a4) _a5)))
    let u1 := (RupTerm.elimR (orig_396 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) _a0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_392 a h) u0))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_397 a h) u2) u1) _a6)
  )
private theorem der_759 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(140, false), (28, true), (29, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u3 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a3)))
    let u4 := (RupTerm.elimR (orig_250 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u5 := (RupTerm.elimR (orig_254 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u6 := (RupTerm.elimR (orig_257 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u7 := (RupTerm.elimR (der_745 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u4) u5) u6)))
    let u8 := (RupTerm.elimR (der_746 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u4) u6) _a3)))
    let u9 := (RupTerm.elimR (der_631 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) u2) u1) _a1) _a2) u4) u6)))
    let u10 := (RupTerm.elimR (RupTerm.elimL (der_642 a h) u9) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u8) _a1) _a2) u5)))
    let u11 := (RupTerm.elimR (der_757 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u7) u8) u2) u3) _a1) _a2) u4) u6)))
    (RupTerm.elimL (RupTerm.elimL (orig_35 a h) u11) u10)
  )
private theorem der_760 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(34, false), (30, false), (33, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_517 a h) _a2))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_524 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_501 a h) _a1) u0))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_504 a h) _a1) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_526 a h) _a0) u2))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_521 a h) _a2) u4) u3)
  )
private theorem der_761 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(23, false), (19, true), (24, true), (26, true), (28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (der_606 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a2) u1) _a3) u2) _a4) _a5)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_402 a h) _a0))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_620 a h) _a0) _a1) u3))
    let u6 := (RupTerm.elimR (der_663 a h) (fun ht => (RupTerm.elimL ht u4)))
    let u7 := (RupTerm.elimR (orig_416 a h) (fun ht => (RupTerm.elimL ht u5)))
    let u8 := (RupTerm.elimR (orig_420 a h) (fun ht => (RupTerm.elimL ht u5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_635 a h) u6) _a2) u1) _a3) u2) _a4) _a5) u7) u8)
  )
private theorem der_762 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(10, false), (6, true), (140, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_82 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_234 a h) _a0))
    let u2 := (RupTerm.elimR (orig_238 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u0)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_239 a h) u1) u2) _a2)
  )
private theorem der_763 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, true), (29, true), (30, false), (32, true), (35, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (der_756 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a5)))
    let u4 := (RupTerm.elimR (der_759 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a5)))
    let u5 := (RupTerm.elimR (der_748 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a5)))
    let u6 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a5)))
    let u7 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a5)))
    let u8 := (RupTerm.elimR (der_612 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u1) u7) u2) _a0) _a1)))
    let u9 := (RupTerm.elimR (der_606 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u1) u7) u2) _a0) _a1)))
    let u10 := (RupTerm.elimR (orig_53 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u11 := (RupTerm.elimR (der_762 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u10) u4)))
    let u12 := (RupTerm.elimR (orig_57 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u13 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u3)))
    let u14 := (RupTerm.elimR (orig_245 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u11)))
    let u15 := (RupTerm.elimR (orig_246 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u14) u5)))
    let u16 := (RupTerm.elimR (orig_240 a h) (fun ht => (RupTerm.elimL ht u15)))
    let u17 := (RupTerm.elimR (orig_60 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u18 := (RupTerm.elimR (orig_62 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u19 := (RupTerm.elimR (der_761 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u18) u6) u7) _a0) _a1)))
    let u20 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u19)))
    let u21 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u20) u8)))
    let u22 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u21)))
    let u23 := (RupTerm.elimR (der_755 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u22) u6) u7) _a0) _a1)))
    let u24 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_592 a h) u14) u22) u19) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a4) u5)))
    let u25 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_758 a h) u23) u13) u16) u18) _a3) (fun ht => (RupTerm.elimL ht u9)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_760 a h) u24) _a2) u25)
  )
private theorem der_764 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false), (171, false)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.ofUnit (RupTerm.elimL (orig_584 a h) _a0))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_585 a h) _a0))
    let u2 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_562 a h) _a1) u2))
    (RupTerm.elimL (RupTerm.elimL (orig_583 a h) _a0) u3)
  )
private theorem der_765 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(162, true), (31, true), (32, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => False.elim (
    let u0 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_752 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a1) _a2) _a3)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_556 a h) u2))
    let u4 := (RupTerm.elimR (der_764 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (der_753 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u1) _a1) u3)))
    let u6 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u5)))
    let u7 := (RupTerm.elimR (orig_548 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) u4)))
    let u8 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u7)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_763 a h) u8) u5) u2) _a2) _a3) _a0)
  )
private theorem der_766 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(31, true), (32, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (der_752 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2)))
    let u2 := (RupTerm.elimR (der_765 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) _a2)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_541 a h) u2) u0))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (orig_579 a h) u3))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_580 a h) u3))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_581 a h) u3))
    let u7 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u6)))
    let u8 := (RupTerm.elimR (orig_562 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u7) u4)))
    (RupTerm.elimL (RupTerm.elimL (orig_556 a h) u1) u8)
  )
private theorem der_767 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, true), (6, true), (7, true), (18, true), (19, true), (32, true), (33, true), (162, true), (170, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => RupTerm.rupCons fun _a3 => RupTerm.rupCons fun _a4 => RupTerm.rupCons fun _a5 => RupTerm.rupCons fun _a6 => RupTerm.rupCons fun _a7 => RupTerm.rupCons fun _a8 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u4 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a7)))
    let u5 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) _a0)))
    let u6 := (RupTerm.elimR (orig_555 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) _a8)))
    let u7 := (RupTerm.elimR (orig_550 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (der_748 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) u7) _a7)))
    let u9 := (RupTerm.elimR (der_759 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) u7) _a7)))
    let u10 := (RupTerm.elimR (der_756 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) u7) _a7)))
    let u11 := (RupTerm.elimR (der_612 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u1) u4) u2) _a0) u7)))
    let u12 := (RupTerm.elimR (der_761 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a4) u3) u4) _a0) u7)))
    let u13 := (RupTerm.elimR (der_606 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u3) u1) u4) u2) _a0) u7)))
    let u14 := (RupTerm.elimR (der_762 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) u9)))
    let u15 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a2) u10)))
    let u16 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a3) u12)))
    let u17 := (RupTerm.elimR (orig_245 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u15) u14)))
    let u18 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u16) u11)))
    let u19 := (RupTerm.elimR (orig_246 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u17) u8)))
    let u20 := (RupTerm.elimR (orig_399 a h) (fun ht => (RupTerm.elimL ht u18)))
    let u21 := (RupTerm.elimR (orig_240 a h) (fun ht => (RupTerm.elimL ht u19)))
    let u22 := (RupTerm.elimR (der_755 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u20) u3) u4) _a0) u7)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_758 a h) u22) u15) u21) _a4) _a5) _a6) u13)
  )
private theorem der_768 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(32, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (der_766 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a0) _a1)))
    let u2 := (RupTerm.elimR (orig_54 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.elimR (orig_58 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u4 := (RupTerm.elimR (orig_61 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u5 := (RupTerm.elimR (orig_63 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u6 := (RupTerm.elimR (orig_64 a h) (fun ht => (RupTerm.elimL ht u1)))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_433 a h) u1))
    let u8 := (RupTerm.ofUnit (RupTerm.elimL (orig_563 a h) u1))
    let u9 := (RupTerm.elimR (orig_568 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u6) _a1)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_569 a h) u8) u9))
    let u11 := (RupTerm.elimR (orig_580 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.elimR (orig_541 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u11)))
    let u13 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (orig_584 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u15 := (RupTerm.elimR (orig_587 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u16 := (RupTerm.elimR (der_767 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u2) u3) u4) u5) _a0) u7) u12) u15)))
    let u17 := (RupTerm.ofUnit (RupTerm.elimL (orig_48 a h) u16))
    let u18 := (RupTerm.ofUnit (RupTerm.elimL (orig_543 a h) u16))
    let u19 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u13) u17)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_548 a h) u18) u19) u14)
  )
private theorem der_769 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(165, false), (24, true), (167, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_544 a h) _a0) u1))
    let u3 := (RupTerm.elimR (RupTerm.elimL (orig_548 a h) _a0) (fun ht => (RupTerm.elimL ht _a2)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_547 a h) u3) _a1))
    (RupTerm.elimL (RupTerm.elimL (orig_48 a h) u2) u4)
  )
private theorem der_770 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(31, false), (35, true), (162, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => RupTerm.rupCons fun _a2 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.elimR (der_768 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u4 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u5 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a2)))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_437 a h) u3))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_557 a h) u3))
    let u8 := (RupTerm.elimR (der_764 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (der_754 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u10 := (RupTerm.elimR (der_769 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u8)))
    let u11 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u10)))
    let u12 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u11)))
    let u13 := (RupTerm.elimR (orig_555 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u12) u9)))
    let u14 := (RupTerm.elimR (orig_550 a h) (fun ht => (RupTerm.elimL ht u13)))
    let u15 := (RupTerm.elimR (der_759 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) u14) _a2)))
    let u16 := (RupTerm.elimR (der_756 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) u14) _a2)))
    let u17 := (RupTerm.elimR (der_612 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u4) u1) u5) u2) u11) u14)))
    let u18 := (RupTerm.elimR (der_748 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u11) u14) _a2)))
    let u19 := (RupTerm.elimR (orig_54 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u20 := (RupTerm.elimR (orig_58 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u21 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u20) u16)))
    let u22 := (RupTerm.elimR (orig_61 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u23 := (RupTerm.elimR (orig_63 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u24 := (RupTerm.elimR (der_762 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u19) u15)))
    let u25 := (RupTerm.elimR (orig_245 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u24)))
    let u26 := (RupTerm.elimR (der_761 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u23) u4) u5) u11) u14)))
    let u27 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u22) u26)))
    let u28 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u27) u17)))
    let u29 := (RupTerm.elimR (RupTerm.elimL (der_592 a h) u25) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u26) u6) _a1) u18)))
    (RupTerm.elimL (RupTerm.elimL (orig_399 a h) u29) u28)
  )
private theorem der_771 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(162, true), (35, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u1 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.elimR (der_768 a h) (fun ht => (RupTerm.elimL ht _a1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_557 a h) u2))
    let u4 := (RupTerm.elimR (der_764 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (der_754 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.elimR (der_769 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u4)))
    let u7 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u6)))
    let u8 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u1) u7)))
    let u9 := (RupTerm.elimR (orig_555 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u8) u5)))
    let u10 := (RupTerm.elimR (orig_550 a h) (fun ht => (RupTerm.elimL ht u9)))
    let u11 := (RupTerm.elimR (der_770 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht _a1) _a0)))
    let u12 := (RupTerm.elimR (orig_434 a h) (fun ht => (RupTerm.elimL ht u2)))
    let u13 := (RupTerm.ofUnit (RupTerm.elimL (orig_437 a h) u2))
    let u14 := (RupTerm.elimR (orig_547 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u10)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_739 a h) u14) u1) u10) u12) u11) u13) _a1) u4)
  )
private theorem der_772 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(35, true)] :=
  RupTerm.rupCons fun _a0 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (der_768 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_557 a h) u1))
    let u3 := (RupTerm.elimR (der_771 a h) (fun ht => (RupTerm.elimL ht _a0)))
    let u4 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_541 a h) u3) u0))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_579 a h) u4))
    let u6 := (RupTerm.ofUnit (RupTerm.elimL (orig_580 a h) u4))
    let u7 := (RupTerm.ofUnit (RupTerm.elimL (orig_581 a h) u4))
    let u8 := (RupTerm.elimR (RupTerm.elimL (orig_562 a h) u2) (fun ht => (RupTerm.elimL ht u5)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_705 a h) u8) u6) u7)
  )
private theorem der_773 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(164, false)] :=
  RupTerm.rupCons fun _a0 => False.elim (
    let u0 := (RupTerm.ofUnit (der_772 a h))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_579 a h) _a0))
    let u2 := (RupTerm.ofUnit (RupTerm.elimL (orig_580 a h) _a0))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_581 a h) _a0))
    let u4 := (RupTerm.elimR (RupTerm.elimL (der_701 a h) u0) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.ofUnit (RupTerm.elimL (orig_557 a h) u4))
    let u6 := (RupTerm.elimR (der_705 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u2) u3)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_562 a h) u5) u6) u1)
  )
private theorem der_774 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(28, true), (29, true)] :=
  RupTerm.rupCons fun _a0 => RupTerm.rupCons fun _a1 => False.elim (
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.elimR (orig_538 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u2 := (RupTerm.elimR (orig_539 a h) (fun ht => (RupTerm.elimL ht u0)))
    let u3 := (RupTerm.ofUnit (der_772 a h))
    let u4 := (RupTerm.elimR (orig_86 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_90 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.elimR (orig_93 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u7 := (RupTerm.elimR (orig_95 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u8 := (RupTerm.elimR (orig_435 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u9 := (RupTerm.elimR (orig_438 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (orig_530 a h) u3))
    let u11 := (RupTerm.ofUnit (der_773 a h))
    let u12 := (RupTerm.elimR (orig_541 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u11)))
    let u13 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u14 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u12)))
    let u15 := (RupTerm.elimR (der_759 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) u12)))
    let u16 := (RupTerm.elimR (der_756 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) u12)))
    let u17 := (RupTerm.elimR (der_612 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u13) u1) u14) u2) _a0) _a1)))
    let u18 := (RupTerm.elimR (der_606 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u13) u1) u14) u2) _a0) _a1)))
    let u19 := (RupTerm.elimR (der_748 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht _a0) _a1) u12)))
    let u20 := (RupTerm.elimR (der_755 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL ht u6) u13) u14) _a0) _a1)))
    let u21 := (RupTerm.elimR (der_671 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u15)))
    let u22 := (RupTerm.elimR (der_741 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u20) u18)))
    let u23 := (RupTerm.elimR (der_640 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u16)))
    let u24 := (RupTerm.elimR (orig_235 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u21) u4)))
    let u25 := (RupTerm.elimR (orig_403 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u22) u7)))
    let u26 := (RupTerm.elimR (orig_245 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u23) u4)))
    let u27 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (der_645 a h) u24) u16) (fun ht => (RupTerm.elimL ht u19)))
    let u28 := (RupTerm.elimR (orig_404 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u25) u17)))
    let u29 := (RupTerm.elimR (orig_246 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u26) u19)))
    let u30 := (RupTerm.elimR (orig_236 a h) (fun ht => (RupTerm.elimL ht u27)))
    let u31 := (RupTerm.elimR (orig_398 a h) (fun ht => (RupTerm.elimL ht u28)))
    let u32 := (RupTerm.elimR (orig_240 a h) (fun ht => (RupTerm.elimL ht u29)))
    let u33 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_49 a h) u30) u21) u22) u31) u8))
    let u34 := (RupTerm.elimR (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (der_758 a h) u20) u23) u32) u31) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u9) u18)))
    let u35 := (RupTerm.ofUnit (RupTerm.elimL (orig_505 a h) u33))
    let u36 := (RupTerm.elimR (RupTerm.elimL (orig_516 a h) u34) (fun ht => (RupTerm.elimL ht u10)))
    let u37 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_513 a h) u34) u35))
    let u38 := (RupTerm.elimR (RupTerm.elimL (orig_509 a h) u33) (fun ht => (RupTerm.elimL ht u36)))
    (RupTerm.elimL (RupTerm.elimL (RupTerm.elimL (orig_532 a h) u3) u37) u38)
  )
private theorem der_775 (a : Nat -> Bool) (h : witnessCnf.eval a = true) : RupTerm.litsSat a [(167, false)] :=
  RupTerm.rupCons fun _a0 => False.elim (
    let u0 := (RupTerm.ofUnit (der_772 a h))
    let u1 := (RupTerm.ofUnit (RupTerm.elimL (orig_585 a h) _a0))
    let u2 := (RupTerm.elimR (RupTerm.elimL (der_701 a h) u0) (fun ht => (RupTerm.elimL ht u1)))
    let u3 := (RupTerm.ofUnit (RupTerm.elimL (orig_557 a h) u2))
    (RupTerm.elimL (RupTerm.elimL (der_764 a h) _a0) u3)
  )

theorem witness_cnf_unsat : witnessCnf.Unsat :=
  fun a => eq_false_of_ne_true fun h =>
    let u0 := (RupTerm.ofUnit (der_726 a h))
    let u1 := (RupTerm.ofUnit (der_772 a h))
    let u2 := (RupTerm.ofUnit (der_773 a h))
    let u3 := (RupTerm.elimR (orig_541 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u0) u2)))
    let u4 := (RupTerm.elimR (orig_535 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u5 := (RupTerm.elimR (orig_536 a h) (fun ht => (RupTerm.elimL ht u3)))
    let u6 := (RupTerm.ofUnit (der_775 a h))
    let u7 := (RupTerm.elimR (der_769 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u4) u6)))
    let u8 := (RupTerm.elimR (orig_543 a h) (fun ht => (RupTerm.elimL ht u7)))
    let u9 := (RupTerm.elimR (orig_554 a h) (fun ht => (RupTerm.elimL (RupTerm.elimL ht u5) u8)))
    let u10 := (RupTerm.ofUnit (RupTerm.elimL (der_774 a h) u8))
    let u11 := (RupTerm.ofUnit (RupTerm.elimL (der_738 a h) u10))
    let u12 := (RupTerm.ofUnit (RupTerm.elimL (orig_550 a h) u10))
    let u13 := (RupTerm.elimR (RupTerm.elimL (der_701 a h) u1) (fun ht => (RupTerm.elimL ht u11)))
    let u14 := (RupTerm.ofUnit (RupTerm.elimL (RupTerm.elimL (orig_555 a h) u12) u9))
    let u15 := (RupTerm.ofUnit (RupTerm.elimL (orig_557 a h) u13))
    (RupTerm.elimL (RupTerm.elimL (der_754 a h) u14) u15)

theorem disproof_theorem.{u} : ¬ canonicalProp.{u} := by
  intro h
  obtain ⟨D, hPaths, hDecomp, hCard⟩ := h (V := ULift.{u} (Fin 6)) ((PathDecompBridge.edgeGraph 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]).comap ULift.down)
  have hBound : D.card ≤ 3 := by
    have hceil : Nat.ceil (((6 : Nat) : Rat) / 2) ≤ 3 := by norm_num
    simpa [Fintype.card_ulift, Fintype.card_fin] using hCard.trans hceil
  exact PathDecompBridge.no_path_decomp_ulift_of_cnf_unsat.{u} 6 3 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] (by decide) (cnf_matches_encoder ▸ witness_cnf_unsat) ⟨D, hPaths, hDecomp, hBound⟩

