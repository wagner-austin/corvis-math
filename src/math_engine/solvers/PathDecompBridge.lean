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
