import problems.brualdi_schroeder_rem410.Statement

namespace BrualdiSchroederRemark4_10

-- 1. Finite arithmetic and list helpers

private def setFin {n : Nat} {α : Type} (f : Fin n → α) (k : Fin n) (v : α) : Fin n → α :=
  fun i => if i = k then v else f i
private theorem setFin_self {n : Nat} {α : Type} (f : Fin n → α) (k : Fin n) (v : α) :
    setFin f k v k = v := by simp [setFin]
private theorem setFin_ne {n : Nat} {α : Type} (f : Fin n → α) {k i : Fin n} (v : α) (h : i ≠ k) :
    setFin f k v i = f i := by simp [setFin, h]

private def circAdd (n : Nat) (i r : Fin n) : Fin n := ⟨(i.val + r.val) % n, Nat.mod_lt _ (Fin.pos i)⟩
private def circSub (n : Nat) (j i : Fin n) : Fin n := ⟨(j.val + (n - i.val)) % n, Nat.mod_lt _ (Fin.pos i)⟩

private theorem circAdd_circSub {n : Nat} (i j : Fin n) :
    (i.val + (circSub n j i).val) % n = j.val := by
  simp only [circSub]; have hi := i.isLt; have hj := j.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : i.val + (j.val + (n - i.val)) = j.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem circAdd_eq_iff {n : Nat} (i r j : Fin n) :
    (i.val + r.val) % n = j.val ↔ r = circSub n j i := by
  constructor
  · intro h; apply Fin.ext; simp only [circSub]; have hi := i.isLt; have hr := r.isLt
    have h2 : ((i.val + r.val) % n + (n - i.val)) % n = (j.val + (n - i.val)) % n := by rw [h]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h2
    have h3 : i.val + r.val + (n - i.val) = r.val + n := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hr] at h2; exact h2
  · intro h; subst h; exact circAdd_circSub i j

private theorem circAdd_inj_right {n : Nat} (i r₁ r₂ : Fin n) :
    circAdd n i r₁ = circAdd n i r₂ → r₁ = r₂ := fun h =>
  ((circAdd_eq_iff i r₁ (circAdd n i r₂)).mp (congrArg Fin.val h)).trans
    ((circAdd_eq_iff i r₂ (circAdd n i r₂)).mp rfl).symm

private theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_of_inj f hinj hnd.2⟩
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hxa : x = a := hinj x a hfx; subst hxa; exact hnd.1 hx

private def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (finList n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem mem_finList : ∀ {n : Nat} (x : Fin n), x ∈ finList n
  | 0, x => Fin.elim0 x
  | n + 1, ⟨v, hv⟩ => by
    simp only [finList, List.mem_cons, List.mem_map]
    by_cases h : v = n
    · exact Or.inl (Fin.ext h)
    · have hlt : v < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hv) h
      exact Or.inr ⟨⟨v, hlt⟩, mem_finList ⟨v, hlt⟩, rfl⟩

private theorem nodup_finList : ∀ (n : Nat), (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [finList, List.nodup_cons, List.mem_map]
    let emb : Fin n → Fin (n + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    refine ⟨fun ⟨x, _, hx⟩ => Nat.ne_of_lt x.isLt (congrArg (@Fin.val (n + 1)) hx),
      nodup_map_of_inj emb (fun a b h => Fin.ext (congrArg (@Fin.val (n + 1)) h)) (nodup_finList n)⟩

private theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd; have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hlen_t := nodup_length_le t (l₂.erase a) hnd.2 fun z hz =>
      (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hz)).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have hlen_er : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]; exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
    simp only [List.length_cons]; omega

private theorem surj_of_inj {n : Nat} {f : Fin n → Fin n} (hinj : ∀ i j, f i = f j → i = j) :
    ∀ y : Fin n, ∃ x : Fin n, f x = y := fun y =>
  Classical.byContradiction fun hny => by
    have hnd := nodup_map_of_inj f hinj (nodup_finList n)
    have hlen : ((finList n).map f).length = (finList n).length := List.length_map ..
    have hle := nodup_length_le _ _ hnd fun z hz =>
      (List.mem_erase_of_ne (fun h => by
        subst h; rcases List.mem_map.mp hz with ⟨x, _, hfx⟩; exact hny ⟨x, hfx⟩)).mpr (mem_finList z)
    have hmem : y ∈ finList n := mem_finList y
    have hlen_er : ((finList n).erase y).length + 1 = (finList n).length := by
      rw [List.length_erase_of_mem hmem]; exact Nat.sub_add_cancel (List.length_pos_of_mem hmem)
    omega

private theorem hasCoeff_unique {n : Nat} {e : Fin n → Nat} {c₁ c₂ : Nat}
    (h1 : HasCoeff n e c₁) (h2 : HasCoeff n e c₂) : c₁ = c₂ := by
  classical
  rcases h1 with ⟨L₁, hlen₁, hnd₁, hiff₁⟩; rcases h2 with ⟨L₂, hlen₂, hnd₂, hiff₂⟩
  have h12 := nodup_length_le L₁ L₂ hnd₁ (fun π hπ => (hiff₂ π).mp ((hiff₁ π).mpr hπ))
  have h21 := nodup_length_le L₂ L₁ hnd₂ (fun π hπ => (hiff₁ π).mp ((hiff₂ π).mpr hπ))
  omega

-- 2. Counting and double-counting

private def countUpTo (n : Nat) : (k : Nat) → k ≤ n → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | k + 1, hk, p => (if p ⟨k, hk⟩ then 1 else 0) + countUpTo n k (Nat.le_of_lt hk) p

private theorem countUpTo_eq_countFin : ∀ (k n : Nat) (hk : k ≤ n) (p : Fin n → Bool),
    countUpTo n k hk p = countFin k (fun i => p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)
  | 0, _, _, _ => rfl
  | k + 1, n, hk, p => by simp only [countUpTo, countFin]; rw [countUpTo_eq_countFin k n (Nat.le_of_lt hk) p]
private theorem countUpTo_full (n : Nat) (p : Fin n → Bool) :
    countUpTo n n (Nat.le_refl n) p = countFin n p := countUpTo_eq_countFin n n (Nat.le_refl n) p
private theorem countUpTo_congr (n : Nat) : ∀ (k : Nat) (hk : k ≤ n) (p q : Fin n → Bool),
    (∀ i : Fin n, i.val < k → p i = q i) → countUpTo n k hk p = countUpTo n k hk q
  | 0, _, _, _, _ => rfl
  | k + 1, hk, p, q, h => by
    simp only [countUpTo, h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    rw [countUpTo_congr n k (Nat.le_of_lt hk) p q (fun i hi => h i (Nat.lt_succ_of_lt hi))]
private theorem countUpTo_zero (n : Nat) : ∀ (k : Nat) (hk : k ≤ n) (p : Fin n → Bool),
    (∀ i : Fin n, i.val < k → p i = false) → countUpTo n k hk p = 0
  | 0, _, _, _ => rfl
  | k + 1, hk, p, h => by
    simp only [countUpTo, h ⟨k, hk⟩ (Nat.lt_succ_self k), Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact countUpTo_zero n k (Nat.le_of_lt hk) p (fun i hi => h i (Nat.lt_succ_of_lt hi))
private theorem countFin_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ i, p i = q i) :
    countFin n p = countFin n q := by
  rw [← countUpTo_full, ← countUpTo_full]; exact countUpTo_congr n n (Nat.le_refl n) p q (fun i _ => h i)
private theorem countFin_ge0 {n : Nat} (r : Fin n) (π : Fin n → Fin n) :
    countFin n (fun i => decide (0 ≤ i.val ∧ (i.val + r.val) % n = (π i).val)) =
    countFin n (fun i => decide ((i.val + r.val) % n = (π i).val)) := countFin_congr fun _ => by simp

private theorem countFin_le_of_imp {n : Nat} {p q : Fin n → Bool}
    (h : ∀ i, p i = true → q i = true) : countFin n p ≤ countFin n q := by
  rw [← countUpTo_full, ← countUpTo_full]
  have hgen : ∀ (m : Nat) (hm : m ≤ n), countUpTo n m hm p ≤ countUpTo n m hm q := by
    intro m; induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm; simp only [countUpTo]; have h1 := ih (Nat.le_of_lt hm)
      by_cases hp : p ⟨m, hm⟩ = true
      · rw [if_pos hp, if_pos (h ⟨m, hm⟩ hp)]; omega
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]; omega
  exact hgen n (Nat.le_refl n)

private theorem length_filter_finList :
    ∀ (n : Nat) (p : Fin n → Bool), ((finList n).filter p).length = countFin n p
  | 0, _ => rfl
  | n + 1, p => by
    simp only [finList, countFin, List.filter_cons, List.filter_map]
    cases p ⟨n, Nat.lt_succ_self n⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.length_map]
      exact length_filter_finList n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    · simp only [↓reduceIte, List.length_cons, List.length_map]
      have ih := length_filter_finList n (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      change ((finList n).filter (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).length + 1 = _; omega

private theorem pairwise_gt_finList : ∀ (n : Nat), (finList n).Pairwise (fun a b : Fin n => b.val < a.val)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    simp only [finList, List.pairwise_cons, List.mem_map]
    refine ⟨fun b ⟨x, _, hx⟩ => by have : b.val = x.val := (congrArg (@Fin.val (n + 1)) hx).symm; omega,
      List.Pairwise.map (fun (i : Fin n) => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)))
        (fun _ _ h => h) (pairwise_gt_finList n)⟩

private def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ + sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
private theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → Nat), sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [sumFin, sumFin_add n]; omega
private theorem sumFin_zero : ∀ (n : Nat) (f : Fin n → Nat), (∀ i, f i = 0) → sumFin n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hf => by simp only [sumFin, hf ⟨n, Nat.lt_succ_self n⟩, Nat.zero_add]; exact sumFin_zero n _ (fun i => hf ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem sumFin_indicator_eq_one :
    ∀ (n : Nat) (r₀ : Fin n), sumFin n (fun r => if r = r₀ then 1 else 0) = 1
  | 0, r₀ => Fin.elim0 r₀
  | n + 1, ⟨v, hv⟩ => by
    simp only [sumFin]
    by_cases h : v = n
    · rw [if_pos (Fin.ext h.symm), sumFin_zero n _ (fun i => by
        rw [if_neg (fun heq => by have : i.val = v := congrArg (@Fin.val (n + 1)) heq; omega)])]
    · rw [if_neg (fun heq => h (congrArg (@Fin.val (n + 1)) heq).symm), Nat.zero_add]
      have hlt : v < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hv) h
      have hcongr : (fun (i : Fin n) => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨v, hv⟩ then 1 else 0) =
          (fun (i : Fin n) => if i = ⟨v, hlt⟩ then 1 else 0) := by
        funext i; by_cases hi : i = ⟨v, hlt⟩
        · have heq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = ⟨v, hv⟩ := Fin.ext (congrArg (@Fin.val n) hi)
          rw [if_pos heq, if_pos hi]
        · rw [if_neg hi]; exact if_neg (fun heq => hi (Fin.ext (congrArg (@Fin.val (n + 1)) heq)))
      rw [hcongr]; exact sumFin_indicator_eq_one n ⟨v, hlt⟩

private theorem sumFin_countUpTo_circSub (n : Nat) (π : Fin n → Fin n) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFin n (fun r => countUpTo n k hk (fun i => decide ((i.val + r.val) % n = (π i).val))) = k
  | 0, _ => sumFin_zero n _ (fun _ => rfl)
  | k + 1, hk => by
    simp only [countUpTo]; rw [sumFin_add, sumFin_countUpTo_circSub n π k (Nat.le_of_lt hk)]
    have h1 : (fun r : Fin n => if decide ((k + r.val) % n = (π ⟨k, hk⟩).val) = true then 1 else 0) =
        (fun r : Fin n => if r = circSub n (π ⟨k, hk⟩) ⟨k, hk⟩ then 1 else 0) := by
      funext r; by_cases hr : r = circSub n (π ⟨k, hk⟩) ⟨k, hk⟩
      · rw [if_pos (decide_eq_true ((circAdd_eq_iff ⟨k, hk⟩ r (π ⟨k, hk⟩)).mpr hr)), if_pos hr]
      · have hne : (k + r.val) % n ≠ (π ⟨k, hk⟩).val := fun heq => hr ((circAdd_eq_iff ⟨k, hk⟩ r (π ⟨k, hk⟩)).mp heq)
        rw [if_neg (by rw [decide_eq_false hne]; decide), if_neg hr]
    rw [h1, sumFin_indicator_eq_one]; omega

private theorem sumFin_eq_n_of_matches {n : Nat} {e : Fin n → Nat} {π : Fin n → Fin n}
    (hm : MatchesMonomial n e π) : sumFin n e = n := by
  have heq : e = fun r => countUpTo n n (Nat.le_refl n) (fun i => decide ((i.val + r.val) % n = (π i).val)) := by
    funext r; rw [countUpTo_full]; exact (hm.2 r).symm
  rw [heq]; exact sumFin_countUpTo_circSub n π n (Nat.le_refl n)

-- 3. Verified 3-support enumerator

private def f0 : Fin 3 := ⟨0, by decide⟩
private def f1 : Fin 3 := ⟨1, by decide⟩
private def f2 : Fin 3 := ⟨2, by decide⟩
private def fin3List : List (Fin 3) := [f0, f1, f2]
private def decFin3 (e : Fin 3 → Nat) (j : Fin 3) : Fin 3 → Nat := fun i => if i = j then e i - 1 else e i
private def eOf {n : Nat} (rs : Fin 3 → Fin n) (es : Fin 3 → Nat) : Fin n → Nat :=
  fun r => if r = rs f0 then es f0 else if r = rs f1 then es f1 else if r = rs f2 then es f2 else 0

private theorem fin3_cases (j : Fin 3) : j = f0 ∨ j = f1 ∨ j = f2 := by
  rcases j with ⟨v, hv⟩; match v, hv with
  | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl) | 2, _ => exact Or.inr (Or.inr rfl)

private theorem eOf_apply {n : Nat} {rs : Fin 3 → Fin n} (hinj : ∀ a b, rs a = rs b → a = b)
    (es : Fin 3 → Nat) (j : Fin 3) : eOf rs es (rs j) = es j := by
  simp only [eOf]; rcases fin3_cases j with rfl | rfl | rfl
  · rw [if_pos rfl]
  · rw [if_neg (fun h => by have := hinj _ _ h; contradiction), if_pos rfl]
  · rw [if_neg (fun h => by have := hinj _ _ h; contradiction),
        if_neg (fun h => by have := hinj _ _ h; contradiction), if_pos rfl]

private def enumTrin (n : Nat) (rs : Fin 3 → Fin n) :
    (k : Nat) → k ≤ n → (Fin 3 → Nat) → (Fin n → Fin n) → (Fin n → Bool) → List (Fin n → Fin n)
  | 0, _, es, cur, _ => if es f0 = 0 ∧ es f1 = 0 ∧ es f2 = 0 then [cur] else []
  | k + 1, hk, es, cur, uv =>
    let p : Fin n := ⟨k, hk⟩
    fin3List.flatMap fun j =>
      let v := circAdd n p (rs j)
      if es j > 0 ∧ uv v = false then
        enumTrin n rs k (Nat.le_of_lt hk) (decFin3 es j) (setFin cur p v) (setFin uv v true)
      else []

private def countTrin (n : Nat) (rs : Fin 3 → Fin n) :
    (k : Nat) → k ≤ n → (Fin 3 → Nat) → (Fin n → Bool) → Nat
  | 0, _, es, _ => if es f0 = 0 ∧ es f1 = 0 ∧ es f2 = 0 then 1 else 0
  | k + 1, hk, es, uv =>
    let p : Fin n := ⟨k, hk⟩
    let step (j : Fin 3) : Nat :=
      let v := circAdd n p (rs j)
      if es j > 0 ∧ uv v = false then countTrin n rs k (Nat.le_of_lt hk) (decFin3 es j) (setFin uv v true) else 0
    step f0 + step f1 + step f2

private theorem length_enumTrin (n : Nat) (rs : Fin 3 → Fin n) :
    ∀ (k : Nat) (hk : k ≤ n) (es : Fin 3 → Nat) (cur : Fin n → Fin n) (uv : Fin n → Bool),
      (enumTrin n rs k hk es cur uv).length = countTrin n rs k hk es uv
  | 0, _, _, _, _ => by simp only [enumTrin, countTrin]; split <;> rfl
  | k + 1, hk, es, cur, uv => by
    have hbr : ∀ j : Fin 3,
        (if es j > 0 ∧ uv (circAdd n ⟨k, hk⟩ (rs j)) = false then
          enumTrin n rs k (Nat.le_of_lt hk) (decFin3 es j)
            (setFin cur ⟨k, hk⟩ (circAdd n ⟨k, hk⟩ (rs j)))
            (setFin uv (circAdd n ⟨k, hk⟩ (rs j)) true) else []).length =
        if es j > 0 ∧ uv (circAdd n ⟨k, hk⟩ (rs j)) = false then
          countTrin n rs k (Nat.le_of_lt hk) (decFin3 es j) (setFin uv (circAdd n ⟨k, hk⟩ (rs j)) true)
        else 0 := fun j => by split; exact length_enumTrin n rs k (Nat.le_of_lt hk) _ _ _; rfl
    simp only [enumTrin, countTrin, fin3List, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, hbr]; omega

private theorem enumTrin_eq_above (n : Nat) (rs : Fin 3 → Fin n) :
    ∀ (k : Nat) (hk : k ≤ n) (es : Fin 3 → Nat) (cur : Fin n → Fin n) (uv : Fin n → Bool)
      {π : Fin n → Fin n}, π ∈ enumTrin n rs k hk es cur uv → ∀ i : Fin n, k ≤ i.val → π i = cur i
  | 0, _, _, cur, _, π, hmem, i, _ => by
    simp only [enumTrin] at hmem; split at hmem
    · simp only [List.mem_singleton] at hmem; rw [hmem]
    · contradiction
  | k + 1, hk, es, cur, uv, π, hmem, i, hi => by
    simp only [enumTrin, List.mem_flatMap] at hmem; rcases hmem with ⟨j, _, hsub⟩
    have hne : i ≠ ⟨k, hk⟩ := fun heq => by have : i.val = k := congrArg Fin.val heq; omega
    split at hsub
    · have := enumTrin_eq_above n rs k (Nat.le_of_lt hk) _ _ _ hsub i (by omega)
      rw [setFin_ne _ _ hne] at this; exact this
    · contradiction

private theorem enumTrin_nodup (n : Nat) (rs : Fin 3 → Fin n) (hinj : ∀ a b, rs a = rs b → a = b) :
    ∀ (k : Nat) (hk : k ≤ n) (es : Fin 3 → Nat) (cur : Fin n → Fin n) (uv : Fin n → Bool),
      (enumTrin n rs k hk es cur uv).Nodup
  | 0, _, _, cur, _ => by
    simp only [enumTrin]; split; exact List.pairwise_singleton _ cur; exact List.nodup_nil
  | k + 1, hk, es, cur, uv => by
    let p : Fin n := ⟨k, hk⟩
    let br (j : Fin 3) : List (Fin n → Fin n) :=
      if es j > 0 ∧ uv (circAdd n p (rs j)) = false then
        enumTrin n rs k (Nat.le_of_lt hk) (decFin3 es j)
          (setFin cur p (circAdd n p (rs j))) (setFin uv (circAdd n p (rs j)) true) else []
    have hnd_br : ∀ j : Fin 3, (br j).Nodup := fun j => by
      simp only [br]; split; exact enumTrin_nodup n rs hinj k (Nat.le_of_lt hk) _ _ _; exact List.nodup_nil
    have hval_br : ∀ (j : Fin 3) {π}, π ∈ br j → π p = circAdd n p (rs j) := fun j π hmem => by
      simp only [br] at hmem; split at hmem
      · have := enumTrin_eq_above n rs k (Nat.le_of_lt hk) _ _ _ hmem p (Nat.le_refl k)
        rw [setFin_self] at this; exact this
      · contradiction
    have hdisj : ∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ π₁ ∈ br j₁, ∀ π₂ ∈ br j₂, π₁ ≠ π₂ := by
      intro j₁ j₂ hne π₁ h1 π₂ h2 heq; subst heq
      exact hne (hinj j₁ j₂ (circAdd_inj_right p (rs j₁) (rs j₂) ((hval_br j₁ h1).symm.trans (hval_br j₂ h2))))
    simp only [enumTrin, fin3List, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨hnd_br f0, ⟨hnd_br f1, hnd_br f2, hdisj f1 f2 (by decide)⟩, fun π₁ h1 π₂ h2 => ?_⟩
    rcases List.mem_append.mp h2 with h2a | h2b
    · exact hdisj f0 f1 (by decide) π₁ h1 π₂ h2a
    · exact hdisj f0 f2 (by decide) π₁ h1 π₂ h2b

private structure TrinInv (n : Nat) (rs : Fin 3 → Fin n) (Es : Fin 3 → Nat)
    (k : Nat) (hk : k ≤ n) (es : Fin 3 → Nat) (cur : Fin n → Fin n) (uv : Fin n → Bool) : Prop where
  inj_above : ∀ i j : Fin n, k ≤ i.val → k ≤ j.val → cur i = cur j → i = j
  uv_spec : ∀ v : Fin n, uv v = true ↔ ∃ i : Fin n, k ≤ i.val ∧ cur i = v
  in_supp_above : ∀ i : Fin n, k ≤ i.val → ∃ j : Fin 3, (i.val + (rs j).val) % n = (cur i).val
  rem : ∀ j : Fin 3, es j + countFin n (fun i => decide (k ≤ i.val ∧ (i.val + (rs j).val) % n = (cur i).val)) = Es j

private theorem countFin_setFin_ge {n : Nat} (k : Nat) (hk : k < n) (cur : Fin n → Fin n) (r r' : Fin n) :
    countFin n (fun i => decide (k ≤ i.val ∧ (i.val + r.val) % n = (setFin cur ⟨k, hk⟩ (circAdd n ⟨k, hk⟩ r') i).val)) =
    (if r = r' then 1 else 0) +
    countFin n (fun i => decide (k + 1 ≤ i.val ∧ (i.val + r.val) % n = (cur i).val)) := by
  rw [← countUpTo_full, ← countUpTo_full]
  have hgen : ∀ (m : Nat) (hm : m ≤ n),
      countUpTo n m hm (fun i => decide (k ≤ i.val ∧ (i.val + r.val) % n = (setFin cur ⟨k, hk⟩ (circAdd n ⟨k, hk⟩ r') i).val)) =
      (if k < m ∧ r = r' then 1 else 0) +
      countUpTo n m hm (fun i => decide (k + 1 ≤ i.val ∧ (i.val + r.val) % n = (cur i).val)) := by
    intro m; induction m with
    | zero => intro _; simp [countUpTo]
    | succ m ih =>
      intro hm; simp only [countUpTo]; rw [ih (Nat.le_of_lt hm)]
      by_cases hmk : m = k
      · subst hmk; have hne_ge : ¬ (m + 1 ≤ m) := by omega
        by_cases hrr' : r = r'
        · subst hrr'; simp [setFin, hne_ge, circAdd]
        · have hne_mod : (m + r.val) % n ≠ (circAdd n ⟨m, hm⟩ r').val :=
            fun h => hrr' (circAdd_inj_right ⟨m, hm⟩ r r' (Fin.ext h))
          simp [setFin, hne_ge, hrr', hne_mod]
      · have hfin_ne : (⟨m, hm⟩ : Fin n) ≠ ⟨k, hk⟩ := fun heq => hmk (congrArg Fin.val heq)
        have hkm_iff : k < m + 1 ↔ k < m := by omega
        have hge_iff : k ≤ m ↔ k + 1 ≤ m := by omega
        simp only [setFin, hfin_ne, ↓reduceIte, hge_iff, hkm_iff]; omega
  simpa [hk] using hgen n (Nat.le_refl n)

private theorem trinInv_step {n : Nat} {rs : Fin 3 → Fin n} (hinj : ∀ a b, rs a = rs b → a = b)
    {Es : Fin 3 → Nat} {k : Nat} {hk : k + 1 ≤ n} {es : Fin 3 → Nat} {cur : Fin n → Fin n}
    {uv : Fin n → Bool} (hinv : TrinInv n rs Es (k + 1) hk es cur uv) (j : Fin 3)
    (hguard : es j > 0 ∧ uv (circAdd n ⟨k, hk⟩ (rs j)) = false) :
    TrinInv n rs Es k (Nat.le_of_lt hk) (decFin3 es j)
      (setFin cur ⟨k, hk⟩ (circAdd n ⟨k, hk⟩ (rs j)))
      (setFin uv (circAdd n ⟨k, hk⟩ (rs j)) true) := by
  have hv_fresh : ∀ i : Fin n, k + 1 ≤ i.val → cur i ≠ circAdd n ⟨k, hk⟩ (rs j) := fun i hi hci => by
    have := (hinv.uv_spec _).mpr ⟨i, hi, hci⟩; rw [hguard.2] at this; contradiction
  have hge_of_ne : ∀ i : Fin n, k ≤ i.val → i ≠ ⟨k, hk⟩ → k + 1 ≤ i.val := fun i hi hne => by
    have : i.val ≠ k := fun h => hne (Fin.ext h); omega
  refine
    { inj_above := fun i₁ i₂ h1 h2 heq => by
        by_cases hi1 : i₁ = ⟨k, hk⟩ <;> by_cases hi2 : i₂ = ⟨k, hk⟩
        · exact hi1.trans hi2.symm
        · subst hi1; rw [setFin_self, setFin_ne _ _ hi2] at heq; exact False.elim (hv_fresh i₂ (hge_of_ne i₂ h2 hi2) heq.symm)
        · subst hi2; rw [setFin_ne _ _ hi1, setFin_self] at heq; exact False.elim (hv_fresh i₁ (hge_of_ne i₁ h1 hi1) heq)
        · rw [setFin_ne _ _ hi1, setFin_ne _ _ hi2] at heq
          exact hinv.inj_above i₁ i₂ (hge_of_ne i₁ h1 hi1) (hge_of_ne i₂ h2 hi2) heq
      uv_spec := fun w => by
        by_cases hwv : w = circAdd n ⟨k, hk⟩ (rs j)
        · subst hwv; rw [setFin_self]; exact ⟨fun _ => ⟨⟨k, hk⟩, Nat.le_refl k, setFin_self ..⟩, fun _ => rfl⟩
        · rw [setFin_ne _ _ hwv, hinv.uv_spec w]; constructor
          · rintro ⟨i, hi, hci⟩
            have hip : i ≠ ⟨k, hk⟩ := fun h => by have : i.val = k := congrArg Fin.val h; omega
            exact ⟨i, by omega, by rw [setFin_ne _ _ hip]; exact hci⟩
          · rintro ⟨i, hi, hci⟩; by_cases hip : i = ⟨k, hk⟩
            · subst hip; rw [setFin_self] at hci; exact False.elim (hwv hci.symm)
            · rw [setFin_ne _ _ hip] at hci; exact ⟨i, hge_of_ne i hi hip, hci⟩
      in_supp_above := fun i hi => by
        by_cases hip : i = ⟨k, hk⟩
        · subst hip; rw [setFin_self]; exact ⟨j, rfl⟩
        · rw [setFin_ne _ _ hip]; exact hinv.in_supp_above i (hge_of_ne i hi hip)
      rem := fun l => by
        rw [countFin_setFin_ge k hk cur (rs l) (rs j)]; have hrem := hinv.rem l
        by_cases hlj : l = j
        · subst hlj; simp only [decFin3, ↓reduceIte]; have := hguard.1; omega
        · have hrne : rs l ≠ rs j := fun h => hlj (hinj l j h)
          simp only [decFin3, hlj, hrne, ↓reduceIte]; omega }

private theorem enumTrin_sound (n : Nat) (rs : Fin 3 → Fin n) (hinj : ∀ a b, rs a = rs b → a = b) (Es : Fin 3 → Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (es : Fin 3 → Nat) (cur : Fin n → Fin n) (uv : Fin n → Bool),
      TrinInv n rs Es k hk es cur uv → ∀ π ∈ enumTrin n rs k hk es cur uv, MatchesMonomial n (eOf rs Es) π
  | 0, _, es, cur, _, hinv, π, hmem => by
    simp only [enumTrin] at hmem; split at hmem
    · rename_i hzero; simp only [List.mem_singleton] at hmem; subst hmem
      have hinj_pi : ∀ i j : Fin n, π i = π j → i = j := fun i j => hinv.inj_above i j (Nat.zero_le _) (Nat.zero_le _)
      refine ⟨⟨hinj_pi, surj_of_inj hinj_pi⟩, fun r => ?_⟩
      have hrem_j : ∀ j : Fin 3, countFin n (fun i => decide ((i.val + (rs j).val) % n = (π i).val)) = Es j := fun j => by
        have h0 : es j = 0 := by rcases fin3_cases j with rfl | rfl | rfl <;> simp [hzero]
        have := hinv.rem j; rw [h0, Nat.zero_add, countFin_ge0] at this; exact this
      by_cases h0 : r = rs f0; · subst h0; rw [eOf_apply hinj]; exact hrem_j f0
      · by_cases h1 : r = rs f1; · subst h1; rw [eOf_apply hinj]; exact hrem_j f1
        · by_cases h2 : r = rs f2; · subst h2; rw [eOf_apply hinj]; exact hrem_j f2
          · simp only [eOf, h0, h1, h2, ↓reduceIte]; rw [← countUpTo_full]
            refine countUpTo_zero n n (Nat.le_refl n) _ fun i _ => ?_
            rw [decide_eq_false_iff_not]; intro hmod
            rcases hinv.in_supp_above i (Nat.zero_le _) with ⟨j, hj⟩
            have hrj : r = rs j := ((circAdd_eq_iff i r (π i)).mp hmod).trans ((circAdd_eq_iff i (rs j) (π i)).mp hj).symm
            rcases fin3_cases j with rfl | rfl | rfl <;> contradiction
    · contradiction
  | k + 1, hk, es, cur, uv, hinv, π, hmem => by
    simp only [enumTrin, List.mem_flatMap] at hmem; rcases hmem with ⟨j, _, hsub⟩
    split at hsub
    · rename_i hg; exact enumTrin_sound n rs hinj Es k (Nat.le_of_lt hk) _ _ _ (trinInv_step hinj hinv j hg) π hsub
    · contradiction

private theorem enumTrin_complete (n : Nat) (rs : Fin 3 → Fin n) (hinj : ∀ a b, rs a = rs b → a = b) (Es : Fin 3 → Nat) :
    ∀ (k : Nat) (hk : k ≤ n) (es : Fin 3 → Nat) (cur : Fin n → Fin n) (uv : Fin n → Bool),
      TrinInv n rs Es k hk es cur uv → ∀ π : Fin n → Fin n, MatchesMonomial n (eOf rs Es) π →
        (∀ i : Fin n, k ≤ i.val → π i = cur i) → π ∈ enumTrin n rs k hk es cur uv
  | 0, _, es, cur, _, hinv, π, hm, hagree => by
    have hpi : π = cur := funext fun i => hagree i (Nat.zero_le _); subst hpi
    have h0 : ∀ j : Fin 3, es j = 0 := fun j => by
      have ha := hinv.rem j; have hb := hm.2 (rs j); rw [eOf_apply hinj] at hb
      rw [countFin_ge0, hb] at ha; omega
    simp [enumTrin, h0 f0, h0 f1, h0 f2]
  | k + 1, hk, es, cur, uv, hinv, π, hm, hagree => by
    let r := circSub n (π ⟨k, hk⟩) ⟨k, hk⟩
    have hmod_p : (k + r.val) % n = (π ⟨k, hk⟩).val := circAdd_circSub ⟨k, hk⟩ (π ⟨k, hk⟩)
    have hpi_p : π ⟨k, hk⟩ = circAdd n ⟨k, hk⟩ r := Fin.ext hmod_p.symm
    have hpos_r : 0 < eOf rs Es r := by
      rw [← hm.2 r]
      have hmono : ∀ (a b : Nat) (hab : a ≤ b) (hb : b ≤ n) (f : Fin n → Bool),
          countUpTo n a (Nat.le_trans hab hb) f ≤ countUpTo n b hb f := by
        intro a b hab; induction hab with
        | refl => intro _ _; exact Nat.le_refl _
        | step _ ih => intro hb f; have := ih (Nat.le_of_lt hb) f; simp only [countUpTo]; omega
      have hle := hmono (k + 1) n hk (Nat.le_refl n) (fun i => decide ((i.val + r.val) % n = (π i).val))
      rw [countUpTo_full] at hle
      have hstep : countUpTo n (k + 1) hk (fun i => decide ((i.val + r.val) % n = (π i).val)) ≥ 1 := by
        simp only [countUpTo]; rw [if_pos (decide_eq_true hmod_p)]; omega
      omega
    have hex_j : ∃ j : Fin 3, r = rs j := by
      by_cases h0 : r = rs f0; · exact ⟨f0, h0⟩
      · by_cases h1 : r = rs f1; · exact ⟨f1, h1⟩
        · by_cases h2 : r = rs f2; · exact ⟨f2, h2⟩
          · simp [eOf, h0, h1, h2] at hpos_r
    rcases hex_j with ⟨j, hrj⟩
    have huv_f : uv (circAdd n ⟨k, hk⟩ (rs j)) = false := by
      rw [← hrj, ← hpi_p, Bool.eq_false_iff]; intro ht
      rcases (hinv.uv_spec (π ⟨k, hk⟩)).mp ht with ⟨i, hi, hci⟩
      have heq : i.val = k := congrArg Fin.val (hm.1.1 i ⟨k, hk⟩ ((hagree i hi).trans hci)); omega
    have hej_pos : es j > 0 := by
      have hrem := hinv.rem j; have htot := hm.2 (rs j); rw [eOf_apply hinj] at htot
      have h1 := countFin_setFin_ge k hk cur (rs j) (rs j); rw [if_pos rfl] at h1
      have h2 : countFin n (fun i => decide (k ≤ i.val ∧ (i.val + (rs j).val) % n = (setFin cur ⟨k, hk⟩ (circAdd n ⟨k, hk⟩ (rs j)) i).val)) ≤
          countFin n (fun i => decide ((i.val + (rs j).val) % n = (π i).val)) := by
        refine countFin_le_of_imp fun i hi => ?_; rw [decide_eq_true_iff] at hi ⊢
        by_cases hip : i = ⟨k, hk⟩
        · subst hip; rw [← hrj]; exact hmod_p
        · rw [setFin_ne _ _ hip] at hi
          have hi' : k + 1 ≤ i.val := by have : i.val ≠ k := fun h => hip (Fin.ext h); omega
          rw [hagree i hi']; exact hi.2
      omega
    have hmem_j : j ∈ fin3List := by rcases fin3_cases j with rfl | rfl | rfl <;> simp [fin3List]
    simp only [enumTrin, List.mem_flatMap]; refine ⟨j, hmem_j, ?_⟩
    rw [if_pos ⟨hej_pos, huv_f⟩]
    refine enumTrin_complete n rs hinj Es k (Nat.le_of_lt hk) _ _ _ (trinInv_step hinj hinv j ⟨hej_pos, huv_f⟩) π hm fun i hi => ?_
    by_cases hip : i = ⟨k, hk⟩
    · subst hip; rw [setFin_self, ← hrj, hpi_p]
    · rw [setFin_ne _ _ hip]; have hi' : k + 1 ≤ i.val := by have : i.val ≠ k := fun h => hip (Fin.ext h); omega
      exact hagree i hi'

private def runTrin (n : Nat) (rs : Fin 3 → Fin n) (es : Fin 3 → Nat) : Nat :=
  countTrin n rs n (Nat.le_refl n) es (fun _ => false)

private theorem hasCoeff_runTrin (n : Nat) (rs : Fin 3 → Fin n) (hinj : ∀ a b, rs a = rs b → a = b)
    (es : Fin 3 → Nat) : HasCoeff n (eOf rs es) (runTrin n rs es) := by
  have hz : ∀ r : Fin n, countFin n (fun i => decide (n ≤ i.val ∧ (i.val + r.val) % n = i.val)) = 0 := fun r => by
    rw [← countUpTo_full]
    exact countUpTo_zero n n (Nat.le_refl n) _ fun i _ => decide_eq_false (fun h => Nat.not_le_of_lt i.isLt h.1)
  have hinv0 : TrinInv n rs es n (Nat.le_refl n) es (fun i => i) (fun _ => false) :=
    { inj_above := fun i _ hi _ _ => False.elim (Nat.not_le_of_lt i.isLt hi)
      uv_spec := fun _ => by simp only [Bool.false_eq_true, false_iff]; rintro ⟨i, hi, _⟩; exact Nat.not_le_of_lt i.isLt hi
      in_supp_above := fun i hi => False.elim (Nat.not_le_of_lt i.isLt hi)
      rem := fun j => by rw [hz (rs j)]; omega }
  exact ⟨enumTrin n rs n (Nat.le_refl n) es (fun i => i) (fun _ => false),
    length_enumTrin n rs n (Nat.le_refl n) es (fun i => i) (fun _ => false),
    enumTrin_nodup n rs hinj n (Nat.le_refl n) es (fun i => i) (fun _ => false),
    fun π => ⟨fun hm => enumTrin_complete n rs hinj es n (Nat.le_refl n) es (fun i => i) (fun _ => false) hinv0
      π hm (fun i hi => False.elim (Nat.not_le_of_lt i.isLt hi)),
      enumTrin_sound n rs hinj es n (Nat.le_refl n) es (fun i => i) (fun _ => false) hinv0 π⟩⟩

-- 4. Refutation of Remark 4.10 at n = 8

private def mk3 {α : Type} (a b c : α) : Fin 3 → α | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c

private theorem mk3_inj {α : Type} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ x y : Fin 3, mk3 a b c x = mk3 a b c y → x = y := fun x y h => by
  rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
    first | rfl | exact False.elim (hab h) | exact False.elim (hac h) | exact False.elim (hbc h) |
      exact False.elim (hab h.symm) | exact False.elim (hac h.symm) | exact False.elim (hbc h.symm)

private def e242 : Fin 8 → Nat := eOf (mk3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) (mk3 2 4 2)
private theorem isTrinomial_e242 : IsTrinomial 8 e242 := rfl

private theorem hasCoeff_e242_20 : HasCoeff 8 e242 20 := by
  have h := hasCoeff_runTrin 8 (mk3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
    (mk3_inj (by decide) (by decide) (by decide)) (mk3 2 4 2)
  have hv : runTrin 8 (mk3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) (mk3 2 4 2) = 20 := rfl
  rw [hv] at h; exact h

/-- Direct kernel check of all 56 sorted triples `0 ≤ r₀ < r₁ < r₂ < 8` and balanced exponents `(3,3,2), (3,2,3), (2,3,3)`. -/
private def checkAllBalanced8 : Bool :=
  (List.range 8).all fun r0 => (List.range 8).all fun r1 => (List.range 8).all fun r2 =>
    if h : r0 < r1 ∧ r1 < r2 ∧ r2 < 8 then
      let rs := mk3 (⟨r0, by omega⟩ : Fin 8) ⟨r1, by omega⟩ ⟨r2, by omega⟩
      decide (runTrin 8 rs (mk3 3 3 2) ≤ 16) && decide (runTrin 8 rs (mk3 3 2 3) ≤ 16) && decide (runTrin 8 rs (mk3 2 3 3) ≤ 16)
    else true

private theorem all_balanced_check_true : checkAllBalanced8 = true := rfl

private theorem runTrin8_balanced_le_16 (r₀ r₁ r₂ : Fin 8) (h01 : r₀.val < r₁.val) (h12 : r₁.val < r₂.val)
    (e₀ e₁ e₂ : Nat) (hbal : (e₀ = 3 ∧ e₁ = 3 ∧ e₂ = 2) ∨ (e₀ = 3 ∧ e₁ = 2 ∧ e₂ = 3) ∨ (e₀ = 2 ∧ e₁ = 3 ∧ e₂ = 3)) :
    runTrin 8 (mk3 r₀ r₁ r₂) (mk3 e₀ e₁ e₂) ≤ 16 := by
  have hcheck := all_balanced_check_true
  simp only [checkAllBalanced8, List.all_eq_true, List.mem_range] at hcheck
  have hspec := hcheck r₀.val r₀.isLt r₁.val r₁.isLt r₂.val r₂.isLt
  have hcond : r₀.val < r₁.val ∧ r₁.val < r₂.val ∧ r₂.val < 8 := ⟨h01, h12, r₂.isLt⟩
  rw [dif_pos hcond] at hspec; simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  rcases hbal with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hspec.1.1
  · exact hspec.1.2
  · exact hspec.2

private theorem extract_support3_8 (e : Fin 8 → Nat) (htri : IsTrinomial 8 e) :
    ∃ r₀ r₁ r₂ : Fin 8, r₀.val < r₁.val ∧ r₁.val < r₂.val ∧
      e = eOf (mk3 r₀ r₁ r₂) (mk3 (e r₀) (e r₁) (e r₂)) ∧ 0 < e r₀ ∧ 0 < e r₁ ∧ 0 < e r₂ := by
  let S : List (Fin 8) := (finList 8).filter (fun r => decide (0 < e r))
  have hlen : S.length = 3 := by rw [length_filter_finList, htri]
  have hsort : S.Pairwise (fun a b : Fin 8 => b.val < a.val) := List.Pairwise.filter _ (pairwise_gt_finList 8)
  match hS : S with
  | [r₂, r₁, r₀] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hsort
    have hmem_iff : ∀ r : Fin 8, r ∈ S ↔ 0 < e r := fun r => by
      simp only [S, List.mem_filter, mem_finList, true_and, decide_eq_true_eq]
    refine ⟨r₀, r₁, r₂, hsort.2.1, hsort.1.1, ?_, (hmem_iff r₀).mp (by rw [hS]; simp),
      (hmem_iff r₁).mp (by rw [hS]; simp), (hmem_iff r₂).mp (by rw [hS]; simp)⟩
    funext r
    by_cases h0 : r = r₀; · subst h0; simp [eOf, f0, mk3]
    · by_cases h1 : r = r₁; · subst h1; simp [eOf, f0, f1, mk3, h0]
      · by_cases h2 : r = r₂; · subst h2; simp [eOf, f0, f1, f2, mk3, h0, h1]
        · simp only [eOf, f0, f1, f2, mk3, h0, h1, h2, ↓reduceIte]
          have hnot : ¬ (0 < e r) := fun hpos => by
            have hmr := (hmem_iff r).mpr hpos; rw [hS] at hmr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmr
            rcases hmr with rfl | rfl | rfl <;> contradiction
          omega
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

private theorem sumFin8_eOf (r₀ r₁ r₂ : Fin 8) (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (e₀ e₁ e₂ : Nat) : sumFin 8 (eOf (mk3 r₀ r₁ r₂) (mk3 e₀ e₁ e₂)) = e₀ + e₁ + e₂ := by
  have he : eOf (mk3 r₀ r₁ r₂) (mk3 e₀ e₁ e₂) =
      fun r => (if r = r₀ then e₀ else 0) + (if r = r₁ then e₁ else 0) + (if r = r₂ then e₂ else 0) := by
    funext r; simp only [eOf, f0, f1, f2, mk3]
    by_cases h0 : r = r₀; · subst h0; simp [h01, h02]
    · by_cases h1 : r = r₁; · subst h1; simp [h0, h12]
      · by_cases h2 : r = r₂; · subst h2; simp [h0, h1]
        · simp [h0, h1, h2]
  have hsingle : ∀ (a : Fin 8) (v : Nat), sumFin 8 (fun r => if r = a then v else 0) = v := fun a v => by
    match a with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ | ⟨7,_⟩ => simp [sumFin]
  rw [he, sumFin_add, sumFin_add, hsingle r₀ e₀, hsingle r₁ e₁, hsingle r₂ e₂]

private theorem balanced_trinomial_8_le_16 (e_bal : Fin 8 → Nat) (c_bal : Nat)
    (htri : IsTrinomial 8 e_bal) (hbal : IsBalancedExponents 8 e_bal)
    (hcoeff : HasCoeff 8 e_bal c_bal) (hpos : 0 < c_bal) : c_bal ≤ 16 := by
  rcases hcoeff with ⟨L, hlen, hnd, hiff⟩
  have hne : L ≠ [] := fun h => by rw [h] at hlen; simp at hlen; omega
  rcases List.exists_mem_of_ne_nil L hne with ⟨π₀, hπ₀⟩
  have hsum : sumFin 8 e_bal = 8 := sumFin_eq_n_of_matches ((hiff π₀).mpr hπ₀)
  rcases extract_support3_8 e_bal htri with ⟨r₀, r₁, r₂, h01lt, h12lt, he_eq, hp0, hp1, hp2⟩
  have h01 : r₀ ≠ r₁ := fun h => by subst h; omega
  have h02 : r₀ ≠ r₂ := fun h => by subst h; omega
  have h12 : r₁ ≠ r₂ := fun h => by subst h; omega
  have hsum3 : e_bal r₀ + e_bal r₁ + e_bal r₂ = 8 := by rw [he_eq, sumFin8_eOf r₀ r₁ r₂ h01 h02 h12] at hsum; exact hsum
  have hc_eOf : HasCoeff 8 (eOf (mk3 r₀ r₁ r₂) (mk3 (e_bal r₀) (e_bal r₁) (e_bal r₂))) c_bal := by rw [← he_eq]; exact ⟨L, hlen, hnd, hiff⟩
  rw [hasCoeff_unique hc_eOf (hasCoeff_runTrin 8 _ (mk3_inj h01 h02 h12) _)]
  have := hbal r₀ r₁ hp0 hp1; have := hbal r₁ r₀ hp1 hp0; have := hbal r₀ r₂ hp0 hp2
  have := hbal r₂ r₀ hp2 hp0; have := hbal r₁ r₂ hp1 hp2; have := hbal r₂ r₁ hp2 hp1
  exact runTrin8_balanced_le_16 r₀ r₁ r₂ h01lt h12lt _ _ _ (by omega)

/-- Complete refutation of Brualdi & Schroeder (ADAM 2018, #P2.01, Remark 4.10, p. 15). -/
theorem target_proof : TargetProp := by
  intro hconj; rcases hconj 8 (by decide) with ⟨e_bal, c_bal, htri, hbal, hcoeff, hpos, hmax⟩
  have hle16 := balanced_trinomial_8_le_16 e_bal c_bal htri hbal hcoeff hpos
  have hge20 := hmax e242 20 isTrinomial_e242 hasCoeff_e242_20 (by decide); omega

end BrualdiSchroederRemark4_10
