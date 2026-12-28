import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace CheckedLemmas

-- Source: campaigns/wow3_gt8/Proof.lean
-- Dual-kernel receipt: proof_blob_sha256=5eabe6fcaa354972af4ffa28c20a769b5de765b108cdb0b4302114d6c02d31e6
-- export_ndjson_sha256=e4b61af6219531fdafdaf0773ff4e3dabdd636f65f32c4d013e8f5868236ae67
-- Axioms: Classical.choice, Quot.sound, propext

theorem rounded_implies_halfSlack_bound (B E : ℝ) (q : Int)
    (hround : |(q : ℝ) - E| ≤ (1 / 2 : ℝ)) (hB : B ≤ (q : ℝ)) :
    B ≤ E + (1 / 2 : ℝ) := by
  have h1 : (q : ℝ) - E ≤ (1 / 2 : ℝ) := (abs_le.mp hround).2
  linarith

theorem unrounded_implies_halfSlack_bound (B E : ℝ) (hB : B ≤ E) :
    B ≤ E + (1 / 2 : ℝ) := by
  linarith

-- Source: campaigns/hn_129420890/Proof.lean
-- Dual-kernel receipt: proof_blob_sha256=ebeb59e316f5ac41b8990d3a73af349931a51615311ba982040db42cfbd3e69c
-- export_ndjson_sha256=732af4099568aafaddc68c781a03b100056eb0b6bbc16d30e8b122a6da1db673
-- Axioms: Classical.choice, Quot.sound, propext

def enumPair (k : Nat) : Nat × Nat :=
  let m := Nat.sqrt k
  let r := k - m * m
  if r ≤ m then (r, m) else (m, r - m - 1)

def pairIdx (p : Nat × Nat) : Nat :=
  let m := max p.1 p.2
  if p.2 = m then m * m + p.1 else m * m + m + 1 + p.2

theorem sq_succ_expand (m : Nat) : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem sqrt_eq_of_bounds {k m : Nat} (h1 : m * m ≤ k) (h2 : k < (m + 1) * (m + 1)) :
    Nat.sqrt k = m := by
  have hs1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hs2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  by_cases hlt : Nat.sqrt k < m
  · have hle : Nat.sqrt k + 1 ≤ m := hlt
    have hsq : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) ≤ m * m := Nat.mul_le_mul hle hle
    omega
  · by_cases hgt : m < Nat.sqrt k
    · have hle : m + 1 ≤ Nat.sqrt k := hgt
      have hsq : (m + 1) * (m + 1) ≤ Nat.sqrt k * Nat.sqrt k := Nat.mul_le_mul hle hle
      omega
    · omega

theorem sqrt_mono {a b : Nat} (h : a ≤ b) : Nat.sqrt a ≤ Nat.sqrt b := by
  have hs1 : Nat.sqrt a * Nat.sqrt a ≤ a := Nat.sqrt_le a
  have hs2 : b < (Nat.sqrt b + 1) * (Nat.sqrt b + 1) := Nat.lt_succ_sqrt b
  by_cases hgt : Nat.sqrt b < Nat.sqrt a
  · have hle : Nat.sqrt b + 1 ≤ Nat.sqrt a := hgt
    have hsq : (Nat.sqrt b + 1) * (Nat.sqrt b + 1) ≤ Nat.sqrt a * Nat.sqrt a :=
      Nat.mul_le_mul hle hle
    omega
  · omega

theorem enumPair_pairIdx (p : Nat × Nat) : enumPair (pairIdx p) = p := by
  cases p with
  | mk a b =>
    dsimp only [pairIdx, enumPair]
    have ha : a ≤ max a b := Nat.le_max_left a b
    have hb : b ≤ max a b := Nat.le_max_right a b
    have hmul : (max a b + 1) * (max a b + 1) = max a b * max a b + 2 * max a b + 1 :=
      sq_succ_expand (max a b)
    by_cases hbm : b = max a b
    · rw [if_pos hbm]
      have hsq : Nat.sqrt (max a b * max a b + a) = max a b :=
        sqrt_eq_of_bounds (by omega) (by omega)
      rw [hsq]
      have hsub : max a b * max a b + a - max a b * max a b = a := by omega
      rw [hsub, if_pos ha]
      exact Prod.ext rfl hbm.symm
    · rw [if_neg hbm]
      have ham : a = max a b := by omega
      have hblt : b < max a b := by omega
      have hsq : Nat.sqrt (max a b * max a b + max a b + 1 + b) = max a b :=
        sqrt_eq_of_bounds (by omega) (by omega)
      rw [hsq]
      have hsub : max a b * max a b + max a b + 1 + b - max a b * max a b = max a b + 1 + b := by
        omega
      rw [hsub, if_neg (by omega)]
      exact Prod.ext ham.symm (by omega)

theorem max_enumPair (k : Nat) : max (enumPair k).1 (enumPair k).2 = Nat.sqrt k := by
  dsimp only [enumPair]
  have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  have hmul : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 :=
    sq_succ_expand (Nat.sqrt k)
  by_cases hle : k - Nat.sqrt k * Nat.sqrt k ≤ Nat.sqrt k
  · rw [if_pos hle]; omega
  · rw [if_neg hle]; omega

theorem pairIdx_enumPair (k : Nat) : pairIdx (enumPair k) = k := by
  dsimp only [enumPair, pairIdx]
  have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have h2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
  have hmul : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 :=
    sq_succ_expand (Nat.sqrt k)
  by_cases hle : k - Nat.sqrt k * Nat.sqrt k ≤ Nat.sqrt k
  · rw [if_pos hle]
    have hmax : max (k - Nat.sqrt k * Nat.sqrt k) (Nat.sqrt k) = Nat.sqrt k := by omega
    rw [hmax, if_pos rfl]
    omega
  · rw [if_neg hle]
    have hmax : max (Nat.sqrt k) (k - Nat.sqrt k * Nat.sqrt k - Nat.sqrt k - 1) = Nat.sqrt k := by
      omega
    have hne : k - Nat.sqrt k * Nat.sqrt k - Nat.sqrt k - 1 ≠ Nat.sqrt k := by omega
    rw [hmax, if_neg hne]
    omega

theorem max_le_of_pairIdx_le {a b a0 b0 : Nat}
    (h : pairIdx (a, b) ≤ pairIdx (a0, b0)) :
    max a b ≤ max a0 b0 := by
  have h1 : max a b = Nat.sqrt (pairIdx (a, b)) := by
    have ht := max_enumPair (pairIdx (a, b))
    rw [enumPair_pairIdx] at ht; exact ht
  have h2 : max a0 b0 = Nat.sqrt (pairIdx (a0, b0)) := by
    have ht := max_enumPair (pairIdx (a0, b0))
    rw [enumPair_pairIdx] at ht; exact ht
  rw [h1, h2]
  exact sqrt_mono h

-- Source: campaigns/brualdi_schroeder_rem410/Proof.lean
-- Dual-kernel receipt: proof_blob_sha256=67582da5cbc344276bcec1d73da19cb46c2f018a275c1ef5f29ebda06a403f4f
-- export_ndjson_sha256=39a2cc260134a765a310243d0a99d802a4f2aa003b50167e43d1acfb1067975e
-- Axioms: Classical.choice, Quot.sound, propext

def setFin {n : Nat} {α : Type} (f : Fin n → α) (k : Fin n) (v : α) : Fin n → α :=
  fun i => if i = k then v else f i

theorem setFin_self {n : Nat} {α : Type} (f : Fin n → α) (k : Fin n) (v : α) :
    setFin f k v k = v := by simp [setFin]

theorem setFin_ne {n : Nat} {α : Type} (f : Fin n → α) {k i : Fin n} (v : α) (h : i ≠ k) :
    setFin f k v i = f i := by simp [setFin, h]

def circAdd (n : Nat) (i r : Fin n) : Fin n :=
  ⟨(i.val + r.val) % n, Nat.mod_lt _ (Fin.pos i)⟩

def circSub (n : Nat) (j i : Fin n) : Fin n :=
  ⟨(j.val + (n - i.val)) % n, Nat.mod_lt _ (Fin.pos i)⟩

theorem circAdd_circSub {n : Nat} (i j : Fin n) :
    (i.val + (circSub n j i).val) % n = j.val := by
  simp only [circSub]; have hi := i.isLt; have hj := j.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : i.val + (j.val + (n - i.val)) = j.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem circAdd_eq_iff {n : Nat} (i r j : Fin n) :
    (i.val + r.val) % n = j.val ↔ r = circSub n j i := by
  constructor
  · intro h; apply Fin.ext; simp only [circSub]; have hi := i.isLt; have hr := r.isLt
    have h2 : ((i.val + r.val) % n + (n - i.val)) % n = (j.val + (n - i.val)) % n := by rw [h]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h2
    have h3 : i.val + r.val + (n - i.val) = r.val + n := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hr] at h2; exact h2
  · intro h; subst h; exact circAdd_circSub i j

theorem circAdd_inj_right {n : Nat} (i r₁ r₂ : Fin n) :
    circAdd n i r₁ = circAdd n i r₂ → r₁ = r₂ := fun h =>
  ((circAdd_eq_iff i r₁ (circAdd n i r₂)).mp (congrArg Fin.val h)).trans
    ((circAdd_eq_iff i r₂ (circAdd n i r₂)).mp rfl).symm

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_of_inj f hinj hnd.2⟩
    rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
    have hxa : x = a := hinj x a hfx; subst hxa; exact hnd.1 hx

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨n, Nat.lt_succ_self n⟩ :: (finList n).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem mem_finList : ∀ {n : Nat} (x : Fin n), x ∈ finList n
  | 0, x => Fin.elim0 x
  | n + 1, ⟨v, hv⟩ => by
    simp only [finList, List.mem_cons, List.mem_map]
    by_cases h : v = n
    · exact Or.inl (Fin.ext h)
    · have hlt : v < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hv) h
      exact Or.inr ⟨⟨v, hlt⟩, mem_finList ⟨v, hlt⟩, rfl⟩

theorem nodup_finList : ∀ (n : Nat), (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    simp only [finList, List.nodup_cons, List.mem_map]
    let emb : Fin n → Fin (n + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    refine ⟨fun ⟨x, _, hx⟩ => Nat.ne_of_lt x.isLt (congrArg (@Fin.val (n + 1)) hx),
      nodup_map_of_inj emb (fun a b h => Fin.ext (congrArg (@Fin.val (n + 1)) h)) (nodup_finList n)⟩

theorem nodup_length_le {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ z ∈ l₁, z ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd; have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hlen_t := nodup_length_le t (l₂.erase a) hnd.2 fun z hz =>
      (List.mem_erase_of_ne (fun h => by subst h; exact hnd.1 hz)).mpr (hsub z (List.mem_cons_of_mem _ hz))
    have hlen_er : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]; exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
    simp only [List.length_cons]; omega

theorem surj_of_inj {n : Nat} {f : Fin n → Fin n} (hinj : ∀ i j, f i = f j → i = j) :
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

-- Source: campaigns/wow3_gt11/Proof.lean
-- Dual-kernel receipt: proof_blob_sha256=24979b1d500b7c7d8cb3d8e87aeae999b693289486381dea3637a075aa3b11fb
-- export_ndjson_sha256=dd13e5527e52345100c13c85f0d1fd8945bdcf0fe40d91191787da9dccc47209
-- Axioms: Classical.choice, Quot.sound, propext

theorem countP_add_not {α : Type} (L : List α) (p : α → Bool) :
    L.countP p + L.countP (fun x => !p x) = L.length := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem countP_le_length {α : Type} (L : List α) (p : α → Bool) :
    L.countP p ≤ L.length := by
  have := countP_add_not L p
  omega

theorem countP_mono {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    L.countP p ≤ L.countP q := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.countP_cons]
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have ha := h a List.mem_cons_self
    cases hp : p a
    · cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have hq : q a = true := ha hp
      rw [hq]
      simp only [↓reduceIte]
      omega

theorem countP_lt_of_witness {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true)
    (w : α) (hw : w ∈ L) (hpw : p w = false) (hqw : q w = true) :
    L.countP p < L.countP q := by
  induction L with
  | nil => cases hw
  | cons a t ih =>
    simp only [List.countP_cons]
    cases hw with
    | head =>
      rw [hpw, hqw]
      have iht := countP_mono t p q (fun x hx => h x (List.mem_cons_of_mem w hx))
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | tail _ hwt =>
      have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx)) hwt
      have ha := h a List.mem_cons_self
      cases hp : p a
      · cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have hq : q a = true := ha hp
        rw [hq]
        simp only [↓reduceIte]
        omega

theorem countP_eq_zero_iff {α : Type} (L : List α) (p : α → Bool) :
    L.countP p = 0 ↔ ∀ x ∈ L, p x = false := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.mem_cons, forall_eq_or_imp]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, true_and]
      exact ih
    · simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
      omega

theorem countP_pos_iff {α : Type} (L : List α) (p : α → Bool) :
    0 < L.countP p ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, List.mem_cons, exists_eq_or_imp]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, false_or]
      exact ih
    · simp only [↓reduceIte, true_or, iff_true]
      omega

end CheckedLemmas
