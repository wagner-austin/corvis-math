import problems.erdos_112.Clauses

namespace Ramsey112

def digit (p i : Nat) : Nat := p / 8 ^ i % 8

def orderly (p : Nat) : Bool :=
  (List.range 5).all (fun i => Nat.blt (digit p i) 5) &&
  Nat.beq (2 ^ digit p 0 + 2 ^ digit p 1 + 2 ^ digit p 2 + 2 ^ digit p 3 + 2 ^ digit p 4) 31

def witness (next : List Nat) (r : Nat) : Nat × Nat × Nat × Nat × Nat → Bool
  | (c, f, p, q, m) => orderly p && orderly q && next.any (Nat.beq m) &&
    (List.range 5).all fun i => (List.range 5).all fun j =>
      let k := if Nat.beq f 1 then 5 * digit q j + digit p i else 5 * digit p i + digit q j
      m.testBit (5 * i + j) == (r.testBit k || Nat.beq k c)

def grows (current next : List Nat) (table : List (Nat × List (Nat × Nat × Nat × Nat × Nat))) :
    Bool :=
  current.all (fun r => table.any fun e => Nat.beq r e.1) &&
  table.all fun e => (List.range 25).all (fun c => e.1.testBit c || e.2.any fun w => Nat.beq c w.1) &&
    e.2.all (witness next e.1)

def Same (M N : Matrix55) : Prop :=
  ∃ (f : Bool) (p q : Equiv.Perm (Fin 5)), ∀ i j, N i j = if f then M (q j) (p i) else M (p i) (q j)

def put (M : Matrix55) (a b : Fin 5) : Matrix55 := fun i j => M i j || (decide (i = a) && decide (j = b))

theorem Same.trans {M N K : Matrix55} (h : Same M N) (k : Same N K) : Same M K := by
  obtain ⟨f, p, q, h⟩ := h
  obtain ⟨g, r, s, k⟩ := k
  cases g
  · refine ⟨f, r.trans p, s.trans q, fun i j => ?_⟩
    simp only [k, h, Bool.false_eq_true, ite_false]
    rfl
  · refine ⟨!f, r.trans q, s.trans p, fun i j => ?_⟩
    rw [k, h]
    cases f <;> rfl

theorem Same.put {M N : Matrix55} (h : Same M N) (a b : Fin 5) :
    ∃ c d, N c d = M a b ∧ Same (put M a b) (put N c d) := by
  obtain ⟨f, p, q, h⟩ := h
  cases f
  · refine ⟨p.symm a, q.symm b, by rw [h]; simp, false, p, q, fun i j => ?_⟩
    simp only [Ramsey112.put, h, Bool.false_eq_true, ite_false, Equiv.eq_symm_apply]
  · refine ⟨p.symm b, q.symm a, by rw [h]; simp, true, p, q, fun i j => ?_⟩
    simp only [Ramsey112.put, h, ite_true, Equiv.eq_symm_apply]
    rw [Bool.and_comm]

theorem distinct : ∀ a b c d e : Fin 5,
    2 ^ a.val + 2 ^ b.val + 2 ^ c.val + 2 ^ d.val + 2 ^ e.val = 31 →
      Function.Injective ![a, b, c, d, e] := by decide +kernel

theorem orderly_perm {p : Nat} (h : orderly p = true) :
    ∃ e : Equiv.Perm (Fin 5), ∀ i, (e i).val = digit p i.val := by
  unfold orderly at h
  rw [Bool.and_eq_true] at h
  have small : ∀ i, i < 5 → digit p i < 5 := fun i hi =>
    Nat.blt_eq.mp (List.all_eq_true.mp h.1 i (List.mem_range.mpr hi))
  have total := Nat.eq_of_beq_eq_true h.2
  let f : Fin 5 → Fin 5 := fun i => ⟨digit p i.val, small _ i.isLt⟩
  have inj : Function.Injective f := by
    have := distinct (f 0) (f 1) (f 2) (f 3) (f 4) total
    have e : ![f 0, f 1, f 2, f 3, f 4] = f := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at this
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun _ => rfl⟩

theorem decode_put (r : Nat) (a b : Fin 5) (i j : Fin 5) : put (decode r) a b i j =
    (r.testBit (5 * i.val + j.val) || Nat.beq (5 * i.val + j.val) (5 * a.val + b.val)) := by
  unfold put decode
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, Fin.ext_iff]
  omega

theorem grows_sound {current next : List Nat}
    {table : List (Nat × List (Nat × Nat × Nat × Nat × Nat))} (h : grows current next table = true)
    {r : Nat} (hr : r ∈ current) {a b : Fin 5} (empty : decode r a b = false) :
    ∃ m ∈ next, Same (put (decode r) a b) (decode m) := by
  unfold grows at h
  rw [Bool.and_eq_true] at h
  obtain ⟨⟨r', ws⟩, hw, hrr⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.1 r hr)
  obtain rfl : r = r' := Nat.eq_of_beq_eq_true hrr
  have row := List.all_eq_true.mp h.2 _ hw
  simp only [Bool.and_eq_true] at row
  have cell := List.all_eq_true.mp row.1 (5 * a.val + b.val) (List.mem_range.mpr (by omega))
  have empty' : r.testBit (5 * a.val + b.val) = false := empty
  rw [empty', Bool.false_or] at cell
  obtain ⟨⟨c, f, p, q, m⟩, hm, hc⟩ := List.any_eq_true.mp cell
  have hc := Nat.eq_of_beq_eq_true hc
  have ok := List.all_eq_true.mp row.2 _ hm
  simp only [witness, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hp, hq⟩, hn⟩, cells⟩ := ok
  obtain ⟨m', hm', hmm⟩ := List.any_eq_true.mp hn
  obtain rfl : m = m' := Nat.eq_of_beq_eq_true hmm
  obtain ⟨p', hp'⟩ := orderly_perm hp
  obtain ⟨q', hq'⟩ := orderly_perm hq
  refine ⟨m, hm', Nat.beq f 1, p', q', fun i j => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp cells i.val (List.mem_range.mpr i.isLt)) j.val
    (List.mem_range.mpr j.isLt)
  rw [decode_put, decode_put]
  rw [hp', hq', hc]
  have this := beq_iff_eq.mp this
  show m.testBit _ = _
  rw [this]
  cases Nat.beq f 1 <;> rfl

end Ramsey112
