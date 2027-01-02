import problems.erdos_112.Dimacs

namespace Printing

private theorem digits (n : Nat) : (Nat.toDigits 10 n).all Char.isDigit = true :=
  List.all_eq_true.mpr fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h

private theorem absent (n : Nat) {c : Char} (hc : c.isDigit = false) :
    c ∉ Nat.toDigits 10 n := by
  intro h
  have := List.all_eq_true.mp (digits n) c h
  simp [hc] at this

private theorem decimal_digits (n : Nat) : decimal (Nat.toDigits 10 n) = some n := by
  simp [decimal, Nat.toDigits_ne_nil, digits]

private theorem signed_string (x : Int) : signed (toString x).toList = some x := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split
  · have h : (Nat.toDigits 10 x.toNat).head? ≠ some '-' :=
      fun e => absent x.toNat (by decide : '-'.isDigit = false) (List.mem_of_mem_head? e)
    simp [signed, Nat.toList_repr, h, decimal_digits]
    omega
  · simp [signed, String.toList_append, Nat.toList_repr, show "-".toList = ['-'] by rfl,
      decimal_digits]
    omega

private theorem absent_signed (x : Int) {c : Char} (hc : c.isDigit = false) (hm : c ≠ '-') :
    c ∉ (toString x).toList := by
  rw [Int.toString_eq_repr, Int.repr_eq_ite]
  split <;> simp [Nat.toList_repr, show "-".toList = ['-'] by rfl, hm, absent _ hc]

private theorem row_cons (x : Int) (c : List Int) :
    (row (x :: c)).toList = (toString x).toList ++ ' ' :: (row c).toList := by
  simp [row, show " ".toList = [' '] by rfl]

private theorem row_single (c : List Int) : '\n' ∉ (row c).toList := by
  induction c with
  | nil => decide
  | cons x c ih =>
    simp [-Int.toString_eq_repr, row_cons, absent_signed x (by decide : '\n'.isDigit = false) (by decide), ih]

private theorem words_row (c : List Int) :
    (row c).toList.splitOn ' ' = c.map (fun x => (toString x).toList) ++ [['0']] := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [row_cons, List.splitOn_append_cons_self_of_not_mem
      (absent_signed x (by decide) (by decide)), ih]
    rfl

private theorem read_row (c : List Int) : readRow (row c).toList = some c := by
  have h : (c.map fun x => (toString x).toList).mapM signed = some c := by
    induction c with
    | nil => rfl
    | cons x c ih => simp only [List.map_cons, List.mapM_cons, signed_string, ih]; rfl
  simp [-Int.toString_eq_repr, -List.mapM_map, readRow, words_row, guard, h]

private theorem header_chars (v k : Nat) :
    (header v k).toList = ['p',' ','c','n','f',' '] ++
      (Nat.toDigits 10 v ++ ' ' :: Nat.toDigits 10 k) := by
  change ("p cnf " ++ toString v ++ " " ++ toString k).toList = _
  simp [Nat.toString_eq_repr, Nat.toList_repr,
    show "p cnf ".toList = ['p',' ','c','n','f',' '] by rfl, show " ".toList = [' '] by rfl]

private theorem header_single (v k : Nat) : '\n' ∉ (header v k).toList := by
  simp [header_chars, absent _ (by decide : '\n'.isDigit = false)]

private theorem read_header (v k : Nat) : readHeader (header v k).toList = some (v,k) := by
  have h : (header v k).toList.splitOn ' ' =
      [['p'], ['c','n','f'], Nat.toDigits 10 v, Nat.toDigits 10 k] := by
    rw [header_chars]
    change (['p'] ++ ' ' :: (['c','n','f'] ++ ' ' ::
      (Nat.toDigits 10 v ++ ' ' :: Nat.toDigits 10 k))).splitOn ' ' = _
    rw [List.splitOn_append_cons_self_of_not_mem (by decide),
      List.splitOn_append_cons_self_of_not_mem (by decide),
      List.splitOn_append_cons_self_of_not_mem (absent _ (by decide)),
      List.splitOn_eq_singleton (absent _ (by decide))]
  simp [readHeader, h, decimal_digits]

private theorem lines_body (cs : Rows) : (body cs).toList.splitOn '\n' =
    cs.map (fun c => (row c).toList) ++ [[]] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h : (body (c :: cs)).toList = (row c).toList ++ '\n' :: (body cs).toList := by
      simp only [body, List.map_cons, String.join_cons, String.toList_append,
        show "\n".toList = ['\n'] by rfl, List.append_assoc, List.singleton_append]
    rw [h, List.splitOn_append_cons_self_of_not_mem (row_single c), ih]
    rfl

theorem fields_text (v : Nat) (cs : Rows) : fields (text v cs) = some (v, cs.length, cs) := by
  have h : (cs.map fun c => (row c).toList).mapM readRow = some cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, List.mapM_cons, read_row, ih]; rfl
  have ht : (text v cs).toList = (header v cs.length).toList ++ '\n' :: (body cs).toList := by
    simp only [text, String.toList_append, show "\n".toList = ['\n'] by rfl,
      List.append_assoc, List.singleton_append]
  unfold fields
  rw [ht, List.splitOn_append_cons_self_of_not_mem (header_single _ _), lines_body]
  simp [-List.mapM_map, read_header, guard, h]

theorem dimacs_text (v : Nat) (cs : Rows) :
    dimacs (text v cs) = if legal v cs then some (v, cs.length, cs) else none := by
  cases h : legal v cs <;> simp [dimacs, fields_text, h, guard]

end Printing
