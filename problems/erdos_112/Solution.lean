import problems.erdos_112.CompleteStatement
import problems.erdos_112.PrintingStatement
import problems.erdos_112.Whole
import problems.erdos_112.PricesHold
import problems.erdos_112.SmallHold
import problems.erdos_112.Cover
import problems.erdos_112.Roundtrip

namespace Ramsey112

theorem complete (D : Glue.Data) (data : D.check = true) (small : ∀ J ∈ D.jobs, ¬ Glue.Open J)
    (table : List Row) (profiles : List (List Nat)) (prices : priceCheck table profiles = true)
    (closed : ∀ m ∈ masksFromEleven, Closed m) :
    (∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30 :=
  whole (Glue.small_statement D data small) (prices_hold table profiles prices) fun m hm =>
    let ⟨leaves, cover, refuted⟩ := closed m hm
    .inr (cover_statement m 400 leaves cover refuted)

end Ramsey112

open Ramsey112

namespace Printing

private theorem row_end (c : List Int) :
    row c ++ "\n" = c.foldr (fun x s => toString x ++ " " ++ s) "0\n" := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    change (toString x ++ " " ++ row c) ++ "\n" = _
    rw [String.append_assoc, ih]
    rfl

theorem same_output (d : Draft) : output d [] = String.join (original d) := by
  unfold output rows leafFormula text original body
  simp only [List.map_nil, List.nil_append, String.join_cons, row_end]
  rfl

theorem leaf_output (d : Draft) (p : List Int) :
    output d p = s!"p cnf {d.last} {d.clauses.length + p.length}\n" ++
      String.join (p.map fun x => s!"{x} 0\n") ++ body d.clauses.reverse := by
  unfold output text rows leafFormula body
  rw [List.length_append, List.length_map, List.length_reverse, Nat.add_comm,
    List.map_append, String.join_append, List.map_map]
  simp only [header, Function.comp_def, row, List.foldr_cons, List.foldr_nil, String.append_assoc]
  rfl

theorem main_writes (args : List String) (b : Bool) (m : Nat) (p : List Int)
    (h : request args = some (b, m, p))
    (ok : legal (source b m).last (rows (source b m) p) = true) :
    main args = write (output (source b m) p) := by
  have e : prepare args = some (output (source b m) p) := by
    simp [prepare, h, guard, ok]
  unfold main
  rw [e]

private theorem refuted (v : Nat) (cs : Rows) (h : NoSolution (text v cs)) :
    ¬ ∃ a, Satisfies a cs := by
  obtain ⟨w, k, ls, parsed, unsat⟩ := h
  rw [dimacs_text] at parsed
  split at parsed
  · cases parsed
    rintro ⟨a, ha⟩
    apply unsat
    refine ⟨{i | a i = true}, fun c hc => ?_⟩
    obtain ⟨x, hx, ht⟩ := ha c hc
    refine ⟨x, hx, ?_⟩
    change 0 < x ↔ a x.natAbs = true
    by_cases pos : 0 < x <;> simp [holds, pos] at ht ⊢ <;> simp [ht]
  · contradiction

theorem closed_of_text (m : Nat) (h : ClosedText m) : Closed m := by
  obtain ⟨leaves, cover, all⟩ := h
  refine ⟨leaves, cover, fun p hp => ?_⟩
  obtain ⟨b, hb⟩ := all p hp
  unfold output rows at hb
  have r := refuted _ _ hb
  unfold LeafRefuted formula formulaKept
  cases b <;> simp only [source, Bool.false_eq_true, ↓reduceIte] at r
  · exact Or.inl r
  · exact Or.inr r

theorem small_of_text (J : Job)
    (h : NoSolution (text (Glue.draft J).last (Glue.draft J).clauses.reverse)) : ¬ Glue.Open J :=
  refuted _ _ h

theorem complete_of_texts (D : Glue.Data) (data : D.check = true)
    (small : ∀ J ∈ D.jobs, NoSolution (text (Glue.draft J).last (Glue.draft J).clauses.reverse))
    (table : List Row) (profiles : List (List Nat)) (prices : priceCheck table profiles = true)
    (closed : ∀ m ∈ masksFromEleven, ClosedText m) :
    (∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30 :=
  complete D data (fun J hj => small_of_text J (small J hj)) table profiles prices
    (fun m hm => closed_of_text m (closed m hm))

end Printing
