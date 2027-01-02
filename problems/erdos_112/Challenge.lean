import problems.erdos_112.CompleteStatement
import problems.erdos_112.PrintingStatement

namespace Ramsey112

theorem complete (D : Glue.Data) (data : D.check = true) (small : ∀ J ∈ D.jobs, ¬ Glue.Open J)
    (table : List Row) (profiles : List (List Nat)) (prices : priceCheck table profiles = true)
    (closed : ∀ m ∈ masksFromEleven, Closed m) :
    (∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30 := by
  sorry

end Ramsey112

open Ramsey112

namespace Printing

theorem fields_text (v : Nat) (cs : Rows) :
    fields (text v cs) = some (v, cs.length, cs) := by sorry

theorem dimacs_text (v : Nat) (cs : Rows) :
    dimacs (text v cs) = if legal v cs then some (v, cs.length, cs) else none := by sorry

theorem same_output (d : Draft) : output d [] = String.join (original d) := by sorry

theorem leaf_output (d : Draft) (p : List Int) :
    output d p = s!"p cnf {d.last} {d.clauses.length + p.length}\n" ++
      String.join (p.map fun x => s!"{x} 0\n") ++ body d.clauses.reverse := by sorry

theorem main_writes (args : List String) (b : Bool) (m : Nat) (p : List Int)
    (h : request args = some (b, m, p))
    (ok : legal (source b m).last (rows (source b m) p) = true) :
    main args = write (output (source b m) p) := by sorry

theorem closed_of_text (m : Nat) (h : ClosedText m) : Closed m := by sorry

theorem small_of_text (J : Job)
    (h : NoSolution (text (Glue.draft J).last (Glue.draft J).clauses.reverse)) : ¬ Glue.Open J := by sorry

theorem complete_of_texts (D : Glue.Data) (data : D.check = true)
    (small : ∀ J ∈ D.jobs, NoSolution (text (Glue.draft J).last (Glue.draft J).clauses.reverse))
    (table : List Row) (profiles : List (List Nat)) (prices : priceCheck table profiles = true)
    (closed : ∀ m ∈ masksFromEleven, ClosedText m) :
    (∀ N, 30 ≤ N → ErdosRadoProperty 6 3 N) ∧ dirRamsey 6 3 ≤ 30 := by sorry

end Printing
