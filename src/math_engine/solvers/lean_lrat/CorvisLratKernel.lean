import Std.Tactic.BVDecide.LRAT.Internal.LRATCheckerSound
import Std.Tactic.BVDecide.LRAT.Internal.Formula.Instance
import Std.Tactic.BVDecide.LRAT.Internal.Convert

open Std.Sat Std.Tactic.BVDecide.LRAT Std.Tactic.BVDecide.LRAT.Internal

namespace KernelLrat

abbrev RawAction := Action (List (Nat × Bool)) Nat

def toPosFin (n : Nat) (v : Nat) : Option (PosFin n) :=
  if h1 : 0 < v then
    if h2 : v < n then some ⟨v, ⟨h1, h2⟩⟩ else none
  else none

def insertLit {n : Nat} (acc : List (Literal (PosFin n))) (l : Literal (PosFin n)) :
    Option (List (Literal (PosFin n))) :=
  match acc with
  | [] => some [l]
  | h :: t =>
    if h.1 = l.1 then
      if h.2 = l.2 then some (h :: t) else none
    else
      (insertLit t l).map (fun rest => h :: rest)

private theorem insertLit_mem {n : Nat} {acc res : List (Literal (PosFin n))} {l : Literal (PosFin n)}
    (h : insertLit acc l = some res) : ∀ x, x ∈ res ↔ x = l ∨ x ∈ acc := by
  induction acc generalizing res with
  | nil =>
    simp [insertLit] at h; subst h; simp
  | cons a t ih =>
    simp only [insertLit] at h
    split at h
    · split at h
      · injection h with h; subst h
        have hal : a = l := Prod.ext ‹_› ‹_›
        subst hal; intro x; simp
      · contradiction
    · cases hrec : insertLit t l with
      | none => simp [hrec] at h
      | some t' =>
        simp [hrec] at h; subst h
        intro x; simp only [List.mem_cons, ih hrec]; grind

private theorem insertLit_inv {n : Nat} {acc res : List (Literal (PosFin n))} {l : Literal (PosFin n)}
    (h : insertLit acc l = some res)
    (hnd : List.Nodup acc)
    (hkey : ∀ v : PosFin n, (v, true) ∉ acc ∨ (v, false) ∉ acc) :
    List.Nodup res ∧ (∀ v : PosFin n, (v, true) ∉ res ∨ (v, false) ∉ res) := by
  induction acc generalizing res with
  | nil =>
    simp [insertLit] at h; subst h
    refine ⟨by simp, fun v => ?_⟩
    rcases l with ⟨lv, lb⟩; cases lb <;> simp
  | cons a t ih =>
    simp only [insertLit] at h
    split at h
    · split at h
      · injection h with h; subst h; exact ⟨hnd, hkey⟩
      · contradiction
    · rename_i hne
      cases hrec : insertLit t l with
      | none => simp [hrec] at h
      | some t' =>
        simp [hrec] at h; subst h
        rw [List.nodup_cons] at hnd
        have hkey_t : ∀ v : PosFin n, (v, true) ∉ t ∨ (v, false) ∉ t := by grind
        have ⟨hnd', hkey'⟩ := ih hrec hnd.2 hkey_t
        have hmem := insertLit_mem hrec
        have ha_not_t' : a ∉ t' := by
          rw [hmem]; rintro (rfl | hm)
          · exact hne rfl
          · exact hnd.1 hm
        refine ⟨List.nodup_cons.mpr ⟨ha_not_t', hnd'⟩, fun v => ?_⟩
        by_cases hva : v = a.1
        · subst hva
          rcases a with ⟨av, ab⟩
          cases ab
          · refine Or.inl ?_
            intro hm
            rcases List.mem_cons.mp hm with heq | hm'
            · simp at heq
            · rw [hmem] at hm'
              rcases hm' with heq | hmt
              · exact hne (by simpa using congrArg Prod.fst heq)
              · rcases hkey av with h1 | h2
                · exact h1 (List.mem_cons_of_mem (av, false) hmt)
                · exact h2 List.mem_cons_self
          · refine Or.inr ?_
            intro hm
            rcases List.mem_cons.mp hm with heq | hm'
            · simp at heq
            · rw [hmem] at hm'
              rcases hm' with heq | hmt
              · exact hne (by simpa using congrArg Prod.fst heq)
              · rcases hkey av with h1 | h2
                · exact h1 List.mem_cons_self
                · exact h2 (List.mem_cons_of_mem (av, true) hmt)
        · rcases hkey' v with h1 | h2
          · refine Or.inl (fun hm => ?_)
            rcases List.mem_cons.mp hm with heq | hm'
            · exact hva (congrArg Prod.fst heq)
            · exact h1 hm'
          · refine Or.inr (fun hm => ?_)
            rcases List.mem_cons.mp hm with heq | hm'
            · exact hva (congrArg Prod.fst heq)
            · exact h2 hm'

def buildLitList {n : Nat} : List (Nat × Bool) → List (Literal (PosFin n)) → Option (List (Literal (PosFin n)))
  | [], acc => some acc
  | (v, b) :: rest, acc =>
    match toPosFin n v with
    | none => none
    | some pf =>
      match insertLit acc (pf, b) with
      | none => none
      | some acc' => buildLitList rest acc'

private theorem buildLitList_inv {n : Nat} (ls : List (Nat × Bool)) (acc res : List (Literal (PosFin n)))
    (h : buildLitList ls acc = some res)
    (hnd : List.Nodup acc)
    (hkey : ∀ v : PosFin n, (v, true) ∉ acc ∨ (v, false) ∉ acc) :
    List.Nodup res ∧ (∀ v : PosFin n, (v, true) ∉ res ∨ (v, false) ∉ res) := by
  induction ls generalizing acc with
  | nil => simp [buildLitList] at h; subst h; exact ⟨hnd, hkey⟩
  | cons hd tl ih =>
    rcases hd with ⟨v, b⟩
    simp only [buildLitList] at h
    cases hpf : toPosFin n v with
    | none => simp [hpf] at h
    | some pf =>
      simp [hpf] at h
      cases hins : insertLit acc (pf, b) with
      | none => simp [hins] at h
      | some acc' =>
        simp [hins] at h
        have ⟨hnd', hkey'⟩ := insertLit_inv hins hnd hkey
        exact ih acc' h hnd' hkey'

private theorem buildLitList_mem_complete {n : Nat} (ls : List (Nat × Bool)) (acc res : List (Literal (PosFin n)))
    (h : buildLitList ls acc = some res) :
    (∀ x ∈ acc, x ∈ res) ∧ (∀ v b, (v, b) ∈ ls → ∃ pf : PosFin n, pf.val = v ∧ (pf, b) ∈ res) := by
  induction ls generalizing acc with
  | nil =>
    simp [buildLitList] at h; subst h
    exact ⟨fun _ hx => hx, fun _ _ hm => by contradiction⟩
  | cons hd tl ih =>
    rcases hd with ⟨v0, b0⟩
    simp only [buildLitList] at h
    cases hpf : toPosFin n v0 with
    | none => simp [hpf] at h
    | some pf0 =>
      simp [hpf] at h
      cases hins : insertLit acc (pf0, b0) with
      | none => simp [hins] at h
      | some acc' =>
        simp [hins] at h
        have ⟨h1, h2⟩ := ih acc' h
        have hpf0v : pf0.val = v0 := by
          unfold toPosFin at hpf
          split at hpf
          · split at hpf
            · injection hpf with hpf; subst hpf; rfl
            · contradiction
          · contradiction
        refine ⟨fun x hx => h1 x ((insertLit_mem hins x).mpr (Or.inr hx)), fun v b hm => ?_⟩
        rcases List.mem_cons.mp hm with heq | htl
        · injection heq with hv hb
          subst hv; subst hb
          exact ⟨pf0, hpf0v, h1 (pf0, b) ((insertLit_mem hins (pf0, b)).mpr (Or.inl rfl))⟩
        · exact h2 v b htl

def mkClause (n : Nat) (ls : List (Nat × Bool)) : Option (DefaultClause n) :=
  match h : buildLitList ls [] with
  | none => none
  | some cl =>
    have hinv := buildLitList_inv ls [] cl h List.nodup_nil (fun _ => Or.inl (by simp))
    some ⟨cl, hinv.2, hinv.1⟩

def cnfClauseToDefault (n : Nat) (cl : CNF.Clause Nat) : Option (DefaultClause n) :=
  mkClause n (cl.map (fun l => (l.1 + 1, l.2)))

private theorem cnfClauseToDefault_sat {n : Nat} (cl : CNF.Clause Nat) (dc : DefaultClause n)
    (h : cnfClauseToDefault n cl = some dc) (assign : Nat → Bool) :
    cl.eval assign = true →
    Entails.eval (fun pf : PosFin n => assign (pf.val - 1)) dc := by
  intro hev
  simp only [CNF.Clause.eval, List.any_eq_true, beq_iff_eq] at hev
  rcases hev with ⟨⟨v, b⟩, hmem, hval⟩
  unfold cnfClauseToDefault mkClause at h
  split at h
  · contradiction
  · rename_i res hb
    injection h with hdc
    subst hdc
    have hmap : (v + 1, b) ∈ cl.map (fun l => (l.1 + 1, l.2)) :=
      List.mem_map.mpr ⟨(v, b), hmem, rfl⟩
    have ⟨pf, hpfv, hpfmem⟩ := (buildLitList_mem_complete _ [] res hb).2 (v + 1) b hmap
    simp only [Entails.eval, Clause.eval, List.any_eq_true, decide_eq_true_eq]
    refine ⟨(pf, b), hpfmem, ?_⟩
    simpa [hpfv] using hval

def convertCnf (n : Nat) (cnf : CNF Nat) : DefaultFormula n :=
  DefaultFormula.ofArray (#[none] ++ cnf.clauses.map (cnfClauseToDefault n))

private theorem unsat_of_convertCnf_unsat {n : Nat} (cnf : CNF Nat) :
    Unsatisfiable (PosFin n) (convertCnf n cnf) → cnf.Unsat := by
  intro hunsat assign
  apply eq_false_of_ne_true
  intro heval
  apply hunsat (fun pf => assign (pf.val - 1))
  simp only [Formula.formulaEntails_def, List.all_eq_true, decide_eq_true_eq]
  intro dc hdc
  unfold convertCnf at hdc
  simp only [Formula.toList, DefaultFormula.toList, DefaultFormula.ofArray,
    Array.toList_append, Array.toList_map, List.cons_append, List.nil_append,
    List.map_nil, List.append_nil, List.filterMap_cons, id_eq] at hdc
  rw [List.mem_filterMap] at hdc
  rcases hdc with ⟨opt, hopt, hconv⟩
  rw [List.mem_map] at hopt
  rcases hopt with ⟨cl, hcl_mem, rfl⟩
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hcl_mem
  rcases hcl_mem with ⟨i, hi, rfl⟩
  simp only [CNF.eval, Array.all_eq_true] at heval
  exact cnfClauseToDefault_sat _ dc hconv assign (heval i hi)

def convertRawAction (n : Nat) : RawAction → Option (Action (DefaultClause n) (PosFin n))
  | .addEmpty id rup => some (.addEmpty id rup)
  | .addRup id c rup => (mkClause n c).map (fun dc => .addRup id dc rup)
  | .addRat id c piv rup rat =>
    match mkClause n c, toPosFin n piv.1 with
    | some dc, some pf =>
      if Clause.contains dc (pf, piv.2) then
        some (.addRat id dc (pf, piv.2) rup rat)
      else
        none
    | _, _ => none
  | .del ids => some (.del ids)

private theorem convertRawAction_wf {n : Nat} (ra : RawAction) (a : Action (DefaultClause n) (PosFin n))
    (h : convertRawAction n ra = some a) : WellFormedAction a := by
  cases ra with
  | addEmpty id rup => simp [convertRawAction] at h; subst h; trivial
  | addRup id c rup =>
    simp only [convertRawAction] at h
    cases hc : mkClause n c with
    | none => simp [hc] at h
    | some dc => simp [hc] at h; subst h; trivial
  | addRat id c piv rup rat =>
    simp only [convertRawAction] at h
    cases hc : mkClause n c with
    | none => simp [hc] at h
    | some dc =>
      cases hp : toPosFin n piv.1 with
      | none => simp [hc, hp] at h
      | some pf =>
        simp only [hc, hp] at h
        split at h
        · rename_i hcont
          injection h with h; subst h
          exact Clause.limplies_iff_mem (pf, piv.2) dc |>.mpr ((Clause.contains_iff dc (pf, piv.2)).mp hcont)
        · contradiction
  | del ids => simp [convertRawAction] at h; subst h; trivial

def convertProof (n : Nat) (raw : List RawAction) : List (Action (DefaultClause n) (PosFin n)) :=
  raw.filterMap (convertRawAction n)

private theorem convertProof_wf {n : Nat} (raw : List RawAction) :
    ∀ a ∈ convertProof n raw, WellFormedAction a := by
  intro a ha
  unfold convertProof at ha
  rw [List.mem_filterMap] at ha
  rcases ha with ⟨ra, _, hconv⟩
  exact convertRawAction_wf ra a hconv

def checkKernel (n : Nat) (raw : List RawAction) (cnf : CNF Nat) : Bool :=
  lratChecker (convertCnf n cnf) (convertProof n raw) == .success

theorem checkKernel_sound (n : Nat) (raw : List RawAction) (cnf : CNF Nat) :
    checkKernel n raw cnf = true → cnf.Unsat := by
  intro h
  unfold checkKernel at h
  simp only [beq_iff_eq] at h
  apply unsat_of_convertCnf_unsat (n := n)
  apply lratCheckerSound
  · exact DefaultFormula.readyForRupAdd_ofArray _
  · exact DefaultFormula.readyForRatAdd_ofArray _
  · exact convertProof_wf raw
  · exact h

end KernelLrat
