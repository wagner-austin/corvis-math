import problems.nine_quarters.Near
import problems.nine_quarters.cases.CaseSevFiveLow
import problems.nine_quarters.cases.CaseSevFiveTT
import problems.nine_quarters.cases.CaseSevLowLowT
import problems.nine_quarters.cases.CaseSevLowTTT
import problems.nine_quarters.cases.CaseSevFiveFive
import problems.nine_quarters.cases.CaseSevFiveComT
import problems.nine_quarters.cases.CaseSevFiveFiveTT
import problems.nine_quarters.cases.CaseSevFiveSixTT
import problems.nine_quarters.cases.CaseSevLowFiveFive
import problems.nine_quarters.cases.CaseSevLowFiveSix
import problems.nine_quarters.cases.CaseSevFiveT
import problems.nine_quarters.cases.CaseSevHigh4
import problems.nine_quarters.cases.CaseSevHigh5
import problems.nine_quarters.cases.CaseSevHalf5
import problems.nine_quarters.cases.CaseSevHalf6
import problems.nine_quarters.cases.CaseSevHalf7
import problems.nine_quarters.cases.CaseSevCom
import problems.nine_quarters.cases.CaseSevFiveSev
import problems.nine_quarters.cases.CaseSevSixBig
import problems.nine_quarters.cases.CaseSevSixFive
import problems.nine_quarters.cases.CaseSevSixSix
import problems.nine_quarters.cases.CaseSevSevFive
import problems.nine_quarters.cases.CaseSevSixSev
import problems.nine_quarters.cases.CaseSevSevSev
import problems.nine_quarters.cases.CaseSevSixTT
import problems.nine_quarters.cases.CaseSevSevTT
import problems.nine_quarters.cases.CaseSevTwin44
import problems.nine_quarters.cases.CaseSevTwinV
import problems.nine_quarters.cases.CaseSevTwinSix4
import problems.nine_quarters.cases.CaseSevTwinSix5
import problems.nine_quarters.cases.CaseSevTwinSev
import problems.nine_quarters.cases.CaseSevNone0
import problems.nine_quarters.cases.CaseSevFive0
import problems.nine_quarters.cases.CaseSevNone1
import problems.nine_quarters.cases.CaseSevFive1
import problems.nine_quarters.cases.CaseSevNone2
import problems.nine_quarters.cases.CaseSevFive2
import problems.nine_quarters.cases.CaseSevNone3
import problems.nine_quarters.cases.CaseSevFive3
import problems.nine_quarters.cases.CaseSevSix0n
import problems.nine_quarters.cases.CaseSevSix0p
import problems.nine_quarters.cases.CaseSevSix1n
import problems.nine_quarters.cases.CaseSevSix1p
import problems.nine_quarters.cases.CaseSevSix2n
import problems.nine_quarters.cases.CaseSevSix2p
import problems.nine_quarters.cases.CaseSevSixXn
import problems.nine_quarters.cases.CaseSevFiveX4n
import problems.nine_quarters.cases.CaseSevFiveX5n
import problems.nine_quarters.cases.CaseSevSixXl
import problems.nine_quarters.cases.CaseSevFiveX4l
import problems.nine_quarters.cases.CaseSevFiveX5l
import problems.nine_quarters.cases.CaseSevSixXf
import problems.nine_quarters.cases.CaseSevFiveX4f
import problems.nine_quarters.cases.CaseSevFiveX5f
import problems.nine_quarters.cases.CaseSevSixXs
import problems.nine_quarters.cases.CaseSevFiveX4s
import problems.nine_quarters.cases.CaseSevFiveX5s
import problems.nine_quarters.cases.CaseSevNoneX4n
import problems.nine_quarters.cases.CaseSevNoneX5n
import problems.nine_quarters.cases.CaseSevNoneX4l
import problems.nine_quarters.cases.CaseSevNoneX5l
import problems.nine_quarters.cases.CaseSevNoneX4f
import problems.nine_quarters.cases.CaseSevNoneX5f
import problems.nine_quarters.cases.CaseSevNoneX4s
import problems.nine_quarters.cases.CaseSevNoneX5s
import problems.nine_quarters.cases.CaseSevNoneX4b
import problems.nine_quarters.cases.CaseSevNoneX5b
open SimpleGraph Finset
open scoped Classical
namespace NineQuarters.Rule.Seven
set_option maxHeartbeats 0
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
variable (hn : 10 ≤ n) (hc : ThreeConnected G) (h : TwoCyclic G)
include hn hc h

theorem lineSevFiveLow {v a b c t0 t1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1].Nodup) (da : G.degree a = 4) (db : G.degree b = 5)
    (dc : G.degree c = 4) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (vt0 : G.Adj v t0)
    (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1⟩,⟨n_b_c,n_b_t0,n_b_t1⟩,⟨n_c_t0,n_c_t1⟩,n_t0_t1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevFiveLow hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveTT {v a b t0 t1 t2 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,t2].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dt2 : G.degree t2 = 3)
    (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vt2 : G.Adj v t2) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_t2⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_t2⟩,⟨n_b_t0,n_b_t1,n_b_t2⟩,⟨n_t0_t1,n_t0_t2⟩,n_t1_t2⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevFiveTT hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := t2) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevLowLowT {v a b t0 t1 t2 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,t2].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 4) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dt2 : G.degree t2 = 3)
    (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vt2 : G.Adj v t2) (t0a : G.Adj t0 a) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_t2⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_t2⟩,⟨n_b_t0,n_b_t1,n_b_t2⟩,⟨n_t0_t1,n_t0_t2⟩,n_t1_t2⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt1 vt1.symm t1b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevLowLowT hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := t2) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevLowTTT {v a t0 t1 t2 t3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,t0,t1,t2,t3].Nodup) (da : G.degree a = 4)
    (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dt2 : G.degree t2 = 3)
    (dt3 : G.degree t3 = 3) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vt2 : G.Adj v t2)
    (vt3 : G.Adj v t3) (t0a : G.Adj t0 a) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_t0,n_v_t1,n_v_t2,n_v_t3⟩,⟨n_a_t0,n_a_t1,n_a_t2,n_a_t3⟩,⟨n_t0_t1,n_t0_t2,n_t0_t3⟩,⟨n_t1_t2,n_t1_t3⟩,n_t2_t3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevLowTTT hn hc h (x0 := v) (x1 := a) (x2 := t0) (x3 := t1) (x4 := t2) (x5 := t3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveFive {v a b t0 r0 r1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0].Nodup) (da : G.degree a = 5) (db : G.degree b = 5)
    (dt0 : G.degree t0 = 3) (dr0 : G.degree r0 = 3) (dr1 : G.degree r1 = 3) (vt0 : G.Adj v t0)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (r0a : G.Adj r0 a) (r1b : G.Adj r1 b) (r0_t0 : r0 ≠ t0)
    (r0_r1 : r0 ≠ r1) (r1_t0 : r1 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0⟩,⟨n_a_b,n_a_t0⟩,n_b_t0⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevFiveFive hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := r0) (x5 := r1) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveComT {v a b t0 t1 r0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1].Nodup) (da : G.degree a = 5) (db : G.degree b = 5)
    (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dr0 : G.degree r0 = 3) (vt0 : G.Adj v t0)
    (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (r0a : G.Adj r0 a) (r0b : G.Adj r0 b)
    (r0_t0 : r0 ≠ t0) (r0_t1 : r0 ≠ t1) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1⟩,⟨n_a_b,n_a_t0,n_a_t1⟩,⟨n_b_t0,n_b_t1⟩,n_t0_t1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dr0 r0a r0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevFiveComT hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := r0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveFiveTT {v a b t0 t1 t2 r0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,t2].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dt2 : G.degree t2 = 3)
    (dr0 : G.degree r0 = 3) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vt2 : G.Adj v t2)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (r0a : G.Adj r0 a) (r0_t0 : r0 ≠ t0) (r0_t1 : r0 ≠ t1)
    (r0_t2 : r0 ≠ t2) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_t2⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_t2⟩,⟨n_b_t0,n_b_t1,n_b_t2⟩,⟨n_t0_t1,n_t0_t2⟩,n_t1_t2⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevFiveFiveTT hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := t2) (x6 := r0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveSixTT {v a b t0 t1 t2 r0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,t2].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dt2 : G.degree t2 = 3)
    (dr0 : G.degree r0 = 3) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vt2 : G.Adj v t2)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (r0a : G.Adj r0 a) (r0_t0 : r0 ≠ t0) (r0_t1 : r0 ≠ t1)
    (r0_t2 : r0 ≠ t2) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_t2⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_t2⟩,⟨n_b_t0,n_b_t1,n_b_t2⟩,⟨n_t0_t1,n_t0_t2⟩,n_t1_t2⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevFiveSixTT hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := t2) (x6 := r0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevLowFiveFive {v a c d t0 t1 r0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,c,d,t0,t1].Nodup) (da : G.degree a = 4) (dc : G.degree c = 5)
    (dd : G.degree d = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dr0 : G.degree r0 = 3)
    (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t1c : G.Adj t1 c) (t1d : G.Adj t1 d)
    (r0c : G.Adj r0 c) (r0_t0 : r0 ≠ t0) (r0_t1 : r0 ≠ t1) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_c,n_v_d,n_v_t0,n_v_t1⟩,⟨n_a_c,n_a_d,n_a_t0,n_a_t1⟩,⟨n_c_d,n_c_t0,n_c_t1⟩,⟨n_d_t0,n_d_t1⟩,n_t0_t1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_d := tri hn h dt1 vt1.symm t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have c_d := tri hn h dt1 t1c t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevLowFiveFive hn hc h (x0 := v) (x1 := a) (x2 := c) (x3 := d) (x4 := t0) (x5 := t1) (x6 := r0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevLowFiveSix {v a c d t0 t1 r0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,c,d,t0,t1].Nodup) (da : G.degree a = 4) (dc : G.degree c = 5)
    (dd : G.degree d = 6) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dr0 : G.degree r0 = 3)
    (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t1c : G.Adj t1 c) (t1d : G.Adj t1 d)
    (r0c : G.Adj r0 c) (r0_t0 : r0 ≠ t0) (r0_t1 : r0 ≠ t1) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_c,n_v_d,n_v_t0,n_v_t1⟩,⟨n_a_c,n_a_d,n_a_t0,n_a_t1⟩,⟨n_c_d,n_c_t0,n_c_t1⟩,⟨n_d_t0,n_d_t1⟩,n_t0_t1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_d := tri hn h dt1 vt1.symm t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have c_d := tri hn h dt1 t1c t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevLowFiveSix hn hc h (x0 := v) (x1 := a) (x2 := c) (x3 := d) (x4 := t0) (x5 := t1) (x6 := r0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveT {v t0 t1 t2 t3 t4 : Fin n}
    (dv : G.degree v = 7) (nd : [v,t0,t1,t2,t3,t4].Nodup) (dt0 : G.degree t0 = 3)
    (dt1 : G.degree t1 = 3) (dt2 : G.degree t2 = 3) (dt3 : G.degree t3 = 3)
    (dt4 : G.degree t4 = 3) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vt2 : G.Adj v t2)
    (vt3 : G.Adj v t3) (vt4 : G.Adj v t4) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_t0,n_v_t1,n_v_t2,n_v_t3,n_v_t4⟩,⟨n_t0_t1,n_t0_t2,n_t0_t3,n_t0_t4⟩,⟨n_t1_t2,n_t1_t3,n_t1_t4⟩,⟨n_t2_t3,n_t2_t4⟩,n_t3_t4⟩ := nd
  apply excludeSevFiveT hn hc h (x0 := v) (x1 := t0) (x2 := t1) (x3 := t2) (x4 := t3) (x5 := t4) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevHigh4 {v a b t0 f0 f1 f2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,a3].Nodup) (da : G.degree a = 4)
    (dt0 : G.degree t0 = 3) (da3 : G.degree a3 = 4) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (of0b : ¬ G.Adj f0 b) (of1b : ¬ G.Adj f1 b) (of2b : ¬ G.Adj f2 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_a3⟩,⟨n_f0_f1,n_f0_f2,n_f0_a3⟩,⟨n_f1_f2,n_f1_a3⟩,n_f2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevHigh4 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := f2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevHigh5 {v a b t0 f0 f1 f2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,a3].Nodup) (da : G.degree a = 4)
    (dt0 : G.degree t0 = 3) (da3 : G.degree a3 = 5) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (of0b : ¬ G.Adj f0 b) (of1b : ¬ G.Adj f1 b) (of2b : ¬ G.Adj f2 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_a3⟩,⟨n_f0_f1,n_f0_f2,n_f0_a3⟩,⟨n_f1_f2,n_f1_a3⟩,n_f2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a3 := kf0.five ka3 da3
  have of1a3 := kf1.five ka3 da3
  have of2a3 := kf2.five ka3 da3
  have all := complete (l := [a,b,t0,f0,f1,f2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevHigh5 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := f2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevHalf5 {v a b t0 f0 f1 f2 f3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,f3].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_f3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_f3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_f3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_f3⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3⟩,⟨n_f1_f2,n_f1_f3⟩,n_f2_f3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,f3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f3 b ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 b ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 b ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 b ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  apply excludeSevHalf5 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := f2) (x7 := f3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevHalf6 {v a b t0 r0 f0 f1 f2 f3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,f3].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dr0 : G.degree r0 = 3) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (kf2 : Fu G v f2) (kf3 : Fu G v f3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (r0a : G.Adj r0 a) (r0_t0 : r0 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_f3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_f3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_f3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_f3⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3⟩,⟨n_f1_f2,n_f1_f3⟩,n_f2_f3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,f3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f3 b ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 b ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 b ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 b ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  apply excludeSevHalf6 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := r0) (x5 := f0) (x6 := f1) (x7 := f2) (x8 := f3) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f1 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f2 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f3 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevHalf7 {v a b t0 r0 f0 f1 f2 f3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,f3].Nodup) (da : G.degree a = 5)
    (dt0 : G.degree t0 = 3) (dr0 : G.degree r0 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (r0a : G.Adj r0 a) (r0_t0 : r0 ≠ t0) (b_r0 : b ≠ r0) (of0b : ¬ G.Adj f0 b)
    (of1b : ¬ G.Adj f1 b) (of2b : ¬ G.Adj f2 b) (of3b : ¬ G.Adj f3 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_f3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_f3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_f3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_f3⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3⟩,⟨n_f1_f2,n_f1_f3⟩,n_f2_f3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,f3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 a ∧ ¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  apply excludeSevHalf7 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := r0) (x5 := f0) (x6 := f1) (x7 := f2) (x8 := f3) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f1 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f2 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f3 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevCom {v a b t0 r0 f0 f1 f2 x3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,x3].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (dr0 : G.degree r0 = 3) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (kf2 : Fu G v f2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (r0a : G.Adj r0 a) (r0b : G.Adj r0 b) (r0_t0 : r0 ≠ t0) (x3_r0 : x3 ≠ r0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_x3⟩,⟨n_f0_f1,n_f0_f2,n_f0_x3⟩,⟨n_f1_f2,n_f1_x3⟩,n_f2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dr0 r0a r0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevCom hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := r0) (x5 := f0) (x6 := f1) (x7 := f2) (x8 := x3) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f1 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f2 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevFiveSev {v a b c d t0 t1 r0 f0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,d,t0,t1,f0].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dc : G.degree c = 5) (dd : G.degree d = 7) (dt0 : G.degree t0 = 3)
    (dt1 : G.degree t1 = 3) (dr0 : G.degree r0 = 3) (kf0 : Fu G v f0) (vt0 : G.Adj v t0)
    (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1d : G.Adj t1 d)
    (r0c : G.Adj r0 c) (r0_t0 : r0 ≠ t0) (r0_t1 : r0 ≠ t1) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_d,n_v_t0,n_v_t1,n_v_f0⟩,⟨n_a_b,n_a_c,n_a_d,n_a_t0,n_a_t1,n_a_f0⟩,⟨n_b_c,n_b_d,n_b_t0,n_b_t1,n_b_f0⟩,⟨n_c_d,n_c_t0,n_c_t1,n_c_f0⟩,⟨n_d_t0,n_d_t1,n_d_f0⟩,⟨n_t0_t1,n_t0_f0⟩,n_t1_f0⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_d := tri hn h dt1 vt1.symm t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have c_d := tri hn h dt1 t1c t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have of0d := kf0.big v_d (by omega)
  have all := complete (l := [a,b,c,d,t0,t1,f0]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevFiveSev hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := d) (x5 := t0) (x6 := t1) (x7 := r0) (x8 := f0) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevSixBig {v a b c t0 t1 f0 f1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1,f0,f1].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (t1c : G.Adj t1 c) (t1b : G.Adj t1 b) (of0c : ¬ G.Adj f0 c) (of1c : ¬ G.Adj f1 c) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1,n_v_f0,n_v_f1⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1,n_a_f0,n_a_f1⟩,⟨n_b_c,n_b_t0,n_b_t1,n_b_f0,n_b_f1⟩,⟨n_c_t0,n_c_t1,n_c_f0,n_c_f1⟩,⟨n_t0_t1,n_t0_f0,n_t0_f1⟩,⟨n_t1_f0,n_t1_f1⟩,n_f0_f1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt1 t1b t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have all := complete (l := [a,b,c,t0,t1,f0,f1]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSixBig hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) (x6 := f0) (x7 := f1) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSixFive {v a b c t0 t1 f0 f1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1,f0,f1].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dc : G.degree c = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1,n_v_f0,n_v_f1⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1,n_a_f0,n_a_f1⟩,⟨n_b_c,n_b_t0,n_b_t1,n_b_f0,n_b_f1⟩,⟨n_c_t0,n_c_t1,n_c_f0,n_c_f1⟩,⟨n_t0_t1,n_t0_f0,n_t0_f1⟩,⟨n_t1_f0,n_t1_f1⟩,n_f0_f1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt1 t1b t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have all := complete (l := [a,b,c,t0,t1,f0,f1]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 c ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 c ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 c ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 c) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSixFive hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) (x6 := f0) (x7 := f1) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSixSix {v a b c t0 t1 f0 f1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1,f0,f1].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dc : G.degree c = 6) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1,n_v_f0,n_v_f1⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1,n_a_f0,n_a_f1⟩,⟨n_b_c,n_b_t0,n_b_t1,n_b_f0,n_b_f1⟩,⟨n_c_t0,n_c_t1,n_c_f0,n_c_f1⟩,⟨n_t0_t1,n_t0_f0,n_t0_f1⟩,⟨n_t1_f0,n_t1_f1⟩,n_f0_f1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt1 t1b t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have all := complete (l := [a,b,c,t0,t1,f0,f1]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 c ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 c ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 c ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 c) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSixSix hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) (x6 := f0) (x7 := f1) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSevFive {v a b c t0 t1 r0 f0 f1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1,f0,f1].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 7) (dc : G.degree c = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3)
    (dr0 : G.degree r0 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (vt0 : G.Adj v t0)
    (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1b : G.Adj t1 b)
    (r0c : G.Adj r0 c) (r0_t0 : r0 ≠ t0) (r0_t1 : r0 ≠ t1) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1,n_v_f0,n_v_f1⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1,n_a_f0,n_a_f1⟩,⟨n_b_c,n_b_t0,n_b_t1,n_b_f0,n_b_f1⟩,⟨n_c_t0,n_c_t1,n_c_f0,n_c_f1⟩,⟨n_t0_t1,n_t0_f0,n_t0_f1⟩,⟨n_t1_f0,n_t1_f1⟩,n_f0_f1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt1 t1b t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have of0b := kf0.big v_b (by omega)
  have of1b := kf1.big v_b (by omega)
  have all := complete (l := [a,b,c,t0,t1,f0,f1]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 c ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f1 c ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 c ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSevFive hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) (x6 := r0) (x7 := f0) (x8 := f1) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f1 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevSixSev {v a b c d t0 t1 f0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,d,t0,t1,f0].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dc : G.degree c = 4) (dd : G.degree d = 7) (dt0 : G.degree t0 = 3)
    (dt1 : G.degree t1 = 3) (kf0 : Fu G v f0) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1d : G.Adj t1 d) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_d,n_v_t0,n_v_t1,n_v_f0⟩,⟨n_a_b,n_a_c,n_a_d,n_a_t0,n_a_t1,n_a_f0⟩,⟨n_b_c,n_b_d,n_b_t0,n_b_t1,n_b_f0⟩,⟨n_c_d,n_c_t0,n_c_t1,n_c_f0⟩,⟨n_d_t0,n_d_t1,n_d_f0⟩,⟨n_t0_t1,n_t0_f0⟩,n_t1_f0⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_d := tri hn h dt1 vt1.symm t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have c_d := tri hn h dt1 t1c t1d (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have of0d := kf0.big v_d (by omega)
  have all := complete (l := [a,b,c,d,t0,t1,f0]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevSixSev hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := d) (x5 := t0) (x6 := t1) (x7 := f0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSevSev {v a b c t0 t1 f0 x1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1,f0,x1].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 7) (dc : G.degree c = 4) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3)
    (kf0 : Fu G v f0) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vx1 : G.Adj v x1) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1,n_v_f0,n_v_x1⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1,n_a_f0,n_a_x1⟩,⟨n_b_c,n_b_t0,n_b_t1,n_b_f0,n_b_x1⟩,⟨n_c_t0,n_c_t1,n_c_f0,n_c_x1⟩,⟨n_t0_t1,n_t0_f0,n_t0_x1⟩,⟨n_t1_f0,n_t1_x1⟩,n_f0_x1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt1 t1b t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have of0b := kf0.big v_b (by omega)
  have all := complete (l := [a,b,c,t0,t1,f0,x1]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 c ∧ ¬ G.Adj f0 x1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c ∧ ¬ G.Adj f0 x1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 x1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevSevSev hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) (x6 := f0) (x7 := x1) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSixTT {v a b c t0 t1 t2 f0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1,t2,f0].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dt2 : G.degree t2 = 3)
    (kf0 : Fu G v f0) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (vt2 : G.Adj v t2) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1b : G.Adj t1 b) (t2c : G.Adj t2 c) (t2b : G.Adj t2 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1,n_v_t2,n_v_f0⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1,n_a_t2,n_a_f0⟩,⟨n_b_c,n_b_t0,n_b_t1,n_b_t2,n_b_f0⟩,⟨n_c_t0,n_c_t1,n_c_t2,n_c_f0⟩,⟨n_t0_t1,n_t0_t2,n_t0_f0⟩,⟨n_t1_t2,n_t1_f0⟩,n_t2_f0⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt1 t1b t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt2 t2b t2c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have all := complete (l := [a,b,c,t0,t1,t2,f0]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevSixTT hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) (x6 := t2) (x7 := f0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSevTT {v a b c t0 t1 t2 f0 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,c,t0,t1,t2,f0].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 7) (dc : G.degree c = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3)
    (dt2 : G.degree t2 = 3) (kf0 : Fu G v f0) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1)
    (vt2 : G.Adj v t2) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1c : G.Adj t1 c) (t1b : G.Adj t1 b)
    (t2c : G.Adj t2 c) (t2b : G.Adj t2 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_c,n_v_t0,n_v_t1,n_v_t2,n_v_f0⟩,⟨n_a_b,n_a_c,n_a_t0,n_a_t1,n_a_t2,n_a_f0⟩,⟨n_b_c,n_b_t0,n_b_t1,n_b_t2,n_b_f0⟩,⟨n_c_t0,n_c_t1,n_c_t2,n_c_f0⟩,⟨n_t0_t1,n_t0_t2,n_t0_f0⟩,⟨n_t1_t2,n_t1_f0⟩,n_t2_f0⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_c := tri hn h dt1 vt1.symm t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt1 t1b t1c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have b_c := tri hn h dt2 t2b t2c (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have of0b := kf0.big v_b (by omega)
  have all := complete (l := [a,b,c,t0,t1,t2,f0]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 c) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevSevTT hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := c) (x4 := t0) (x5 := t1) (x6 := t2) (x7 := f0) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevTwin44 {v a b t0 t1 a0 a1 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,a0,a1].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (da0 : G.degree a0 = 4)
    (da1 : G.degree a1 = 4) (ka0 : As G v a0) (ka1 : As G v a1) (vt0 : G.Adj v t0)
    (vt1 : G.Adj v t1) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1a : G.Adj t1 a) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_a0,n_v_a1⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_a0,n_a_a1⟩,⟨n_b_t0,n_b_t1,n_b_a0,n_b_a1⟩,⟨n_t0_t1,n_t0_a0,n_t0_a1⟩,⟨n_t1_a0,n_t1_a1⟩,n_a0_a1⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt1 t1a t1b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_a0 := ka0.adj
  have n_a0 := ka0.nt
  have v_a1 := ka1.adj
  have n_a1 := ka1.nt
  apply excludeSevTwin44 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := a0) (x6 := a1) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevTwinV {v a b t0 t1 v0 l0 l1 l2 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,v0].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (dv0 : G.degree v0 = 5)
    (dl0 : G.degree l0 = 4) (dl1 : G.degree l1 = 4) (dl2 : G.degree l2 = 4) (vt0 : G.Adj v t0)
    (vt1 : G.Adj v t1) (vv0 : G.Adj v v0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1a : G.Adj t1 a)
    (t1b : G.Adj t1 b) (l0v0 : G.Adj l0 v0) (l1v0 : G.Adj l1 v0) (l2v0 : G.Adj l2 v0)
    (l0_l1 : l0 ≠ l1) (l0_l2 : l0 ≠ l2) (l1_l2 : l1 ≠ l2)
    (ntv0 : ∀ t, G.Adj v0 t → G.degree t ≠ 3) (ntl0 : ∀ t, G.Adj l0 t → G.degree t ≠ 3)
    (ntl1 : ∀ t, G.Adj l1 t → G.degree t ≠ 3) (ntl2 : ∀ t, G.Adj l2 t → G.degree t ≠ 3) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_v0⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_v0⟩,⟨n_b_t0,n_b_t1,n_b_v0⟩,⟨n_t0_t1,n_t0_v0⟩,n_t1_v0⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt1 t1a t1b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  apply excludeSevTwinV hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := v0) (x6 := l0) (x7 := l1) (x8 := l2) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevTwinSix4 {v a b t0 t1 f0 f1 a2 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,f0,f1,a2].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (da2 : G.degree a2 = 4)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1a : G.Adj t1 a) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_f0,n_v_f1,n_v_a2⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_f0,n_a_f1,n_a_a2⟩,⟨n_b_t0,n_b_t1,n_b_f0,n_b_f1,n_b_a2⟩,⟨n_t0_t1,n_t0_f0,n_t0_f1,n_t0_a2⟩,⟨n_t1_f0,n_t1_f1,n_t1_a2⟩,⟨n_f0_f1,n_f0_a2⟩,n_f1_a2⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt1 t1a t1b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have all := complete (l := [a,b,t0,t1,f0,f1,a2]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevTwinSix4 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := f0) (x6 := f1) (x7 := a2) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevTwinSix5 {v a b t0 t1 f0 f1 a2 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,f0,f1,a2].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (da2 : G.degree a2 = 5)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (t1a : G.Adj t1 a) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_f0,n_v_f1,n_v_a2⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_f0,n_a_f1,n_a_a2⟩,⟨n_b_t0,n_b_t1,n_b_f0,n_b_f1,n_b_a2⟩,⟨n_t0_t1,n_t0_f0,n_t0_f1,n_t0_a2⟩,⟨n_t1_f0,n_t1_f1,n_t1_a2⟩,⟨n_f0_f1,n_f0_a2⟩,n_f1_a2⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt1 t1a t1b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have of0a2 := kf0.five ka2 da2
  have of1a2 := kf1.five ka2 da2
  have all := complete (l := [a,b,t0,t1,f0,f1,a2]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevTwinSix5 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := f0) (x6 := f1) (x7 := a2) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevTwinSev {v a b t0 t1 f0 f1 f2 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,t1,f0,f1,f2].Nodup) (da : G.degree a = 5)
    (db : G.degree b = 7) (dt0 : G.degree t0 = 3) (dt1 : G.degree t1 = 3) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (kf2 : Fu G v f2) (vt0 : G.Adj v t0) (vt1 : G.Adj v t1) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (t1a : G.Adj t1 a) (t1b : G.Adj t1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_t1,n_v_f0,n_v_f1,n_v_f2⟩,⟨n_a_b,n_a_t0,n_a_t1,n_a_f0,n_a_f1,n_a_f2⟩,⟨n_b_t0,n_b_t1,n_b_f0,n_b_f1,n_b_f2⟩,⟨n_t0_t1,n_t0_f0,n_t0_f1,n_t0_f2⟩,⟨n_t1_f0,n_t1_f1,n_t1_f2⟩,⟨n_f0_f1,n_f0_f2⟩,n_f1_f2⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt1 t1a t1b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have of0b := kf0.big v_b (by omega)
  have of1b := kf1.big v_b (by omega)
  have of2b := kf2.big v_b (by omega)
  have all := complete (l := [a,b,t0,t1,f0,f1,f2]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevTwinSev hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := t1) (x5 := f0) (x6 := f1) (x7 := f2) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNone0 {v f0 f1 f2 f3 a4 a5 a6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,a4,a5,a6].Nodup) (da4 : G.degree a4 = 4)
    (da5 : G.degree a5 = 4) (da6 : G.degree a6 = 4) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (ka4 : As G v a4) (ka5 : As G v a5) (ka6 : As G v a6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_a4,n_v_a5,n_v_a6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_a4,n_f0_a5,n_f0_a6⟩,⟨n_f1_f2,n_f1_f3,n_f1_a4,n_f1_a5,n_f1_a6⟩,⟨n_f2_f3,n_f2_a4,n_f2_a5,n_f2_a6⟩,⟨n_f3_a4,n_f3_a5,n_f3_a6⟩,⟨n_a4_a5,n_a4_a6⟩,n_a5_a6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_a4 := ka4.adj
  have n_a4 := ka4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have v_a6 := ka6.adj
  have n_a6 := ka6.nt
  have all := complete (l := [f0,f1,f2,f3,a4,a5,a6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  apply excludeSevNone0 hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := a4) (x6 := a5) (x7 := a6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFive0 {v a b t0 f0 a1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,a1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da1 : G.degree a1 = 4) (da2 : G.degree a2 = 4)
    (da3 : G.degree a3 = 4) (kf0 : Fu G v f0) (ka1 : As G v a1) (ka2 : As G v a2)
    (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_a1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_a1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_a1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_a1,n_t0_a2,n_t0_a3⟩,⟨n_f0_a1,n_f0_a2,n_f0_a3⟩,⟨n_a1_a2,n_a1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_a1 := ka1.adj
  have n_a1 := ka1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have all := complete (l := [a,b,t0,f0,a1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevFive0 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := a1) (x6 := a2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNone1 {v f0 f1 f2 f3 a4 a5 a6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,a4,a5,a6].Nodup) (da4 : G.degree a4 = 4)
    (da5 : G.degree a5 = 4) (da6 : G.degree a6 = 5) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (ka4 : As G v a4) (ka5 : As G v a5) (ka6 : As G v a6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_a4,n_v_a5,n_v_a6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_a4,n_f0_a5,n_f0_a6⟩,⟨n_f1_f2,n_f1_f3,n_f1_a4,n_f1_a5,n_f1_a6⟩,⟨n_f2_f3,n_f2_a4,n_f2_a5,n_f2_a6⟩,⟨n_f3_a4,n_f3_a5,n_f3_a6⟩,⟨n_a4_a5,n_a4_a6⟩,n_a5_a6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_a4 := ka4.adj
  have n_a4 := ka4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have v_a6 := ka6.adj
  have n_a6 := ka6.nt
  have of0a6 := kf0.five ka6 da6
  have of1a6 := kf1.five ka6 da6
  have of2a6 := kf2.five ka6 da6
  have of3a6 := kf3.five ka6 da6
  have all := complete (l := [f0,f1,f2,f3,a4,a5,a6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  apply excludeSevNone1 hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := a4) (x6 := a5) (x7 := a6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFive1 {v a b t0 f0 a1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,a1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da1 : G.degree a1 = 4) (da2 : G.degree a2 = 4)
    (da3 : G.degree a3 = 5) (kf0 : Fu G v f0) (ka1 : As G v a1) (ka2 : As G v a2)
    (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_a1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_a1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_a1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_a1,n_t0_a2,n_t0_a3⟩,⟨n_f0_a1,n_f0_a2,n_f0_a3⟩,⟨n_a1_a2,n_a1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_a1 := ka1.adj
  have n_a1 := ka1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a3 := kf0.five ka3 da3
  have all := complete (l := [a,b,t0,f0,a1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevFive1 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := a1) (x6 := a2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNone2 {v f0 f1 f2 f3 a4 a5 a6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,a4,a5,a6].Nodup) (da4 : G.degree a4 = 4)
    (da5 : G.degree a5 = 5) (da6 : G.degree a6 = 5) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (ka4 : As G v a4) (ka5 : As G v a5) (ka6 : As G v a6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_a4,n_v_a5,n_v_a6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_a4,n_f0_a5,n_f0_a6⟩,⟨n_f1_f2,n_f1_f3,n_f1_a4,n_f1_a5,n_f1_a6⟩,⟨n_f2_f3,n_f2_a4,n_f2_a5,n_f2_a6⟩,⟨n_f3_a4,n_f3_a5,n_f3_a6⟩,⟨n_a4_a5,n_a4_a6⟩,n_a5_a6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_a4 := ka4.adj
  have n_a4 := ka4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have v_a6 := ka6.adj
  have n_a6 := ka6.nt
  have of0a5 := kf0.five ka5 da5
  have of0a6 := kf0.five ka6 da6
  have of1a5 := kf1.five ka5 da5
  have of1a6 := kf1.five ka6 da6
  have of2a5 := kf2.five ka5 da5
  have of2a6 := kf2.five ka6 da6
  have of3a5 := kf3.five ka5 da5
  have of3a6 := kf3.five ka6 da6
  have all := complete (l := [f0,f1,f2,f3,a4,a5,a6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 a4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  apply excludeSevNone2 hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := a4) (x6 := a5) (x7 := a6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFive2 {v a b t0 f0 a1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,a1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da1 : G.degree a1 = 4) (da2 : G.degree a2 = 5)
    (da3 : G.degree a3 = 5) (kf0 : Fu G v f0) (ka1 : As G v a1) (ka2 : As G v a2)
    (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_a1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_a1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_a1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_a1,n_t0_a2,n_t0_a3⟩,⟨n_f0_a1,n_f0_a2,n_f0_a3⟩,⟨n_a1_a2,n_a1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_a1 := ka1.adj
  have n_a1 := ka1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a2 := kf0.five ka2 da2
  have of0a3 := kf0.five ka3 da3
  have all := complete (l := [a,b,t0,f0,a1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 a1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevFive2 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := a1) (x6 := a2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNone3 {v f0 f1 f2 f3 a4 a5 a6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,a4,a5,a6].Nodup) (da4 : G.degree a4 = 5)
    (da5 : G.degree a5 = 5) (da6 : G.degree a6 = 5) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (ka4 : As G v a4) (ka5 : As G v a5) (ka6 : As G v a6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_a4,n_v_a5,n_v_a6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_a4,n_f0_a5,n_f0_a6⟩,⟨n_f1_f2,n_f1_f3,n_f1_a4,n_f1_a5,n_f1_a6⟩,⟨n_f2_f3,n_f2_a4,n_f2_a5,n_f2_a6⟩,⟨n_f3_a4,n_f3_a5,n_f3_a6⟩,⟨n_a4_a5,n_a4_a6⟩,n_a5_a6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_a4 := ka4.adj
  have n_a4 := ka4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have v_a6 := ka6.adj
  have n_a6 := ka6.nt
  have of0a4 := kf0.five ka4 da4
  have of0a5 := kf0.five ka5 da5
  have of0a6 := kf0.five ka6 da6
  have of1a4 := kf1.five ka4 da4
  have of1a5 := kf1.five ka5 da5
  have of1a6 := kf1.five ka6 da6
  have of2a4 := kf2.five ka4 da4
  have of2a5 := kf2.five ka5 da5
  have of2a6 := kf2.five ka6 da6
  have of3a4 := kf3.five ka4 da4
  have of3a5 := kf3.five ka5 da5
  have of3a6 := kf3.five ka6 da6
  have all := complete (l := [f0,f1,f2,f3,a4,a5,a6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  apply excludeSevNone3 hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := a4) (x6 := a5) (x7 := a6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFive3 {v a b t0 f0 a1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,a1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da1 : G.degree a1 = 5) (da2 : G.degree a2 = 5)
    (da3 : G.degree a3 = 5) (kf0 : Fu G v f0) (ka1 : As G v a1) (ka2 : As G v a2)
    (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_a1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_a1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_a1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_a1,n_t0_a2,n_t0_a3⟩,⟨n_f0_a1,n_f0_a2,n_f0_a3⟩,⟨n_a1_a2,n_a1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_a1 := ka1.adj
  have n_a1 := ka1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a1 := kf0.five ka1 da1
  have of0a2 := kf0.five ka2 da2
  have of0a3 := kf0.five ka3 da3
  have all := complete (l := [a,b,t0,f0,a1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 a1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  apply excludeSevFive3 hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := a1) (x6 := a2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSix0n {v a b t0 f0 f1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 4) (da3 : G.degree a3 = 4)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2) (ka3 : As G v a3) (vt0 : G.Adj v t0)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (of0b : ¬ G.Adj f0 b) (of1b : ¬ G.Adj f1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_a3⟩,⟨n_f0_f1,n_f0_a2,n_f0_a3⟩,⟨n_f1_a2,n_f1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have all := complete (l := [a,b,t0,f0,f1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSix0n hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSix0p {v a b t0 r0 f0 f1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dr0 : G.degree r0 = 3) (da2 : G.degree a2 = 4)
    (da3 : G.degree a3 = 4) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2)
    (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (r0b : G.Adj r0 b)
    (r0_t0 : r0 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_a3⟩,⟨n_f0_f1,n_f0_a2,n_f0_a3⟩,⟨n_f1_a2,n_f1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have all := complete (l := [a,b,t0,f0,f1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSix0p hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := r0) (x5 := f0) (x6 := f1) (x7 := a2) (x8 := a3) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f1 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_a2 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_a3 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevSix1n {v a b t0 f0 f1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 4) (da3 : G.degree a3 = 5)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2) (ka3 : As G v a3) (vt0 : G.Adj v t0)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (of0b : ¬ G.Adj f0 b) (of1b : ¬ G.Adj f1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_a3⟩,⟨n_f0_f1,n_f0_a2,n_f0_a3⟩,⟨n_f1_a2,n_f1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a3 := kf0.five ka3 da3
  have of1a3 := kf1.five ka3 da3
  have all := complete (l := [a,b,t0,f0,f1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSix1n hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSix1p {v a b t0 r0 f0 f1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dr0 : G.degree r0 = 3) (da2 : G.degree a2 = 4)
    (da3 : G.degree a3 = 5) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2)
    (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (r0b : G.Adj r0 b)
    (r0_t0 : r0 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_a3⟩,⟨n_f0_f1,n_f0_a2,n_f0_a3⟩,⟨n_f1_a2,n_f1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a3 := kf0.five ka3 da3
  have of1a3 := kf1.five ka3 da3
  have all := complete (l := [a,b,t0,f0,f1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSix1p hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := r0) (x5 := f0) (x6 := f1) (x7 := a2) (x8 := a3) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f1 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_a2 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_a3 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevSix2n {v a b t0 f0 f1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 5) (da3 : G.degree a3 = 5)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2) (ka3 : As G v a3) (vt0 : G.Adj v t0)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (of0b : ¬ G.Adj f0 b) (of1b : ¬ G.Adj f1 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_a3⟩,⟨n_f0_f1,n_f0_a2,n_f0_a3⟩,⟨n_f1_a2,n_f1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a2 := kf0.five ka2 da2
  have of0a3 := kf0.five ka3 da3
  have of1a2 := kf1.five ka2 da2
  have of1a3 := kf1.five ka3 da3
  have all := complete (l := [a,b,t0,f0,f1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 a3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSix2n hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := a3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSix2p {v a b t0 r0 f0 f1 a2 a3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,a3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dr0 : G.degree r0 = 3) (da2 : G.degree a2 = 5)
    (da3 : G.degree a3 = 5) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2)
    (ka3 : As G v a3) (vt0 : G.Adj v t0) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (r0b : G.Adj r0 b)
    (r0_t0 : r0 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_a3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_a3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_a3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_a3⟩,⟨n_f0_f1,n_f0_a2,n_f0_a3⟩,⟨n_f1_a2,n_f1_a3⟩,n_a2_a3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have v_a3 := ka3.adj
  have n_a3 := ka3.nt
  have of0a2 := kf0.five ka2 da2
  have of0a3 := kf0.five ka3 da3
  have of1a2 := kf1.five ka2 da2
  have of1a3 := kf1.five ka3 da3
  have all := complete (l := [a,b,t0,f0,f1,a2,a3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevSix2p hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := r0) (x5 := f0) (x6 := f1) (x7 := a2) (x8 := a3) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_f1 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_a2 r0 (by first | assumption | (symm; assumption)) dr0)
      | (rintro rfl; exact n_a3 r0 (by first | assumption | (symm; assumption)) dr0)
      | grind

theorem lineSevSixXn {v a b t0 f0 f1 f2 x3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (of0x3 : ¬ G.Adj f0 x3) (of1x3 : ¬ G.Adj f1 x3) (of2x3 : ¬ G.Adj f2 x3) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_x3⟩,⟨n_f0_f1,n_f0_f2,n_f0_x3⟩,⟨n_f1_f2,n_f1_x3⟩,n_f2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevSixXn hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := f2) (x7 := x3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveX4n {v a b t0 f0 f1 a2 x3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 4) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (ka2 : As G v a2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (of0x3 : ¬ G.Adj f0 x3) (of1x3 : ¬ G.Adj f1 x3) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX4n hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveX5n {v a b t0 f0 f1 a2 x3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 5) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (ka2 : As G v a2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) (of0x3 : ¬ G.Adj f0 x3) (of1x3 : ¬ G.Adj f1 x3) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have of0a2 := kf0.five ka2 da2
  have of1a2 := kf1.five ka2 da2
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b) := by
    rintro ⟨z0,z1⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX5n hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSixXl {v a b t0 f0 f1 f2 x3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dx3 : G.degree x3 = 4) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (kf2 : Fu G v f2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a)
    (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_x3⟩,⟨n_f0_f1,n_f0_f2,n_f0_x3⟩,⟨n_f1_f2,n_f1_x3⟩,n_f2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevSixXl hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := f2) (x7 := x3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveX4l {v a b t0 f0 f1 a2 x3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 4) (dx3 : G.degree x3 = 4)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX4l hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevFiveX5l {v a b t0 f0 f1 a2 x3 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 5) (dx3 : G.degree x3 = 4)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have of0a2 := kf0.five ka2 da2
  have of1a2 := kf1.five ka2 da2
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX5l hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevSixXf {v a b t0 f0 f1 f2 x3 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dx3 : G.degree x3 = 5) (ds8 : G.degree s8 = 3)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (s8x3 : G.Adj s8 x3) (s8_t0 : s8 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_x3⟩,⟨n_f0_f1,n_f0_f2,n_f0_x3⟩,⟨n_f1_f2,n_f1_x3⟩,n_f2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevSixXf hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := f2) (x7 := x3) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevFiveX4f {v a b t0 f0 f1 a2 x3 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 4) (dx3 : G.degree x3 = 5)
    (ds8 : G.degree s8 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2)
    (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (s8x3 : G.Adj s8 x3) (s8_t0 : s8 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX4f hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a2 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevFiveX5f {v a b t0 f0 f1 a2 x3 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 5) (dx3 : G.degree x3 = 5)
    (ds8 : G.degree s8 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2)
    (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (s8x3 : G.Adj s8 x3) (s8_t0 : s8 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have of0a2 := kf0.five ka2 da2
  have of1a2 := kf1.five ka2 da2
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX5f hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a2 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevSixXs {v a b t0 f0 f1 f2 x3 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,f2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 6) (dt0 : G.degree t0 = 3) (dx3 : G.degree x3 = 6) (ds8 : G.degree s8 = 3)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2) (vt0 : G.Adj v t0) (vx3 : G.Adj v x3)
    (t0a : G.Adj t0 a) (t0b : G.Adj t0 b) (s8x3 : G.Adj s8 x3) (s8_t0 : s8 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_f2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_f2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_f2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_f2,n_t0_x3⟩,⟨n_f0_f1,n_f0_f2,n_f0_x3⟩,⟨n_f1_f2,n_f1_x3⟩,n_f2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have all := complete (l := [a,b,t0,f0,f1,f2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 a ∧ ¬ G.Adj f2 b ∧ ¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  apply excludeSevSixXs hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := f2) (x7 := x3) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevFiveX4s {v a b t0 f0 f1 a2 x3 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 4) (dx3 : G.degree x3 = 6)
    (ds8 : G.degree s8 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2)
    (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (s8x3 : G.Adj s8 x3) (s8_t0 : s8 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 a2 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 a2 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 a2) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX4s hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a2 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevFiveX5s {v a b t0 f0 f1 a2 x3 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,a,b,t0,f0,f1,a2,x3].Nodup) (da : G.degree a = 4)
    (db : G.degree b = 5) (dt0 : G.degree t0 = 3) (da2 : G.degree a2 = 5) (dx3 : G.degree x3 = 6)
    (ds8 : G.degree s8 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (ka2 : As G v a2)
    (vt0 : G.Adj v t0) (vx3 : G.Adj v x3) (t0a : G.Adj t0 a) (t0b : G.Adj t0 b)
    (s8x3 : G.Adj s8 x3) (s8_t0 : s8 ≠ t0) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_a,n_v_b,n_v_t0,n_v_f0,n_v_f1,n_v_a2,n_v_x3⟩,⟨n_a_b,n_a_t0,n_a_f0,n_a_f1,n_a_a2,n_a_x3⟩,⟨n_b_t0,n_b_f0,n_b_f1,n_b_a2,n_b_x3⟩,⟨n_t0_f0,n_t0_f1,n_t0_a2,n_t0_x3⟩,⟨n_f0_f1,n_f0_a2,n_f0_x3⟩,⟨n_f1_a2,n_f1_x3⟩,n_a2_x3⟩ := nd
  have v_a := tri hn h dt0 vt0.symm t0a (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_b := tri hn h dt0 vt0.symm t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have a_b := tri hn h dt0 t0a t0b (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_a2 := ka2.adj
  have n_a2 := ka2.nt
  have of0a2 := kf0.five ka2 da2
  have of1a2 := kf1.five ka2 da2
  have all := complete (l := [a,b,t0,f0,f1,a2,x3]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 a ∧ ¬ G.Adj f0 b ∧ ¬ G.Adj f0 f1) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 x3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 a ∧ ¬ G.Adj f1 b ∧ ¬ G.Adj f1 f0) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  apply excludeSevFiveX5s hn hc h (x0 := v) (x1 := a) (x2 := b) (x3 := t0) (x4 := f0) (x5 := f1) (x6 := a2) (x7 := x3) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a2 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevNoneX4n {v f0 f1 f2 f3 f4 a5 x6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 4)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4)
    (ka5 : As G v a5) (vx6 : G.Adj v x6) (of0x6 : ¬ G.Adj f0 x6) (of1x6 : ¬ G.Adj f1 x6)
    (of2x6 : ¬ G.Adj f2 x6) (of3x6 : ¬ G.Adj f3 x6) (of4x6 : ¬ G.Adj f4 x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX4n hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNoneX5n {v f0 f1 f2 f3 f4 a5 x6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 5)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4)
    (ka5 : As G v a5) (vx6 : G.Adj v x6) (of0x6 : ¬ G.Adj f0 x6) (of1x6 : ¬ G.Adj f1 x6)
    (of2x6 : ¬ G.Adj f2 x6) (of3x6 : ¬ G.Adj f3 x6) (of4x6 : ¬ G.Adj f4 x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have of0a5 := kf0.five ka5 da5
  have of1a5 := kf1.five ka5 da5
  have of2a5 := kf2.five ka5 da5
  have of3a5 := kf3.five ka5 da5
  have of4a5 := kf4.five ka5 da5
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2) := by
    rintro ⟨z0,z1,z2⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX5n hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNoneX4l {v f0 f1 f2 f3 f4 a5 x6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 4)
    (dx6 : G.degree x6 = 4) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2)
    (kf3 : Fu G v f3) (kf4 : Fu G v f4) (ka5 : As G v a5) (vx6 : G.Adj v x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX4l hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNoneX5l {v f0 f1 f2 f3 f4 a5 x6 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 5)
    (dx6 : G.degree x6 = 4) (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2)
    (kf3 : Fu G v f3) (kf4 : Fu G v f4) (ka5 : As G v a5) (vx6 : G.Adj v x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have of0a5 := kf0.five ka5 da5
  have of1a5 := kf1.five ka5 da5
  have of2a5 := kf2.five ka5 da5
  have of3a5 := kf3.five ka5 da5
  have of4a5 := kf4.five ka5 da5
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX5l hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) <;>
    first
      | assumption | (symm; assumption)
      | grind

theorem lineSevNoneX4f {v f0 f1 f2 f3 f4 a5 x6 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 4)
    (dx6 : G.degree x6 = 5) (ds8 : G.degree s8 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4) (ka5 : As G v a5) (vx6 : G.Adj v x6)
    (s8x6 : G.Adj s8 x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX4f hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f3 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f4 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a5 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevNoneX5f {v f0 f1 f2 f3 f4 a5 x6 s8 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 5)
    (dx6 : G.degree x6 = 5) (ds8 : G.degree s8 = 3) (kf0 : Fu G v f0) (kf1 : Fu G v f1)
    (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4) (ka5 : As G v a5) (vx6 : G.Adj v x6)
    (s8x6 : G.Adj s8 x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have of0a5 := kf0.five ka5 da5
  have of1a5 := kf1.five ka5 da5
  have of2a5 := kf2.five ka5 da5
  have of3a5 := kf3.five ka5 da5
  have of4a5 := kf4.five ka5 da5
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX5f hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) (x8 := s8) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f3 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f4 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a5 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevNoneX4s {v f0 f1 f2 f3 f4 a5 x6 s8 s9 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 4)
    (dx6 : G.degree x6 = 6) (ds8 : G.degree s8 = 3) (ds9 : G.degree s9 = 3) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4) (ka5 : As G v a5)
    (vx6 : G.Adj v x6) (s8x6 : G.Adj s8 x6) (s9x6 : G.Adj s9 x6) (s8_s9 : s8 ≠ s9) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX4s hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) (x8 := s8) (x9 := s9) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f0 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f3 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f3 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f4 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f4 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_a5 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a5 s9 (by first | assumption | (symm; assumption)) ds9)
      | grind

theorem lineSevNoneX5s {v f0 f1 f2 f3 f4 a5 x6 s8 s9 : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 5)
    (dx6 : G.degree x6 = 6) (ds8 : G.degree s8 = 3) (ds9 : G.degree s9 = 3) (kf0 : Fu G v f0)
    (kf1 : Fu G v f1) (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4) (ka5 : As G v a5)
    (vx6 : G.Adj v x6) (s8x6 : G.Adj s8 x6) (s9x6 : G.Adj s9 x6) (s8_s9 : s8 ≠ s9) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have of0a5 := kf0.five ka5 da5
  have of1a5 := kf1.five ka5 da5
  have of2a5 := kf2.five ka5 da5
  have of3a5 := kf3.five ka5 da5
  have of4a5 := kf4.five ka5 da5
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX5s hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) (x8 := s8) (x9 := s9) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f0 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f3 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f3 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_f4 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f4 s9 (by first | assumption | (symm; assumption)) ds9)
      | (rintro rfl; exact n_a5 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a5 s9 (by first | assumption | (symm; assumption)) ds9)
      | grind

theorem lineSevNoneX4b {v f0 f1 f2 f3 f4 a5 x6 s8 l m : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 4)
    (dx6 : G.degree x6 = 6) (ds8 : G.degree s8 = 3) (dl : G.degree l = 4) (dm : G.degree m = 5)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4)
    (ka5 : As G v a5) (vx6 : G.Adj v x6) (s8x6 : G.Adj s8 x6) (s8l : G.Adj s8 l)
    (s8m : G.Adj s8 m) (lx6 : G.Adj l x6) (mx6 : G.Adj m x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have x6_l := tri hn h ds8 s8x6 s8l (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have x6_m := tri hn h ds8 s8x6 s8m (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have l_m := tri hn h ds8 s8l s8m (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 a5 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 a5 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 a5 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 a5 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 a5 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all a5
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 a5) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX4b hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) (x8 := s8) (x9 := l) (x10 := m) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f3 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f4 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a5 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

theorem lineSevNoneX5b {v f0 f1 f2 f3 f4 a5 x6 s8 l m : Fin n}
    (dv : G.degree v = 7) (nd : [v,f0,f1,f2,f3,f4,a5,x6].Nodup) (da5 : G.degree a5 = 5)
    (dx6 : G.degree x6 = 6) (ds8 : G.degree s8 = 3) (dl : G.degree l = 4) (dm : G.degree m = 5)
    (kf0 : Fu G v f0) (kf1 : Fu G v f1) (kf2 : Fu G v f2) (kf3 : Fu G v f3) (kf4 : Fu G v f4)
    (ka5 : As G v a5) (vx6 : G.Adj v x6) (s8x6 : G.Adj s8 x6) (s8l : G.Adj s8 l)
    (s8m : G.Adj s8 m) (lx6 : G.Adj l x6) (mx6 : G.Adj m x6) : False := by
  have nd7 := nd.of_cons
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_or,or_false,
    not_false_eq_true,and_true] at nd
  obtain ⟨⟨n_v_f0,n_v_f1,n_v_f2,n_v_f3,n_v_f4,n_v_a5,n_v_x6⟩,⟨n_f0_f1,n_f0_f2,n_f0_f3,n_f0_f4,n_f0_a5,n_f0_x6⟩,⟨n_f1_f2,n_f1_f3,n_f1_f4,n_f1_a5,n_f1_x6⟩,⟨n_f2_f3,n_f2_f4,n_f2_a5,n_f2_x6⟩,⟨n_f3_f4,n_f3_a5,n_f3_x6⟩,⟨n_f4_a5,n_f4_x6⟩,n_a5_x6⟩ := nd
  have x6_l := tri hn h ds8 s8x6 s8l (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have x6_m := tri hn h ds8 s8x6 s8m (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have l_m := tri hn h ds8 s8l s8m (by first | assumption | (symm; assumption) | (rintro rfl; omega))
  have v_f0 := kf0.adj
  have d_f0 := kf0.low
  have n_f0 := kf0.nt
  have v_f1 := kf1.adj
  have d_f1 := kf1.low
  have n_f1 := kf1.nt
  have v_f2 := kf2.adj
  have d_f2 := kf2.low
  have n_f2 := kf2.nt
  have v_f3 := kf3.adj
  have d_f3 := kf3.low
  have n_f3 := kf3.nt
  have v_f4 := kf4.adj
  have d_f4 := kf4.low
  have n_f4 := kf4.nt
  have v_a5 := ka5.adj
  have n_a5 := ka5.nt
  have of0a5 := kf0.five ka5 da5
  have of1a5 := kf1.five ka5 da5
  have of2a5 := kf2.five ka5 da5
  have of3a5 := kf3.five ka5 da5
  have of4a5 := kf4.five ka5 da5
  have all := complete (l := [f0,f1,f2,f3,f4,a5,x6]) (by rw [dv]; rfl) nd7 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  have b0 : ¬ (¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b1 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b2 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b3 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b4 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4 ∧ ¬ G.Adj f0 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b5 : ¬ (¬ G.Adj f0 f1 ∧ ¬ G.Adj f0 f2 ∧ ¬ G.Adj f0 f3 ∧ ¬ G.Adj f0 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf0.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f0 _ fx (by assumption)
  have b6 : ¬ (¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b7 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b8 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b9 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b10 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4 ∧ ¬ G.Adj f1 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b11 : ¬ (¬ G.Adj f1 f0 ∧ ¬ G.Adj f1 f2 ∧ ¬ G.Adj f1 f3 ∧ ¬ G.Adj f1 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf1.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f1 _ fx (by assumption)
  have b12 : ¬ (¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b13 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b14 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b15 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b16 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4 ∧ ¬ G.Adj f2 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b17 : ¬ (¬ G.Adj f2 f0 ∧ ¬ G.Adj f2 f1 ∧ ¬ G.Adj f2 f3 ∧ ¬ G.Adj f2 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf2.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f2 _ fx (by assumption)
  have b18 : ¬ (¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b19 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b20 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b21 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b22 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4 ∧ ¬ G.Adj f3 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b23 : ¬ (¬ G.Adj f3 f0 ∧ ¬ G.Adj f3 f1 ∧ ¬ G.Adj f3 f2 ∧ ¬ G.Adj f3 f4) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf3.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f3 _ fx (by assumption)
  have b24 : ¬ (¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f0
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b25 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b26 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b27 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f3
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b28 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3 ∧ ¬ G.Adj f4 x6) := by
    rintro ⟨z0,z1,z2,z3,z4⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all f4
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  have b29 : ¬ (¬ G.Adj f4 f0 ∧ ¬ G.Adj f4 f1 ∧ ¬ G.Adj f4 f2 ∧ ¬ G.Adj f4 f3) := by
    rintro ⟨z0,z1,z2,z3⟩
    obtain ⟨x,m,xp,fx⟩ := kf4.miss all x6
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
      | contradiction | exact (G.irrefl fx).elim | exact n_f4 _ fx (by assumption)
  apply excludeSevNoneX5b hn hc h (x0 := v) (x1 := f0) (x2 := f1) (x3 := f2) (x4 := f3) (x5 := f4) (x6 := a5) (x7 := x6) (x8 := s8) (x9 := l) (x10 := m) <;>
    first
      | assumption | (symm; assumption)
      | (rintro rfl; exact n_f0 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f1 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f2 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f3 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_f4 s8 (by first | assumption | (symm; assumption)) ds8)
      | (rintro rfl; exact n_a5 s8 (by first | assumption | (symm; assumption)) ds8)
      | grind

end NineQuarters.Rule.Seven
