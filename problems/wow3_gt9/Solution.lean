import problems.wow3_gt9.Statement

namespace WoW3GT9

open SimpleGraph Matrix Polynomial

private theorem noDiamond : ¬ (diamond ⊴ completeGraph (Fin 6)) := by
  intro h
  have missing : ¬ diamond.Adj 2 3 := by
    rw [diamond, fromEdgeSet_adj]
    decide
  rw [eq_top_of_isIndContained_top h] at missing
  exact missing ((top_adj _ _).mpr (by decide))

private def labels (v : Fin 6) : Finset (Fin 3) :=
  if v = 0 then Finset.univ else ∅

private theorem labels_valid : RainbowDominating (completeGraph (Fin 6)) labels := by
  intro v hv c
  have hn : v ≠ 0 := by
    intro h
    simp [h, labels] at hv
  exact ⟨0, (top_adj _ _).mpr hn, by simp [labels]⟩

private theorem labels_weight : weight labels = 3 := by
  simp [weight, labels, apply_ite Finset.card]

private theorem minimal (g : Fin 6 → Finset (Fin 3))
    (hg : RainbowDominating (completeGraph (Fin 6)) g) : 3 ≤ weight g := by
  by_cases h : ∃ v, g v = ∅
  · obtain ⟨v, hv⟩ := h
    have cover : Finset.univ.biUnion g = Finset.univ := by
      apply Finset.univ_subset_iff.mp
      intro c _
      obtain ⟨u, _, hu⟩ := hg v hv c
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, hu⟩
    have bound : (Finset.univ.biUnion g).card ≤ weight g := Finset.card_biUnion_le
    rwa [cover, Finset.card_fin] at bound
  · have bound : (∑ _ : Fin 6, 1 : ℕ) ≤ weight g :=
      Finset.sum_le_sum fun v _ => Finset.card_pos.mpr
        (Finset.ne_empty_iff_nonempty.mp fun hv => h ⟨v, hv⟩)
    exact le_trans (by simp) bound

private theorem spectrum [DecidableRel (completeGraph (Fin 6)).Adj] :
    ((completeGraph (Fin 6)).adjMatrix ℝ).charpoly =
      (X - C 5) * (X + C 1) ^ 5 := by
  let u : Fin 6 → ℝ := fun _ => 1
  have adj : (completeGraph (Fin 6)).adjMatrix ℝ =
      vecMulVec u u - scalar (Fin 6) 1 := by
    ext i j
    change ((⊤ : SimpleGraph (Fin 6)).adjMatrix ℝ) i j = _
    by_cases h : i = j <;> simp [vecMulVec_apply, h, u]
  rw [adj, charpoly_sub_scalar, charpoly_vecMulVec]
  norm_num [dotProduct, u, smul_eq_C_mul, sub_comp, mul_comp, pow_comp, map_ofNat]
  ring

private theorem energy_six : energy (completeGraph (Fin 6)) = 10 := by
  unfold energy
  simp only [spectrum]
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (pow_ne_zero _ (X_add_C_ne_zero _))),
      roots_X_sub_C, roots_pow, roots_X_add_C]
  norm_num [Multiset.map_nsmul, Multiset.sum_nsmul]

theorem target_proof : TargetProp := by
  refine ⟨6, completeGraph (Fin 6), labels, 10, connected_top, noDiamond, labels_valid, ?_, ?_, ?_⟩
  · rw [labels_weight]
    exact minimal
  · norm_num [energy_six]
  · norm_num [labels_weight]

end WoW3GT9
