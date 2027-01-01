import ChargeLimit.AnnReflection

/-! Second moments and the contraction of the fourth moment. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

lemma squares (x : Space) : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs,sq_abs]

lemma seconds (R : ℝ) (i : Fin 4) :
    ∫ x in region R, coord 2 i x = (∫ x in region R, radial x)/4 := by
  have hs : (∫ x in region R, ∑ j, coord 2 j x) = ∫ x in region R, radial x := by
    apply setIntegral_congr_fun (meas _)
    intro x hx
    have hn := nonzero hx
    simp only [coord,← Finset.sum_div,squares,radial]
    field_simp
  rw [integral_finsetSum _ (fun j _ => coord_int R j 2)] at hs
  rw [← hs]
  simp_rw [fun j => identical R 2 j i]
  simp

lemma contraction (R : ℝ) (i : Fin 4) :
    ∑ j, (∫ x in region R, mixed i j x) = ∫ x in region R, coord 2 i x := by
  rw [← integral_finsetSum _ (fun j _ => mixed_int R i j)]
  apply setIntegral_congr_fun (meas _)
  intro x hx
  have hn := nonzero hx
  simp only [mixed,← Finset.sum_div,← Finset.mul_sum,squares,coord]
  field_simp

lemma diagonal (i : Fin 4) : mixed i i = coord 4 i := by
  funext x
  rw [mixed,coord,← pow_add]

end ChargeLimit.Annulus
