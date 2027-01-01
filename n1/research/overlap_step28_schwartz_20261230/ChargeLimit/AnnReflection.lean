import ChargeLimit.AnnMoments

/-! Isotropy of real moments by an explicit orthogonal reflection. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}

lemma isotropic (R : ℝ) (n : ℕ) {v w : Space} (h : ‖v‖ = ‖w‖) :
    ∫ x in region R, moment n v x = ∫ x in region R, moment n w x := by
  let T : Space ≃ₗᵢ[ℝ] Space := (ℝ ∙ (v-w))ᗮ.reflection
  have hv : T v = w := Submodule.reflection_sub h
  have he := T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    ((region R).indicator (moment n w))
  rw [← integral_indicator (meas _),← integral_indicator (meas _),← he]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Set.indicator,region,Set.mem_setOf_eq,T.norm_map,← hv,moment,T.inner_map_map]

lemma axis_norm (i : Fin 4) : ‖axis i‖ = 1 := by simp [axis]
lemma axis_dot (i : Fin 4) (x : Space) : ⟪x,axis i⟫_ℝ = x i := by
  simp [axis,EuclideanSpace.inner_single_right]

lemma coord_eq (i : Fin 4) (n : ℕ) : coord n i = moment n (axis i) := by
  funext x
  rw [coord,moment,axis_dot]

lemma coord_int (R : ℝ) (i : Fin 4) (n : ℕ) : IntegrableOn (coord n i) (region R) := by
  rw [coord_eq]
  exact moment_int _ _ _

lemma identical (R : ℝ) (n : ℕ) (i j : Fin 4) :
    ∫ x in region R, coord n i x = ∫ x in region R, coord n j x := by
  rw [coord_eq,coord_eq]
  exact isotropic R n (by rw [axis_norm,axis_norm])

end ChargeLimit.Annulus
