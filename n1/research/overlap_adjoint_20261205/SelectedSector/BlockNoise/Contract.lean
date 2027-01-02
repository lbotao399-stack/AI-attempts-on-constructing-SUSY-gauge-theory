import BlockNoise.Preserve

/-! The integral of the norm cannot increase, with constant one on every array size. This estimate uses the normalized positive kernel after integrating the norm majorant. -/
namespace XuGap.BlockNoise
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
open ActualRepairReferenceMeasurable851 MeasureTheory
variable {n m : ℕ} (P : Config n → Config m → ℝ)
variable (t : Transition P)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) (hf : Integrable f (linkMeasure n))

include t in
theorem pointwise (V : Config m) :
    ‖push P f V‖ ≤ push P (fun U => ‖f U‖) V := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (t.pos U V).le,smul_eq_mul])

include t hf in
theorem contract :
    (∫ V, ‖push P f V‖ ∂linkMeasure m) ≤ ∫ U, ‖f U‖ ∂linkMeasure n :=
  (integral_mono (propagate P t f hf).norm
    (propagate P t _ hf.norm) (pointwise P t f)).trans_eq (preserve P t _ hf.norm)

include t hf in
theorem uniform (C : ℝ) (b : ∀ U V, P U V ≤ C) (V : Config m) :
    ‖push P f V‖ ≤ C * ∫ U, ‖f U‖ ∂linkMeasure n := by
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (incoming P t f hf V).norm (hf.norm.const_mul C)
      (fun U => size P t f C b U V))

end
end XuGap.BlockNoise
#print axioms XuGap.BlockNoise.pointwise
#print axioms XuGap.BlockNoise.contract
#print axioms XuGap.BlockNoise.uniform
