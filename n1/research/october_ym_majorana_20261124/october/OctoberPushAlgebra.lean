-- SPDX-License-Identifier: Apache-2.0
import OctoberPushVariation

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson Filter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {c f : Side} {S : StepData c f} {G : Gauge} {β : ℝ}

/-- With the October density bound, integration exists on every outgoing field. -/
theorem recovered_push_slice (h : S.IsKernel β G) (V : Config G c) (F : Config G f → X)
    (hf : Integrable F (prior G f)) :
    Integrable (fun U => S.density β U V • F U) (prior G f) := by
  obtain ⟨bound, upper⟩ := h.bound
  have measurableRow : Measurable (fun U => S.density β U V) := by
    change Measurable ((fun p : Config G f × Config G c => S.density β p.1 p.2) ∘ fun U => (U,V))
    exact h.meas.comp (measurable_id.prodMk measurable_const)
  apply (hf.norm.const_mul bound).mono' (measurableRow.aestronglyMeasurable.smul hf.aestronglyMeasurable)
  apply Eventually.of_forall
  intro U
  change ‖S.density β U V • F U‖ ≤ bound * ‖F U‖
  rw [norm_smul, Real.norm_of_nonneg (h.positive U V)]
  exact mul_le_mul_of_nonneg_right (upper U V) (norm_nonneg _)

/-- The marginal uses only joint integrability of the normalized lift. -/
theorem recovered_push_integrable (h : S.IsKernel β G) (F : Config G f → X)
    (hf : Integrable F (prior G f)) : Integrable (S.push β F) (prior G c) := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasure (prior G c) := by infer_instance
  letI : SigmaFinite (prior G c) := IsFiniteMeasure.toSigmaFinite _
  letI : IsProbabilityMeasure (prior G f) := by infer_instance
  letI : IsFiniteMeasure (prior G f) := by infer_instance
  letI : SigmaFinite (prior G f) := IsFiniteMeasure.toSigmaFinite _
  exact (recovered_push_integrand h F hf).integral_prod_right

theorem recovered_push_add (h : S.IsKernel β G) (F F' : Config G f → X)
    (hf : Integrable F (prior G f)) (hf' : Integrable F' (prior G f)) :
    S.push β (F + F') = S.push β F + S.push β F' := by
  funext V
  simpa only [StepData.push, Pi.add_apply, smul_add] using
    integral_add (recovered_push_slice h V F hf) (recovered_push_slice h V F' hf')

theorem recovered_push_smul (S : StepData c f) (F : Config G f → ℂ) (β : ℝ) (z : ℂ)
    (_ : Integrable F (prior G f)) : S.push β (z • F) = z • S.push β F := by
  funext V
  change (∫ U, S.density β U V • (z • F U) ∂prior G f) =
    z • ∫ U, S.density β U V • F U ∂prior G f
  simp_rw [smul_comm (S.density β _ _) z]
  exact integral_smul _ _

/-- The normalization cancels signed source errors without a volume factor. -/
theorem push_difference_norm (h : S.IsKernel β G) (F F' : Config G f → X)
    (hf : Integrable F (prior G f)) (hf' : Integrable F' (prior G f)) :
    (∫ V, ‖S.push β F V - S.push β F' V‖ ∂prior G c) ≤
      ∫ U, ‖F U - F' U‖ ∂prior G f := by
  have linear (V : Config G c) : S.push β (F - F') V = S.push β F V - S.push β F' V := by
    simpa only [StepData.push, Pi.sub_apply, smul_sub] using
      integral_sub (recovered_push_slice h V F hf) (recovered_push_slice h V F' hf')
  simpa only [linear, Pi.sub_apply] using push_norm_integral_le h (F - F') (hf.sub hf')

#print axioms recovered_push_slice
#print axioms recovered_push_integrable
#print axioms recovered_push_add
#print axioms recovered_push_smul
#print axioms push_difference_norm
end OctoberRecovery
