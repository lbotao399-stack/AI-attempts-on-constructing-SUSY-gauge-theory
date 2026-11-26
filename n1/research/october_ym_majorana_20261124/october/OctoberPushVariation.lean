-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson Filter

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
variable {μ : Measure α} {ν : Measure γ} [SFinite ν]

omit [MeasurableSpace α] [SFinite ν] in
/-- Each Markov row preserves the incoming norm before the fine variable is integrated. -/
theorem row_integral_norm {k : α → γ → ℝ} (hp : ∀ x y, 0 ≤ k x y)
    (ht : ∀ x, (∫ y, k x y ∂ν) = 1) (F : α → X) (x : α) :
    (∫ y, ‖k x y • F x‖ ∂ν) = ‖F x‖ := by
  simp_rw [norm_smul, Real.norm_of_nonneg (hp _ _)]
  rw [integral_mul_const, ht, one_mul]

/-- Normalization alone pays the full joint L¹ cost. No uniform density bound enters. -/
theorem markov_lift_integrable {k : α → γ → ℝ}
    (hm : Measurable fun p : α × γ => k p.1 p.2) (hp : ∀ x y, 0 ≤ k x y)
    (hi : ∀ x, Integrable (k x) ν) (ht : ∀ x, (∫ y, k x y ∂ν) = 1)
    (F : α → X) (hf : Integrable F μ) :
    Integrable (fun p : α × γ => k p.1 p.2 • F p.1) (μ.prod ν) := by
  have joint : AEStronglyMeasurable (fun p : α × γ => k p.1 p.2 • F p.1) (μ.prod ν) :=
    hm.aestronglyMeasurable.smul hf.aestronglyMeasurable.comp_fst
  apply (integrable_prod_iff joint).2
  exact ⟨Eventually.of_forall (fun x => (hi x).smul_const (F x)),
    by simpa only [row_integral_norm hp ht F] using hf.norm⟩

variable {c f : Side} {S : StepData c f} {G : Gauge} {β : ℝ}

theorem recovered_push_integrand (h : S.IsKernel β G) (F : Config G f → X)
    (hf : Integrable F (prior G f)) : Integrable
    (fun p : Config G f × Config G c => S.density β p.1 p.2 • F p.1)
      ((prior G f).prod (prior G c)) :=
  markov_lift_integrable h.meas h.positive h.integrable h.total F hf

/-- The signed source has L¹ operator bound one under each actual October push. -/
theorem push_norm_integral_le (h : S.IsKernel β G) (F : Config G f → X)
    (hf : Integrable F (prior G f)) :
    (∫ V, ‖S.push β F V‖ ∂prior G c) ≤ ∫ U, ‖F U‖ ∂prior G f := by
  rw [← StepData.push_integral h (fun U => ‖F U‖) hf.norm]
  apply integral_mono (StepData.push_integrable h F hf).norm
    (StepData.push_integrable h (fun U => ‖F U‖) hf.norm)
  intro V
  unfold StepData.push
  simpa only [norm_smul, Real.norm_of_nonneg (h.positive _ _), smul_eq_mul] using
    (norm_integral_le_integral_norm (fun U => S.density β U V • F U))

#print axioms row_integral_norm
#print axioms markov_lift_integrable
#print axioms recovered_push_integrand
#print axioms push_norm_integral_le
end OctoberRecovery
