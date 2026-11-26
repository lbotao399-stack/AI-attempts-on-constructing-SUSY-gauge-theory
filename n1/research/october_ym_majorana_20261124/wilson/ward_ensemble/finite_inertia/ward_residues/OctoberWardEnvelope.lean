-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory

variable {c f : Side} {G : Gauge} {S : StepData c f} {β : ℝ}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A common positive envelope for vector-valued incoming marks survives the actual push. -/
theorem ward_envelope_push (h : S.IsKernel β G)
    (F : Config G f → X) (W : Config G f → ℝ) (hw : Integrable W (prior G f))
    (bound : ∀ U, ‖F U‖ ≤ W U) (V : Config G c) :
    ‖S.push β F V‖ ≤ S.push β W V := by
  unfold StepData.push
  apply norm_integral_le_of_norm_le (StepData.push_slice h V W hw)
  apply Filter.Eventually.of_forall
  intro U
  rw [norm_smul, Real.norm_of_nonneg (h.positive U V), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (bound U) (h.positive U V)

/-- Every observed gauge field with positive envelope has a normalized mark in the unit ball. -/
theorem ward_envelope_normalized (h : S.IsKernel β G)
    (F : Config G f → X) (W : Config G f → ℝ) (hw : Integrable W (prior G f))
    (bound : ∀ U, ‖F U‖ ≤ W U) (V : Config G c) (hv : 0 < S.push β W V) :
    ‖(S.push β W V)⁻¹ • S.push β F V‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hv).le]
  calc
    _ ≤ (S.push β W V)⁻¹ * S.push β W V :=
      mul_le_mul_of_nonneg_left (ward_envelope_push h F W hw bound V) (inv_pos.mpr hv).le
    _ = 1 := inv_mul_cancel₀ hv.ne'

/-- Coarse integration recovers the incoming vector mark with its common scalar normalization. -/
theorem ward_envelope_integral [CompleteSpace X] (h : S.IsKernel β G)
    (F : Config G f → X) (W : Config G f → ℝ)
    (hf : Integrable F (prior G f)) (hw : Integrable W (prior G f)) :
    (∫ V, S.push β W V ∂prior G c)⁻¹ • (∫ V, S.push β F V ∂prior G c) =
    (∫ U, W U ∂prior G f)⁻¹ • (∫ U, F U ∂prior G f) := by
  rw [StepData.push_integral h W hw, StepData.push_integral h F hf]

#print axioms ward_envelope_push
#print axioms ward_envelope_normalized
#print axioms ward_envelope_integral
end OctoberRecovery
