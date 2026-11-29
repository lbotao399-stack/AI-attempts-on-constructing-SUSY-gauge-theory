-- SPDX-License-Identifier: Apache-2.0
import OctoberPushAlgebra

set_option autoImplicit false
noncomputable section

namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory Filter

/-- On any measurable collection of coarse observations where the discrepancy
exceeds the specified multiple of the pushed reference, its reference mass
is controlled by the signed fine-source error in the original October step. -/
theorem observed_current_error {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c f : Side} {G : Gauge} (S : StepData c f) (β : ℝ) (h : S.IsKernel β G)
    (F R : Config G f → X) (B : Config G f → ℝ) (a : ℝ)
    (hF : Integrable F (prior G f)) (hR : Integrable R (prior G f))
    (hB : Integrable B (prior G f)) (A : Set (Config G c)) (hA : MeasurableSet A)
    (bad : ∀ V ∈ A, a * S.push β B V ≤ ‖S.push β F V - S.push β R V‖) :
    a * (∫ V in A, S.push β B V ∂prior G c) ≤
      ∫ U, ‖F U - R U‖ ∂prior G f := by
  have hi := ((recovered_push_integrable h F hF).sub
    (recovered_push_integrable h R hR)).norm
  calc
    _ = ∫ V in A, a * S.push β B V ∂prior G c := (integral_const_mul _ _).symm
    _ ≤ ∫ V in A, ‖S.push β F V - S.push β R V‖ ∂prior G c :=
      setIntegral_mono_on (((recovered_push_integrable h B hB).const_mul a).integrableOn)
        hi.integrableOn hA bad
    _ ≤ ∫ V, ‖S.push β F V - S.push β R V‖ ∂prior G c :=
      setIntegral_le_integral hi (Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ _ := push_difference_norm h F R hF hR

#print axioms observed_current_error
end OctoberRecovery
