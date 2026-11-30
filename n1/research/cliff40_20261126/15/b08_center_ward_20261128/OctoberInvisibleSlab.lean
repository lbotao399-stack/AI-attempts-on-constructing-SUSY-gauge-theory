-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- A Haar-preserving change of fine links flipping a signed character removes
its contribution against every invariant pulled-back mark. -/
theorem invisible_center_character {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (F M : X → ℝ) (flip : ∀ x, F (e x) = - F x)
    (fixed : ∀ x, M (e x) = M x) :
    (∫ x, F x * M x ∂μ) = 0 := by
  have eqv := he.integral_comp' (fun x => F x * M x)
  simp only [flip, fixed, neg_mul, integral_neg] at eqv
  linarith

/-- The observable is the actual October output mark. Its fine conditional
mean need only be invariant under the selected center-link flip. -/
theorem invisible_october_slab {c f : Side} {G : Gauge}
    (S : StepData c f) (β : ℝ) (F : Config G f → ℝ) (M : Config G c → ℝ)
    (e : Config G f ≃ᵐ Config G f) (he : MeasurePreserving e (prior G f) (prior G f))
    (flip : ∀ U, F (e U) = - F U)
    (fixed : ∀ U, (∫ V, S.density β (e U) V * M V ∂prior G c) =
                  ∫ V, S.density β U V * M V ∂prior G c)
    (hi : Integrable (fun p : Config G f × Config G c =>
       F p.1 * (S.density β p.1 p.2 * M p.2)) ((prior G f).prod (prior G c))) :
    (∫ V, S.push β F V * M V ∂prior G c) = 0 := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsProbabilityMeasure (prior G f) := by infer_instance
  letI : SigmaFinite (prior G f) := IsFiniteMeasure.toSigmaFinite _
  letI : SigmaFinite (prior G c) := IsFiniteMeasure.toSigmaFinite _
  calc
    _ = ∫ V, ∫ U, F U * (S.density β U V * M V) ∂prior G f ∂prior G c := by
      apply integral_congr_ae
      filter_upwards with V
      unfold StepData.push
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with U
      simp only [smul_eq_mul]
      ring
    _ = ∫ U, ∫ V, F U * (S.density β U V * M V) ∂prior G c ∂prior G f :=
      (integral_integral_swap hi).symm
    _ = ∫ U, F U * (∫ V, S.density β U V * M V ∂prior G c) ∂prior G f := by
      simp_rw [integral_const_mul]
    _ = 0 := invisible_center_character _ e he F _ flip fixed

#print axioms invisible_center_character
#print axioms invisible_october_slab
end OctoberRecovery
