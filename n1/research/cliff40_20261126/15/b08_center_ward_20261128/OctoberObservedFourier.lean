-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- One fine envelope controls every directional deficit, even when the direction
is selected from the observed coarse field. The vacuum and rows may be signed. -/
theorem observed_fourier_floor {c f : Side} {G : Gauge} {ι : Type*}
    (S : StepData c f) (β : ℝ) (h : S.IsKernel β G)
    (F R : Config G f → ℝ) (P : ι → Config G f → ℝ) (a : ι → ℝ)
    (hf : Integrable F (prior G f)) (hr : Integrable R (prior G f))
    (hp : ∀ i, Integrable (P i) (prior G f))
    (bound : ∀ i U, a i * F U - P i U ≤ R U)
    (select : Config G c → ι) (V : Config G c) :
    a (select V) * S.push β F V - S.push β (P (select V)) V ≤ S.push β R V := by
  let i := select V
  have hF := S.push_slice h V F hf
  have hP := S.push_slice h V (P i) (hp i)
  have hR := S.push_slice h V R hr
  unfold StepData.push
  change a i * (∫ U, S.density β U V • F U ∂prior G f) -
    (∫ U, S.density β U V • P i U ∂prior G f) ≤ _
  rw [← integral_const_mul, ← integral_sub (hF.const_mul (a i)) hP]
  apply integral_mono ((hF.const_mul _).sub hP) hR
  intro U
  change a i * (S.density β U V * F U) - S.density β U V * P i U ≤ S.density β U V * R U
  simpa only [smul_eq_mul, mul_sub, mul_left_comm] using
    mul_le_mul_of_nonneg_left (bound i U) (h.positive U V)

/-- The mass of outputs with a specified directional deficit is controlled by
the single fine envelope integral, independently of the number of modes. -/
theorem observed_fourier_floor_event {c f : Side} {G : Gauge} {ι : Type*}
    (S : StepData c f) (β : ℝ) (h : S.IsKernel β G)
    (F R : Config G f → ℝ) (P : ι → Config G f → ℝ) (a : ι → ℝ)
    (hf : Integrable F (prior G f)) (hr : Integrable R (prior G f))
    (hp : ∀ i, Integrable (P i) (prior G f)) (hR : ∀ U, 0 ≤ R U)
    (bound : ∀ i U, a i * F U - P i U ≤ R U)
    (select : Config G c → ι) (A : Set (Config G c)) (hA : MeasurableSet A) (t : ℝ)
    (bad : ∀ V ∈ A, t * S.push β (fun U => |F U|) V ≤
      a (select V) * S.push β F V - S.push β (P (select V)) V) :
    t * (∫ V in A, S.push β (fun U => |F U|) V ∂prior G c) ≤ ∫ U, R U ∂prior G f := by
  rw [← integral_const_mul, ← S.push_integral h R hr]
  have hB := S.push_integrable h _ hf.abs
  have hE := S.push_integrable h R hr
  apply le_trans (setIntegral_mono_on (hB.const_mul t).integrableOn hE.integrableOn hA
    (fun V hv => (bad V hv).trans
      (observed_fourier_floor S β h F R P a hf hr hp bound select V)))
  apply setIntegral_le_integral hE
  exact Filter.Eventually.of_forall fun V =>
    integral_nonneg fun U => mul_nonneg (h.positive U V) (hR U)

#print axioms observed_fourier_floor
#print axioms observed_fourier_floor_event
end OctoberRecovery
