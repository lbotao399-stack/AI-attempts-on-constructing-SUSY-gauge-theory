-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Push
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open MeasureTheory YM YM.RG YM.Lattice YM.Wilson

/-- Two independent original October transitions preserve the spin-order test.
    The four densities include their unnormalized fine vacuum or cofactor. -/
theorem projected_ward_order {c f : Side} {G : Gauge} (T : StepData c f) (β : ℝ)
    (h : T.IsKernel β G) (pPlus pMinus excessPlus excessMinus : Config G f → ℝ)
    (hp : Integrable pPlus (prior G f)) (hm : Integrable pMinus (prior G f))
    (he : Integrable excessPlus (prior G f)) (hf : Integrable excessMinus (prior G f))
    (hPlus : (∫ U, pPlus U ∂prior G f) < 0)
    (hMinus : (∫ U, pMinus U ∂prior G f) < 0) :
    0 < (∫ V : Config G c × Config G c,
      T.push β pPlus V.1 * T.push β excessMinus V.2 -
      T.push β pMinus V.1 * T.push β excessPlus V.2 ∂(prior G c).prod (prior G c)) ↔
      (∫ U, excessPlus U ∂prior G f) / (∫ U, pPlus U ∂prior G f) <
      (∫ U, excessMinus U ∂prior G f) / (∫ U, pMinus U ∂prior G f) := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasure (prior G c) := by infer_instance
  letI : SigmaFinite (prior G c) := IsFiniteMeasure.toSigmaFinite _
  rw [integral_sub ((StepData.push_integrable h _ hp).mul_prod (StepData.push_integrable h _ hf))
      ((StepData.push_integrable h _ hm).mul_prod (StepData.push_integrable h _ he))]
  rw [integral_prod_mul, integral_prod_mul, StepData.push_integral h _ hp,
      StepData.push_integral h _ hf, StepData.push_integral h _ hm,
      StepData.push_integral h _ he, sub_pos]
  have hh : (-(∫ U, excessPlus U ∂prior G f)) / (-(∫ U, pPlus U ∂prior G f)) <
      (-(∫ U, excessMinus U ∂prior G f)) / (-(∫ U, pMinus U ∂prior G f)) ↔
      (-(∫ U, excessPlus U ∂prior G f)) * (-(∫ U, pMinus U ∂prior G f)) <
      (-(∫ U, excessMinus U ∂prior G f)) * (-(∫ U, pPlus U ∂prior G f)) :=
    div_lt_div_iff₀ (neg_pos.mpr hPlus) (neg_pos.mpr hMinus)
  simpa [mul_comm] using hh.symm

#print axioms projected_ward_order
end OctoberRecovery
