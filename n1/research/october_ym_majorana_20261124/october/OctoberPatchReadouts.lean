-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Measurable

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson
open scoped BigOperators Classical

variable (P : Patch) {C : KernelChoices} {G : Gauge}

/-- Sum a marked local frame before eliminating its shared site tag. -/
theorem patch_frame_readout (U : CoverConfig G) (F : P.Frame G → ℝ) :
    ∑ i, P.frameMass C U i * F (P.frame C U i) =
      if P.usesMin C U then F (P.selected U) else
        ((P.eligible C U).card : ℝ)⁻¹ *
          ∑ i ∈ P.eligible C U, F (P.frame C U i) := by
  classical
  by_cases h : P.usesMin C U
  · have hc : (Fintype.card P.FrameTag : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [Patch.frameMass, Patch.frame, if_pos h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · rw [if_neg h, Finset.mul_sum]
    simp only [Patch.frameMass, if_neg h, ite_mul, zero_mul, ← Finset.sum_filter]
    simp

/-- The actual bond predictor has one common value on its minimizing branch.
The patch weights on the other branch remain at their original offsets. -/
theorem patch_predictor_readout (Y : P.Connector G) (F : G.El → ℝ) :
    ∑ i, P.predictorMass C Y i * F (P.predict C Y i) =
      if P.usesBest C Y then F (P.best Y) else ∑ i, P.weight i * F (Y i) := by
  classical
  by_cases h : P.usesBest C Y
  · have hc : (Fintype.card P.Points : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [Patch.predictorMass, Patch.predict, if_pos h, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · simp only [Patch.predictorMass, Patch.predict, if_neg h]

theorem recovered_frameMass_sum (h : P.Branches C G) (U : CoverConfig G) :
    ∑ i, P.frameMass C U i = 1 := by
  classical
  have hc : ((P.eligible C U).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (h.axial_exists U)).ne'
  simpa [hc, nsmul_eq_mul] using patch_frame_readout P (C := C) U (fun _ => 1)

theorem recovered_predictorMass_sum (Y : P.Connector G) :
    ∑ i, P.predictorMass C Y i = 1 := by
  simpa only [mul_one, P.weight_sum, ite_self] using patch_predictor_readout P (C := C) Y (fun _ => 1)

#print axioms patch_frame_readout
#print axioms patch_predictor_readout
#print axioms recovered_frameMass_sum
#print axioms recovered_predictorMass_sum
end OctoberRecovery
