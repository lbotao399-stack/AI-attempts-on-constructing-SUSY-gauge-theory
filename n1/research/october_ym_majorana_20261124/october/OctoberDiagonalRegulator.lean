-- SPDX-License-Identifier: Apache-2.0
import OctoberRegulatedGrid

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Wilson YM.Stationary Filter
open scoped Topology

/-- Recover the logarithmic coefficient along a single sequence of finite
    volumes and positive real regulators with quantified momentum resolution. -/
theorem diagonal_regulated_log {G : Gauge} (hG : G.Simple)
    (n : ℕ → Side) (p : ℕ → Clip) (R : ℕ → PathData G) (μ : ℕ → ℝ) (i : ℕ → G.ColorIndex)
    (peak : ∀ q j, j ≤ 4 → SameJet j (mainTerm (p q) (R q) ∘ (represent (n:=n q))) (energy ∘ represent))
    (positive : ∀ q, 0 < μ q) (vanish : Tendsto μ atTop (𝓝 0))
    (resolved : Tendsto (fun q => ((n q).val:ℝ)^2*(μ q)^8*Real.log (μ q)⁻¹) atTop atTop)
    (side : ∀ᶠ q in atTop, 4 ≤ (n q).val) :
    let P := fun q => PoleTest (n:=n q) (p q) (R q) (μ q)
    let sample := fun q => ((transverseMode (P q) (i q) 2 - 2*transverseMode (P q) (i q) 1 +
      transverseMode (P q) (i q) 0) / ((2*Real.pi/(n q).val:ℝ):ℂ)^2).re
    Tendsto (fun q => sample q / Real.log (μ q)⁻¹) atTop (𝓝 (-G.slopeConstant)) := by
  intro P sample
  obtain ⟨B,D,_,_,finite⟩ := finite_regulated_log hG
  have growth := Real.tendsto_log_atTop.comp
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨vanish,Eventually.of_forall positive⟩))
  have small := vanish.eventually (gt_mem_nhds zero_lt_one)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (by simpa only [zero_add] using (growth.const_div_atTop B).add (resolved.const_div_atTop D))
  filter_upwards [growth.eventually_gt_atTop 0,small,side] with q logpos mass sideq
  have bound := finite (n q) (p q) (R q) (peak q) (μ q) (positive q) mass.le (i q) sideq
  change |sample q+G.slopeConstant*Real.log (μ q)⁻¹| ≤ _ at bound
  change 0 < Real.log (μ q)⁻¹ at logpos
  rw [Real.dist_eq,sub_neg_eq_add,div_add' _ _ _ logpos.ne',abs_div,abs_of_pos logpos]
  have scaled := div_le_div_of_nonneg_right bound logpos.le
  apply scaled.trans_eq
  rw [add_div,div_div]
  rfl

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.diagonal_regulated_log
