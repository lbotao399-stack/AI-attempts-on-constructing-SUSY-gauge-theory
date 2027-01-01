import XuGap.WardGramRelative
import Su2Construction.Definitions

/-! The vacuum-relative Gram estimate on the entire unbounded interval
m ≥ μ, 0 < μ ≤ 1. Above one, the second unitary changes sign.
No bound on the inverse is used at mass zero. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero

variable (r : FixedRegulator) (U : r.gaugeConfig) (m μ : ℝ)
  (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem high_inverse (hm : 1 ≤ m) : ‖(kernel U m)⁻¹‖ ≤ 1 := by
  have hu := kernel_unit r.beta U m r.geometry.even ha (by linarith)
  have hq : star (-WardGram.second U) * (-WardGram.second U) = 1 := by
    rw [star_neg,neg_mul_neg,second_unit r.beta U ha]
  have h := two_lower _ _ (kernel U m)⁻¹ (first_unit _) hq
    (a := (1+m)/2) (b := (m-1)/2) (by linarith) (by linarith)
  rw [smul_neg,← neg_smul,← Complex.ofReal_neg,show -((m-1)/2) = (1-m)/2 by ring,
    ← pencil,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    norm_one,show (1+m)/2 - (m-1)/2 = 1 by ring,one_mul] at h
  exact h

theorem interval_inverse (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m) :
    ‖(kernel U m)⁻¹‖ ≤ μ⁻¹ := by
  rcases le_total m 1 with h|h
  · exact (inverse_bound r.beta U m r.geometry.even ha (hp.trans_le hm) h).trans (inv_anti₀ hp hm)
  exact (high_inverse r U m ha h).trans (one_le_inv₀ hp |>.mpr ht)

theorem interval_word (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    {k : ℕ} (f : Fin k → r.slots → ℂ) :
    ‖fieldWord U m k f‖ ≤ ‖vacuum U m‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)) := by
  have h := solved_uniform (kernel U m) (orderRows f) (slot_even _)
    (skew_majorana r.beta U m ha) (kernel_unit r.beta U m r.geometry.even ha (hp.trans_le hm))
    (interval_inverse r U m μ ha hp ht hm)
  simp only [orderRows,len_order] at h
  exact h

end XuGap.Su2Construction
end
