import XuGap.ActualRectIncrement
import Mathlib.Analysis.Calculus.Deriv.Slope
noncomputable section
open MeasureTheory Set Filter Topology Complex intervalIntegral Metric
open scoped Interval Real
namespace XuGap
theorem actualComplexDerivative_littleBound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℂ → V} {a : V}
    (h : ∀ ε>0, ∀ᶠ t in 𝓝 (0:ℂ), ‖f t-f 0-t • a‖≤ε*‖t‖) :
    HasDerivAt f a 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(h (ε/2) (by positivity)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht0
  have he : t≠0 := ht0
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _),zero_add,← inv_smul_smul₀ he a,← smul_sub,norm_smul,norm_inv]
  have hn : 0<‖t‖ := norm_pos_iff.mpr he
  calc
    ‖t‖⁻¹*‖f t-f 0-t • a‖ ≤ ‖t‖⁻¹*(ε/2*‖t‖) :=
      mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hn.le)
    _ = ε/2 := by field_simp [hn.ne']
    _ < ε := by linarith
#print axioms XuGap.actualComplexDerivative_littleBound
end XuGap
