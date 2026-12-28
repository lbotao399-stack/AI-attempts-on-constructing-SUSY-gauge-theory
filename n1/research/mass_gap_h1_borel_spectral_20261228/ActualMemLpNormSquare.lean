import Mathlib.MeasureTheory.Function.ContinuousMapDense
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap

theorem memLp_two_norm_square {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℂ) (hf : MemLp f 2 μ) : ‖hf.toLp f‖^2 = ∫ p, ‖f p‖^2 ∂μ := by
  rw [Lp.norm_toLp,hf.eLpNorm_eq_integral_rpow_norm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ∞)]
  have hn : 0 ≤ ∫ p, ‖f p‖^2 ∂μ := integral_nonneg fun p => sq_nonneg _
  simp only [ENNReal.toReal_ofNat,Real.rpow_natCast,ENNReal.toReal_ofReal (Real.rpow_nonneg hn _)]
  rw [show (2:ℝ)⁻¹ = 1/2 by norm_num,← Real.sqrt_eq_rpow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  ]
  convert Real.sq_sqrt hn using 1
  norm_num

#print axioms XuGap.memLp_two_norm_square
end XuGap
