import TargetChargedProduct.Levels

/-! Explicit decay of the terminal error and of the inverse plateau length. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def iterLog (s : Scales) (x : ℝ) (i : ℕ) := Real.log (Real.log (referenceSize s x i))

theorem log_limit (s : Scales) (x : ℝ) :
    Tendsto (fun i => Real.log (referenceSize s x i)) atTop atTop :=
  Real.tendsto_log_atTop.comp (size_limit s x)

theorem iter_limit (s : Scales) (x : ℝ) : Tendsto (iterLog s x) atTop atTop :=
  Real.tendsto_log_atTop.comp (log_limit s x)

theorem source_decay (D : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (D * t^3) * Real.exp (-2 * t^4)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop D] with t ht hd
  rw [← Real.exp_add,Real.exp_le_exp]
  have e := mul_le_mul_of_nonneg_right hd (show 0 ≤ t^3 by positivity)
  have f : t ≤ t^4 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 4)
  linarith

theorem plateau_decay :
    Tendsto (fun t : ℝ => (Real.exp t)^2 / Real.exp (t^2)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_
    Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop 3] with t ht
  rw [pow_two,← Real.exp_add,← Real.exp_sub,Real.exp_le_exp]
  nlinarith

theorem plateau_limit (s : Scales) (x : ℝ) :
    Tendsto (fun i => Real.log (referenceSize s x i)^2 /
      Real.exp ((iterLog s x i)^2)) atTop (𝓝 0) := by
  refine (plateau_decay.comp (iter_limit s x)).congr' ?_
  filter_upwards [(log_limit s x).eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,iterLog,Real.exp_log hi]

end
end TargetReconstruction.ShortTest.Charged
