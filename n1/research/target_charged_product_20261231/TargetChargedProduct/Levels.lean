import TargetShortDistance.Running

/-! The reference inverse coupling and length on an arbitrary increasing schedule. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

def gaugeSlope : ℝ := 11 / (3 * Real.pi^2)

theorem gauge_pos : 0 < gaugeSlope := by unfold gaugeSlope; positivity

def referenceSize (s : Scales) (x : ℝ) (n : ℕ) : ℝ :=
  x + gaugeSlope * Real.log (s.r 0 / s.r n)

theorem length_limit (s : Scales) : Tendsto (logSize s) atTop atTop := by
  have t : Tendsto s.r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨s.zero,Eventually.of_forall s.pos⟩
  exact Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp t)

theorem length_ratio (s : Scales) (n : ℕ) :
    Real.log (s.r 0 / s.r n) = Real.log (s.r 0) + logSize s n := by
  rw [Real.log_div (s.pos _).ne' (s.pos _).ne',logSize,Real.log_inv,sub_eq_add_neg]

theorem linear_size (s : Scales) (x : ℝ) (n : ℕ) :
    referenceSize s x n = gaugeSlope * logSize s n + (x + gaugeSlope * Real.log (s.r 0)) := by
  rw [referenceSize,length_ratio]
  ring

theorem size_limit (s : Scales) (x : ℝ) : Tendsto (referenceSize s x) atTop atTop := by
  simp_rw [show referenceSize s x = fun n => gaugeSlope * logSize s n +
    (x + gaugeSlope * Real.log (s.r 0)) from funext (linear_size s x)]
  exact tendsto_atTop_add_const_right _ _ ((length_limit s).const_mul_atTop gauge_pos)

theorem size_slow (s : Scales) (x : ℝ) (k : ℕ) :
    Tendsto (fun n => Real.log (referenceSize s x n)^k / logSize s n) atTop (𝓝 0) := by
  let b := x + gaugeSlope * Real.log (s.r 0)
  have t := (Real.tendsto_pow_log_div_mul_add_atTop gaugeSlope⁻¹
    (-gaugeSlope⁻¹ * b) k (inv_ne_zero gauge_pos.ne')).comp (size_limit s x)
  refine t.congr fun n => ?_
  simp only [Function.comp_apply]
  have hh : gaugeSlope⁻¹ * referenceSize s x n + -gaugeSlope⁻¹ * b = logSize s n := by
    rw [linear_size]
    change gaugeSlope⁻¹ * (gaugeSlope * logSize s n + b) + _ = _
    field_simp [gauge_pos.ne']
    ring
  rw [hh]

end
end TargetReconstruction.ShortTest.Charged
