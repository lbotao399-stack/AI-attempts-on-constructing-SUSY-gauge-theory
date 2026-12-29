import XuGap.ActualU1PolarityConvergenceU01
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of the literal Wilson sign series on the open norm ball

The radius follows from the existing coefficient estimates. The Banach
algebra argument uses no spectral coordinates or simplicity assumption.
-/

noncomputable section
open scoped ENNReal NNReal Matrix Matrix.L2OpNorm
open Filter XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolarityConvergenceU01
namespace XuGap.Measured

variable (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def wilsonSeries := FormalMultilinearSeries.ofScalars A (fun k => (signCoeff k : ℂ))

omit [CompleteSpace A] in
theorem series_radius : 1 ≤ (wilsonSeries A).radius := by
  have h := (wilsonSeries A).le_radius_of_eventually_le (r := (1 : ℝ≥0)) 1
  rw [ENNReal.coe_one] at h
  apply h
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [NNReal.coe_one,one_pow,mul_one,wilsonSeries]
  apply (FormalMultilinearSeries.ofScalars_norm_le _ _ _ hk).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signCoeff_nonneg k)]
  exact signCoeff_le_one k

theorem series_analytic {x : A} (h : ‖x‖ < 1) :
    AnalyticAt ℂ (fun y : A => ∑' k, (signCoeff k : ℂ) • y^k) x := by
  have hp := (wilsonSeries A).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one (series_radius A))
  have hx : x ∈ EMetric.ball (0 : A) (wilsonSeries A).radius := by
    apply lt_of_lt_of_le _ (series_radius A)
    rw [edist_dist,dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr h
  rw [← FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  exact hp.analyticAt_of_mem hx

#print axioms XuGap.Measured.wilsonSeries
#print axioms XuGap.Measured.series_radius
#print axioms XuGap.Measured.series_analytic

end XuGap.Measured
