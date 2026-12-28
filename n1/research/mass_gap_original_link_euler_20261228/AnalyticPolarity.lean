import XuGap.ActualU1AdmittedPolarityU01
import XuGap.PathCalculus
import Mathlib.Analysis.Analytic.OfScalars

/-!
# The literal overlap power series

A local Fréchet derivative in the operator norm on the *open* unit
slack ball. We do not differentiate the radial continuous extension.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {X : Type*} [TopologicalSpace X] {p : ℝ × X}
open ActualU1PolarityConvergenceU01 FormalMultilinearSeries
open scoped NNReal ENNReal
variable {n : ℕ} [NeZero n]

def polarExpansion (n : ℕ) : FormalMultilinearSeries ℂ (Op n) (Op n) :=
  ofScalars (Op n) (fun k => (signCoeff k : ℂ))

theorem polarExpansion_radius (n : ℕ) [NeZero n] : 1 ≤ (polarExpansion n).radius := by
  have h := (polarExpansion n).le_radius_of_bound 1 (r := 1) (by
    intro k
    rw [polarExpansion,ofScalars_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (signCoeff_nonneg k)]
    simpa using signCoeff_le_one k)
  simpa using h

theorem overlapSeries_analytic (W : Op n) (hw : ‖W‖ < 1) :
    AnalyticAt ℂ (fun T : Op n => ∑' k : ℕ, (signCoeff k : ℂ) • T ^ k) W := by
  rw [← FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  refine ((polarExpansion n).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le (polarExpansion_radius n))).analyticAt_of_mem ?_
  rw [EMetric.mem_ball,edist_dist,dist_zero_right]
  apply lt_of_lt_of_le _ (polarExpansion_radius n)
  simpa using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hw

theorem overlapSeries_C1 (W : Op n) (hw : ‖W‖ < 1) :
    ContDiffAt ℝ 1 (fun T : Op n => ∑' k : ℕ, (signCoeff k : ℂ) • T ^ k) W :=
  ((overlapSeries_analytic W hw).restrictScalars (𝕜 := ℝ)).contDiffAt

omit [NeZero n] in
theorem PathC1.viaSlack {H : ℝ × X → Op n} (h : PathC1 H p) :
    PathC1 (fun z => slack (H z)) p :=
  (pathC1_const (1 : Op n)).sub ((pathC1_const ((1/256 : ℂ))).smul (pathC1_pow h 2))

theorem PathC1.viaPolarity {H : ℝ × X → Op n} (h : PathC1 H p) (hw : ‖slack (H p)‖ < 1) :
    PathC1 (fun z => polarity (H z)) p :=
  ((pathC1_const (1/16 : ℂ)).smul h).mul (h.viaSlack.smooth (overlapSeries_C1 _ hw))

end XuGap

#print axioms XuGap.polarExpansion_radius
#print axioms XuGap.overlapSeries_analytic
#print axioms XuGap.overlapSeries_C1
#print axioms XuGap.PathC1.viaSlack
#print axioms XuGap.PathC1.viaPolarity
