import Su2Scalar.Jacobi
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise differentiation of the cyclic trace series with a geometric majorant on every smaller disk. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def logTerm (A : Matrix I I ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (z^(k+1) / (k+1:ℂ)) * (A^(k+1)).trace

def logSlope (A : Matrix I I ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ((z • A)^k * A).trace

omit [Nonempty I] in
theorem logTerm_deriv (A : Matrix I I ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt (logTerm A k) (logSlope A k z) z := by
  unfold logTerm logSlope
  have hn : (k:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  convert (((hasDerivAt_pow (k+1) z).div_const (k+1:ℂ)).mul_const
    (A^(k+1)).trace) using 1
  rw [smul_pow,smul_mul_assoc,← pow_succ,Matrix.trace_smul,smul_eq_mul,Nat.cast_add,
    Nat.cast_one,Nat.add_sub_cancel,mul_div_cancel_left₀ _ hn]

theorem slope_bound (A : Matrix I I ℂ) (k : ℕ) (z : ℂ) {q : ℝ} (h : ‖z • A‖ ≤ q) :
    ‖logSlope A k z‖ ≤ ‖(Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap‖ * (q^k * ‖A‖) := by
  apply ((Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h k)) (norm_nonneg _))

omit [Nonempty I] in
theorem slope_sum (A : Matrix I I ℂ) (z : ℂ) (h : ‖z • A‖ < 1) :
    HasSum (fun k => logSlope A k z) (((1-z • A)⁻¹ * A).trace) := by
  have hh := (hasSum_geom_series_inverse _ h).mul_right A
  rw [← Matrix.nonsing_inv_eq_ringInverse] at hh
  exact hh.mapL (Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap

def series (A : Matrix I I ℂ) (z : ℂ) := ∑' k, logTerm A k z

theorem series_deriv (A : Matrix I I ℂ) {R : ℝ} (hR : 0 < R)
    (h : R * ‖A‖ < 1) {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (series A) (((1-z • A)⁻¹ * A).trace) z := by
  have hb (u : ℂ) (hu : u ∈ Metric.ball (0:ℂ) R) : ‖u • A‖ ≤ R * ‖A‖ := by
    rw [Metric.mem_ball,dist_zero_right] at hu
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hu.le (norm_nonneg _)
  have hz' : z ∈ Metric.ball (0:ℂ) R := by rwa [Metric.mem_ball,dist_zero_right]
  rw [← (slope_sum A z ((hb z hz').trans_lt h)).tsum_eq]
  apply hasDerivAt_tsum_of_isPreconnected (g:=logTerm A) (g':=logSlope A)
    (((summable_geometric_of_lt_one (by positivity) h).mul_right ‖A‖).mul_left
      ‖(Matrix.traceLinearMap I ℂ ℂ).toContinuousLinearMap‖)
    Metric.isOpen_ball (convex_ball (0:ℂ) R).isPreconnected
    (fun k u _ => logTerm_deriv A k u) (fun k u hu => slope_bound A k u (hb u hu))
    (Metric.mem_ball_self hR) _ hz'
  simp [logTerm]
  exact summable_zero

end XuGap.Su2Construction.Scalar
end
