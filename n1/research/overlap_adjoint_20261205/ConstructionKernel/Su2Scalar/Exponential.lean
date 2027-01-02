import Su2Scalar.Power

/-! The exponential identity on the open contraction ball follows by a zero derivative. It does not impose a smallness bound on the determinant itself. -/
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

theorem constant_deriv {f : ℂ → ℂ} {R : ℝ} (h : ∀ z : ℂ, ‖z‖ < R → HasDerivAt f 0 z)
    {x y : ℂ} (hx : ‖x‖ < R) (hy : ‖y‖ < R) : f x = f y := by
  have hh (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) R) : HasFDerivAt f (0 : ℂ →L[ℂ] ℂ) z := by
    rw [Metric.mem_ball,dist_zero_right] at hz
    convert (h z hz).hasFDerivAt using 1
    ext
    simp
  apply (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero
    (𝕜:=ℂ) (fun z hz => (hh z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hh z hz).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffOn z hz))
  · rwa [Metric.mem_ball,dist_zero_right]
  · rwa [Metric.mem_ball,dist_zero_right]

theorem det_series (A : Matrix I I ℂ) (h : ‖A‖ < 1) :
    Complex.exp (-series A 1) = (1-A).det := by
  let R := 1 + (1 - ‖A‖)
  have hr : 1 < R := by unfold R; linarith
  have hp : 0 < R := by linarith
  have hb : R * ‖A‖ < 1 := by
    unfold R
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]
  let f := fun z : ℂ => (1-z • A).det * Complex.exp (series A z)
  have hf (z : ℂ) (hz : ‖z‖ < R) : HasDerivAt f 0 z := by
    have hn : ‖z • A‖ < 1 := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right hz.le (norm_nonneg A)).trans_lt hb
    have hu : IsUnit (1-z • A) := (Units.oneSub _ hn).isUnit
    have hd := (det_jacobi A z hu).mul (series_deriv A hp hb hz).cexp
    convert hd using 1
    ring
  have he := constant_deriv hf (x:=1) (y:=0) (by rwa [norm_one]) (by rwa [norm_zero])
  have hs : series A 0 = 0 := by simp [series,logTerm]
  simp only [f,one_smul,zero_smul,sub_zero,Matrix.det_one,hs,Complex.exp_zero,one_mul] at he
  rw [Complex.exp_neg]
  exact (eq_inv_of_mul_eq_one_left he).symm

end XuGap.Su2Construction.Scalar
end
