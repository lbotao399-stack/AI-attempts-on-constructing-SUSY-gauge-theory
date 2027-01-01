import IndexTransport.Sign

/-! An exact complex sign trace for the original regulator on its own support. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {I : Type} [Fintype I] [DecidableEq I]
    {n : ℕ} [NeZero n]

theorem grade_zero (W : WilsonFrame I) : W.chir.trace = 0 := by
  have p : W.chir * W.gamma 0 * W.gamma 0 = W.chir := by
    rw [mul_assoc, W.gammaSq, mul_one]
  have q : (W.chir * W.gamma 0 * W.gamma 0).trace = -W.chir.trace := by
    rw [Matrix.trace_mul_cycle, mul_assoc, W.graded, mul_neg, ← mul_assoc,
      W.gammaSq, one_mul, Matrix.trace_neg]
  rw [p] at q
  linear_combination q / 2

theorem chir_trace (U : Config n) : (chir (n:=n)).trace = 0 :=
  grade_zero (actualWilsonFrame U)

theorem original (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U ≠ 0) :
    signIndex (wilsonH U) = (indexValue r U : ℂ) := by
  rw [← axial_index r U h, axialQ_formula, Matrix.trace_smul,
    Matrix.trace_sub, chir_trace U, smul_eq_mul]
  rw [index_slot]
  ring

end IndexTransport

#print axioms IndexTransport.grade_zero
#print axioms IndexTransport.chir_trace
#print axioms IndexTransport.original
