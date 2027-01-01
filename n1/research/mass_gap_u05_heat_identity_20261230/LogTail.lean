import ThermalWords.Sharp
import ThermalWords.Partition

/-! Separate the extensive ground-state term from a one-sided thermal remainder before taking the trace. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU1SignScalarU01

def remLog (x u : ℝ) := Real.log (Real.exp (-2*u*|x|)+1) / 2

theorem split_log (x u : ℝ) :
    halfLog x u = u/2 * x + u/2 * |x| + remLog x u := by
  unfold halfLog remLog
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have e : Real.exp (2*u*x) + 1 =
        Real.exp (2*u*x) * (Real.exp (-2*u*x) + 1) := by
      rw [mul_add,← Real.exp_add,show 2*u*x+ -2*u*x = 0 by ring,Real.exp_zero,mul_one,add_comm]
    rw [e,Real.log_mul (by positivity) (by positivity),Real.log_exp]
    ring
  · rw [abs_of_nonpos h,show -2*u* -x = 2*u*x by ring]
    ring

theorem rem_nonneg (x u : ℝ) : 0 ≤ remLog x u :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_left (Real.exp_pos _).le)) (by norm_num)

theorem rem_bound {x : ℝ} (h : 1/4 ≤ x^2) (hu : 0 ≤ u) :
    remLog x u ≤ Real.exp (-u) / 2 := by
  have he : 1/2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
  have ht : -2*u*|x| ≤ -u := by nlinarith
  have a := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-2*u*|x|)+1 by positivity)
  rw [add_sub_cancel_right] at a
  exact div_le_div_of_nonneg_right (a.trans (Real.exp_le_exp.mpr ht)) (by norm_num)

#print axioms ThermalWords.remLog
#print axioms ThermalWords.split_log
#print axioms ThermalWords.rem_nonneg
#print axioms ThermalWords.rem_bound

end ThermalWords
end
