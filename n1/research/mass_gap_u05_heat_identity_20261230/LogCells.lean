import ThermalWords.ExactCells
import ThermalWords.FarLinks

/-! A site decomposition of the exact scalar on the gauge support, independent of any choice of smooth eigenvectors. -/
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
variable {d k l : ℕ} {x : Site n} {V : Config n} {β' : ℝ}

def logCell (u : ℝ) (x : Site n) (U : Config n) :=
  u/2 * absoluteCell x U + atSite x (upperTail u U)

theorem total_log (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (u : ℝ) :
    (∑ x, logCell u x U) = Real.log (scalar U u) := by
  simp only [logCell,Finset.sum_add_distrib,← Finset.mul_sum,absoluteCell,total_sites]
  rw [trace_polarity s,upperTail,trace_spec (actual_wilson_hermitian U),
    Complex.ofReal_re,Complex.ofReal_re,log_scalar hn]
  rfl

theorem logCell_error (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u) (x : Site n) (d : ℕ) :
    |logCell u x U - u/2 * cutCell d x U| ≤
      24*u * radius^(d+1) + 6*Real.exp (-u) := by
  rw [logCell,add_sub_right_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_sub_comm,abs_of_nonneg (by positivity : 0 ≤ u/2)]
  refine add_le_add ((mul_le_mul_of_nonneg_left (cell_error s x d)
    (by positivity : 0 ≤ u/2)).trans_eq ?_) ((atSite_bound _ _).trans
      ((mul_le_mul_of_nonneg_left (tail_norm s hu) (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_))
  all_goals ring

theorem logCell_decay (s : gaugeDensity β U ≠ 0) (v : gaugeDensity β' V ≠ 0)
    (e : sameBall l x U V) (hu : 0 ≤ u) :
    |logCell u x U - logCell u x V| ≤ 48*u * radius^(l+1) + 12*Real.exp (-u) := by
  have a := logCell_error s hu x l
  rw [cut_local e] at a
  have b := logCell_error v hu x l
  rw [abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans ((add_le_add a b).trans_eq (by ring))

#print axioms ThermalWords.logCell
#print axioms ThermalWords.total_log
#print axioms ThermalWords.logCell_error
#print axioms ThermalWords.logCell_decay

end ThermalWords
end
