import ThermalWords.TraceCut
import ThermalWords.Action

/-! A uniform estimate on the admitted support for the logarithm of the change of weight. The bound is linear in the number of pairs. -/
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
variable {β' : ℝ}

def actionCut (β β' u : ℝ) (d : ℕ) (U : Config n) :=
  (β' - β) * plaquetteTotal U + u/2 * traceCut d U

def logBudget (n d : ℕ) (u : ℝ) :=
  (pairCount n:ℝ) * (Real.exp (-u) + 4*u*radius^(d+1))

theorem error_action (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u)
    (β' : ℝ) (d : ℕ) :
    |actionChange β β' u U - actionCut β β' u d U| ≤ logBudget n d u := by
  rw [actionChange,actionCut,add_sub_add_left_eq_sub,log_scalar hn,
    add_sub_right_comm,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ u/2),abs_sub_comm,
    abs_of_nonneg (rem_le s hu).1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (traceCut_error s d)
    (by positivity : 0 ≤ u/2)) (rem_le s hu).2).trans_eq ?_
  unfold logBudget
  ring

theorem budget_nonneg (n d : ℕ) (hu : 0 ≤ u) : 0 ≤ logBudget n d u := by
  unfold logBudget radius
  positivity

#print axioms ThermalWords.actionCut
#print axioms ThermalWords.logBudget
#print axioms ThermalWords.error_action
#print axioms ThermalWords.budget_nonneg

end ThermalWords
end
