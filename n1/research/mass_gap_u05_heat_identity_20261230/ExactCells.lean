import ThermalWords.LocalTrace

/-! The exact absolute-value density is exponentially insensitive to arbitrary admissible changes outside an l-step torus neighborhood. -/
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

def absoluteCell (x : Site n) (U : Config n) :=
  atSite x (wilsonH U * polarity (wilsonH U))

theorem cell_error (s : gaugeDensity β U ≠ 0) (x : Site n) (d : ℕ) :
    |cutCell d x U - absoluteCell x U| ≤ 48 * radius^(d+1) := by
  rw [← polynomial_cell,absoluteCell,← map_sub]
  refine (atSite_bound _ _).trans ((mul_le_mul_of_nonneg_left (polynomial_bound s d)
    (by norm_num : (0:ℝ) ≤ 12)).trans_eq ?_)
  ring

theorem absolute_decay (s : gaugeDensity β U ≠ 0) (v : gaugeDensity β' V ≠ 0)
    (e : sameBall l x U V) :
    |absoluteCell x U - absoluteCell x V| ≤ 96 * radius^(l+1) := by
  have a := cell_error s x l
  rw [cut_local e,abs_sub_comm] at a
  exact (abs_sub_le _ (cutCell l x V) _).trans
    ((add_le_add a (cell_error v x l)).trans_eq (by ring))

def upperTail (u : ℝ) (U : Config n) :=
  spec (actual_wilson_hermitian U).eigenvectorUnitary.val
    (fun i => remLog ((actual_wilson_hermitian U).eigenvalues i) u)

theorem tail_norm (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u) :
    ‖upperTail u U‖ ≤ Real.exp (-u)/2 := by
  apply spec_bound _ (by positivity)
  intro i
  rw [abs_of_nonneg (rem_nonneg _ _)]
  exact rem_bound (admitted_gap s i) hu

#print axioms ThermalWords.absoluteCell
#print axioms ThermalWords.cell_error
#print axioms ThermalWords.absolute_decay
#print axioms ThermalWords.upperTail
#print axioms ThermalWords.tail_norm

end ThermalWords
end
