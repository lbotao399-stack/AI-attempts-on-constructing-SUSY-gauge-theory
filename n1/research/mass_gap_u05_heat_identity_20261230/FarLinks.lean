import ThermalWords.ModeLocality
import ThermalWords.Density

/-! Volume- and truncation-independent exponential locality of each approximating action density on the admitted gauge set. -/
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

theorem cut_decay (s : gaugeDensity β U ≠ 0) (v : gaugeDensity β' V ≠ 0)
    (e : sameBall l x U V) (d : ℕ) :
    |cutCell d x U - cutCell d x V| ≤ 384 * radius^(l+1) := by
  rw [cutCell,cutCell,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  simp only [← Finset.sum_sub_distrib,← mul_sub]
  have a := weighted_bound (by unfold radius; positivity) d (mode_pair s v e)
  linarith

theorem action_decay (s : gaugeDensity β U ≠ 0) (v : gaugeDensity β' V ≠ 0)
    (e : sameBall l x U V) (hl : 1 ≤ l) (b c : ℝ) (hu : 0 ≤ u) (d : ℕ) :
    |actionCell b c u d x U - actionCell b c u d x V| ≤ 192 * u * radius^(l+1) := by
  rw [actionCell,actionCell,square_local (e.shrink hl),add_sub_add_left_eq_sub,
    ← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ u/2)]
  exact (mul_le_mul_of_nonneg_left (cut_decay s v e d) (by positivity : 0 ≤ u/2)).trans_eq
    (by ring)

#print axioms ThermalWords.cut_decay
#print axioms ThermalWords.action_decay

end ThermalWords
end
