import BoundaryWords.Resolution
import BoundaryWords.UnionBound
import BoundaryWords.VacuumChord

/-! The positive mass response both controls and is controlled by the fraction of vacuum lost at zero mass. Only the reverse inequality uses the slot count. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder

def slotsCost (n : ℕ) := 4 * (Fintype.card (Slot n):ℝ)

theorem trace_cost (he : Even n) (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    1-‖vacuum U 0‖/‖vacuum U m‖ ≤ massReading m U ∧
    massReading m U ≤ slotsCost n * (1-‖vacuum U 0‖/‖vacuum U m‖) := by
  have z := norm_pos_iff.mpr (vacuum_massive_nonzero β U h m p b (by
    rw [charge_orientation he]; norm_num))
  have q := (div_le_one z).mpr (vacuum_increasing he h le_rfl p.le b)
  have a := fourth_loss (div_nonneg (norm_nonneg _) z.le) q
  have g (i : Slot n) := occupied_window p (eigen_window h i)
  rw [mass_spectrum h p b]
  constructor
  · exact a.1.trans (by rw [← fraction_product he h p b]; exact missing g _)
  · have d := a.2
    rw [← fraction_product he h p b] at d
    apply (Finset.sum_le_sum fun i hi => (each_missing g Finset.univ hi).trans d).trans
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,slotsCost]
    exact le_of_eq (by ring)

theorem trace_nonnegative (h : gaugeDensity β U ≠ 0) (p : 0 < m) (b : m ≤ 1) :
    0 ≤ massReading m U := by
  rw [mass_spectrum h p b]
  exact Finset.sum_nonneg fun i _ => (occupied_window p (eigen_window h i)).1

#print axioms BoundaryWords.slotsCost
#print axioms BoundaryWords.trace_cost
#print axioms BoundaryWords.trace_nonnegative

end BoundaryWords
end
