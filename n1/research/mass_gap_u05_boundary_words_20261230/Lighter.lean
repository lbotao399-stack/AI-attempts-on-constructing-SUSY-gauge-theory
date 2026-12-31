import BoundaryWords.PartitionChord
import BoundaryWords.ReferenceScale

/-! Decreasing an auxiliary mass by the square of a factor decreases the excess vacuum by at least the same factor. -/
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
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01

theorem partition_increasing (he : Even n) (p : 0 < t) (e : t ≤ m)
    (b : m ≤ 1) (β : ℝ) :
    ‖denominator (n:=n) β t‖ ≤ ‖denominator (n:=n) β m‖ := by
  rw [← sea_integral he p (e.trans b),← sea_integral he (p.trans_le e) b]
  apply integral_mono (sea_integrable _ _ _) (sea_integrable _ _ _)
  intro U
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  exact mul_le_mul_of_nonneg_left (vacuum_increasing he h p.le e b)
    (gauge_density_nonnegative β U)

theorem lighter (he : Even n) (p : 0 < m) (b : m ≤ 1) (hr : 0 < r)
    (q : r ≤ 1) (a : 0 < t) (e : t ≤ r^2*m) (β : ℝ) :
    ‖denominator (n:=n) β t‖ - ‖denominator (n:=n) β 0‖ ≤
      r * ‖denominator (n:=n) β m‖ := by
  have g := partition_increasing he a e
    ((mul_le_of_le_one_left p.le (pow_le_one₀ hr.le q)).trans b) β
  exact ((sub_le_sub g le_rfl).trans (partition_chord he p b hr q β)).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hr.le)

#print axioms BoundaryWords.partition_increasing
#print axioms BoundaryWords.lighter

end BoundaryWords
end
