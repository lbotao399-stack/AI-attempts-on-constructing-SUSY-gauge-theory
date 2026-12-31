import BoundaryWords.TraceMeasure
import BoundaryWords.PartitionChord

/-! All estimates integrate against the same positive-mass law. The pointwise singular sharp reading never appears in a denominator. -/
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

theorem pressure_bounds (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) (U : Config n) :
    seaDensity β m U - seaDensity β 0 U ≤ pressureDensity β m U ∧
    pressureDensity β m U ≤ slotsCost n * (seaDensity β m U - seaDensity β 0 U) := by
  by_cases h : gaugeDensity β U = 0
  · simp [pressureDensity,seaDensity,h]
  have u : vacuum U m ≠ 0 :=
    vacuum_massive_nonzero β U h m p b (by rw [charge_orientation he]; norm_num)
  have eq : seaDensity β m U - seaDensity β 0 U =
      seaDensity β m U * (1-‖vacuum U 0‖/‖vacuum U m‖) := by
    rw [mul_sub,mul_one,seaDensity,mul_assoc,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr u)]
    rfl
  rw [eq,mul_left_comm (slotsCost n)]
  have z := trace_cost he h p b
  exact ⟨mul_le_mul_of_nonneg_left z.1 (sea_pos _ _ _),
    mul_le_mul_of_nonneg_left z.2 (sea_pos _ _ _)⟩

theorem pressure_nonneg (p : 0 < m) (b : m ≤ 1) (β : ℝ) (U : Config n) :
    0 ≤ pressureDensity β m U := by
  by_cases h : gaugeDensity β U = 0
  · simp [pressureDensity,seaDensity,h]
  exact mul_nonneg (sea_pos _ _ _) (trace_nonnegative h p b)

theorem pressure_int (he : Even n) (p : 0 < m) (b : m ≤ 1) (β : ℝ) :
    Integrable (pressureDensity β m) (linkMeasure n) := by
  apply Integrable.mono' (((sea_integrable n β m).sub (sea_integrable n β 0)).const_mul
    (slotsCost n)) (pressure_measurable _ _ _).aestronglyMeasurable
  exact Eventually.of_forall fun U => by
    rw [Real.norm_eq_abs,abs_of_nonneg (pressure_nonneg p b β U)]
    exact (pressure_bounds he p b β U).2

#print axioms BoundaryWords.pressure_bounds
#print axioms BoundaryWords.pressure_nonneg
#print axioms BoundaryWords.pressure_int

end BoundaryWords
end
