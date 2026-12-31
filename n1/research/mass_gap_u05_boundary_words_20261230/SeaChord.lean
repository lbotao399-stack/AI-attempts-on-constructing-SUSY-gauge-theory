import BoundaryWords.VacuumChord
import BoundaryWords.ReferenceDensity

/-! Integration preserves the chord on the original AP partition functions with no ratios at individual links. -/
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

theorem sharp_sea (he : Even n) (β : ℝ) (U : Config n) :
    (seaDensity β 0 U : ℂ) = gaugeDensity β U * vacuum U 0 := by
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  have e : 0 ≤ (vacuum U 0).re := by
    rcases vacuum_massless_nonnegative_of_orientation β U h
        (by rw [charge_orientation he]; norm_num) with v|v
    · exact v.le
    · exact v.ge
  have f : vacuum U 0 = ((vacuum U 0).re:ℂ) :=
    Complex.ext (by simp) (by simp [vacuum_im_zero β U h 0])
  rw [seaDensity,Complex.ofReal_mul]
  congr 1
  rw [f,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]

theorem sharp_total (he : Even n) (β : ℝ) :
    ∫ U, seaDensity β 0 U ∂linkMeasure n = ‖denominator (n:=n) β 0‖ := by
  have t : denominator (n:=n) β 0 =
      ((∫ U, seaDensity β 0 U ∂linkMeasure n : ℝ):ℂ) := by
    rw [denominator,← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall (fun U => (sharp_sea he β U).symm))
  rw [t,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact integral_nonneg (sea_pos β 0)

theorem chord_density (he : Even n) (p : 0 ≤ m) (b : m ≤ 1)
    (hr : 0 ≤ r) (q : r ≤ 1) (β : ℝ) (U : Config n) :
    seaDensity β (r^2*m) U - seaDensity β 0 U ≤
      r * (seaDensity β m U - seaDensity β 0 U) := by
  by_cases h : gaugeDensity β U = 0
  · simp [seaDensity,h]
  simp only [seaDensity,← mul_sub]
  rw [mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (vacuum_chord he h p b hr q)
    (gauge_density_nonnegative β U)

#print axioms BoundaryWords.sharp_sea
#print axioms BoundaryWords.sharp_total
#print axioms BoundaryWords.chord_density

end BoundaryWords
end
