import SeaHopping.Sum

/-! The original gap and upper Wilson norm put every eigenvalue in the two intervals. The sign comes from the original convergent series. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

open ActualU1AdmittedPolarityU01 ActualU1PolarityConvergenceU01

def jump (U : Config n) := skew chir (polarity (wilsonH U))

theorem low_band (adm : gaugeDensity β U ≠ 0) (j : Slot n) :
    1/2 ≤ |(actual_wilson_hermitian U).eigenvalues j| := by
  have e := hermitian_gap_from_slack _ (actual_wilson_hermitian U)
    (actual_slack_admitted β U adm) j
  exact le_of_sq_le_sq (by rw [sq_abs]; linarith) (abs_nonneg _)

theorem high_band (adm : gaugeDensity β U ≠ 0) (j : Slot n) :
    |(actual_wilson_hermitian U).eigenvalues j| ≤ 57/8 := by
  apply (eigen_abs_le_norm _ (actual_wilson_hermitian U) j).trans
  nlinarith [actual_wilson_norm_bound β U adm]

theorem wilson_jump (adm : gaugeDensity β U ≠ 0) :
    square (defect U) ≤ 1/4 * square (chir : Op n) +
      (2/9) * square (skew chir ((wilsonH U)^2)) +
      (57/8) * product (defect U) (jump U) := by
  let hh := actual_wilson_hermitian U
  let V := hh.eigenvectorUnitary
  have e := spectral_inequality chir V.val V.property.1 V.property.2
    hh.eigenvalues (low_band adm) (high_band adm)
  have he : wilsonH U = spec V.val hh.eigenvalues := hh.spectral_theorem
  rw [← he] at e
  unfold jump
  rw [actual_polarity_is_spectral_sign β U adm]
  exact e

#print axioms XuGap.SeaHopping.jump
#print axioms XuGap.SeaHopping.low_band
#print axioms XuGap.SeaHopping.high_band
#print axioms XuGap.SeaHopping.wilson_jump

end XuGap.SeaHopping
