import SeaSquare.Isometry

/-! The transformation is a contraction on physical row space without any inverse power. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
include a in
theorem lift_contraction (f : Row n) :
    ‖col (liftRow U f)‖ ≤ ‖col f‖ := by
  rw [← dual_norm,← dual_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← parseval U,← parseval U (SeaRows.dual f)]
  apply Finset.sum_le_sum
  intro c hc
  change SeaLocal.component U (SeaRows.dual (liftRow U f)) c ^ 2 ≤ _
  have z : SeaFour.rim c ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg c]⟩
  exact (area_exact a (⟨c,hc⟩ : Colour U) f).trans_le (mul_le_of_le_one_left (sq_nonneg _) z)

#print axioms XuGap.SeaSquare.lift_contraction

end XuGap.SeaSquare
