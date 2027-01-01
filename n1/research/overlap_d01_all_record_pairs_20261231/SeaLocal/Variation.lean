import SeaLocal.Piece

/-! Two terms in the common-divisor comparison, with arbitrary fixed rows. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y)
variable (h : x ≤ y) (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include ax ay h px py

theorem block_transfer (f k : Row n) (hc : c ∈ spectrumRows U) :
    ‖sliced U x f (partnerRow k) c‖ ≤
      (vacuum U y).re * speed U y (dual f) c * component U (dual k) c := by
  rw [vacuum_line ax,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg px]
  apply le_trans (mul_le_mul_of_nonneg_left (block_bound ax _ _ _) px)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (speed_transfer ax h px py ay.2.2 _ hc) (norm_nonneg _)

theorem block_difference (f k : Row n) (hc : c ∈ spectrumRows U) :
    ‖sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c‖ ≤
      ((vacuum U y).re - (vacuum U x).re) *
        (speed U y (dual f) c * component U (dual k) c) +
      (y-x)*((vacuum U y).re * speed U y (dual f) c * speed U y (dual k) c) := by
  have e : sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c =
      -(((vacuum U y).re - (vacuum U x).re : ℝ):ℂ) * piece U (center U y) f (partnerRow k) c +
      ((y-x:ℝ):ℂ) * ((vacuum U x).re * piece U (center U x * center U y) f (partnerRow k) c) := by
    rw [vacuum_line ax,vacuum_line ay,Complex.ofReal_sub,← mul_assoc,
      mul_comm ((y-x:ℝ):ℂ) _,mul_assoc,← block_change ax ay]
    ring
  have d := sub_nonneg.mpr (pf_mono U ax.1 ax.2.1.le h px py)
  rw [e]
  apply le_trans (norm_add_le _ _)
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg d,
    Real.norm_of_nonneg (sub_nonneg.mpr h),Real.norm_of_nonneg px]
  apply add_le_add (mul_le_mul_of_nonneg_left (block_bound ay _ _ _) d)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
  apply le_trans (mul_le_mul_of_nonneg_left (double_bound ax ay _ _ _) px)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (speed_transfer ax h px py ay.2.2 _ hc) (norm_nonneg _)

#print axioms XuGap.SeaLocal.block_transfer
#print axioms XuGap.SeaLocal.block_difference

end XuGap.SeaLocal
