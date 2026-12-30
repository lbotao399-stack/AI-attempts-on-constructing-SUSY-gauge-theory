import SeaIsotropy.Offset

/-! Factor the signed difference through the left energy at the larger mass. The right slot retains the full subtraction. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
open SeaLocal
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include ax ay

theorem commute_centers :
    Commute (center U x) (center U y) :=
  central ay _ (central ax _ (Commute.refl _)).symm

theorem paired_offset (f k : Row n) (c : ℝ) :
    sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c =
      -⟪act (star (center U y)) (act (heightProjection U c) (dual f)),
        offset U x y (act (heightProjection U c) (dual k))⟫_ℂ := by
  have e : sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c =
      -(((vacuum U y).re - (vacuum U x).re : ℝ):ℂ) * piece U (center U y) f (partnerRow k) c +
      ((y-x:ℝ):ℂ) * ((vacuum U x).re *
        piece U (center U x * center U y) f (partnerRow k) c) := by
    rw [vacuum_line ax,vacuum_line ay,Complex.ofReal_sub,← mul_assoc,
      mul_comm ((y-x:ℝ):ℂ) _,mul_assoc,← block_change ax ay]
    ring
  rw [e,(commute_centers ax ay).eq,block_line (energy_center ay),block_line (product_commutes ay ax),
    mate_conjugate,star_mul,apply_mul,adj_left (center U x),offset,inner_sub_right,
    inner_smul_right,inner_smul_right,Complex.ofReal_mul]
  ring

#print axioms XuGap.SeaIsotropy.commute_centers
#print axioms XuGap.SeaIsotropy.paired_offset

end XuGap.SeaIsotropy
