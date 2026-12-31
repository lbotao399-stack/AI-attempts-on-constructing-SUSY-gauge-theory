import SeaFour.Plane

/-! Convert the right argument back to its partner row without changing the counting norm. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaIsotropy
open SeaChiral
open SeaMeasured
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c d t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U) (hd : d ∈ spectrumRows U)
variable (f g h k : Row n) (ax : Active β U x)
def opposite (g : Row n) : Row n :=
  star ((-ActualFiniteSU2OverlapU01.charge) *ᵥ g)

omit [NeZero n] in
theorem dual_opposite : dual (opposite g) = mate g := by
  rw [SeaRows.dual,opposite,star_star];rfl

theorem opposite_norm : ‖col (opposite g)‖ = ‖col g‖ := by
  rw [← dual_norm,dual_opposite,mate_norm]

theorem inverse_partner : partnerRow (opposite g) = g := by
  rw [partnerRow,opposite,star_star, Matrix.mulVec_mulVec,mul_neg,charge_square,neg_neg,Matrix.one_mulVec]

theorem insert_partner : opposite (partnerRow k) = k := by
  rw [opposite,partnerRow,Matrix.mulVec_mulVec,neg_mul,charge_square,neg_neg,
    Matrix.one_mulVec,star_star]

include ax in
theorem pf_order :
    fieldWord U x 4 ![f,g,h,k] = vacuum U x * bracket (line (SeaRows.raw U x)) f g h k :=
  four_word f g h k ax

#print axioms XuGap.SeaFour.opposite
#print axioms XuGap.SeaFour.dual_opposite
#print axioms XuGap.SeaFour.opposite_norm
#print axioms XuGap.SeaFour.inverse_partner
#print axioms XuGap.SeaFour.insert_partner
#print axioms XuGap.SeaFour.pf_order

end XuGap.SeaFour
