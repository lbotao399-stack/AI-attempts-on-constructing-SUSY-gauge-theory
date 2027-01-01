import SeaRoster.Choice
import SeaRoster.Unspent

/-! The high-band factor costs only one reciprocal of the cut. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def high (b : ℝ) (c : Colour U) : Bool := decide (b ≤ c.val)

theorem tail_indicator (b : ℝ) (c : Colour U) : high b c = true ↔ b ≤ c.val :=
  decide_eq_true_iff

include ax in
theorem height_cost {b : ℝ} (hb : 0 < b) (c : Colour U) (h : high b c = true) :
    SeaLocal.weight x c ≤ 1/b := by
  have g : b ≤ c.val := (tail_indicator b c).mp h
  have le := gap_to_one ax.1 c.property
  have p : c.val ≤ SeaFour.radius c x := by
    rw [SeaFour.radius,cost_eq,level]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr le)]
  have l : rim c ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg c.val]⟩
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (g.trans p) (SeaLocal.weight_nonneg _ _)).trans
    ((weight_eq ax _).trans_le l)

#print axioms XuGap.SeaRoster.high
#print axioms XuGap.SeaRoster.tail_indicator
#print axioms XuGap.SeaRoster.height_cost

end XuGap.SeaRoster
