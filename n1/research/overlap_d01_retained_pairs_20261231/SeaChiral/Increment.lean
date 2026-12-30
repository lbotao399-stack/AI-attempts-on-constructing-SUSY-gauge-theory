import SeaChiral.Affine
import SeaChiral.Weights

/-! The ratio increment multiplies a regular numerator. The remaining term is linear in the mass step. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

include ax ay

theorem step_line (f k : Row n) (c : ℝ) :
    sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c =
      -(((ratioAt U y c - ratioAt U x c : ℝ) : ℂ) * ((SeaRows.cost y c : ℂ) *
        piece U (center U y) f (partnerRow k) c)) -
      (((ratioAt U x c * ((y-x) * (1-c^2)) : ℝ) : ℂ) * contactAt U f k c) := by
  rw [vacuum_line ax,vacuum_line ay,← replace_pf ax c,← replace_pf ay c,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub, Complex.ofReal_mul,
    mul_assoc (ratioAt U x c : ℂ) _ (contactAt U f k c),← affine_line ax ay]
  ring

theorem clear_line (f k : Row n) (hc : c ∈ spectrumRows U) (hxy : x ≤ y) :
    SeaRows.cost x c * ‖piece U (center U x) f (partnerRow k) c‖ ≤
      SeaRows.cost y c * SeaLocal.weight y c *
        (component U (dual f) c * component U (dual k) c) := by
  apply le_trans (mul_le_mul_of_nonneg_left (block_bound ax f k c) (cost_pos ax c).le)
  rw [← weight_component ax _ hc, mul_assoc (SeaLocal.weight x c), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cleared_grows ax ay hxy hc)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

#print axioms XuGap.SeaChiral.step_line
#print axioms XuGap.SeaChiral.clear_line

end XuGap.SeaChiral
