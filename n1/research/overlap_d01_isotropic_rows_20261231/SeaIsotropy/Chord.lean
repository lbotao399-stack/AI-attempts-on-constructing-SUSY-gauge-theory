import SeaIsotropy.Factor
import SeaIsotropy.Interior
import SeaIsotropy.Kernel

/-! One common upper mass, with the actual Pfaffian difference paying for either subinterval and every projected test. -/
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
variable {t : ℝ} (atop : Active β U t) (ht : y ≤ t) (pt : 0 ≤ (vacuum U t).re)

include ax ay h px py atop ht pt

theorem all_heights (hc : c ∈ spectrumRows U) :
    shear x y (vacuum U x).re (vacuum U y).re c * intensity y c ≤
      ((vacuum U t).re - (vacuum U x).re) * (vacuum U t).re * intensity t c := by
  rcases (height_nonneg hc).eq_or_lt with e|e
  · subst c
    exact kernel_cap ax ay h px py atop ht pt hc
  exact interior_cap ax ay h px py atop ht pt hc e

theorem chord (f k : Row n) (hc : c ∈ spectrumRows U) :
    ‖sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c‖^2 ≤
      (((vacuum U t).re - (vacuum U x).re) * component U (dual k) c ^ 2) *
      ((vacuum U t).re * speed U t (dual f) c ^ 2) := by
  rw [paired_offset ax ay,norm_neg]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2)
  rw [mul_pow,offset_block ax]
  change speed U y (dual f) c ^ 2 * _ ≤ _
  rw [speed_eq ay,speed_eq atop]
  have e := mul_le_mul_of_nonneg_right (all_heights ax ay h px py atop ht pt hc)
    (mul_nonneg (sq_nonneg (component U (dual k) c)) (sq_nonneg (component U (dual f) c)))
  linarith only [e]

#print axioms XuGap.SeaIsotropy.all_heights
#print axioms XuGap.SeaIsotropy.chord

end XuGap.SeaIsotropy
