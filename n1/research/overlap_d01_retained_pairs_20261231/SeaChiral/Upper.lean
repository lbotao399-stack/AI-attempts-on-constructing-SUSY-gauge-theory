import SeaChiral.Rise

/-! Expenditure on a positive interval is bounded by a single vacuum difference and a weighted term. -/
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

include ax ay h px py

omit py in
theorem rise_upper (hc : c ∈ spectrumRows U) :
    rise U y y c - rise U y x c ≤
    ((vacuum U y).re - (vacuum U x).re) * SeaLocal.weight y c +
      (y-x) * ((vacuum U y).re * intensity y c) := by
  have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cost_grows ax h hc) (ratio_nn ax px c)) (SeaLocal.weight_nonneg y c)
  rw [replace_pf ax] at q
  unfold rise
  rw [← mul_assoc,replace_pf ay]
  linarith only [q]

omit ay in
theorem positive_slack (hc : c ∈ spectrumRows U) (hl : 0 < c) :
    (y-x)^2 * (vacuum U y).re * intensity y c ≤
      (vacuum U y).re - (vacuum U x).re := by
  have q := positive_remove ax h px py hc hl
  have e := cost_pos ax c
  have d := gap_to_one ax.1 hc
  have l := ax.2.1
  have k := e.trans_le (cost_grows ax h hc)
  rw [intensity,← mul_div_assoc,div_le_iff₀ k]
  rw [cost_step x y c] at q ⊢
  nlinarith only [q, mul_nonneg (mul_nonneg py (sub_nonneg.mpr d))
    (mul_nonneg l.le (sub_nonneg.mpr h))]

#print axioms XuGap.SeaChiral.rise_upper
#print axioms XuGap.SeaChiral.positive_slack

end XuGap.SeaChiral
