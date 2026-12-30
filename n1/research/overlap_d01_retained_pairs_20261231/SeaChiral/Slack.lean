import SeaChiral.Upper

/-! Paying the absolute displacement term, including one unmatched line. -/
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

include ax ay h px py in
theorem slack (hc : c ∈ spectrumRows U) :
    (y-x)^2 * (vacuum U y).re * intensity y c ≤
      (vacuum U y).re - (vacuum U x).re := by
  rcases (height_nonneg hc).eq_or_lt with d|d
  · subst c
    have q := zero_removal ax h px py hc
    have v := ay.2.1
    have k := mul_le_mul_of_nonneg_right q v.le
    have j := mul_nonneg (mul_nonneg ax.2.1.le (sub_nonneg.mpr h)) py
    rw [intensity,show SeaRows.cost y 0 = y^2 by simp [SeaRows.cost],← mul_div_assoc,
      div_le_iff₀ (sq_pos_of_pos v)]
    linarith only [k,j]
  exact positive_slack ax h px py hc d

theorem split_square {a b s d : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hs : 0 ≤ s)
    (e : d^2 * b * s ≤ b-a) :
    ((b-a)*Real.sqrt s + d*(b*s))^2 ≤ 4*((b-a)*b*s) := by
  have h₁ : ((b-a)*Real.sqrt s)^2 ≤ (b-a)*b*s := by
    rw [mul_pow,Real.sq_sqrt hs,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_self b ha) (sub_nonneg.mpr hb)) hs
  have h₂ : (d*(b*s))^2 ≤ (b-a)*b*s := by
    linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg (ha.trans hb) hs)]
  linarith only [h₁,h₂,sq_nonneg ((b-a)*Real.sqrt s - d*(b*s))]

#print axioms XuGap.SeaChiral.slack
#print axioms XuGap.SeaChiral.split_square

end XuGap.SeaChiral
