import SeaChiral.Increment

/-! An increasing real function controls the path length on every positive singular height. -/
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
variable {t : ℝ} (atop : Active β U t) (ht : y ≤ t) (pt : 0 ≤ (vacuum U t).re)
variable (f k : Row n)

def rise (U : Config n) (t x c : ℝ) : ℝ :=
  ratioAt U x c * (SeaRows.cost t c * SeaLocal.weight t c) +
      x * ((vacuum U t).re * intensity t c)

include ax ay h px py atop ht pt

theorem step_rise (hc : c ∈ spectrumRows U) (hl : 0 < c) :
    ‖sliced U y f (partnerRow k) c - sliced U x f (partnerRow k) c‖ ≤
      (rise U t y c - rise U t x c) *
        (component U (dual f) c * component U (dual k) c) := by
  have d := sub_nonneg.mpr (ratio_mono ax ay h px py hc hl)
  have k₀ : 0 ≤ component U (dual k) c := norm_nonneg _
  have z₀ := sub_nonneg.mpr (gap_to_one ax.1 hc)
  have s := ratio_nn ax px c
  have q := sub_nonneg.mpr h
  rw [step_line ax ay f k c]
  apply (norm_sub_le _ _).trans
  rw [norm_neg,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg d,Real.norm_of_nonneg (cost_pos ay c).le,Real.norm_of_nonneg (by positivity)]
  have b := mul_le_mul_of_nonneg_left (clear_line ay atop f k hc ht) d
  have j : ratioAt U x c * (1-c^2) ≤ (vacuum U t).re * intensity t c := by
    simpa only [ratioAt,intensity,div_mul_eq_mul_div,mul_div_assoc] using positive_speed ax atop (h.trans ht) px pt hc hl
  have a := mul_le_mul_of_nonneg_left (contact_bound U f k c)
    (show 0 ≤ ratioAt U x c * ((y-x)*(1-c^2)) by positivity)
  have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right j q)
    (mul_nonneg (show 0 ≤ component U (dual f) c from norm_nonneg _) k₀)
  unfold rise
  linarith only [a,b,e]

#print axioms XuGap.SeaChiral.rise
#print axioms XuGap.SeaChiral.step_rise

end XuGap.SeaChiral
