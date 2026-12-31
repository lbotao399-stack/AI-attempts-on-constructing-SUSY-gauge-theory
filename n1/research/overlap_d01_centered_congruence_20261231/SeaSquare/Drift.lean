import SeaRoster.Result

/-! Two monotone coordinates give a mass-specific price, zero on the kernel. -/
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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y t c b : ℝ}
variable (a : gaugeDensity β U ≠ 0) (hc : c ∈ spectrumRows U)
def cursor (c m : ℝ) := SeaFour.along c m - across c m

def drift (c t : ℝ) := (cursor c t - cursor c 0)/2

theorem drift_zero (t : ℝ) : drift 0 t = 0 := by
  simp [drift,cursor,SeaFour.along,across]

include a hc
theorem cursor_rises (hx : 0 ≤ x) (e : x ≤ y) : cursor c x ≤ cursor c y :=
  sub_le_sub (along_rises a hc hx e) (across_falls a hc hx e)

theorem drift_nn (ht : 0 ≤ t) : 0 ≤ drift c t :=
  div_nonneg (sub_nonneg.mpr (cursor_rises a hc le_rfl ht)) (by norm_num)

theorem drift_along (ht : 0 ≤ t) : drift c t ≤ SeaFour.along c t := by
  have v : 1 ≤ across c t + SeaFour.along c t := by
    have b := across_nn hc t
    have h := along_nn c ht
    nlinarith only [SeaFour.circle a hc t,mul_nonneg b h,add_nonneg b h]
  unfold drift cursor
  linarith only [v,along_nn c (le_refl (0:ℝ)),across_le a hc 0]

theorem drift_le (ht : 0 ≤ t) : drift c t ≤ 1 :=
  (drift_along a hc ht).trans (along_le a hc t)

theorem drift_high (ht : 0 ≤ t) (hb : 0 < b) (h : b ≤ c) :
    drift c t ≤ min 1 (t/b) := by
  refine le_min (drift_le a hc ht) ((drift_along a hc ht).trans ?_)
  have u := h.trans (radius_floor a hc t)
  have r : SeaFour.rim c ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith [sq_nonneg c]⟩
  rw [SeaFour.along,if_neg (hb.trans_le h).ne']
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right ht r)
    (hb.le.trans u)).trans (div_le_div_of_nonneg_left ht hb u)

#print axioms XuGap.SeaSquare.cursor
#print axioms XuGap.SeaSquare.drift
#print axioms XuGap.SeaSquare.drift_zero
#print axioms XuGap.SeaSquare.cursor_rises
#print axioms XuGap.SeaSquare.drift_nn
#print axioms XuGap.SeaSquare.drift_along
#print axioms XuGap.SeaSquare.drift_le
#print axioms XuGap.SeaSquare.drift_high

end XuGap.SeaSquare
