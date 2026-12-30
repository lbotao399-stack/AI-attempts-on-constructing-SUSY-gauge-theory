import SeaIsotropy.Deficit

/-! The kernel uses one power of mass per unmatched line. No positive-height multiplicity is imposed at zero. -/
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

theorem kernel_identity {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a b : ℝ) :
    shear x y a b 0 * intensity y 0 = (b/y - a/x)^2 := by
  simp only [shear,intensity,cost,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero,sub_zero]
  field_simp
  ring

include ax ay h px py atop ht pt in
theorem kernel_cap (hc : (0:ℝ) ∈ spectrumRows U) :
    shear x y (vacuum U x).re (vacuum U y).re 0 * intensity y 0 ≤
      ((vacuum U t).re - (vacuum U x).re) * (vacuum U t).re * intensity t 0 := by
  rw [kernel_identity ax.2.1 ay.2.1]
  have a := (div_le_div_iff₀ ax.2.1 ay.2.1).mpr (zero_removal ax h px py hc)
  have b := (div_le_div_iff₀ ay.2.1 atop.2.1).mpr (zero_removal ay ht py pt hc)
  have c := div_le_div_of_nonneg_left px ax.2.1 (h.trans ht)
  have e := pow_le_pow_left₀ (sub_nonneg.mpr a) (sub_le_sub b c) 2
  rw [← sub_div,div_pow] at e
  apply e.trans
  rw [intensity,show cost t 0 = t^2 by simp [cost]]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,
    ← mul_div_assoc,mul_one,sq ((vacuum U t).re - _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ px)
    (sub_nonneg.mpr (pf_mono U ax.1 ax.2.1.le (h.trans ht) px pt))) (sq_nonneg t)

#print axioms XuGap.SeaIsotropy.kernel_identity
#print axioms XuGap.SeaIsotropy.kernel_cap

end XuGap.SeaIsotropy
