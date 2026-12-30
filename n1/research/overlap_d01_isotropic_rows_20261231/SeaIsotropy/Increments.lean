import SeaIsotropy.Common

/-! Generic input for random families, measured against the original upper-minus-middle vacuum increment. -/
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
variable (r : FixedRegulator) {t y R : ℝ} (ht : 0 < t) (u : t < y) (hy : y ≤ 1)
variable {H : r.gaugeConfig → ℝ} (ih : Integrable H (linkMeasure r.geometry.n))

include ht u hy ih

theorem price_control {d : ℝ}
    (h : (∫ U, H U ∂linkMeasure r.geometry.n) ≤ d * capacity r t y)
    (hr : 0 < R) (hs : R^2 * d ≤ scaleD r t y) :
    (∫ U, common r t R H U ∂linkMeasure r.geometry.n) ≤
      (SeaZero.volume r y - SeaZero.volume r 0)/(2*R) := by
  have p := scaleD_pos r ht u
  have m := sub_nonneg.mpr (volume_order r ht.le u.le hy)
  apply common_cap r ih hr
  apply le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [← mul_assoc]
  change R^2*d*((SeaZero.volume r y - SeaZero.volume r t)/scaleD r t y) ≤ _
  rw [← mul_div_assoc,div_le_iff₀ p,mul_comm _ (scaleD r t y)]
  exact mul_le_mul_of_nonneg_right hs m

theorem budget_control {d e : ℝ}
    (h : (∫ U, H U ∂linkMeasure r.geometry.n) ≤ d * capacity r t y)
    (hr : 0 < R) (hs : R^2 * d ≤ scaleD r t y) (b : Budget r y e) :
    (∫ U, common r t R H U ∂linkMeasure r.geometry.n) / SeaZero.volume r 0 ≤ e / (2*R) := by
  rw [div_le_iff₀ (volume_pos r),div_mul_eq_mul_div]
  apply le_trans (price_control r ht u hy ih h hr hs)
  exact div_le_div_of_nonneg_right (surplus r hy b le_rfl (ht.trans u).le) (by positivity)

#print axioms XuGap.SeaIsotropy.price_control
#print axioms XuGap.SeaIsotropy.budget_control

end XuGap.SeaIsotropy
