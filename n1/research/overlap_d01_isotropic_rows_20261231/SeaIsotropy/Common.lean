import SeaIsotropy.Adaptive

/-! Every fieldwise choice has the same integrable upper bound. The two disjoint vacuum increments are charged only once. -/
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

include ih in
theorem common_integrable (t R : ℝ) :
    Integrable (common r t R H) (linkMeasure r.geometry.n) :=
  (((integrable_all r t).sub (integrable_all r 0)).const_mul _).add (ih.const_mul _)

include ih in
theorem common_total (t R : ℝ) :
    (∫ U, common r t R H U ∂linkMeasure r.geometry.n) =
      1/(2*R) * (SeaZero.volume r t - SeaZero.volume r 0) +
        R/2 * ∫ U, H U ∂linkMeasure r.geometry.n := by
  have i : Integrable (fun U => 1/(2*R) * (density r t U - density r 0 U))
      (linkMeasure r.geometry.n) := ((integrable_all r t).sub (integrable_all r 0)).const_mul _
  unfold common
  rw [integral_add i (ih.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub (integrable_all r t) (integrable_all r 0),divisor_all,divisor_all]

include ih in
theorem common_cap (hr : 0 < R)
    (e : R^2 * (∫ U, H U ∂linkMeasure r.geometry.n) ≤
      SeaZero.volume r y - SeaZero.volume r t) :
    (∫ U, common r t R H U ∂linkMeasure r.geometry.n) ≤
      (SeaZero.volume r y - SeaZero.volume r 0)/(2*R) := by
  rw [common_total r ih,le_div_iff₀ (by positivity),add_mul, mul_right_comm (1/(2*R)),
    one_div,inv_mul_cancel₀ (by positivity : 2*R ≠ 0),one_mul]
  linarith only [e]

#print axioms XuGap.SeaIsotropy.common_integrable
#print axioms XuGap.SeaIsotropy.common_total
#print axioms XuGap.SeaIsotropy.common_cap

end XuGap.SeaIsotropy
