import SeaMoment.Borel

/-! The small comparison mass pays the full inverse-height test without a determinant ratio inside the integral. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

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
variable (r : FixedRegulator) {x y e A : ℝ} {v : ℝ → ℝ}
  (hv : Measurable v) (lo : ∀ c, 0 ≤ v c) (hi : ∀ c, v c ≤ 1)
variable (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1) (mark : ∀ c, v c * c^2 ≤ A * discount c)

include hx h hy lo mark

theorem gauge_bound (U : r.gaugeConfig) :
    (y^2-x^2) * weighted r x v U ≤ 16 * A * (density r y U - density r x U) := by
  by_cases z : gaugeDensity r.beta U = 0
  · simp [weighted,density,z]
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U z
  have ax : Active r.beta U x := ⟨z,hx,h.trans hy⟩
  have s := marked_bound ax h (p x hx (h.trans hy)).le (p y (hx.trans_le h) hy).le lo mark
  have a := mul_le_mul_of_nonneg_left s (gauge_density_nonnegative r.beta U)
  unfold weighted density
  linarith only [a]

include hv hi in
theorem integrated_bound :
    (y^2 - x^2) * (slots r * SeaZero.volume r x * ∫ c, v c ∂readings r x) ≤
      16 * A * (SeaZero.volume r y - SeaZero.volume r x) := by
  have by' := density_integrable r (hx.trans_le h) hy
  have bx := density_integrable r hx (h.trans hy)
  have e : (∫ U, (y^2 - x^2) * weighted r x v U ∂linkMeasure r.geometry.n) ≤
      ∫ U, 16 * A * (density r y U - density r x U) ∂linkMeasure r.geometry.n :=
    integral_mono ((weighted_ok r hv lo hi hx (h.trans hy)).const_mul _)
      ((by'.sub bx).const_mul _) (gauge_bound r lo hx h hy mark)
  rw [integral_const_mul,average r hv lo hi hx (h.trans hy),integral_const_mul,
    integral_sub by' bx,density_total r (hx.trans_le h) hy,density_total r hx (h.trans hy)] at e
  exact e

#print axioms XuGap.SeaMoment.gauge_bound
#print axioms XuGap.SeaMoment.integrated_bound

end XuGap.SeaMoment
