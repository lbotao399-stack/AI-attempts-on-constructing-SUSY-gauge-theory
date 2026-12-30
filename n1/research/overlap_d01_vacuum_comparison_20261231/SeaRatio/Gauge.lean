import SeaRatio.Integrals

/-! Gauge density and marked density before integration on the same configurations. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
variable (r : FixedRegulator) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1)
include hx h hy

theorem field_order (U : r.gaugeConfig) :
    density r x U ≤ density r y U := by
  by_cases z : gaugeDensity r.beta U = 0
  · simp [density,z]
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U z
  exact mul_le_mul_of_nonneg_left
    (pf_mono U z hx.le h (p x hx (h.trans hy)).le (p y (hx.trans_le h) hy).le)
    (gauge_density_nonnegative _ _)

theorem field_gain (E : Set ℝ) (U : r.gaugeConfig) :
    0 ≤ bins r y E U - bins r x E U ∧
    bins r y E U - bins r x E U ≤ (density r y U - density r x U) * (slots r * ceiling) := by
  by_cases z : gaugeDensity r.beta U = 0
  · simp [bins,density,z]
  have p := ActualU2ChargeOrientation.actual_pointwise_massive_positive r.geometry r.beta U z
  have a : Active r.beta U x := ⟨z,hx,h.trans hy⟩
  have b : Active r.beta U y := ⟨z,hx.trans_le h,hy⟩
  have w := window_gain a b h (p x hx (h.trans hy)).le (p y (hx.trans_le h) hy).le r.geometry.lower E
  have g := gauge_density_nonnegative r.beta U
  unfold bins density
  rw [mul_assoc, mul_assoc (gaugeDensity _ _) _ (inside _ _ _), ← mul_sub, ← mul_sub, mul_assoc _ _ (slots _ * _)]
  exact ⟨mul_nonneg g w.1,mul_le_mul_of_nonneg_left w.2 g⟩

theorem increasing_volume : SeaZero.volume r x ≤ SeaZero.volume r y := by
  rw [← density_total r hx (h.trans hy),← density_total r (hx.trans_le h) hy]
  exact integral_mono (density_integrable r hx (h.trans hy))
    (density_integrable r (hx.trans_le h) hy) (field_order r hx h hy)

#print axioms XuGap.SeaRatio.field_order
#print axioms XuGap.SeaRatio.field_gain
#print axioms XuGap.SeaRatio.increasing_volume

end XuGap.SeaRatio
