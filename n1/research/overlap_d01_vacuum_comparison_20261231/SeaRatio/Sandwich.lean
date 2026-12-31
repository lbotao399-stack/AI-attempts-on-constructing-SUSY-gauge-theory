import SeaRatio.Gauge

/-! Increment bound for positive sea masses, with no division by a field Pfaffian. -/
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

theorem integrated_gain {E : Set ℝ} (he : MeasurableSet E) :
    0 ≤ SeaZero.volume r y * (readings r y).real E - SeaZero.volume r x * (readings r x).real E ∧
    SeaZero.volume r y * (readings r y).real E - SeaZero.volume r x * (readings r x).real E ≤
      (SeaZero.volume r y - SeaZero.volume r x) * ceiling := by
  have h₁ := h.trans hy
  have h₂ := hx.trans_le h
  have by' := bins_integrable r h₂ hy he
  have bx := bins_integrable r hx h₁ he
  have dy := density_integrable r h₂ hy
  have dx := density_integrable r hx h₁
  have lo : (∫ U, bins r x E U ∂linkMeasure r.geometry.n) ≤
      ∫ U, bins r y E U ∂linkMeasure r.geometry.n :=
    integral_mono bx by' (fun U => sub_nonneg.mp (field_gain r hx h hy E U).1)
  have hi : (∫ U, bins r y E U - bins r x E U ∂linkMeasure r.geometry.n) ≤
      ∫ U, (density r y U - density r x U) * (slots r * ceiling) ∂linkMeasure r.geometry.n :=
    integral_mono (by'.sub bx) ((dy.sub dx).mul_const _) (fun U => (field_gain r hx h hy E U).2)
  rw [integral_sub by' bx,integral_mul_const,integral_sub dy dx,density_total r h₂ hy,
    density_total r hx h₁,bins_total r h₂ hy he,bins_total r hx h₁ he] at hi
  rw [bins_total r h₂ hy he,bins_total r hx h₁ he] at lo
  refine ⟨sub_nonneg.mpr (le_of_mul_le_mul_left lo (slots_pos r)), ?_⟩
  apply le_of_mul_le_mul_left _ (slots_pos r)
  linarith only [hi]

#print axioms XuGap.SeaRatio.integrated_gain

end XuGap.SeaRatio
