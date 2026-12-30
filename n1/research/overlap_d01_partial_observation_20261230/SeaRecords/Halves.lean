import SeaRecords.Selectors

/-! A disk of radius one half through zero and one. Its attainable radii admit a universal upper bound. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
variable {q z : X → ℂ}
theorem double_integral (hm : m ≤ m₀) (hz : Integrable z μ)
    (hq : Measurable[m] q) (hb : ∀ x, ‖q x‖ ≤ 1) :
    (2:ℂ) * (∫ x, positiveHalf q x * z x ∂μ) =
      (∫ x, q x * z x ∂μ) + (∫ x, z x ∂μ) := by
  have h := hz.bdd_mul (hq.mono hm le_rfl).aestronglyMeasurable ⟨1,hb⟩
  rw [← integral_const_mul,← integral_add h hz]
  apply integral_congr_ae
  filter_upwards with x
  unfold positiveHalf
  ring

theorem disk_upper [IsFiniteMeasure μ] (hm : m ≤ m₀) (hz : Integrable z μ)
    (hq : Measurable[m] q) (hb : ∀ x, ‖2 * q x - 1‖ ≤ 1) :
    ‖∫ x, q x * z x ∂μ‖ ≤ (visible μ m z + ‖∫ x, z x ∂μ‖) / 2 := by
  let r := fun x => 2 * q x - 1
  have hmR : Measurable[m] r := (measurable_const.mul hq).sub_const _
  have t := double_integral hm hz hmR hb
  have e : positiveHalf r = q := by funext x; unfold positiveHalf r; ring
  rw [e] at t
  have b := (norm_add_le (∫ x, r x * z x ∂μ) (∫ x, z x ∂μ)).trans
    (add_le_add_right (upper hm hz hmR hb) _)
  rw [← t,norm_mul,Complex.norm_ofNat] at b
  linarith

theorem real_interval {w : ℂ} (hw : ∃ t ∈ Set.Icc (0:ℝ) 1, w = (t:ℂ)) :
    ‖2*w-1‖ ≤ 1 ∧ ‖w‖ ≤ 1 := by
  rcases hw with ⟨t,⟨hl,hu⟩,rfl⟩
  have h : (2:ℂ)*t-1 = ((2*t-1 : ℝ):ℂ) := by push_cast; rfl
  rw [h,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hu⟩

theorem event_interval {w : ℂ} (hw : w = 0 ∨ w = 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, w = (t:ℂ) := by
  rcases hw with rfl|rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩

#print axioms XuGap.SeaRecords.double_integral
#print axioms XuGap.SeaRecords.disk_upper
#print axioms XuGap.SeaRecords.real_interval
#print axioms XuGap.SeaRecords.event_interval

end XuGap.SeaRecords
