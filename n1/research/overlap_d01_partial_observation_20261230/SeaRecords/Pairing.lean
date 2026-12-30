import SeaRecords.Conditional

/-! Complex pull-out against a bounded recorded factor. No choice of regular conditional distributions is needed. -/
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

theorem mean_pairing [IsFiniteMeasure μ] (hm : m ≤ m₀)
    (hq : Measurable[m] q) (hb : ∀ x, ‖q x‖ ≤ 1) (hz : Integrable z μ) :
    ∫ x, q x * z x ∂μ = ∫ x, q x * mean μ m z x ∂μ := by
  have ha := (hq.mono hm le_rfl).aestronglyMeasurable (μ := μ)
  have hr : Measurable[m] (fun x => (q x).re) := Complex.continuous_re.measurable.comp hq
  have hi : Measurable[m] (fun x => (q x).im) := Complex.continuous_im.measurable.comp hq
  have br : ∀ x, ‖(q x).re‖ ≤ 1 :=
    fun x => (Complex.abs_re_le_norm (q x)).trans (hb x)
  have bi : ∀ x, ‖(q x).im‖ ≤ 1 :=
    fun x => (Complex.abs_im_le_norm (q x)).trans (hb x)
  have H : ∀ g : X → ℂ, Integrable g μ →
      (∫ x, q x * g x ∂μ) =
        ((∫ x, (q x).re * (g x).re ∂μ : ℝ) - (∫ x, (q x).im * (g x).im ∂μ : ℝ) : ℝ) +
        ((∫ x, (q x).re * (g x).im ∂μ : ℝ) + (∫ x, (q x).im * (g x).re ∂μ : ℝ) : ℝ) *
          (Complex.I : ℂ) := by
    intro g hg
    have h := hg.bdd_mul ha ⟨1,hb⟩
    have hR : Integrable (fun x => (g x).re) μ := hg.re
    have hI : Integrable (fun x => (g x).im) μ := hg.im
    have hqr := (hr.mono hm le_rfl).aestronglyMeasurable (μ := μ)
    have hqi := (hi.mono hm le_rfl).aestronglyMeasurable (μ := μ)
    apply Complex.ext
    · change RCLike.re (∫ x, q x * g x ∂μ) = _
      rw [← integral_re h]
      change ∫ x, (q x * g x).re ∂μ = _
      simp only [Complex.mul_re]
      rw [integral_sub (hR.bdd_mul hqr ⟨1,br⟩) (hI.bdd_mul hqi ⟨1,bi⟩)]
      simp
    · change RCLike.im (∫ x, q x * g x ∂μ) = _
      rw [← integral_im h]
      change ∫ x, (q x * g x).im ∂μ = _
      simp only [Complex.mul_im]
      rw [integral_add (hI.bdd_mul hqr ⟨1,br⟩) (hR.bdd_mul hqi ⟨1,bi⟩)]
      simp
  rw [H z hz, H _ (mean_int μ m z)]
  have zr : Integrable (fun x => (z x).re) μ := hz.re
  have zi : Integrable (fun x => (z x).im) μ := hz.im
  simp_rw [re_mean, im_mean]
  rw [pairing_real hm hr zr br,pairing_real hm hi zi bi,
    pairing_real hm hr zi br,pairing_real hm hi zr bi]

#print axioms XuGap.SeaRecords.mean_pairing

end XuGap.SeaRecords
