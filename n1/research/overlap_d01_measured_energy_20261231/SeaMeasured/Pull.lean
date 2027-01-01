import SeaMeasured.Word

/-! On an original gauge row of one chirality the signed word is the real part of the rooted pairing. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
open SeaChiral
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {p q : r.gaugeConfig → Row r.geometry.n} {σ : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
include ht hu

omit [MeasurableSpace Ω] in
theorem on_links (x : r.gaugeConfig) (hp : Weyl (dual (p x)) σ) (hq : Weyl (dual (q x)) σ) :
    word r id t σ p q x = (SeaRoots.weight (tuned r t ht hu) p q x).re := by
  rw [word_eq r id ht hu x hp hq,gram,SeaRoots.weight,tuned_density,mass_eq,pair_inner]
  simp only [id_eq]
  by_cases e : gaugeDensity r.beta x = 0
  · simp [density,e]
  erw [mixed_square (show Active r.beta x t from ⟨e,ht,hu⟩) hp hq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

include law

theorem on_history (hp : ∀ x, Weyl (dual (p x)) σ) (hq : ∀ x, Weyl (dual (q x)) σ)
    (cp : Continuous p) (cq : Continuous q) :
    Integrable (word r U t σ (p ∘ U) (q ∘ U)) μ ∧
    (∫ w, word r U t σ (p ∘ U) (q ∘ U) w ∂μ) =
    (∫ x, SeaRoots.weight (tuned r t ht hu) p q x ∂linkMeasure r.geometry.n).re := by
  have e : word r U t σ (p ∘ U) (q ∘ U) =
      fun w => (SeaRoots.weight (tuned r t ht hu) p q (U w)).re :=
    funext fun w => on_links r ht hu (U w) (hp _) (hq _)
  have i : Integrable (SeaRoots.weight (tuned r t ht hu) p q) (linkMeasure r.geometry.n) :=
    weight_ok (tuned_rho r t ht hu) cp cq
  have m : Integrable (SeaRoots.weight (tuned r t ht hu) p q) (Measure.map U μ) := by
    rwa [law.map_eq]
  rw [e]
  refine ⟨(law.integrable_comp i.re.aestronglyMeasurable).mpr i.re,?_⟩
  have v := integral_map law.measurable.aemeasurable m.re.aestronglyMeasurable
  rw [law.map_eq] at v
  exact v.symm.trans (integral_re i)

#print axioms XuGap.SeaMeasured.on_links
#print axioms XuGap.SeaMeasured.on_history

end XuGap.SeaMeasured
