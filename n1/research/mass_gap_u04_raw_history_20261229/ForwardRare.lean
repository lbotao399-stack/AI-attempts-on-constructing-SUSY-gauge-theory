import XuGap.ForwardFactor

/-!
# Transfer of a fixed positive retained event estimate to the same physical norms
-/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace XuGap.Forward

variable {S X V : Type} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
    {r : XuGap.ActualU1FiniteRegulator} {seed : ℝ → Measure X}
    {H : Law r.geometry.n S} {Y : Output r.geometry.n S} {p : S → V}
    (h : Factor r seed H Y p) {m ε : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hs : DualBound (seed m) (seed 0) ε)
include h hm hm' hs

theorem Factor.compare (f : V → ℂ) {M : ℝ} (hm0 : 0 ≤ M)
    (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ M) :
    ‖(∫ s, f (p s) ∂envelope r H Y m) - ∫ s, f (p s) ∂envelope r H Y 0‖ ≤ M * ε := by
  have h1 := h.transfer hm hm' le_rfl zero_le_one hs f M hm0 hf hb
  rwa [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_map h.measurable.aemeasurable hf.aestronglyMeasurable] at h1

theorem Factor.absolute {E : Set V} (he : MeasurableSet E) :
    |(envelope r H Y m).real (p ⁻¹' E) - (envelope r H Y 0).real (p ⁻¹' E)| ≤ ε := by
  have h1 := (h.transfer hm hm' le_rfl zero_le_one hs).mass he
  simp only [measureReal_def,Measure.map_apply h.measurable he] at h1 ⊢
  exact h1

theorem Factor.rare {E : Set V} (he : MeasurableSet E) :
    let A := p ⁻¹' E
    (sea r H m).real A ≤ (∫ s in A, physicalNorm r H Y m s ∂H.μ) ∧
    (∫ s in A, physicalNorm r H Y m s ∂H.μ) ≤ ∫ s in A, insertedNorm r H Y m s ∂H.μ ∧
    (∫ s in A, insertedNorm r H Y m s ∂H.μ) ≤ (envelope r H Y m).real A ∧
    (envelope r H Y m).real A ≤ (envelope r H Y 0).real A + ε := by
  obtain ⟨ha,hb,hc⟩ := retained_event r H Y hm hm' _ (h.measurable he)
  exact ⟨ha,hb,hc,sub_le_iff_le_add'.mp ((le_abs_self _).trans (h.absolute hm hm' hs he))⟩

#print axioms XuGap.Forward.Factor.compare
#print axioms XuGap.Forward.Factor.absolute
#print axioms XuGap.Forward.Factor.rare

end XuGap.Forward
