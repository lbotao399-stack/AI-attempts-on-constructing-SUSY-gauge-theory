import XuGap.ActualPositiveCompactFrequency
import XuGap.BoostPatch
import XuGap.TranslationWaves

noncomputable section

open MeasureTheory ENNReal Filter Topology

open scoped InnerProductSpace SchwartzMap NNReal

namespace XuGap

def actualPositiveDensity (x:Momentum) : ℝ≥0 :=
  ⟨(actualPositiveWeight x).re,actualPositiveWeight_nonneg x⟩

theorem actualPositiveDensity_measurable : Measurable actualPositiveDensity := by
  unfold actualPositiveDensity
  fun_prop

def actualPositiveKernelMeasure : Measure Momentum :=
  volume.withDensity (fun x => (actualPositiveDensity x : ℝ≥0∞))

def actualPositiveFrequencyMeasure (τ : ℝ) : Measure FourMomentum :=
  Measure.map (fun x=>splitPosition (shellShift τ x)) actualPositiveKernelMeasure

theorem actualPositiveFrequencyMeasure_integral (τ : ℝ) (F : FourMomentum→ℝ)
    (hF : Continuous F) :
    (∫ z,F z ∂actualPositiveFrequencyMeasure τ) =
      ∫ x,(actualPositiveWeight x).re*F (splitPosition (shellShift τ x)) := by
  unfold actualPositiveFrequencyMeasure actualPositiveKernelMeasure
  change (∫ z,F z ∂Measure.map (splitPosition ∘ shellShift τ) (volume.withDensity fun x => (actualPositiveDensity x : ℝ≥0∞))) = _
  rw [integral_map ((splitPosition_continuous.comp (shellShift_cont τ)).measurable.aemeasurable)
    hF.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_smul actualPositiveDensity_measurable]
  rfl

end XuGap
