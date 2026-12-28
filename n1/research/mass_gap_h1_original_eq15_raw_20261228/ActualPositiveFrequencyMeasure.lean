import XuGap.ActualPositiveCompactFrequency
import XuGap.PhysicalBand
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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

theorem actualPositiveKernel_mass : IsProbabilityMeasure actualPositiveKernelMeasure := by
  constructor
  unfold actualPositiveKernelMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  simp_rw [actualPositiveDensity, ← ENNReal.ofReal_coe_nnreal]
  change (∫⁻ x, ENNReal.ofReal (actualPositiveWeight x).re)=1
  have hi : Integrable (fun x=>(actualPositiveWeight x).re) :=
    Complex.reCLM.integrable_comp actualPositiveWeight.integrable
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall actualPositiveWeight_nonneg)]
  have h : (∫ x,(actualPositiveWeight x).re)=1 := by
    calc
      _ = (∫ x,actualPositiveWeight x).re := by
        simpa only [RCLike.re_eq_complex_re] using (integral_re (μ:=volume) (actualPositiveWeight.integrable (μ:=volume)))
      _ = 1 := by rw [actualPositiveWeight_mass,Complex.one_re]
  rw [h,ENNReal.ofReal_one]

def actualPositiveFrequencyMeasure (τ : ℝ) : Measure FourMomentum :=
  Measure.map (fun x=>splitPosition (shellShift τ x)) actualPositiveKernelMeasure

theorem actualPositiveFrequencyMeasure_mass (τ : ℝ) :
    IsProbabilityMeasure (actualPositiveFrequencyMeasure τ) := by
  letI := actualPositiveKernel_mass
  exact isProbabilityMeasure_map ((splitPosition_continuous.comp (shellShift_cont τ)).measurable.aemeasurable)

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

#print axioms XuGap.actualPositiveDensity_measurable
#print axioms XuGap.actualPositiveKernel_mass
#print axioms XuGap.actualPositiveFrequencyMeasure_mass
#print axioms XuGap.actualPositiveFrequencyMeasure_integral
end XuGap