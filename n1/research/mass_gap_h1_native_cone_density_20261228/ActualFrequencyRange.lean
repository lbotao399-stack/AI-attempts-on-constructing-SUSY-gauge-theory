import XuGap.ActualFrequencyCut
import XuGap.ActualFrequencyShift
import XuGap.ActualCoordinateProjection
noncomputable section
open Set
open scoped SchwartzMap
namespace XuGap

def actualFrequencyRange (n : ℕ) : Submodule ℂ 𝓢(Momentum,ℂ) :=
  LinearMap.range (actualFrequencyCut actualTimeProjection n).toLinearMap

theorem actualFrequencyRange_shift (n : ℕ) (w : Momentum) (g : 𝓢(Momentum,ℂ))
    (hg : g∈actualFrequencyRange n) : actualTestShift w g∈actualFrequencyRange n := by
  obtain ⟨f,hf⟩ := hg
  change actualFrequencyCut actualTimeProjection n f=g at hf
  refine ⟨actualTestShift w f,?_⟩
  change actualFrequencyCut actualTimeProjection n (actualTestShift w f)=_
  have hh : actualFrequencyCut actualTimeProjection n (actualTestShift w f) =
      actualTestShift w (actualFrequencyCut actualTimeProjection n f) :=
    actualFrequencyMultiplier_commute_shift actualTimeAxis w _ _ _ f
  rw [hh,hf]

theorem actualFrequencyRange_mul (n : ℕ) (b : Momentum → ℂ) (hb : b.HasTemperateGrowth)
    (hshift : ∀ (x : Momentum) (t : ℝ), b (x-t • actualTimeAxis)=b x)
    (g : 𝓢(Momentum,ℂ)) (hg : g∈actualFrequencyRange n) :
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hb g∈actualFrequencyRange n := by
  obtain ⟨f,hf⟩ := hg
  change actualFrequencyCut actualTimeProjection n f=g at hf
  refine ⟨SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hb f,?_⟩
  change actualFrequencyCut actualTimeProjection n (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hb f)=_
  rw [← hf]
  exact actualFrequencyMultiplier_commute_spatial actualTimeAxis _ _ _ b hb hshift f

theorem actualFrequencyCut_preserve_space (n : ℕ) (f : 𝓢(Momentum,ℂ))
    (K : Set Momentum) (hf : Function.support ⇑f ⊆ actualSpaceProjection ⁻¹' K) :
    Function.support ⇑(actualFrequencyCut actualTimeProjection n f) ⊆ actualSpaceProjection ⁻¹' K :=
  actualFrequencyMultiplier_spatialSupport actualTimeAxis _ _ _ f actualSpaceProjection actualSpaceProjection_axis K hf

#print axioms XuGap.actualFrequencyRange_shift
#print axioms XuGap.actualFrequencyRange_mul
#print axioms XuGap.actualFrequencyCut_preserve_space
end XuGap
