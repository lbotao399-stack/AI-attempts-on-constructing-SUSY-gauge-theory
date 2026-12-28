import XuGap.ActualScalarSpatialCenter
import XuGap.ActualFrequencySpatialBump
import XuGap.ActualCylinderInvariant
import XuGap.ActualTestFunctional
import XuGap.ActualProjectionCompact
noncomputable section
open Set Metric Filter Topology
open scoped SchwartzMap
namespace XuGap

theorem actualScalar_spatialSpread_compact
    (L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ) (r : ℝ) (hr : 0<r)
    (hspace : ∀ g∈actualSpatialTests 0 (2*r), L g=0)
    (n : ℕ)
    (hprop : ∀ (g : 𝓢(Momentum,ℂ)), g∈actualFrequencyRange n →
      ∀ (w : Momentum) (δ : ℝ), 0<δ →
        (∀ t : ℝ, -δ<t → t<δ → L (actualTestShift (t • w) g)=0) →
        ∀ t : ℝ, L (actualTestShift (t • w) g)=0)
    (f : 𝓢(Momentum,ℂ)) (K : Set Momentum) (hK : IsCompact K)
    (hf : Function.support ⇑f ⊆ actualSpaceProjection ⁻¹' K) :
    L (actualFrequencyCut actualTimeProjection n f)=0 := by
  let Q := actualFrequencyCut actualTimeProjection n
  let V := actualFrequencyRange n
  have hQf : Q f∈V := ⟨f,rfl⟩
  have hsup := actualFrequencyCut_preserve_space n f K hf
  have hpart := actualTest_cylinder_partition_invariant actualSpaceProjection r hr V (actualFrequencyRange_spatialBump r hr n) K hK (Q f) hQf hsup
  have hvan : ∀ g ∈ (⋃ c : Momentum, (actualTestsIn (actualSpaceProjection ⁻¹' ball c r) ⊓
      V : Set 𝓢(Momentum,ℂ))), L g=0 := by
    intro g hg
    simp only [Set.mem_iUnion] at hg
    obtain ⟨c,hg⟩ := hg
    exact actualScalar_spatialCenter_zero L r hr hspace V (actualFrequencyRange_shift n) hprop c g hg.1 hg.2
  exact actualTestFunctional_zero_spanClosure L _ hvan (Q f) (subset_closure hpart)

theorem actualScalar_spatialSpread (L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ) (r : ℝ) (hr : 0<r)
    (hspace : ∀ g∈actualSpatialTests 0 (2*r), L g=0)
    (n : ℕ)
    (hprop : ∀ (g : 𝓢(Momentum,ℂ)), g∈actualFrequencyRange n →
      ∀ (w : Momentum) (δ : ℝ), 0<δ →
        (∀ t : ℝ, -δ<t → t<δ → L (actualTestShift (t • w) g)=0) →
        ∀ t : ℝ, L (actualTestShift (t • w) g)=0) :
    ∀ f : 𝓢(Momentum,ℂ), L (actualFrequencyCut actualTimeProjection n f)=0 := by
  intro f
  let Q := actualFrequencyCut actualTimeProjection n
  have hlimit := (Q.continuous.tendsto f).comp (actualProjectionCut_tendsto actualSpaceProjection f)
  apply actualTestFunctional_zero_of_limit L (Q f) (fun k => Q (actualProjectionCut actualSpaceProjection k f)) hlimit
  intro k
  obtain ⟨K,hK,hf⟩ := actualProjectionCut_compactProjected actualSpaceProjection k f
  exact actualScalar_spatialSpread_compact L r hr hspace n hprop _ K hK hf

#print axioms XuGap.actualScalar_spatialSpread_compact
#print axioms XuGap.actualScalar_spatialSpread
end XuGap
