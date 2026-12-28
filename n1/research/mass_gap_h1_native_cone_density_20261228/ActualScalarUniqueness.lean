import XuGap.ActualScalarSpatialSpread
import XuGap.ActualScalarTimeSpread
noncomputable section
open scoped SchwartzMap
namespace XuGap

theorem actualScalar_oneSidedUniqueness (L : 𝓢(Momentum,ℂ) →L[ℂ] ℂ) (r : ℝ) (hr : 0<r)
    (hlocal : ∀ g∈actualTimeTests 0 (4*r) ⊓ actualSpatialTests 0 (2*r), L g=0)
    (hTime : ∀ g : 𝓢(Momentum,ℂ), (∀ t : ℝ, -(2*r)<t → t<2*r → L (actualTimeShift t g)=0) →
      ∀ t : ℝ, L (actualTimeShift t g)=0)
    (hDirection : ∀ n (g : 𝓢(Momentum,ℂ)),
      g∈actualFrequencyRange n →
      ∀ (w : Momentum) (δ : ℝ), 0<δ →
        (∀ t : ℝ, -δ<t → t<δ → L (actualTestShift (t • w) g)=0) →
        ∀ t : ℝ, L (actualTestShift (t • w) g)=0) :
    ∀ f : 𝓢(Momentum,ℂ), L f=0 := by
  have hspace := actualScalar_timeSpread L (2*r) (by positivity)
    (by convert hlocal using 1; ring_nf) hTime
  intro f
  apply actualTestFunctional_zero_of_limit L f (fun n => actualFrequencyCut actualTimeProjection n f)
    (actualFrequencyCut_tendsto actualTimeProjection f)
  intro n
  exact actualScalar_spatialSpread L r hr hspace n (hDirection n) f

#print axioms XuGap.actualScalar_oneSidedUniqueness
end XuGap
