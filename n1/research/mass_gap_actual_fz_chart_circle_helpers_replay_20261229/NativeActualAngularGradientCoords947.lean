import XuGap.AngularLift

noncomputable section
namespace XuGap
open MeasureTheory
open scoped InnerProductSpace

variable {Ω A : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]

/-- In genuine gradient-test coordinates the transpose derivative is
the identity: the one-form represented by a scalar harmonic dual
is the gradient inverse of its mean-zero scalar representative.
The record below uses this identification; the actual integration-by-parts
and coefficient identities remain the inputs of AngularMotion. -/
def AngularExpansion.gradientCoordinates
    (μ : Measure Ω) (prob : IsProbabilityMeasure μ)
    (ev : Ω → A) (hint : Integrable ev μ)
    (hzero : (∫ w, ev w ∂μ) = 0) : AngularExpansion Ω A A where
  μ := μ
  prob := prob
  ev := ev
  int := hint
  zero := hzero
  d := LinearMap.id
  arc u w := by
    refine ⟨fun t : ℝ => ev u + t • (ev w-ev u),fun _ => ev w-ev u,?_,?_,?_⟩
    · simp
    · simp only [one_smul]
      abel
    · intro t
      simpa using (hasDerivAt_const t (ev u)).add
        ((hasDerivAt_id t).smul_const (ev w-ev u))

@[simp] theorem AngularExpansion.gradientCoordinates_d
    (μ : Measure Ω) (prob : IsProbabilityMeasure μ)
    (ev : Ω → A) (hint : Integrable ev μ)
    (hzero : (∫ w, ev w ∂μ) = 0) (a : A) :
    (AngularExpansion.gradientCoordinates μ prob ev hint hzero).d a = a := rfl

variable [FiniteDimensional ℂ A]

@[simp] theorem AngularExpansion.gradientCoordinates_lift
    (μ : Measure Ω) (prob : IsProbabilityMeasure μ)
    (ev : Ω → A) (hint : Integrable ev μ)
    (hzero : (∫ w, ev w ∂μ) = 0) (w : Ω) :
    (AngularExpansion.gradientCoordinates μ prob ev hint hzero).lift w = ev w := by
  exact (AngularExpansion.gradientCoordinates μ prob ev hint hzero).evaluation w

#print axioms XuGap.AngularExpansion.gradientCoordinates
#print axioms XuGap.AngularExpansion.gradientCoordinates_d
#print axioms XuGap.AngularExpansion.gradientCoordinates_lift
end XuGap
