import XuGap.HookMetric
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Covariant positive measures with an arbitrary control measure
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

open scoped ENNReal

variable {P : Type*} [MeasurableSpace P] {μ ν : Measure P}

def spectralDensity (μ : Measure P) (f : P → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem density_positive {f g : P → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : spectralDensity μ f = spectralDensity ν g) :
    ∀ᵐ x ∂μ, 0 < f x → 0 < g x := by
  have a : ∀ᵐ x ∂spectralDensity ν g, 0 < g x :=
    (ae_withDensity_iff hg.ennreal_ofReal).mpr <|
      Eventually.of_forall fun _ hx => ENNReal.ofReal_pos.mp (pos_of_ne_zero hx)
  rw [← h] at a
  filter_upwards [(ae_withDensity_iff hf.ennreal_ofReal).mp a] with x hx
  exact fun hp => hx (ENNReal.ofReal_pos.mpr hp).ne'

/-- Cross multiplication removes the unknown change of reference measure.
The measure on the right does not have to dominate the measure on the left. -/
theorem density_cross [SigmaFinite μ] {f g F G : P → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hF : Measurable F) (hG : Measurable G)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (nF : ∀ x, 0 ≤ F x) (nG : ∀ x, 0 ≤ G x)
    (a : spectralDensity μ f = spectralDensity ν F)
    (b : spectralDensity μ g = spectralDensity ν G) :
    ∀ᵐ x ∂μ, f x * G x = g x * F x := by
  let en := fun k : P → ℝ => fun x => ENNReal.ofReal (k x)
  have c : μ.withDensity (en f * en G) = μ.withDensity (en g * en F) := by
    unfold spectralDensity at a b
    simp only [en]
    rw [withDensity_mul μ hf.ennreal_ofReal hG.ennreal_ofReal,
      withDensity_mul μ hg.ennreal_ofReal hF.ennreal_ofReal, a, b,
      ← withDensity_mul ν hF.ennreal_ofReal hG.ennreal_ofReal,
      ← withDensity_mul ν hG.ennreal_ofReal hF.ennreal_ofReal,mul_comm]
  have t := Measure.rnDeriv_withDensity μ (hf.ennreal_ofReal.mul hG.ennreal_ofReal)
  have u := Measure.rnDeriv_withDensity μ (hg.ennreal_ofReal.mul hF.ennreal_ofReal)
  change (μ.withDensity (en f * en G)).rnDeriv μ =ᵐ[μ] en f * en G at t
  rw [c] at t
  filter_upwards [t.symm.trans u] with x hx
  change ENNReal.ofReal (f x) * ENNReal.ofReal (G x) =
    ENNReal.ofReal (g x) * ENNReal.ofReal (F x) at hx
  rw [← ENNReal.ofReal_mul (nf x), ← ENNReal.ofReal_mul (ng x)] at hx
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (nf x) (nG x)),
    ENNReal.toReal_ofReal (mul_nonneg (ng x) (nF x))] using congrArg ENNReal.toReal hx

#print axioms XuGap.density_positive
#print axioms XuGap.density_cross

end XuGap
