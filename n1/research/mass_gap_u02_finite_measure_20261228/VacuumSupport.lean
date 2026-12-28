import XuGap.VacuumLaw

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Exact support of the finite vacuum marginal
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator)

theorem weight_nonzero (U : r.gaugeConfig) :
    weight r U ≠ 0 ↔ gaugeDensity r.beta U ≠ 0 ∧ IsUnit (r.actualD U) := by
  rw [← Complex.ofReal_ne_zero,weight_cast,mul_ne_zero_iff,Complex.ofReal_ne_zero]
  refine and_congr_right fun ha => ?_
  exact vacuum_detects_unit _ _ _ r.geometry.even ha

theorem weight_positive (U : r.gaugeConfig) :
    0 < weight r U ↔ gaugeDensity r.beta U ≠ 0 ∧ IsUnit (r.actualD U) := by
  rw [← weight_nonzero,lt_iff_le_and_ne]
  simp only [weight_nonneg,true_and,ne_comm]

theorem regular_vacuum :
    ∀ᵐ U ∂law r, gaugeDensity r.beta U ≠ 0 ∧ IsUnit (r.actualD U) := by
  rw [law,ae_withDensity_iff (normalized_continuous r).measurable.ennreal_ofReal]
  refine Filter.Eventually.of_forall fun U h => (weight_nonzero r U).mp ?_
  intro hz
  exact h (by simp [normalizedWeight,hz])

theorem dominated_source_integral (q : XuGap.ActualU1FiniteSourceRequest r)
    (f : r.gaugeConfig → Fin q.degree → r.slots → ℂ) (hf : Continuous f)
    (he : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → q.rows U = f U) :
    Integrable (sourceDensity r q) (linkMeasure r.geometry.n) :=
  (XuGap.actualU1_numerator_integrable_on_support r q f hf he).div_const _

theorem full_source_split (q : XuGap.ActualU1FiniteSourceRequest r)
    (h : Integrable (sourceDensity r q) (linkMeasure r.geometry.n))
    (S : Set r.gaugeConfig) (hS : MeasurableSet S) :
    XuGap.actualU1SourceFunctional r q =
      (∫ U in S, sourceDensity r q U ∂linkMeasure r.geometry.n) +
      ∫ U in Sᶜ, sourceDensity r q U ∂linkMeasure r.geometry.n := by
  rw [source_integral,integral_add_compl hS h]

#print axioms XuGap.OriginalMeasure.weight_nonzero
#print axioms XuGap.OriginalMeasure.weight_positive
#print axioms XuGap.OriginalMeasure.regular_vacuum
#print axioms XuGap.OriginalMeasure.dominated_source_integral
#print axioms XuGap.OriginalMeasure.full_source_split

end XuGap.OriginalMeasure
