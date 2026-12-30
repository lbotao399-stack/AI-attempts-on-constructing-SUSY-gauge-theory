import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter
noncomputable section
namespace XuGap
/-- The nonzero reflected squared norm read in the same measurable
carrier selects a physical fibre while retaining every actual conull
source requirement. Here read is the ENNReal-valued squared norm of
the registered actual odd slab vector; no separately normalized law. -/
theorem actualOriginalPositiveOddFibre851
    {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (read : I → ENNReal) (hread : Measurable read)
    (hpos : (∫⁻ l, read l ∂μ) ≠ 0)
    (P : I → Prop) (hP : ∀ᵐ l ∂μ, P l) :
    ∃ l, P l ∧ read l ≠ 0 := by
  by_contra! h
  apply hpos
  apply (lintegral_eq_zero_iff hread).2
  filter_upwards [hP] with l hl
  exact h l hl
#print axioms XuGap.actualOriginalPositiveOddFibre851
end XuGap
