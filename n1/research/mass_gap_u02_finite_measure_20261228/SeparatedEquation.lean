import XuGap.SourceInsertion

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Physical support of the contacts and exact two-point normalization
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator)

/-- The bare inverse charge is site and color diagonal. -/
def Apart (g u : r.slots → ℂ) :=
  ∀ i j : r.slots, i.1 = j.1 → i.2.2 = j.2.2 → g i = 0 ∨ u j = 0

theorem dual_support (g u : r.slots → ℂ) (h : Apart r g u) :
    eqDual r g ⬝ᵥ u = 0 := by
  rw [eqDual,smul_dotProduct,← Matrix.dotProduct_mulVec]
  suffices t : g ⬝ᵥ (-charge *ᵥ u) = 0 by rw [t,smul_zero]
  unfold dotProduct
  apply sum_eq_zero
  intro i _
  rw [Matrix.mulVec,dotProduct,mul_sum]
  apply sum_eq_zero
  intro j _
  rw [Matrix.neg_apply,charge,liftSpin]
  split
  · next e =>
      rcases h i j e.1 e.2 with h'|h' <;> simp [h']
  · simp

theorem separated_equation (q : XuGap.ActualU1FiniteSourceRequest r)
    (u g : r.gaugeConfig → r.slots → ℂ)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 →
      Apart r (g U) (u U) ∧ ∀ j, Apart r (g U) (q.rows U j)) :
    XuGap.actualU1SourceFunctional r (insertEquation r q u g) = 0 := by
  rw [source_integral]
  have hz : sourceDensity r (insertEquation r q u g) = 0 := by
    funext U
    by_cases ha : gaugeDensity r.beta U = 0
    · exact source_zero_off _ _ U ha
    rw [source_contact,dual_support r _ _ (h U ha).1]
    have t (j : Fin q.degree) := dual_support r _ _ ((h U ha).2 j)
    simp [t]
  simp [hz]

theorem normalized_pair (f g : r.slots → ℂ) :
    XuGap.actualU1SourceFunctional r (insertEquation r (emptyRequest r)
      (fun _ => r.physicalFieldRow f) (fun _ => g)) =
      (r.spacing:ℂ)^4 * ((g ᵥ* (-charge)) ⬝ᵥ f) := by
  letI := vacuum_probability r
  rw [contact_observable r _ _ (fun _ => (r.spacing:ℂ)^4 * ((g ᵥ* (-charge)) ⬝ᵥ f))
    (fun _ _ => contact_volume r f g)]
  simp

#print axioms XuGap.OriginalMeasure.dual_support
#print axioms XuGap.OriginalMeasure.separated_equation
#print axioms XuGap.OriginalMeasure.normalized_pair

end XuGap.OriginalMeasure
