import XuGap.EquationUnits
import XuGap.VacuumLaw

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# An actual final equation insertion for arbitrary ordered source degrees
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)
  (u g : r.gaugeConfig → r.slots → ℂ)

def replaceSource (j : Fin q.degree) : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨q.degree, fun U => Function.update (q.rows U) j (u U)⟩

def insertEquation : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨q.degree+2, fun U => extendTest (q.rows U) (u U) (r.physicalEquationRow U (g U))⟩

theorem source_zero_off (U : r.gaugeConfig) (hz : gaugeDensity r.beta U = 0) :
    sourceDensity r q U = 0 := by simp [sourceDensity,hz]

theorem source_contact (U : r.gaugeConfig) :
    sourceDensity r (insertEquation r q u g) U =
      (eqDual r (g U) ⬝ᵥ u U) * sourceDensity r q U -
      ∑ j, (eqDual r (g U) ⬝ᵥ q.rows U j) * sourceDensity r (replaceSource r q u j) U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [source_zero_off r _ U ha]
  simp only [sourceDensity,insertEquation,replaceSource,equation_contact r U ha]
  rw [mul_sub,mul_sum,sub_div,sum_div]
  congr 1
  · ring
  · apply sum_congr rfl
    intro j _
    ring

theorem source_contact_integral :
    XuGap.actualU1SourceFunctional r (insertEquation r q u g) =
      ∫ U, (eqDual r (g U) ⬝ᵥ u U) * sourceDensity r q U -
        ∑ j, (eqDual r (g U) ⬝ᵥ q.rows U j) * sourceDensity r (replaceSource r q u j) U
        ∂linkMeasure r.geometry.n := by
  rw [source_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall (source_contact r q u g))

theorem contact_observable (F : r.gaugeConfig → ℂ)
    (h : ∀ U, gaugeDensity r.beta U ≠ 0 →
      eqDual r (g U) ⬝ᵥ u U = F U) :
    XuGap.actualU1SourceFunctional r (insertEquation r (emptyRequest r) u g) =
      ∫ U, F U ∂law r := by
  rw [source_contact_integral,vacuum_marginal,← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro U
  have t : (∑ j : Fin (emptyRequest r).degree,
      (eqDual r (g U) ⬝ᵥ (emptyRequest r).rows U j) *
        sourceDensity r (replaceSource r (emptyRequest r) u j) U) = 0 :=
    Finset.sum_eq_zero (fun j _ => Fin.elim0 j)
  dsimp only
  rw [t,sub_zero]
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha,source_zero_off r _ U ha]
  rw [h _ ha,sourceDensity]
  simp only [emptyRequest,fieldWord_empty]
  ring

#print axioms XuGap.OriginalMeasure.source_zero_off
#print axioms XuGap.OriginalMeasure.source_contact
#print axioms XuGap.OriginalMeasure.source_contact_integral
#print axioms XuGap.OriginalMeasure.contact_observable

end XuGap.OriginalMeasure
