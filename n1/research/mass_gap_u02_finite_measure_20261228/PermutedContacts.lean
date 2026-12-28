import XuGap.MixedEquation
import XuGap.PhysicalOrder

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Transport every mixed contact, including the partner term, through row permutations
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)
  (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig)

theorem tested_reorder (σ : Equiv.Perm (Fin q.degree)) :
    tested r (reorderSource r q σ) c S = orientation σ * tested r q c S := by
  unfold tested
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  simp only [reordered_density,mul_left_comm (c U)]

theorem tested_invalid (h : ¬ Even q.degree ∨ slotCount r.geometry.n < q.degree) :
    tested r q c S = 0 := by
  simp [tested,fun U => invalid_degree r q U h]

theorem tested_repeat (i j : Fin q.degree) (e : i ≠ j)
    (same : ∀ U, gaugeDensity r.beta U ≠ 0 → q.rows U i = q.rows U j) :
    tested r q c S = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro U _
  by_cases h : gaugeDensity r.beta U = 0
  · rw [source_zero_off r _ U h,mul_zero]
  rw [repeated_density r q U i j e (same U h),mul_zero]

theorem tested_left :
    (∫ U in S, c U * ((gaugeDensity r.beta U:ℂ) *
        leftSourceCoefficient U masslessTuning q.degree (q.rows U) /
        XuGap.actualU1VacuumDenominator r) ∂linkMeasure r.geometry.n) =
      (-1:ℂ)^(q.degree*(q.degree-1)/2) * tested r q c S := by
  rw [tested,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  simp only [left_normalization,mul_left_comm (c U)]

theorem permuted_contacts (u g : SourceRow r) (σ : Equiv.Perm (Fin (q.degree+2)))
    (hq : InDomain r q) (hc : Covered r c) (hu : Covered r u) (hg : Covered r g) :
    tested r (reorderSource r (insertEquation r q u g) σ) c S =
      orientation σ * (tested r q (paired r c u g) S -
        ∑ j, tested r (replaceSource r q u j) (paired r c (fun U => q.rows U j) g) S) := by
  rw [tested_reorder,mixed_equation r q c S u g hq hc hu hg]

#print axioms XuGap.OriginalMeasure.tested_reorder
#print axioms XuGap.OriginalMeasure.tested_invalid
#print axioms XuGap.OriginalMeasure.tested_repeat
#print axioms XuGap.OriginalMeasure.tested_left
#print axioms XuGap.OriginalMeasure.permuted_contacts

end XuGap.OriginalMeasure
