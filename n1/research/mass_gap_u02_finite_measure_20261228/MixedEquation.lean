import XuGap.TestedSource

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Every signed contact as a separate integral over the original measure
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)
  (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) (u g : SourceRow r)

def paired (f g : SourceRow r) (U : r.gaugeConfig) := c U * (eqDual r (g U) ⬝ᵥ f U)

theorem mixed_equation (hq : InDomain r q) (hc : Covered r c)
    (hu : Covered r u) (hg : Covered r g) :
    tested r (insertEquation r q u g) c S =
      tested r q (paired r c u g) S -
        ∑ j, tested r (replaceSource r q u j) (paired r c (fun U => q.rows U j) g) S := by
  let T := fun j : Fin q.degree => fun U => paired r c (fun V => q.rows V j) g U *
    sourceDensity r (replaceSource r q u j) U
  have hj (j : Fin q.degree) (_ : j ∈ univ) :
      Integrable (T j) ((linkMeasure r.geometry.n).restrict S) :=
    tested_integrable r _ _ S (covered_update r u q hq hu j)
      (covered_product r c _ hc (covered_pair r _ g (hq j) hg))
  have h : IntegrableOn (fun U => paired r c u g U * sourceDensity r q U)
      S (linkMeasure r.geometry.n) :=
    tested_integrable r _ _ S hq (covered_product r c _ hc (covered_pair r _ g hu hg))
  unfold tested
  calc
    _ = ∫ U in S, paired r c u g U * sourceDensity r q U - ∑ j, T j U
        ∂linkMeasure r.geometry.n := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro U
      simp only [source_contact,T,paired,mul_sub,mul_sum,mul_assoc]
    _ = _ := by
      rw [integral_sub h (integrable_finset_sum univ hj),integral_finset_sum univ hj]

theorem mixed_isolated (h : ∀ U, gaugeDensity r.beta U ≠ 0 →
    Apart r (g U) (u U) ∧ ∀ j, Apart r (g U) (q.rows U j)) :
    tested r (insertEquation r q u g) c S = 0 := by
  have t : (fun U => c U * sourceDensity r (insertEquation r q u g) U) = 0 := by
    funext U
    by_cases ha : gaugeDensity r.beta U = 0
    · rw [source_zero_off r _ U ha,mul_zero]; rfl
    rw [source_contact,dual_support r _ _ (h U ha).1]
    have b (j : Fin q.degree) := dual_support r _ _ ((h U ha).2 j)
    simp [b]
  rw [tested,t]
  change (∫ _ in S, (0:ℂ) ∂linkMeasure r.geometry.n) = 0
  rw [integral_zero]

#print axioms XuGap.OriginalMeasure.mixed_equation
#print axioms XuGap.OriginalMeasure.mixed_isolated

end XuGap.OriginalMeasure
