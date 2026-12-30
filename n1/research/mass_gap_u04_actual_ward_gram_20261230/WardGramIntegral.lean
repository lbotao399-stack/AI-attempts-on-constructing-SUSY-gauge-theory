import XuGap.WardGramPhysical

/-!
# One scalar comparison before or after the actual gauge integration

The denominator in the expectation is the one at the original mass.
The integral in comparison is an upper bound, never a change of law.
-/

noncomputable section
open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.WardGram

variable {n k : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) (t : ℝ)

theorem integrate_bound {F : Config n → ℂ} (C : ℝ)
    (h : ∀ U, gaugeDensity β U ≠ 0 → ‖F U‖ ≤ pressure (kernel U m) p t * C) :
    ‖∫ U, (gaugeDensity β U:ℂ) * F U ∂linkMeasure n‖ ≤ comparison β m p t n * C := by
  rw [comparison,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((density_integrable _ _ _ _).mul_const _)
  refine Filter.Eventually.of_forall ?_
  intro U
  by_cases ha : gaugeDensity β U = 0
  · simp [density,ha]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _),
    density,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h U ha) (density_nonneg _ _)

def cost (t : ℝ) (f : Fin k → Slot n → ℂ) :=
  ∏ j, (Real.sqrt t⁻¹ * len (f j))

omit [NeZero n] in
theorem cost_nonneg (f : Fin k → Slot n → ℂ) : 0 ≤ cost t f :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _)

theorem numerator_bound (e : Even n) (hm : 0 ≤ m) (hp : 0 < p) (ht : 0 < t)
    (f : Config n → Fin k → Slot n → ℂ) (hf : Continuous f) {C : ℝ}
    (hc : ∀ U, gaugeDensity β U ≠ 0 → cost t (f U) ≤ C) :
    Integrable (fun U => (gaugeDensity β U:ℂ) * fieldWord U m k (f U)) (linkMeasure n) ∧
    ‖numerator β m k f‖ ≤ comparison β m p t n * C := by
  refine ⟨actual_weighted_word_integrable β m k f hf (fun U => actual_slack_admitted β U),?_⟩
  apply integrate_bound β m p t (F := fun U => fieldWord U m k (f U))
  intro U ha
  exact (soft_word β U m (f U) e ha hm ht hp).trans
    (mul_le_mul_of_nonneg_left (hc U ha) (pressure_nonneg _ _ _))

theorem actual_bound (e : Even n) (hm : 0 ≤ m) (hp : 0 < p) (ht : 0 < t)
    (f : Config n → Fin k → Slot n → ℂ) (hf : Continuous f) {C : ℝ}
    (hc : ∀ U, gaugeDensity β U ≠ 0 → cost t (f U) ≤ C) :
    ‖expectation β m k f‖ ≤ comparison β m p t n * C / ‖denominator (n := n) β m‖ := by
  rw [expectation,norm_div]
  exact div_le_div_of_nonneg_right (numerator_bound β m p t e hm hp ht f hf hc).2 (norm_nonneg _)

#print axioms XuGap.WardGram.integrate_bound
#print axioms XuGap.WardGram.cost
#print axioms XuGap.WardGram.cost_nonneg
#print axioms XuGap.WardGram.numerator_bound
#print axioms XuGap.WardGram.actual_bound

end XuGap.WardGram
