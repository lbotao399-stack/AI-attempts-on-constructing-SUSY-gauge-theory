import MayerSeries.Identity

/-! Absolute integrability of the summed observable is established before the exchange of the integral with its countable series. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open MeasureTheory Filter
open scoped ENNReal
variable {T X : Type} [MeasurableSpace X] {ν : Measure X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : T → X → E}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem sum_norm (f : T → E) : ‖∑' i, f i‖ₑ ≤ ∑' i, ‖f i‖ₑ := by
  by_cases h : (∑' i, ‖f i‖ₑ) = ∞
  · exact h.symm ▸ le_top
  have s := tsum_enorm_ne_top_iff_summable_norm.mp h
  simp only [← ofReal_norm,← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) s]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm s)

theorem exchange [Countable T] {f : X → E} (h : ∀ i, Integrable (F i) ν)
    (s : Summable (fun i => ∫ x, ‖F i x‖ ∂ν)) (a : ∀ x, HasSum (fun i => F i x) (f x)) :
    Integrable f ν ∧ HasSum (fun i => ∫ x, F i x ∂ν) (∫ x, f x ∂ν) := by
  have e := funext (fun x => (a x).tsum_eq)
  rw [← e]
  refine ⟨⟨AEStronglyMeasurable.tsum (fun i => (h i).1),?_⟩,
    hasSum_integral_of_summable_integral_norm h s⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine (lintegral_mono (fun x => sum_norm (fun i => F i x))).trans_lt ?_
  rw [lintegral_tsum (fun i => (h i).1.enorm)]
  simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (h _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) s]
  exact ENNReal.ofReal_lt_top

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.sum_norm
#print axioms XuGap.MayerSeries.exchange
