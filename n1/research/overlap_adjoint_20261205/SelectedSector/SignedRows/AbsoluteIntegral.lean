import GroupedPaths.AggregateIntegral

/-! Finite subsums over the whole exterior output basis control the countable input family before any cancellation of different inputs. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open MeasureTheory
open scoped ENNReal
variable {I Y X : Type} [Fintype Y] [MeasurableSpace X] {μ : Measure X} {L : ℝ≥0∞}
  {f : I → Y → X → ℂ}

theorem finite_to_total
    (h : ∀ v : Finset I, ∑ i ∈ v, ∑ y, ∫⁻ x, ENNReal.ofReal ‖f i y x‖ ∂μ ≤ L) :
    (∑' i, ∑ y, ∫⁻ x, ENNReal.ofReal ‖f i y x‖ ∂μ) ≤ L := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le h

theorem summable_norms (hL : L ≠ ⊤) (hf : ∀ i y, Integrable (f i y) μ)
    (h : (∑' i, ∑ y, ∫⁻ x, ENNReal.ofReal ‖f i y x‖ ∂μ) ≤ L) (y : Y) :
    Summable (fun i => ∫ x, ‖f i y x‖ ∂μ) := by
  have ht : (∑' i, ∫⁻ x, ENNReal.ofReal ‖f i y x‖ ∂μ) < ⊤ := by
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hL))
    exact ENNReal.tsum_le_tsum fun i => Finset.single_le_sum
      (f := fun j => ∫⁻ x, ENNReal.ofReal ‖f i j x‖ ∂μ) (fun _ _ => bot_le) (Finset.mem_univ y)
  refine (ENNReal.summable_toReal ht.ne).congr (fun i => ?_)
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun x => norm_nonneg _))
    (hf i y).norm.aestronglyMeasurable).symm

theorem signed_interchange [Countable I] (hL : L ≠ ⊤) (hf : ∀ i y, Integrable (f i y) μ)
    (h : (∑' i, ∑ y, ∫⁻ x, ENNReal.ofReal ‖f i y x‖ ∂μ) ≤ L) (y : Y) :
    HasSum (fun i => ∫ x, f i y x ∂μ) (∫ x, ∑' i, f i y x ∂μ) :=
  hasSum_integral_of_summable_integral_norm (fun i => hf i y) (summable_norms hL hf h y)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.finite_to_total
#print axioms XuGap.SignedRows.summable_norms
#print axioms XuGap.SignedRows.signed_interchange
