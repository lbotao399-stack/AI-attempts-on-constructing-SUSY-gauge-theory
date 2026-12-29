import VectorLimit
import VariationLimits

/-!
# Countable summation in bounded variation
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]

variable [CompleteSpace V]

theorem series_measure {ι : Type*} {m : ι → VectorMeasure W V} {b : ι → ℝ}
    (hb : Summable b) (hm : ∀ i, VariationBound (m i) (b i)) :
    ∃ a : VectorMeasure W V, (∀ E, HasSum (fun i => m i E) (a E)) ∧
      VariationBound a (∑' i, b i) := by
  classical
  have hs (E : Set W) : Summable (fun i => ‖m i E‖) :=
    Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => VariationBound.cell (hm i) E) hb
  let g (E : Set W) := ∑' i, m i E
  have h (E : Set W) : HasSum (fun i => m i E) (g E) := (hs E).of_norm.hasSum
  have near : ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset ι in atTop, ∀ E,
      dist ((∑ i ∈ s, m i) E) (g E) < ε := by
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp hb.hasSum ε he] with s es E
    rw [measure_sum_apply,dist_eq_norm]
    rw [Real.dist_eq] at es
    have diff : ‖(∑ i ∈ s, m i E) - g E‖ ≤ (∑' i, b i) - ∑ i ∈ s, b i := by
      have ht := (h E).const_sub (∑ i ∈ s, m i E)
      apply le_of_tendsto_of_tendsto ht.norm (hb.hasSum.sub_const (∑ i ∈ s,b i))
      filter_upwards [eventually_ge_atTop s] with t hst
      rw [norm_sub_rev,← Finset.sum_sdiff hst,← Finset.sum_sdiff hst,add_sub_cancel_right,add_sub_cancel_right]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => VariationBound.cell (hm i) E)
    exact diff.trans_lt ((le_abs_self _).trans_lt (by rwa [abs_sub_comm]))
  obtain ⟨a,ha⟩ := vector_limit (l := atTop) (fun s : Finset ι => ∑ i ∈ s, m i) g near
  refine ⟨a,fun E => by rw [ha]; exact h E,
    bound_limit hb.hasSum (fun s => bound_sum s hm) ?_⟩
  intro E
  simp_rw [measure_sum_apply,ha]
  exact h E

#print axioms E07.Review.series_measure
end E07.Review
