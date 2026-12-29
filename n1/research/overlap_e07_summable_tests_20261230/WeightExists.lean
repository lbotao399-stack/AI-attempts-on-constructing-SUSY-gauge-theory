import Weight
import SimpleLimit

/-!
# Bounded Borel multiplication without a density
-/
noncomputable section
open MeasureTheory Set Filter Topology
namespace E07.Review
variable {W V : Type} [MeasurableSpace W] [NormedAddCommGroup V]


variable [NormedSpace ℂ V] [CompleteSpace V]

theorem weight_exists {m : VectorMeasure W V} {b c : ℝ} (hm : VariationBound m b)
    {f : W → ℂ} (hf : Measurable f) (hc : 0 ≤ c) (h : ∀ w, ‖f w‖ ≤ c) :
    ∃ g : VectorMeasure W V, HasWeight m f g b ∧ VariationBound g (c*b) := by
  let u (n : ℕ) := ((1:ℝ)/2)^n
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have hl : Tendsto u atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose s hs he using fun n => simple_net hf h (hu n)
  obtain ⟨g,hg,lim⟩ := simple_limit hm hc hs (fun n => (hu n).le) hl
    (fun n w => (he n w).le)
  refine ⟨g,?_,hg⟩
  intro ε hp t ht E
  have bd : Tendsto (fun i => (u i + ε)*b) atTop (𝓝 (ε*b)) := by
    simpa only [zero_add] using (hl.add_const ε).mul_const b
  refine le_of_tendsto_of_tendsto ((lim E).dist tendsto_const_nhds) bd
    (Eventually.of_forall fun i => hm.simple_dist _ _ (add_nonneg (hu i).le hp)
      (fun w => ?_) E)
  rw [← dist_eq_norm]
  refine (dist_triangle_left _ _ (f w)).trans ?_
  simp only [dist_eq_norm]
  exact add_le_add (he _ _).le (ht w)

#print axioms E07.Review.weight_exists
end E07.Review
