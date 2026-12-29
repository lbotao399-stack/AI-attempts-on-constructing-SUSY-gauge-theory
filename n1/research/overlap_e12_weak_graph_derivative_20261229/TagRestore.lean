import PathVariation

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000

open Finset

variable {ι : Type*} [Fintype ι]

/-- Lower control is on the sum of the actual likelihoods. A tag may be impossible. -/
theorem restore_tags (p L : ι → ℝ) (a z : ℝ)
    (hz : 0 ≤ z) (h : a ≤ ∑ i, p i * L i) :
    a * z ≤ ∑ i, p i * (L i * z) := by
  simp_rw [←mul_assoc]
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right h hz

theorem restore_noise (p L n : ι → ℝ) (b : ℝ)
    (hp : ∀ i, 0 ≤ p i * L i) (hn : ∀ i, b ≤ n i)
    (unit : ∑ i, p i * L i = 1) :
    b ≤ ∑ i, p i * (L i * n i) := by
  calc
    b = (∑ i, p i * L i) * b := by rw [unit, one_mul]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_left (hn i) (hp i)).trans_eq (mul_assoc _ _ _)

theorem tag_cost (p v : ι → ℝ) (C : ℝ)
    (hp : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1) (h : ∀ i, v i ≤ C) :
    ∑ i, p i * v i ≤ C := by
  calc
    _ ≤ ∑ i, p i * C :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = C := by rw [← sum_mul, total, one_mul]

theorem inverse_restore (p L : ι → ℝ) (A B z : ℝ)
    (ha : 0 ≤ A) (hz : 0 ≤ z)
    (h : 1 ≤ B * ∑ i, p i * L i) :
    A * z ≤ A * B * (∑ i, p i * (L i * z)) := by
  have r := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hz) ha
  simp_rw [← mul_assoc (p _) (L _) z]
  rw [←sum_mul]
  simpa only [one_mul, mul_assoc] using r

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem vector_tag_mean (w : ι → ℝ) (h : ∀ i, 0 ≤ w i)
    (norm : ∑ i, w i = 1) (v : ι → E) (C : ℝ) (hv : ∀ i, ‖v i‖ ≤ C) :
    ‖∑ i, w i • v i‖ ≤ C := by
  refine (norm_sum_le _ _).trans ?_
  have step (i : ι) : ‖w i • v i‖ = w i * ‖v i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h i)]
  simp_rw [step]
  exact tag_cost w _ _ h norm hv

/-- Uniform bound after summing over predictor tags, with the raw vector unchanged. -/
theorem aggregate_cost (p : ι → ℝ) (g : ι → ℕ → ℝ) (f : ℕ → E)
    {n j : ℕ} (hj : j ≤ n) (A B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1)
    (hg : ∀ k i, i ≤ n → |g k i| ≤ A) (hb : ∀ k, cost (g k) n ≤ B) :
    ∑ k, p k * cost (fun i => g k i • f i) n ≤
      A * cost f n + (‖f j‖ + cost f n) * B := by
  refine tag_cost p _ _ hp unit fun k => ?_
  exact (mixed_cost (g k) f A hj (hg k)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb k)
      (add_nonneg (norm_nonneg _) (cost_nonneg _ _))))

#print axioms Overlap.WeakGraph.restore_tags
#print axioms Overlap.WeakGraph.restore_noise
#print axioms Overlap.WeakGraph.tag_cost
#print axioms Overlap.WeakGraph.inverse_restore
#print axioms Overlap.WeakGraph.vector_tag_mean
#print axioms Overlap.WeakGraph.aggregate_cost

end Overlap.WeakGraph
