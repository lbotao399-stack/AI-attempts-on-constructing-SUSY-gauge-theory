import PathVariation

noncomputable section
namespace Overlap.WeakGraph
set_option maxHeartbeats 1000000

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact summation by parts including the two end traces. -/
theorem trace_change (u : ℕ → ℝ) (f : ℕ → E) (n : ℕ) :
    (∑ i ∈ range n, (u (i+1)-u i) • f i) +
    (∑ i ∈ range n, u (i+1) • (f (i+1)-f i)) =
      u n • f n - u 0 • f 0 := by
  rw [← sum_add_distrib, ← sum_range_sub (fun i => u i • f i) n]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_smul, smul_sub]
  abel

theorem circle_transpose (u : ℕ → ℝ) (f : ℕ → E) (n : ℕ)
    (hu : u n = u 0) (hf : f n = f 0) :
    (∑ i ∈ range n, (u (i+1)-u i) • f i) =
      -(∑ i ∈ range n, u (i+1) • (f (i+1)-f i)) := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [hu, hf, sub_self] using trace_change u f n

theorem circle_price (u : ℕ → ℝ) (f : ℕ → E) (n : ℕ)
    (hu : u n = u 0) (hf : f n = f 0) (h : ∀ i ≤ n, |u i| ≤ 1) :
    ‖∑ i ∈ range n, (u (i+1)-u i) • f i‖ ≤ cost f n := by
  rw [circle_transpose u f n hu hf, norm_neg]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (h (i+1) (mem_range.mp hi))

/-- The smooth factor need not be bounded below on the circle. -/
theorem tagged_circle (u g : ℕ → ℝ) (f : ℕ → E) {n p : ℕ} (A : ℝ)
    (hp : p ≤ n) (hu : u n = u 0) (hg : g n = g 0) (hf : f n = f 0)
    (h : ∀ i ≤ n, |u i| ≤ 1) (k : ∀ i ≤ n, |g i| ≤ A) :
    ‖∑ i ∈ range n, (u (i+1)-u i) • (g i • f i)‖ ≤
      A * cost f n + (‖f p‖ + cost f n) * cost g n :=
  (circle_price u (fun i => g i • f i) n hu (by simp only [hg,hf]) h).trans
    (mixed_cost g f A hp k)

omit [NormedSpace ℝ E] in
/-- For increasing or decreasing intervals, with both traces at a division point. -/
theorem split_price (f : ℕ → E) (n p : ℕ) :
    cost f (p+n) = cost f p + cost (fun i => f (p+i)) n := by
  simp only [cost, sum_range_add, Nat.add_assoc]

#print axioms Overlap.WeakGraph.trace_change
#print axioms Overlap.WeakGraph.circle_transpose
#print axioms Overlap.WeakGraph.circle_price
#print axioms Overlap.WeakGraph.tagged_circle
#print axioms Overlap.WeakGraph.split_price

end Overlap.WeakGraph
