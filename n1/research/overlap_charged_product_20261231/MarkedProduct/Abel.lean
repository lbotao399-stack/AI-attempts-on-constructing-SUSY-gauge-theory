import MarkedProduct.CommonCut

/-! A finite Abel estimate using the inverse couplings. No monotonicity or convergence of their increments is needed. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def prefixSum (v : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Finset.range j, v k

theorem prefixSum_add (v : ℕ → ℝ) (j : ℕ) :
    prefixSum v (j+1) = prefixSum v j + v j :=
  Finset.sum_range_succ v j

theorem by_parts (v w : ℕ → ℝ) (q : ℕ) :
    ∑ j ∈ Finset.range q, v j * w (j+1) =
      prefixSum v q * w q + ∑ j ∈ Finset.range q, prefixSum v j * (w j - w (j+1)) := by
  induction q with
  | zero => simp [prefixSum]
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, prefixSum_add]
    ring

theorem abel_bound {v w : ℕ → ℝ} {B : ℝ} {q : ℕ}
    (h : ∀ j ≤ q, |prefixSum v j| ≤ B) :
    |∑ j ∈ Finset.range q, v j * w (j+1)| ≤
      B * (|w q| + ∑ j ∈ Finset.range q, |w j - w (j+1)|) := by
  rw [by_parts, mul_add, Finset.mul_sum]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h q le_rfl) (abs_nonneg _)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun j hj => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (h j (Finset.mem_range.mp hj).le) (abs_nonneg _)

theorem weighted_center {J : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {L κ C : ℝ} {q : ℕ}
    (h : 0 < L) (v : Difference J u L q)
    (p : ∀ j ≤ q, ∀ᶠ d in 𝓝[>] (0:ℝ), |J j d - κ * Real.log (1/d)| ≤ C)
    (w : ℕ → ℝ) :
    |(∑ j ∈ Finset.range q, u j * w (j+1)) -
      κ * Real.log L * ∑ j ∈ Finset.range q, w (j+1)| ≤
      2*C * (|w q| + ∑ j ∈ Finset.range q, |w j - w (j+1)|) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  exact abel_bound (v := fun j => u j - κ * Real.log L) fun j hj =>
    bounded_center h (fun k hk => v k (lt_of_lt_of_le hk hj))
      (fun k hk => p k (hk.trans hj))

end MarkedProduct

#print axioms MarkedProduct.prefixSum_add
#print axioms MarkedProduct.by_parts
#print axioms MarkedProduct.abel_bound
#print axioms MarkedProduct.weighted_center
