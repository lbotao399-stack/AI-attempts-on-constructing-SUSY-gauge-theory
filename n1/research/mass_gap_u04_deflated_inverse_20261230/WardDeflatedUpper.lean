import XuGap.WardDeflatedBudget

/-!
# The next degree costs at most the trace after any fractional deletion
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

theorem upper_step {z : I → ℝ} {k : ℕ} (hx : ∀ i, 0 ≤ x i) (hz : Fits z k) :
    totalThrough x (k+1) ≤ totalThrough x k * remaining x z := by
  calc
    totalThrough x (k+1) ≤ totalThrough x k +
        ∑ u : Finset I, action (k+1) u (item x u * ∑ i ∈ u, (1-z i)) := by
      rw [totalThrough,totalThrough,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun u _ => cover_layer x hx hz u
    _ ≤ _ := by
      rw [← degree_identity,totalThrough,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro u _
      by_cases h : u.card ≤ k
      · simp only [action,if_pos h,remaining]
        exact mul_le_mul_of_nonneg_left (add_le_add_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => mul_nonneg (hx i) (sub_nonneg.mpr (hz.2.1 i)))) _) (item_nn _ hx _)
      simp [action,h]

theorem upper_chain (hx : ∀ i, 0 ≤ x i) (z : ℕ → I → ℝ) (hz : ∀ k, Fits (z k) k) (q : ℕ) :
    totalThrough x q ≤ ∏ k ∈ Finset.range q, remaining x (z k) := by
  induction q with
  | zero => simp [through_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact (upper_step x hx (hz k)).trans (mul_le_mul_of_nonneg_right ih
      (zero_le_one.trans (remaining_ge x hx (hz k))))

#print axioms XuGap.WardDeflated.upper_step
#print axioms XuGap.WardDeflated.upper_chain

end XuGap.WardDeflated
