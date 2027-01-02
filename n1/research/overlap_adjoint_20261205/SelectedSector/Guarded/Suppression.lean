import Guarded.Threshold

/-! Recover the unweighted tail of any number of distinct new edges while keeping an arbitrary nonnegative test on the exterior reading. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

open scoped ENNReal

theorem suppress {I : Type} {P : I → Type} [∀ i, Fintype (P i)]
    (w : I → ℝ≥0∞) (c : ∀ i, P i → ℕ) (B : ∀ i, P i → ℝ≥0∞)
    {μ : ℝ} (hp : 0 ≤ μ) {price : ℝ≥0∞}
    (bound : (∑' i, w i * (∑ u, ENNReal.ofReal (Real.exp (μ*c i u)) * B i u)) ≤ price)
    (k : ℕ) :
    (∑' i, w i * (∑ u with k ≤ c i u, B i u)) ≤
      ENNReal.ofReal (Real.exp (-(μ*k))) * price := by
  refine le_trans ?_ (mul_le_mul_right bound _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [mul_left_comm _ (w i),Finset.mul_sum (a := ENNReal.ofReal (Real.exp (-(μ*k))))]
  refine mul_le_mul_right ?_ (w i)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun u => k ≤ c i u) Finset.univ))
  refine Finset.sum_le_sum fun u hu => ?_
  have hk := (Finset.mem_filter.mp hu).2
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine le_mul_of_one_le_left zero_le ?_
  rw [ENNReal.one_le_ofReal,Real.one_le_exp_iff]
  rw [neg_add_eq_sub]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hp)

end
end XuGap.Guarded
#print axioms XuGap.Guarded.suppress
