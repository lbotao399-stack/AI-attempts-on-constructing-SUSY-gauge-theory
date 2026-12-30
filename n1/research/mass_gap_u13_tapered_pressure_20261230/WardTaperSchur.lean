import XuGap.WardTaperKernel

/-!
# Summing every displaced link with the same two endpoint weights
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {E I : Type*} [Fintype E] [Fintype I] {J : I → E → ℝ} {C : ℝ}
  {X : Matrix I I ℂ} {d : E → ℝ}

theorem weighted_cost (hj : ∀ i e, 0 ≤ J i e)
    (hc : ∀ i j, ∑ e, J i e * J j e ≤ C)
    (hx : ∀ i j, ‖X i j‖ ≤ ∑ e, J i e * J j e * d e)
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    (∑ i, ∑ j, r i * ‖X i j‖ ^ 2 * r j) ≤ C * ∑ e, (d e * column J r e) ^ 2 := by
  rw [← column_square J r d]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he := (pow_le_pow_left₀ (norm_nonneg _) (hx i j) 2).trans
    (schur_row (w := fun e => J i e * J j e) (fun e => mul_nonneg (hj i e) (hj j e)) d (hc i j))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (hr i)) (hr j)).trans
    (le_of_eq (by ring))

variable [DecidableEq I]

theorem weighted_relative (hj : ∀ i e, 0 ≤ J i e)
    (hc : ∀ i j, ∑ e, J i e * J j e ≤ C)
    (hx : ∀ i j, ‖X i j‖ ≤ ∑ e, J i e * J j e * d e)
    {a h : I → ℝ} (ha : ∀ i, a i < 1) (hh : ∀ i, 0 < h i) :
    energy (relative a h X) ≤
      C * ∑ e, (d e * column J (fun i => (1-a i)/h i) e) ^ 2 := by
  rw [relative_energy ha hh]
  exact weighted_cost hj hc hx (fun i => div_nonneg (sub_pos.mpr (ha i)).le (hh i).le)

#print axioms XuGap.WardTaper.weighted_cost
#print axioms XuGap.WardTaper.weighted_relative

end XuGap.WardTaper
