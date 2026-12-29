import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Separated
set_option maxHeartbeats 1000000

open scoped InnerProductSpace
variable {ι : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Whole spectral ties give mutually orthogonal components even when
each component has dimension greater than one. -/
theorem orthogonal_sum (s : Finset ι) (v : ι → E)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi,inner_self_eq_norm_sq]
  intro j hj hji
  exact orth i hi j hj (Ne.symm hji)

theorem mask_price (s : Finset ι) (v : ι → E)
    (orth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i,v j⟫_ℂ = 0)
    (z : ι → ℂ) (C : ℝ) (cap : ∀ i ∈ s, ‖z i‖ ≤ C) :
    ‖∑ i ∈ s, z i • v i‖^2 ≤ C^2 * ‖∑ i ∈ s, v i‖^2 := by
  have t : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪z i • v i,z j • v j⟫_ℂ = 0 := by
    intro i hi j hj h
    rw [inner_smul_left,inner_smul_right,orth i hi j hj h,mul_zero,mul_zero]
  rw [orthogonal_sum s _ t,orthogonal_sum s _ orth, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [norm_smul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (cap i hi) 2) (sq_nonneg _)

/-- Subtracting a common multiple of the uncut row from each
projected row changes the coefficient cap by its l1 cost. -/
theorem adjust {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) (v : ι → F) (z a : ι → ℂ) :
    (∑ i ∈ s, z i • (v i - a i • ∑ j ∈ s, v j)) =
     ∑ i ∈ s, (z i - ∑ j ∈ s, z j * a j) • v i := by
  simp only [smul_sub,smul_smul,sub_smul,Finset.sum_sub_distrib]
  rw [← Finset.sum_smul,Finset.smul_sum]

theorem adjusted_cap (s : Finset ι) (z a : ι → ℂ)
    (C : ℝ) (h : ∀ i ∈ s, ‖z i‖ ≤ C) {i : ι} (hi : i ∈ s) :
    ‖z i - ∑ j ∈ s, z j * a j‖ ≤ C * (1 + ∑ j ∈ s, ‖a j‖) := by
  rw [mul_add,mul_one,Finset.mul_sum]
  refine (norm_sub_le _ _).trans (add_le_add (h _ hi) ((norm_sum_le _ _).trans ?_))
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h j hj) (norm_nonneg _)

#print axioms Overlap.Separated.orthogonal_sum
#print axioms Overlap.Separated.mask_price
#print axioms Overlap.Separated.adjust
#print axioms Overlap.Separated.adjusted_cap

end Overlap.Separated
