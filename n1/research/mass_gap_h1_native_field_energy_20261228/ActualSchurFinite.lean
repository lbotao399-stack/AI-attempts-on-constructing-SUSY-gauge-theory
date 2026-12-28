import XuGap.EnergyBlocks
noncomputable section
open scoped BigOperators
namespace XuGap

/-! Finite positive row/column Schur estimate. This is used on the
actual limiting curl blocks after the linear-in-energy shell bound. -/
theorem actualSchurFinite {J K : Type*} (s : Finset J) (t : Finset K)
    (b : J → K → ℝ) (z : K → ℝ) (C D : ℝ)
    (hb : ∀ j ∈ s, ∀ k ∈ t, 0 ≤ b j k) (hC : 0 ≤ C)
    (hrow : ∀ j ∈ s, ∑ k ∈ t, b j k ≤ C)
    (hcol : ∀ k ∈ t, ∑ j ∈ s, b j k ≤ D) :
    ∑ j ∈ s, (∑ k ∈ t, b j k*z k)^2 ≤ C*D*∑ k ∈ t,z k^2 := by
  calc
    _ ≤ ∑ j ∈ s, C*∑ k ∈ t, b j k*z k^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul t
        (r := fun k => b j k*z k) (f := fun k => b j k) (g := fun k => b j k*z k^2)
        (hb j hj) (fun k hk => mul_nonneg (hb j hj k hk) (sq_nonneg _)) (fun k _ => by ring)
      exact h.trans (mul_le_mul_of_nonneg_right (hrow j hj) (Finset.sum_nonneg fun k hk =>
        mul_nonneg (hb j hj k hk) (sq_nonneg _)))
    _ = C*∑ k ∈ t, (∑ j ∈ s, b j k)*z k^2 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ C*(∑ k ∈ t, D*z k^2) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (hcol k hk) (sq_nonneg _)) hC
    _ = _ := by rw [← Finset.mul_sum,mul_assoc]
#print axioms XuGap.actualSchurFinite
end XuGap
