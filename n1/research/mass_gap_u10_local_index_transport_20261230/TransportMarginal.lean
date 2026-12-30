import XuGap.TransportCovariance

/-! A principal marginal has the same quadratic form on the read coordinates. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


def subform (s : Finset κ) (C : Matrix κ κ ℝ) (y : κ → ℝ) :=
  ∑ i ∈ s, y i * (∑ j ∈ s, C i j * y j)

theorem subform_eq (s : Finset κ) (C : Matrix κ κ ℝ) (y : κ → ℝ)
    (h : ∀ i ∉ s, y i = 0) : subform s C y = y ⬝ᵥ (C *ᵥ y) := by
  apply Eq.trans (b := ∑ i ∈ s, y i * (C *ᵥ y) i)
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply Finset.sum_subset (Finset.subset_univ s)
    intro j _ hj
    rw [h j hj, mul_zero]
  · apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    rw [h i hi, zero_mul]

omit [Fintype κ] in
theorem weighted_col (s : Finset κ) (B : Matrix ι κ ℝ) (x w : ι → ℝ)
    (h : ∀ j ∉ s, ∀ i, w i ≠ 0 → B i j = 0) :
    ∀ j ∉ s, (Bᵀ *ᵥ taper w x) j = 0 := by
  intro j hj
  apply Finset.sum_eq_zero
  intro i _
  change B i j * (w i * x i) = 0
  by_cases hw : w i = 0
  · simp [hw]
  · rw [h j hj i hw, zero_mul]

theorem marginal_eq (s : Finset κ) (B : Matrix ι κ ℝ) (C : Matrix κ κ ℝ)
    (x w : ι → ℝ) (h : ∀ j ∉ s, ∀ i, w i ≠ 0 → B i j = 0) :
    subform s C (Bᵀ *ᵥ taper w x) =
      taper w x ⬝ᵥ (B *ᵥ (C *ᵥ (Bᵀ *ᵥ taper w x))) := by
  rw [subform_eq s C _ (weighted_col s B x w h), dotProduct_comm (taper w x),
    pairing B, dotProduct_comm]

theorem weight_contract (w x : ι → ℝ) (h : ∀ i, w i ^ 2 ≤ 1) :
    taper w x ⬝ᵥ taper w x ≤ x ⬝ᵥ x := by
  apply Finset.sum_le_sum
  intro i _
  rw [taper_formula]
  calc
    _ = w i ^ 2 * (x i * x i) := by ring
    _ ≤ _ := mul_le_of_le_one_left (mul_self_nonneg _) (h i)

theorem compress_bound (s : Finset κ) (B : Matrix ι κ ℝ) (C : Matrix κ κ ℝ)
    (x w : ι → ℝ) (h : ∀ j ∉ s, ∀ i, w i ≠ 0 → B i j = 0)
    (hw : ∀ i, w i^2 ≤ 1) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ z, z ⬝ᵥ (B *ᵥ (C *ᵥ (Bᵀ *ᵥ z))) ≤ K * (z ⬝ᵥ z)) :
    subform s C (Bᵀ *ᵥ taper w x) ≤ K * (x ⬝ᵥ x) := by
  rw [marginal_eq s B C x w h]
  exact (hb _).trans (mul_le_mul_of_nonneg_left (weight_contract w x hw) hk)

#print axioms XuGap.LocalIndex.subform
#print axioms XuGap.LocalIndex.subform_eq
#print axioms XuGap.LocalIndex.weighted_col
#print axioms XuGap.LocalIndex.marginal_eq
#print axioms XuGap.LocalIndex.weight_contract
#print axioms XuGap.LocalIndex.compress_bound

end XuGap.LocalIndex
end
