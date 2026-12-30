import Mathlib

/-! Moving a taper from one side of a transported map to the other. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
variable {ι κ : Type*} [Fintype ι] [Fintype κ]


def taper (w z : ι → ℝ) (i : ι) := w i * z i

def commute (T : Matrix ι κ ℝ) (w : ι → ℝ) (v x : κ → ℝ) :=
  taper w (T *ᵥ x) - T *ᵥ taper v x

theorem pairing (T : Matrix ι κ ℝ) (x : κ → ℝ) (y : ι → ℝ) :
    (T *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Tᵀ *ᵥ y) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

omit [Fintype ι] in
theorem commute_entry (T : Matrix ι κ ℝ) (w : ι → ℝ) (v x : κ → ℝ) (i : ι) :
    commute T w v x i = ∑ j, T i j * (w i-v j) * x j := by
  simp only [commute, taper, Pi.sub_apply, mulVec, dotProduct, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

omit [Fintype ι] in
theorem taper_formula (w x : ι → ℝ) (i : ι) : taper w x i = w i * x i := rfl

omit [Fintype ι] in
theorem commute_small (T : Matrix ι κ ℝ) (w : ι → ℝ) (v x : κ → ℝ) (i : ι)
    {D B M : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B)
    (h : ∀ j, T i j ≠ 0 → |w i - v j| ≤ D)
    (hx : ∀ j, |x j| ≤ B) (ht : ∑ j, |T i j| ≤ M) :
    |commute T w v x i| ≤ M * D * B := by
  rw [commute_entry]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j, |T i j| * D * B := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : T i j = 0
      · simp [hj]
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h j hj) (abs_nonneg _)) (hx j)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) hD)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hD) hB

#print axioms XuGap.LocalIndex.taper
#print axioms XuGap.LocalIndex.commute
#print axioms XuGap.LocalIndex.pairing
#print axioms XuGap.LocalIndex.commute_entry
#print axioms XuGap.LocalIndex.taper_formula
#print axioms XuGap.LocalIndex.commute_small

end XuGap.LocalIndex
end
