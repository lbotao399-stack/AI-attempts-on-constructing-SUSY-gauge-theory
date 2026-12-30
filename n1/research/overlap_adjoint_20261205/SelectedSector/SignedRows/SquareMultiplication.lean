import SignedRows.Schur

/-! Pass a matrix with controlled absolute sums through either side of the same expansion. A selected column or row can retain its own smaller bound. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} {a b c : ℝ}

variable [Fintype I] [Fintype J] [Fintype K] {A : Matrix I J ℝ} {B : Matrix J K ℝ}

omit [Fintype I] in
theorem controls.right (h : controls B.transpose b) (i : I) :
    ∑ k, (A * B) i k ^ 2 ≤ b^2 * ∑ j, A i j ^ 2 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm (A i _)] using h (A i)

omit [Fintype K] in
theorem controls.left (h : controls A a) (k : K) :
    ∑ i, (A * B) i k ^ 2 ≤ a^2 * ∑ j, B j k ^ 2 := h (fun j => B j k)

omit [Fintype I] in
theorem squareRows.right (h : squareRows A a) (g : controls B.transpose b) :
    squareRows (A * B) (a*b) := by
  intro i
  refine (g.right (A := A) i).trans ?_
  rw [mul_pow, mul_comm (a^2)]
  exact mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)

omit [Fintype I] in
theorem squareRows.left (h : squareRows B b) (ha : 0 ≤ a) (p : ∀ i j, 0 ≤ A i j)
    (r : ∀ i, ∑ j, A i j ≤ a) : squareRows (A * B) (a*b) := by
  intro i
  refine (Finset.sum_le_sum fun k _ =>
    mean_cap (A i) (fun j => B j k) (p i) (r i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_pow, sq a, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (r i) (sq_nonneg b))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h j) (p i j)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.controls.right
#print axioms XuGap.SignedRows.controls.left
#print axioms XuGap.SignedRows.squareRows.right
#print axioms XuGap.SignedRows.squareRows.left
