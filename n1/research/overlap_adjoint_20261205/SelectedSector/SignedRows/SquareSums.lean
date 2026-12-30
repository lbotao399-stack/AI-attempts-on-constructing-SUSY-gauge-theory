import GroupedPaths.RowCosts

/-! All square sums use the nonnegative entry prices. The weight in Cauchy–Schwarz is the entry of the matrix being passed through the square sum. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} {a b c : ℝ}

theorem mean_square [Fintype I] (f g : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, f i * g i)^2 ≤ (∑ i, f i) * ∑ i, f i * (g i)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (f i))
    (fun i => Real.sqrt (f i) * g i)
  simp only [← mul_assoc, ← sq, Real.sq_sqrt (hf _), mul_pow] at h
  exact h

theorem mean_cap [Fintype I] (f g : I → ℝ) (hf : ∀ i, 0 ≤ f i) (h : ∑ i, f i ≤ a) :
    (∑ i, f i * g i)^2 ≤ a * ∑ i, f i * (g i)^2 :=
  (mean_square f g hf).trans (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _)))

def squareRows [Fintype J] (A : Matrix I J ℝ) (a : ℝ) : Prop :=
  ∀ i, ∑ j, A i j ^ 2 ≤ a^2

def squareBoth [Fintype I] [Fintype J] (A : Matrix I J ℝ) (a : ℝ) : Prop :=
  squareRows A a ∧ squareRows A.transpose a

theorem squareBoth.transpose [Fintype I] [Fintype J] {A : Matrix I J ℝ}
    (h : squareBoth A a) : squareBoth A.transpose a :=
  ⟨h.2,h.1⟩

theorem squareRows.entry_le [Fintype J] {A B : Matrix I J ℝ} (h : squareRows A a)
    (l : ∀ i j, 0 ≤ B i j) (u : ∀ i j, B i j ≤ A i j) : squareRows B a :=
  fun i => (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (l i j) (u i j) 2).trans (h i)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.mean_square
#print axioms XuGap.SignedRows.mean_cap
#print axioms XuGap.SignedRows.squareRows
#print axioms XuGap.SignedRows.squareBoth
#print axioms XuGap.SignedRows.squareBoth.transpose
#print axioms XuGap.SignedRows.squareRows.entry_le
