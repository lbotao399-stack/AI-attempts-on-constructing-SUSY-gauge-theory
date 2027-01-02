import SignedRows.SquareSums

/-! Two end weights give an ordinary Euclidean operator bound on the nonnegative matrix. The intermediate factors cancel in the actual matrix product. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} {a b c : ℝ}

variable [Fintype I] [Fintype J] {A : Matrix I J ℝ}

def controls (A : Matrix I J ℝ) (a : ℝ) : Prop :=
  ∀ v : J → ℝ, (∑ i, (∑ j, A i j * v j)^2) ≤ a^2 * ∑ j, (v j)^2

structure weighted (A : Matrix I J ℝ) (l : I → ℝ) (r : J → ℝ) (a : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  pos : 0 ≤ a
  lhs : ∀ i, 0 < l i
  rhs : ∀ j, 0 < r j
  row : ∀ i, ∑ j, A i j * r j ≤ a * l i
  col : ∀ j, ∑ i, A i j * l i ≤ a * r j

variable {l : I → ℝ} {r : J → ℝ}

theorem weighted.flip (h : weighted A l r a) : weighted A.transpose r l a :=
  ⟨fun i j => h.nn j i, h.pos, h.rhs, h.lhs, h.col, h.row⟩

theorem weighted.one_row (h : weighted A l r a) (v : J → ℝ) (i : I) :
    (∑ j, A i j * v j)^2 ≤ a * ∑ j, (A i j*l i) * ((v j)^2/r j) := by
  have t := mean_cap (fun j => A i j * r j) (fun j => v j / r j)
    (fun j => mul_nonneg (h.nn i j) (h.rhs j).le) (h.row i)
  have e (j : J) : A i j * r j * (v j / r j) = A i j * v j := by
    field_simp [(h.rhs j).ne']
  simp_rw [e] at t
  refine t.trans (le_of_eq ?_)
  rw [mul_assoc, Finset.mul_sum (a := l i)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp [(h.rhs j).ne']

theorem weighted.norm (h : weighted A l r a) : controls A a := by
  intro v
  refine (Finset.sum_le_sum fun i _ => h.one_row v i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq a, mul_assoc, Finset.mul_sum (a := a)
    (f := fun j => (v j)^2)]
  apply mul_le_mul_of_nonneg_left _ h.pos
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (h.col j) (div_nonneg (sq_nonneg _) (h.rhs j).le)).trans ?_
  exact le_of_eq (by field_simp [(h.rhs j).ne'])

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.controls
#print axioms XuGap.SignedRows.weighted
#print axioms XuGap.SignedRows.weighted.flip
#print axioms XuGap.SignedRows.weighted.one_row
#print axioms XuGap.SignedRows.weighted.norm
