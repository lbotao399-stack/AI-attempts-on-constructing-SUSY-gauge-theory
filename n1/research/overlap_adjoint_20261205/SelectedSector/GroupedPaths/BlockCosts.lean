import GroupedPaths.RowCosts

/-! Directional costs of the three constituent blocks. Disjoint stacking adds costs across the stack and selects a single cost in the opposite direction. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ}

variable [Fintype l] [Fintype m] [Fintype n]

omit [Fintype l] in
theorem Paths.cols_row (A : Paths Ω α l m) (B : Paths Ω α l n) (i : l) :
    (A.cols B).row i = A.row i + B.row i := by
  simp only [Paths.row, Paths.cols_price, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]

omit [Fintype m] [Fintype n] in
theorem Paths.cols_left (A : Paths Ω α l m) (B : Paths Ω α l n) (j : m) :
    (A.cols B).transpose.row (.inl j) = A.transpose.row j := rfl

omit [Fintype m] [Fintype n] in
theorem Paths.cols_right (A : Paths Ω α l m) (B : Paths Ω α l n) (j : n) :
    (A.cols B).transpose.row (.inr j) = B.transpose.row j := rfl

omit [Fintype l] in
theorem Paths.rows_col (A : Paths Ω α m l) (B : Paths Ω α n l) (i : l) :
    (A.rows B).transpose.row i = A.transpose.row i + B.transpose.row i :=
  Paths.cols_row _ _ i

omit [Fintype m] [Fintype n] in
theorem Paths.rows_left (A : Paths Ω α m l) (B : Paths Ω α n l) (j : m) :
    (A.rows B).row (.inl j) = A.row j := rfl

omit [Fintype m] [Fintype n] in
theorem Paths.rows_right (A : Paths Ω α m l) (B : Paths Ω α n l) (j : n) :
    (A.rows B).row (.inr j) = B.row j := rfl

theorem Paths.cols_both {A : Paths Ω α l m} {B : Paths Ω α l n} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : A.both a) (hB : B.both b) :
    (A.cols B).both (a+b) := by
  constructor
  · intro i
    rw [Paths.cols_row]
    exact add_le_add (hA.1 i) (hB.1 i)
  · rintro (j|j)
    · exact (hA.2 j).trans (le_add_of_nonneg_right hb)
    · exact (hB.2 j).trans (le_add_of_nonneg_left ha)

theorem Paths.rows_both {A : Paths Ω α m l} {B : Paths Ω α n l} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : A.both a) (hB : B.both b) :
    (A.rows B).both (a+b) :=
  Paths.transpose_both (Paths.cols_both ha hb (Paths.transpose_both hA) (Paths.transpose_both hB))

omit [Fintype l] in
theorem Paths.add_both {A B : Paths Ω α m n} {a b : ℝ}
    (hA : A.both a) (hB : B.both b) : (A.add B).both (a+b) := by
  constructor
  · intro i
    simp only [Paths.row, Paths.add_price, Matrix.add_apply, Finset.sum_add_distrib]
    exact add_le_add (hA.1 i) (hB.1 i)
  · intro j
    simp only [Paths.row, Paths.transpose_price, Paths.add_price, Matrix.transpose_apply,
      Matrix.add_apply, Finset.sum_add_distrib]
    exact add_le_add (hA.2 j) (hB.2 j)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.cols_row
#print axioms XuGap.GroupedPaths.Paths.cols_left
#print axioms XuGap.GroupedPaths.Paths.cols_right
#print axioms XuGap.GroupedPaths.Paths.rows_col
#print axioms XuGap.GroupedPaths.Paths.rows_left
#print axioms XuGap.GroupedPaths.Paths.rows_right
#print axioms XuGap.GroupedPaths.Paths.cols_both
#print axioms XuGap.GroupedPaths.Paths.rows_both
#print axioms XuGap.GroupedPaths.Paths.add_both
