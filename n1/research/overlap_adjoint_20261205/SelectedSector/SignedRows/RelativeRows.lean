import SignedRows.WeightProduct

/-! A square sum measured in units of a single endpoint weight passes through the matching weighted product in either direction. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {a b : ℝ}
  {l : I → ℝ} {r : J → ℝ} {t : K → ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ}
variable {c : ℝ}

def relativeRows (A : Matrix I J ℝ) (l : I → ℝ) (a : ℝ) : Prop :=
  ∀ i, ∑ j, A i j ^ 2 ≤ (a * l i)^2

def relativeBoth (A : Matrix I J ℝ) (l : I → ℝ) (r : J → ℝ) (a : ℝ) : Prop :=
  relativeRows A l a ∧ relativeRows A.transpose r a

omit [Fintype I] in
theorem relativeRows.mono (u : relativeRows A l a) (ha : 0 ≤ a) (h : a ≤ b) :
    relativeRows A l b := by
  intro i
  refine (u i).trans ?_
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) (sq_nonneg _)

omit [Fintype I] in
theorem relativeRows.right (u : relativeRows A l a) (w : weighted B r t b) :
    relativeRows (A*B) l (a*b) := by
  intro i
  refine (w.flip.norm.right (A := A) i).trans ?_
  rw [mul_comm a b, mul_assoc, mul_pow b]
  exact mul_le_mul_of_nonneg_left (u i) (sq_nonneg _)

theorem relativeRows.left (v : relativeRows B r b) (w : weighted A l r a) :
    relativeRows (A*B) l (a*b) := by
  intro i
  refine (Finset.sum_le_sum (fun k _ => w.one_row (fun j => B j k) i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have z : ∑ j, ∑ k, (A i j*l i)*(B j k^2/r j) ≤
      ∑ j, (l i*b^2)*(A i j*r j) := by
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.mul_sum,← Finset.sum_div]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (v j) (w.rhs j).le)
      (mul_nonneg (w.nn _ _) (w.lhs _).le)).trans (le_of_eq ?_)
    field_simp [(w.rhs j).ne']
  rw [← Finset.mul_sum] at z
  refine (mul_le_mul_of_nonneg_left (z.trans (mul_le_mul_of_nonneg_left (w.row i)
    (mul_nonneg (w.lhs i).le (sq_nonneg _)))) w.pos).trans (le_of_eq ?_)
  ring

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.relativeRows
#print axioms XuGap.SignedRows.relativeBoth
#print axioms XuGap.SignedRows.relativeRows.mono
#print axioms XuGap.SignedRows.relativeRows.right
#print axioms XuGap.SignedRows.relativeRows.left
