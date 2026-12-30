import SignedRows.RelativeRows

/-! Two-sided propagation and the triangle inequality on each actual price row. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {a b : ℝ}
  {l : I → ℝ} {r : J → ℝ} {t : K → ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ}
variable {c : ℝ}

omit [Fintype I] in
theorem relativeRows.add {D : Matrix I J ℝ} (u : relativeRows A l a)
    (v : relativeRows D l b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relativeRows (A+D) l (a+b) := by
  intro i
  have h : (∑ j, A i j * D i j) ≤ a*b*(l i)^2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (D i)).trans ?_
    refine (mul_le_mul (u i) (v i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  simp only [Matrix.add_apply,add_sq, Finset.sum_add_distrib, mul_assoc (2:ℝ),
    ← Finset.mul_sum]
  nlinarith only [u i,v i,h]

theorem relativeBoth.right (u : relativeBoth A l r a) (w : weighted B r t b) :
    relativeBoth (A*B) l t (a*b) := by
  refine ⟨u.1.right w,?_⟩
  rw [Matrix.transpose_mul, mul_comm]
  exact u.2.left w.flip

theorem relativeBoth.left (u : relativeBoth B r t b) (w : weighted A l r a) :
    relativeBoth (A*B) l t (a*b) := by
  refine ⟨u.1.left w,?_⟩
  rw [Matrix.transpose_mul, mul_comm]
  exact u.2.right w.flip

theorem relativeBoth.mono (u : relativeBoth A l r a) (ha : 0 ≤ a) (h : a ≤ b) :
    relativeBoth A l r b := ⟨u.1.mono ha h, u.2.mono ha h⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.relativeRows.add
#print axioms XuGap.SignedRows.relativeBoth.right
#print axioms XuGap.SignedRows.relativeBoth.left
#print axioms XuGap.SignedRows.relativeBoth.mono
