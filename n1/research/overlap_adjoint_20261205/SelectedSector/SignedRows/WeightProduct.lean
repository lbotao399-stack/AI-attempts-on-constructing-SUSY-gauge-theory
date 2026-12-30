import SignedRows.SquareMultiplication

/-! Composition with the intermediate end weights retained until the original matrix product is formed. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {a b : ℝ}
  {l : I → ℝ} {r : J → ℝ} {t : K → ℝ} {A : Matrix I J ℝ} {B : Matrix J K ℝ}

theorem weighted.product_row (h : weighted A l r a) (g : weighted B r t b) (i : I) :
    ∑ k, (A * B) i k * t k ≤ a*b*l i := by
  simp only [Matrix.mul_apply,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, A i j * (b*r j) := Finset.sum_le_sum fun j _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (g.row j) (h.nn i j)
    _ ≤ _ := by
      simp only [mul_left_comm (A i _), ← Finset.mul_sum]
      rw [mul_left_comm a]
      exact mul_le_mul_of_nonneg_left (h.row i) g.pos

theorem weighted.product (h : weighted A l r a) (g : weighted B r t b) :
    weighted (A * B) l t (a*b) := by
  refine ⟨fun i k => ?_, mul_nonneg h.pos g.pos,h.lhs,g.rhs,h.product_row g,fun k => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (h.nn i j) (g.nn j k)
  · simpa only [← Matrix.transpose_mul, Matrix.transpose_apply, mul_comm b a] using
      g.flip.product_row h.flip k

theorem weighted.entry (h : weighted A l r a) (i : I) (j : J) :
    A i j ≤ a * (l i / r j) := by
  rw [← mul_div_assoc,le_div_iff₀ (h.rhs j)]
  exact (Finset.single_le_sum (f := fun k => A i k * r k)
    (fun k _ => mul_nonneg (h.nn _ _) (h.rhs k).le) (Finset.mem_univ j)).trans (h.row i)

theorem weighted.unit [DecidableEq I] (h : ∀ i, 0 < l i) :
    weighted (1 : Matrix I I ℝ) l l 1 := by
  refine ⟨fun i j => ?_, zero_le_one,h,h,fun i => ?_,fun j => ?_⟩
  · rw [Matrix.one_apply]; split <;> simp
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weighted.product_row
#print axioms XuGap.SignedRows.weighted.product
#print axioms XuGap.SignedRows.weighted.entry
#print axioms XuGap.SignedRows.weighted.unit
