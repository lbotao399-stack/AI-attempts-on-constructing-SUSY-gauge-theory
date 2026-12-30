import SignedRows.SquareMultiplication

/-! The two square sums are taken after totaling every positive path price at each pair of endpoints. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} {a b c : ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
    {α : ℝ} {Ω : Type} {A : Paths Ω α I J} {B : Paths Ω α J K}

theorem uniform (h : A.both a) (ha : 0 ≤ a) :
    weighted A.price (fun _ => 1) (fun _ => 1) a := by
  refine ⟨A.nonneg,ha,fun _ => one_pos,fun _ => one_pos,fun i => ?_,fun j => ?_⟩
  · simp only [mul_one]
    exact h.1 i
  · simp only [mul_one]
    exact h.2 j

theorem square_left (ha : 0 ≤ a) (h : A.both a) (g : squareBoth B.price b) :
    squareBoth (A.mul B).price (a*b) := by
  rw [Paths.mul_price]
  refine ⟨g.1.left ha A.nonneg h.1, ?_⟩
  rw [Matrix.transpose_mul, mul_comm]
  exact g.2.right (uniform h ha).norm

theorem square_right (hb : 0 ≤ b) (h : squareBoth A.price a) (g : B.both b) :
    squareBoth (A.mul B).price (a*b) := by
  rw [Paths.mul_price]
  refine ⟨h.1.right (uniform g hb).flip.norm, ?_⟩
  rw [Matrix.transpose_mul, mul_comm]
  exact h.2.left hb (fun i j => B.nonneg j i) g.2

omit [Fintype I] in
theorem squareRows.add {U W : Matrix I J ℝ} (u : squareRows U a) (w : squareRows W a) :
    squareRows (U+W) (2*a) := by
  intro i
  calc
    _ ≤ ∑ j, 2*(U i j ^ 2 + W i j ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      rw [Matrix.add_apply]
      nlinarith only [sq_nonneg (U i j - W i j)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      nlinarith only [u i, w i]

theorem squareBoth.add {U W : Matrix I J ℝ} (u : squareBoth U a) (w : squareBoth W a) :
    squareBoth (U+W) (2*a) := ⟨u.1.add w.1, u.2.add w.2⟩

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.uniform
#print axioms XuGap.SignedRows.square_left
#print axioms XuGap.SignedRows.square_right
#print axioms XuGap.SignedRows.squareRows.add
#print axioms XuGap.SignedRows.squareBoth.add
