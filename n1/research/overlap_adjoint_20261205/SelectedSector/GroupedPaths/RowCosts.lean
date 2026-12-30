import GroupedPaths.PathBlocks

/-! Directional sums of prices. The forward and reverse sums may have different bounds. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open scoped Matrix
variable {Ω l m n : Type} {α : ℝ}

def Paths.row [Fintype n] (A : Paths Ω α m n) (i : m) : ℝ := ∑ j, A.price i j

def Paths.cap [Fintype n] (A : Paths Ω α m n) (a : ℝ) : Prop := ∀ i, A.row i ≤ a

def Paths.both [Fintype m] [Fintype n] (A : Paths Ω α m n) (a : ℝ) : Prop :=
  A.cap a ∧ A.transpose.cap a

theorem Paths.row_nn [Fintype n] (A : Paths Ω α m n) (i : m) : 0 ≤ A.row i :=
  Finset.sum_nonneg (fun j _ => A.nonneg i j)

theorem Paths.row_single [Fintype n] (A : Paths Ω α m n) (i : m) (j : n) :
    A.price i j ≤ A.row i :=
  Finset.single_le_sum (f := A.price i) (fun k _ => A.nonneg i k) (Finset.mem_univ j)

theorem Paths.mul_row [Fintype m] [Fintype n] (A : Paths Ω α l m) (B : Paths Ω α m n)
    {b : ℝ} (hB : B.cap b) (i : l) : (A.mul B).row i ≤ A.row i * b := by
  unfold Paths.row
  rw [Paths.mul_price]
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hB k) (A.nonneg i k)

theorem Paths.mul_transpose_row [Fintype m] [Fintype l]
    (A : Paths Ω α l m) (B : Paths Ω α m n) {a : ℝ}
    (hA : A.transpose.cap a) (j : n) :
    (A.mul B).transpose.row j ≤ B.transpose.row j * a := by
  have h := B.transpose.mul_row A.transpose hA j
  simpa only [Paths.row, Paths.mul_price, Paths.transpose_price, Matrix.transpose_mul] using h

theorem Paths.mul_both [Fintype l] [Fintype m] [Fintype n]
    {A : Paths Ω α l m} {B : Paths Ω α m n} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : A.both a) (hB : B.both b) : (A.mul B).both (a*b) := by
  constructor
  · exact fun i => (A.mul_row B hB.1 i).trans (mul_le_mul_of_nonneg_right (hA.1 i) hb)
  · intro j
    rw [mul_comm a b]
    exact (A.mul_transpose_row B hA.2 j).trans (mul_le_mul_of_nonneg_right (hB.2 j) ha)

theorem Paths.transpose_both [Fintype m] [Fintype n] {A : Paths Ω α m n} {a : ℝ}
    (h : A.both a) : A.transpose.both a := ⟨h.2, h.1⟩

theorem Paths.adjoint_both [Fintype m] [Fintype n] {A : Paths Ω α m n} {a : ℝ}
    (h : A.both a) : A.adjoint.both a := ⟨h.2, h.1⟩

theorem Paths.unit_row [Fintype n] [DecidableEq n] (i : n) :
    (Paths.unit : Paths Ω α n n).row i = 1 := by
  simp [Paths.row, Paths.unit_price, Matrix.one_apply]

theorem Paths.unit_both [Fintype n] [DecidableEq n] :
    (Paths.unit : Paths Ω α n n).both 1 := by
  constructor
  · exact fun i => (Paths.unit_row i).le
  · intro i
    simp [Paths.row, Paths.transpose_price, Paths.unit_price, Matrix.one_apply]

theorem Paths.zero_row [Fintype n] (i : m) :
    (Paths.zero : Paths Ω α m n).row i = 0 := by
  simp [Paths.row, Paths.zero_price]

theorem Paths.zero_both [Fintype m] [Fintype n] :
    (Paths.zero : Paths Ω α m n).both 0 := by
  constructor <;> intro i <;> simp [Paths.row, Paths.transpose_price, Paths.zero_price]

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Paths.row
#print axioms XuGap.GroupedPaths.Paths.cap
#print axioms XuGap.GroupedPaths.Paths.both
#print axioms XuGap.GroupedPaths.Paths.row_nn
#print axioms XuGap.GroupedPaths.Paths.row_single
#print axioms XuGap.GroupedPaths.Paths.mul_row
#print axioms XuGap.GroupedPaths.Paths.mul_transpose_row
#print axioms XuGap.GroupedPaths.Paths.mul_both
#print axioms XuGap.GroupedPaths.Paths.transpose_both
#print axioms XuGap.GroupedPaths.Paths.adjoint_both
#print axioms XuGap.GroupedPaths.Paths.unit_row
#print axioms XuGap.GroupedPaths.Paths.unit_both
#print axioms XuGap.GroupedPaths.Paths.zero_row
#print axioms XuGap.GroupedPaths.Paths.zero_both
