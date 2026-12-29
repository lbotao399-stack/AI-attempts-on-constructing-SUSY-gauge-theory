import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Trace
set_option maxHeartbeats 1000000

open Matrix

/-- After reordering the missing singular columns to the right, the dual
rows append precisely the bottom block (0,I). -/
theorem complete_minor {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) :
    (fromBlocks A B (0 : Matrix κ ι ℂ) (1 : Matrix κ κ ℂ)).det = A.det := by
  rw [det_fromBlocks_zero₂₁,det_one,mul_one]

variable {n : ℕ}

/-- The cofactor after removing the sparse column is the determinant
with just one test replaced, including the Laplace sign. -/
theorem replace_test (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i j : Fin (n+1)) :
    (A.updateRow i (fun k => if j=k then 1 else 0)).det =
      (-1 : ℂ)^((i:ℕ)+(j:ℕ)) * (A.submatrix i.succAbove j.succAbove).det := by
  rw [det_succ_row _ i, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

theorem column_recovery (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (j : Fin (n+1)) :
    A.det = ∑ i, A i j * (A.updateRow i (fun k => if j=k then 1 else 0)).det := by
  rw [det_succ_column A j]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [replace_test]
  ring

/-- The column annihilates every exceptional entry. Only rows with
small entries are charged a replacement price. -/
theorem sparse_column (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (j : Fin (n+1))
    (τ B : ℝ) (tp : 0 ≤ τ) (bp : 0 ≤ B)
    (cap : ∀ i, A i j = 0 ∨
      (‖A i j‖ ≤ τ ∧ ‖(A.updateRow i (fun k => if j=k then 1 else 0)).det‖ ≤ B)) :
    ‖A.det‖ ≤ ((n:ℝ)+1) * (τ*B) := by
  rw [column_recovery A j]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n+1), τ * B := by
      refine Finset.sum_le_sum ?_
      intro i _
      rw [norm_mul]
      rcases cap i with h|⟨h,g⟩
      · rw [h,norm_zero,zero_mul]
        exact mul_nonneg tp bp
      exact mul_le_mul h g (norm_nonneg _) tp
    _ = _ := by simp

#print axioms Overlap.Trace.complete_minor
#print axioms Overlap.Trace.replace_test
#print axioms Overlap.Trace.column_recovery
#print axioms Overlap.Trace.sparse_column

end Overlap.Trace
