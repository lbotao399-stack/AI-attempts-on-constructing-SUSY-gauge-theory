import XuGap.FrameDeterminant

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Right action on all physical source rows
-/

variable {N k : ℕ} (A T : Kernel N) (f : Rows N k)

def changeRows (T : Kernel N) (f : Rows N k) : Rows N k := fun j => f j ᵥ* T

theorem basis_matrix (N : ℕ) : Matrix.of (basisRow (N := N)) = 1 := by
  ext i j
  rw [Matrix.one_apply]
  rfl

theorem change_basis (b : Fin N) : basisRow b ᵥ* T = T b := by
  change (Matrix.of (basisRow (N := N)) * T) b = _
  rw [basis_matrix,one_mul]

theorem change_append (u v : Row N) :
    changeRows T (appendRows f u v) =
      appendRows (changeRows T f) (u ᵥ* T) (v ᵥ* T) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    rw [changeRows,append_left,append_left]
    rfl
  · intro i
    rw [changeRows,append_right,append_right]
    fin_cases i <;> rfl

theorem skew_congruence (s : Skew A) : Skew (Tᵀ * A * T) := by
  have h : Aᵀ = -A := by ext i j; exact s i j
  have e : (Tᵀ * A * T)ᵀ = -(Tᵀ * A * T) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h,
      neg_mul,mul_neg,mul_assoc]
  intro i j
  exact congrArg (fun M : Kernel N => M i j) e

variable [NeZero N]

theorem highest_det (g : Rows N N) :
    orderedWord N N A g = (Matrix.of g).det := by
  have p : orderedWord N N A basisRow = 1 := (top_word A 1).trans orientation_one
  have h := frame_det A basisRow (Matrix.of g)ᵀ
  rw [p,one_mul,Matrix.det_transpose,basis_matrix] at h
  simpa only [Matrix.vecMul_one] using h

theorem highest_change (g : Rows N N) :
    orderedWord N N (Tᵀ * A * T) (changeRows T g) = orderedWord N N A g * T.det := by
  rw [highest_det,highest_det,← Matrix.det_mul]
  rfl

#print axioms XuGap.OriginalMeasure.basis_matrix
#print axioms XuGap.OriginalMeasure.change_basis
#print axioms XuGap.OriginalMeasure.change_append
#print axioms XuGap.OriginalMeasure.skew_congruence
#print axioms XuGap.OriginalMeasure.highest_det
#print axioms XuGap.OriginalMeasure.highest_change

end XuGap.OriginalMeasure
