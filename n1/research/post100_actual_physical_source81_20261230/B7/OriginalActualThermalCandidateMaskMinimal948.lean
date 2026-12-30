import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualThermalCandidateMask948
noncomputable section
variable {B:Type} [Fintype B] [DecidableEq B]

/-- Original typed H200 potential row list B is fixed before field
values. An actual active weighted omitted subset I only switches
diagonal J factors; absent rows have exact zero J. -/
def maskJ (I:Finset B) (w:B→ℝ) : Matrix B B ℝ :=
  Matrix.diagonal (fun b=>if b∈I then w b else 0)

def maskV (P:Matrix B B ℝ) (I:Finset B) (w:B→ℝ) : Matrix B B ℝ :=
  1-maskJ I w*P*maskJ I w

theorem inactiveV_row (P:Matrix B B ℝ) (I:Finset B) (w:B→ℝ) (i j:B) (hi:i∉I) :
    maskV P I w i j=(1:Matrix B B ℝ) i j := by
  simp [maskV,maskJ,Matrix.diagonal_mul,Matrix.mul_diagonal,hi]

theorem inactiveV_col (P:Matrix B B ℝ) (I:Finset B) (w:B→ℝ) (i j:B) (hj:j∉I) :
    maskV P I w i j=(1:Matrix B B ℝ) i j := by
  simp [maskV,maskJ,Matrix.diagonal_mul,Matrix.mul_diagonal,hj]

/-- Fixed candidate space has an exact identity completion on every
inactive row; its inverse does not require a new numerical mask or
a larger physical Gaussian variable list. -/
theorem inactiveInverse_row (P:Matrix B B ℝ) (I:Finset B) (w:B→ℝ)
    (R:Matrix B B ℝ) (h:maskV P I w*R=1) (i j:B) (hi:i∉I) :
    R i j=(1:Matrix B B ℝ) i j := by
  have hh:=congrArg (fun M:Matrix B B ℝ=>M i j) h
  simp only [Matrix.mul_apply] at hh
  simp_rw [inactiveV_row P I w i _ hi] at hh
  simpa only [←Matrix.mul_apply,Matrix.one_mul] using hh

theorem inactiveInverse_col (P:Matrix B B ℝ) (I:Finset B) (w:B→ℝ)
    (R:Matrix B B ℝ) (h:R*maskV P I w=1) (i j:B) (hj:j∉I) :
    R i j=(1:Matrix B B ℝ) i j := by
  have hh:=congrArg (fun M:Matrix B B ℝ=>M i j) h
  simp only [Matrix.mul_apply] at hh
  simp_rw [inactiveV_col P I w _ j hj] at hh
  simpa only [←Matrix.mul_apply,Matrix.mul_one] using hh

/-- Weighted Schur factor J R J vanishes on every absent candidate
row or column even for a dense active same-owner inverse. This is
a fixed-candidate support statement, not a weighted decay claim. -/
theorem inactiveSchur (I:Finset B) (w:B→ℝ) (R:Matrix B B ℝ) (i j:B)
    (h:i∉I∨j∉I) : (maskJ I w*R*maskJ I w) i j=0 := by
  rcases h with hi|hj
  · simp [maskJ,Matrix.diagonal_mul,Matrix.mul_diagonal,hi]
  · simp [maskJ,Matrix.diagonal_mul,Matrix.mul_diagonal,hj]

end
end XuGap.OriginalActualThermalCandidateMask948
#print axioms XuGap.OriginalActualThermalCandidateMask948.inactiveInverse_row
#print axioms XuGap.OriginalActualThermalCandidateMask948.inactiveInverse_col
#print axioms XuGap.OriginalActualThermalCandidateMask948.inactiveSchur
