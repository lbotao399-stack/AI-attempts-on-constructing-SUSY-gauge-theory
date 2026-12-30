import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Abel

/-!
Exact finite Gaussian donor at PR #1639, candidate only until v4.32 replay.
This models the literal positive UV20 block at fixed gauge: fine exponent
M=CD, physical S=Q/√3 and noise precision P=3Cc. No D inverse is needed.
-/
namespace UV20MatrixGaussian
open Matrix
noncomputable section
variable {c f : Type*} [Fintype c] [DecidableEq c] [Fintype f] [DecidableEq f]

def joint (P : Matrix c c ℂ) (S : Matrix c f ℂ) (M : Matrix f f ℂ) :
    Matrix (c ⊕ f) (c ⊕ f) ℂ :=
  fromBlocks P (-(P*S)) (-(Sᵀ*P)) (M+Sᵀ*P*S)

def shear (S : Matrix c f ℂ) : Matrix (c ⊕ f) (c ⊕ f) ℂ :=
  fromBlocks (1 : Matrix c c ℂ) S 0 (1 : Matrix f f ℂ)

def diagonal (P : Matrix c c ℂ) (M : Matrix f f ℂ) :
    Matrix (c ⊕ f) (c ⊕ f) ℂ := fromBlocks P 0 0 M

/-- The change χ=ξ+Sλ leaves the top Berezin normalization unchanged. -/
theorem shear_det (S : Matrix c f ℂ) : det (shear S)=1 := by
  unfold shear
  rw [det_fromBlocks_zero₂₁,det_one,det_one,one_mul]

/-- Literal diagonalization of the joint positive precision, no inverse of
M or P is used. -/
theorem shear_joint (P : Matrix c c ℂ) (S : Matrix c f ℂ) (M : Matrix f f ℂ) :
    (shear S)ᵀ * joint P S M * shear S = diagonal P M := by
  unfold shear joint diagonal
  simp [fromBlocks_transpose,fromBlocks_multiply,Matrix.mul_assoc]

def coarseRead : Matrix c (c ⊕ f) ℂ := fromCols 1 0
def fineRead : Matrix f (c ⊕ f) ℂ := fromCols 0 1

theorem coarseRead_shear (S : Matrix c f ℂ) :
    coarseRead * shear S = fromCols 1 S := by
  unfold coarseRead shear
  rw [fromCols_mul_fromBlocks]
  simp

theorem fineRead_shear (S : Matrix c f ℂ) :
    fineRead * shear S = fromCols 0 1 := by
  unfold fineRead shear
  rw [fromCols_mul_fromBlocks]
  simp


end
#print axioms shear_det
#print axioms shear_joint
#print axioms coarseRead_shear
#print axioms fineRead_shear
end UV20MatrixGaussian
