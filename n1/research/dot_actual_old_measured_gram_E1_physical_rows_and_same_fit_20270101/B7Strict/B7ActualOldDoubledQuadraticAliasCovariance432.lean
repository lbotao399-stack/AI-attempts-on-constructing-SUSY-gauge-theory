import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Complex.Basic

/-! Exact finite covariance pushforward of the genuine Fourier aliases.
This is an algebraic linear Gaussian covariance identity, not nonlinear law. -/
noncomputable section
namespace B7ActualDoubledQuadratic
open Matrix
open scoped Matrix BigOperators
variable {K I O:Type} [Fintype K] [Fintype I] [Fintype O] [DecidableEq K]

def blockMap (B:K→Matrix O I ℂ) : Matrix O (K×I) ℂ :=
  fun i k=>B k.1 i k.2

def blockCov (C:K→Matrix I I ℂ) : Matrix (K×I) (K×I) ℂ :=
  fun i j=> if i.1=j.1 then C i.1 i.2 j.2 else 0

theorem blockMap_cov_entry (B:K→Matrix O I ℂ) (C:K→Matrix I I ℂ) (i:O) (k:K) (a:I) :
    (blockMap B * blockCov C) i (k,a) = (B k*C k) i a := by
  classical
  simp only [Matrix.mul_apply,blockMap,blockCov,Fintype.sum_prod_type,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  simp

theorem covariance_push (B:K→Matrix O I ℂ) (C:K→Matrix I I ℂ) :
    blockMap B * blockCov C * (blockMap B).conjTranspose =
      ∑ k, B k*C k*(B k).conjTranspose := by
  classical
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,blockMap,Matrix.sum_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  exact blockMap_cov_entry B C i k a

end B7ActualDoubledQuadratic
