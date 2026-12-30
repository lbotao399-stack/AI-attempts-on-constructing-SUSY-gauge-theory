import Persistence

/-! A two-sided balance for a compressed inverse. Its quadratic scaling only
requires a first-order expansion of the shifted solve and the Wilson columns. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def limitExpr (B T C : Op J) :=
  (1/4:ℂ) • (B - (2:ℂ) • (Tᴴ*C-Cᴴ*T) + (8:ℂ) • (Tᴴ*T))

theorem exact_balance (B R C : Op J)
    (gw : R+Rᴴ=(4:ℂ) • (Rᴴ*R)) (sk : B=(2:ℂ) • (Rᴴ*C-Cᴴ*R)) :
    R = limitExpr B R (C+1-R) := by
  unfold limitExpr
  rw [show (8:ℂ) • (Rᴴ*R) = (2:ℂ) • ((4:ℂ) • (Rᴴ*R)) by module]
  rw [← gw, sk]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
    Matrix.mul_sub, Matrix.mul_add,Matrix.mul_one,
    Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul]
  module

omit [DecidableEq J] in
theorem balance_scale (B T C : Op J) (t : ℝ) :
    ((t:ℂ)^2)⁻¹ • limitExpr B T C =
    limitExpr (((t:ℂ)^2)⁻¹ • B) ((t:ℂ)⁻¹ • T) ((t:ℂ)⁻¹ • C) := by
  simp only [limitExpr,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    map_inv₀,Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_add,smul_smul]
  module

def remainderCol (X v : Matrix I J ℂ) (t : ℝ) := (t:ℂ)⁻¹ • (v - X)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem restore_col (X v : Matrix I J ℂ) (t : ℝ) (ht : t ≠ 0) :
    X + (t:ℂ) • remainderCol X v t = v := by
  rw [remainderCol, smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ht),add_sub_cancel]

theorem reduced_balance (A : Op I) (X v : Matrix I J ℂ) (R : Op J)
    (unit : Xᴴ * X = 1) (r : R=1-Xᴴ*v) (t : ℝ) (ht : t ≠ 0)
    (xz : Xᴴ * (A - star A) * X = 0)
    (gw : R+Rᴴ=(4:ℂ) • (Rᴴ*R))
    (sk : vᴴ*(A-star A)*v=(2:ℂ) • (Rᴴ*(Xᴴ*A*v)-(Xᴴ*A*v)ᴴ*R)) :
    ((t:ℂ)^2)⁻¹ • R = limitExpr
      (skewTest A (diffCol A X t - diffCol (star A) X t) (remainderCol X v t))
      (-(Xᴴ * remainderCol X v t)) ((diffCol (star A) X t)ᴴ * v) := by
  have nz := Complex.ofReal_ne_zero.mpr ht
  have g : (A-star A)*X = (t:ℂ) • (diffCol A X t - diffCol (star A) X t) := by
    rw [diffCol,diffCol,smul_sub,smul_inv_smul₀ nz,smul_inv_smul₀ nz,
      ← Matrix.sub_mul,add_sub_add_right_eq_sub]
  have q := skew_expand A X (remainderCol X v t) _ t g xz
  rw [restore_col X v t ht,smul_smul,← sq] at q
  have p : (t:ℂ)⁻¹ • R = -(Xᴴ * remainderCol X v t) := by
    rw [r,remainderCol,Matrix.mul_smul,Matrix.mul_sub,unit,← smul_neg,neg_sub]
  have a : (t:ℂ)⁻¹ • (Xᴴ*A*v+1-R) = (diffCol (star A) X t)ᴴ*v := by
    rw [r,diffCol, Matrix.conjTranspose_smul,Complex.star_def,map_inv₀,
      Complex.conj_ofReal,Matrix.conjTranspose_mul,Matrix.conjTranspose_add,
      Matrix.conjTranspose_one,← Matrix.star_eq_conjTranspose,star_star,
      Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul]
    congr 1
    abel
  rw [exact_balance _ _ _ gw sk,balance_scale,p,a,q,inv_smul_smul₀ (pow_ne_zero 2 nz)]

#print axioms exact_balance
#print axioms balance_scale
#print axioms restore_col
#print axioms reduced_balance
end Actual1655.EvenFlux
