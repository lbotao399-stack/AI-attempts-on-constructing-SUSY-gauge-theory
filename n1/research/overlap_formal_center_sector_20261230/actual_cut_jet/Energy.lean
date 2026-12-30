import JetDefs

/-! Wilson multiplier and exact compression of the skew part. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I J : Type} [Fintype I] [DecidableEq I]

def tangential (A R : Op I) := R * (1 + star A) + star A * (1 + A)

theorem tangent_factor (A R : Op I) (hr : R ^ 2 = star A * A) :
    tangential A R = (R+1) * (star A+R) := by
  rw [tangential,add_mul,one_mul,mul_add,mul_add,mul_add,mul_one,mul_one,← sq,hr]
  abel

def skewTest (A : Op I) (G V : Matrix I J ℂ) :=
  Vᴴ * ((A - star A) * V + G) - Gᴴ * V

omit [DecidableEq I] in
theorem skew_expand (A : Op I) (X V G : Matrix I J ℂ) (t : ℝ)
    (g : (A - star A) * X = (t:ℂ) • G) (xz : Xᴴ * (A - star A) * X = 0) :
    (X + (t:ℂ) • V)ᴴ * (A-star A) * (X + (t:ℂ) • V) =
      (t:ℂ) • ((t:ℂ) • skewTest A G V) := by
  have left := congrArg Matrix.conjTranspose g
  rw [Matrix.conjTranspose_mul,← Matrix.star_eq_conjTranspose,star_sub,star_star,
    Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    ← neg_sub,Matrix.mul_neg,neg_eq_iff_eq_neg] at left
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,xz,zero_add,left,Matrix.neg_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_add,
    g,Matrix.mul_smul,← smul_add,Matrix.mul_smul,skewTest,Matrix.mul_add]
  simp only [Matrix.mul_add,smul_sub,smul_add]
  abel

#print axioms tangent_factor
#print axioms skew_expand
end Actual1655.EvenFlux
