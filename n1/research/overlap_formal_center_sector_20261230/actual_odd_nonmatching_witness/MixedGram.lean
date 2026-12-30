import MagneticUncertainty

/-! Four Weyl commutators enter two auxiliary squares. The coefficients
are rational and do not change the physical Wilson stencil. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

def skewCost (A B : Op I) := Complex.I • (A*B-B*A)

omit [DecidableEq I] in
theorem skew_linear (A B : Op I) (a : star A = -A) (b : star B = -B) :
    formGram ((7/5:ℝ) • A + Complex.I • B) =
      (49/25:ℝ) • formGram A + formGram B - (7/5:ℝ) • skewCost A B := by
  simp only [formGram,skewCost,star_add,star_smul,a,b,star_trivial,Complex.star_def,
    Complex.conj_I,neg_smul,smul_neg,neg_neg,add_mul,mul_add,neg_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Complex.I_mul_I]
  rw [smul_comm Complex.I (7/5:ℝ),smul_sub Complex.I]
  module

omit [DecidableEq I] in
theorem four_gram (A B C D : Op I) (a : star A = -A) (b : star B = -B)
    (c : star C = -C) (d : star D = -D) :
    (7/5:ℝ) • (skewCost A B + skewCost A D + (skewCost B C + skewCost C D)) ≤
      (2:ℝ) • (formGram A + formGram B + (formGram C + formGram D)) := by
  have p := formGram_nonneg ((7/5:ℝ) • A + Complex.I • (B+D))
  have q := formGram_nonneg ((7/5:ℝ) • C + Complex.I • (D-B))
  rw [skew_linear _ _ a (by rw [star_add,b,d,neg_add])] at p
  rw [skew_linear _ _ c (by rw [star_sub,d,b,neg_sub_neg,neg_sub])] at q
  have x : skewCost A (B+D) = skewCost A B + skewCost A D := by
    simp only [skewCost,add_mul,mul_add,smul_add,smul_sub]
    abel
  have y : skewCost C (D-B) = skewCost B C + skewCost C D := by
    simp only [skewCost,sub_mul,mul_sub,smul_sub]
    abel
  rw [x] at p
  rw [y,formGram_diff,add_comm D B] at q
  apply sub_nonneg.mp
  refine (add_nonneg (add_nonneg p q) (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/25)
    (add_nonneg (formGram_nonneg A) (formGram_nonneg C)))).trans_eq ?_
  module

#print axioms skew_linear
#print axioms four_gram
end Actual1655.EvenFlux
