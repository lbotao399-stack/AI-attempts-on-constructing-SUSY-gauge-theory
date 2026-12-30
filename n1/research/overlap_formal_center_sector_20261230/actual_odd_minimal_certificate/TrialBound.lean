import Sandwich

/-! The scale centres the test at a negative Wilson energy. It is used in
a sum of squares only. No mass term is added to the overlap. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def shiftedSquare (W : WilsonFrame I) (c : ℝ) :=
  let X := W.H0 + c • (1:Op I)
  star X * X + X * star X

omit [Nonempty I] in
theorem wilson_chiral_flip (W : WilsonFrame I) :
    W.chir * (W.H * W.H) * W.chir = W.H0 * star W.H0 := by
  have a : W.chir * W.H = W.H0 := by rw [WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]
  have b := congrArg star a
  rw [star_mul,W.selfadjoint.star_eq,W.chirSA.star_eq] at b
  rw [← mul_assoc,a,mul_assoc,b]

theorem shift_tangent (W : WilsonFrame I) (h : Safe W.H) (c : ℝ) :
    (2*c) • weightedEnergy W ≤ shiftedSquare W c := by
  let Z := absWilson W - c • (1:Op I)
  have sz : IsSelfAdjoint Z :=
    (IsSelfAdjoint.of_nonneg (absWilson_pos W h)).sub ((IsSelfAdjoint.all c).smul (.one _))
  have p := sz.mul_self_nonneg
  have q := star_right_conjugate_nonneg p W.chir
  rw [W.chirSA.star_eq] at q
  rw [← sub_nonneg]
  apply le_trans (add_nonneg p q)
  apply le_of_eq
  simp only [shiftedSquare,Z,weightedEnergy,star_add,star_smul,star_one,star_trivial,
    sub_mul,mul_sub,mul_add,add_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    one_mul,mul_one,absWilson_sq W h,wilson_chiral_flip,W.chirSq]
  rw [W.H_square]
  module

theorem shifted_upper (W : WilsonFrame I) (h : Safe W.H) :
    (63/16:ℝ) • ovEnergy W ≤ shiftedSquare W (63/64) := by
  apply le_trans _ (shift_tangent W h _)
  have s := smul_le_smul_of_nonneg_left (weighted_sandwich W h).1
    (by norm_num : (0:ℝ) ≤ 2*(63/64))
  rw [smul_smul,show (2:ℝ)*(63/64)*2=63/16 by norm_num] at s
  exact s

#print axioms wilson_chiral_flip
#print axioms shift_tangent
#print axioms shifted_upper
end Actual1655.EvenFlux
