import PolarBands

/-! The chiral average of the two Wilson polar factors sandwiches the
overlap energy with no approximation to the sign function. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def weightedEnergy (W : WilsonFrame I) :=
  (absWilson W + W.chir * absWilson W * W.chir) + (W.H0 + star W.H0)

def ovEnergy (W : WilsonFrame I) := star W.overlap * W.overlap

theorem abs_flip (W : WilsonFrame I) (h : Safe W.H) :
    W.chir * absWilson W * W.chir = W.H0 * star (W.chir * polarity W.H) := by
  have e := (IsSelfAdjoint.of_nonneg (absWilson_pos W h)).star_eq
  rw [← e,absWilson,star_mul,star_mul,h.polar_star.star_eq,h.self.star_eq,W.chirSA.star_eq,
    ← mul_assoc,WilsonFrame.H,← mul_assoc W.chir W.chir,W.chirSq,one_mul,mul_assoc]

theorem abs_mult (W : WilsonFrame I) (h : Safe W.H) :
    W.chir * polarity W.H * absWilson W = W.H0 := by
  rw [absWilson,mul_assoc,← mul_assoc (polarity W.H),h.polar_square,one_mul,
    WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]

theorem weighted_identity (W : WilsonFrame I) (h : Safe W.H) :
    weightedEnergy W = (4:ℝ) • (W.overlap * absWilson W * star W.overlap) := by
  have e := congrArg star (abs_mult W h)
  rw [star_mul,(IsSelfAdjoint.of_nonneg (absWilson_pos W h)).star_eq] at e
  rw [weightedEnergy,abs_flip W h,WilsonFrame.overlap,star_smul,star_trivial (1/2:ℝ),star_add,
    star_one,Algebra.smul_mul_assoc,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,
    add_mul,one_mul,abs_mult W h,mul_add,mul_one,add_mul,e]
  module

theorem weighted_sandwich (W : WilsonFrame I) (h : Safe W.H) :
    (2:ℝ) • ovEnergy W ≤ weightedEnergy W ∧
    weightedEnergy W ≤ (64:ℝ) • ovEnergy W := by
  obtain ⟨a,b⟩ := absWilson_bounds W h
  have f (r : ℝ) :
      (4:ℝ) • (W.overlap * (r • (1:Op I)) * star W.overlap) = (4*r) • ovEnergy W := by
    rw [Algebra.mul_smul_comm,mul_one,Algebra.smul_mul_assoc,smul_smul,ovEnergy,frame_normal W h]
  have u := smul_le_smul_of_nonneg_left (star_right_conjugate_le_conjugate a W.overlap)
    (by norm_num : (0:ℝ) ≤ 4)
  have v := smul_le_smul_of_nonneg_left (star_right_conjugate_le_conjugate b W.overlap)
    (by norm_num : (0:ℝ) ≤ 4)
  rw [f,show (4:ℝ)*(1/2)=2 by norm_num,← weighted_identity W h] at u
  rw [f,show (4:ℝ)*16=64 by norm_num,← weighted_identity W h] at v
  exact ⟨u,v⟩

theorem weighted_lower (W : WilsonFrame I) (h : Safe W.H) (B P : Op I)
    (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I))
    (energy : (967/1000:ℝ) • (1:Op I) + (15/1000:ℝ) • B ≤ W.H * W.H)
    (spin : P - (2:ℝ) • scalarLap W ≤ B) (fixed : W.chir * P * W.chir = P) :
    (1972/1000:ℝ) • scalarLap W + (14/1000:ℝ) • P - (34/1000:ℝ) • (1:Op I)
      ≤ (64:ℝ) • ovEnergy W := by
  have r := spin_lower W h B P lo hi energy spin
  have s := star_right_conjugate_le_conjugate r W.chir
  rw [W.chirSA.star_eq,mul_add,add_mul,Algebra.mul_smul_comm,mul_one,
    Algebra.smul_mul_assoc,W.chirSq,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    mul_sub,sub_mul,fixed,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,lap_fixed] at s
  apply le_trans _ (weighted_sandwich W h).2
  apply le_trans _ (add_le_add (add_le_add r s) (le_refl (W.H0 + star W.H0)))
  apply le_of_eq
  unfold scalarLap
  module

#print axioms abs_flip
#print axioms abs_mult
#print axioms weighted_identity
#print axioms weighted_sandwich
#print axioms weighted_lower
end Actual1655.EvenFlux
