import RootOrder

/-! Bounds on the absolute Wilson matrix for the actual safe band. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

def absWilson (W : WilsonFrame I) := polarity W.H * W.H

def scalarLap (W : WilsonFrame I) : Op I :=
  1 + (1/2:ℝ) • (W.H0 + star W.H0)

theorem absWilson_pos (W : WilsonFrame I) (h : Safe W.H) : 0 ≤ absWilson W := by
  obtain ⟨V,d,a⟩ := spectral_exists W.H h.self
  rw [absWilson,a,polarity_spectral V d (a ▸ h),spectral_mul,← spectral_zero V,spectral_le]
  intro i
  change 0 ≤ (if 0 < d i then (1:ℝ) else -1) * d i
  split <;> simp only [one_mul,neg_one_mul] <;> linarith

theorem absWilson_sq (W : WilsonFrame I) (h : Safe W.H) :
    absWilson W * absWilson W = W.H * W.H := by
  have e := (IsSelfAdjoint.of_nonneg (absWilson_pos W h)).star_eq
  nth_rw 1 [← e]
  rw [absWilson,star_mul,h.polar_star.star_eq,h.self.star_eq,mul_assoc,
    ← mul_assoc (polarity W.H),h.polar_square,one_mul]

theorem absWilson_bounds (W : WilsonFrame I) (h : Safe W.H) :
    (1/2:ℝ) • (1:Op I) ≤ absWilson W ∧ absWilson W ≤ (16:ℝ) • (1:Op I) := by
  have p := absWilson_pos W h
  constructor
  · apply square_compare ((1/2:ℝ) • (1:Op I)) (absWilson W) (smul_nonneg (by norm_num) zero_le_one) p
    rw [absWilson_sq W h,← sq W.H,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,smul_smul]
    exact (smul_le_smul_of_nonneg_right (by norm_num : (1/2:ℝ) * (1/2) ≤ 1/2)
      (zero_le_one : (0:Op I) ≤ 1)).trans h.margin
  have n : ‖polarity W.H‖ = 1 := CStarRing.norm_of_mem_unitary (by
    constructor <;> rw [h.polar_star.star_eq,h.polar_square])
  have b : ‖absWilson W‖ ≤ 16 :=
    (norm_mul_le (polarity W.H) W.H).trans (by rw [n,one_mul]; exact h.bound)
  have r := op_ge_neg_scalar (IsSelfAdjoint.of_nonneg p).neg
    ((norm_neg _).trans_le b)
  exact neg_le_neg_iff.mp r

theorem spin_lower (W : WilsonFrame I) (h : Safe W.H) (B P : Op I)
    (lo : 0 ≤ B) (hi : B ≤ (4:ℝ) • (1:Op I))
    (energy : (967/1000:ℝ) • (1:Op I) + (15/1000:ℝ) • B ≤ W.H * W.H)
    (spin : P - (2:ℝ) • scalarLap W ≤ B) :
    (983/1000:ℝ) • (1:Op I) + (7/1000:ℝ) • (P - (2:ℝ) • scalarLap W) ≤
      absWilson W := by
  apply le_trans (b:=lowerR B)
  · exact add_le_add le_rfl (smul_le_smul_of_nonneg_left spin (by norm_num))
  apply square_compare (lowerR B) (absWilson W)
    (add_nonneg (smul_nonneg (by norm_num) zero_le_one) (smul_nonneg (by norm_num) lo))
    (absWilson_pos W h)
  rw [absWilson_sq W h]
  exact (square_chord B lo hi).trans energy

omit [Nonempty I] in
theorem lap_fixed (W : WilsonFrame I) :
    W.chir * scalarLap W * W.chir = scalarLap W := by
  have z : W.chir * star W.H0 * W.chir = W.H0 := by
    rw [mul_assoc,W.star_H0,← mul_assoc,W.chirSq,one_mul]
  rw [scalarLap,mul_add,mul_one,Algebra.mul_smul_comm,mul_add,
    add_mul,W.chirSq,Algebra.smul_mul_assoc,add_mul,z,← W.star_H0,
    mul_assoc (star W.H0),W.chirSq,mul_one,add_comm _ W.H0]

#print axioms absWilson_pos
#print axioms absWilson_sq
#print axioms absWilson_bounds
#print axioms spin_lower
#print axioms lap_fixed
end Actual1655.EvenFlux
