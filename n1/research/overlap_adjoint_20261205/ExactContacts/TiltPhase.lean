import ExactContacts.SlopeChange

/-!
# A two-sided real exponential controls complex perturbations in the square norm
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

theorem real_center (x : ℝ) : x^2 / 2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  rcases le_total 0 x with h|h
  · linarith only [Real.quadratic_le_exp_of_nonneg h,Real.add_one_le_exp (-x)]
  linarith only [Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr h),Real.add_one_le_exp x]

theorem square_phase {z : ℂ} (w : ‖z‖ ≤ |x|) :
    ‖Complex.exp z - 1‖^2 ≤ 8*(Real.exp (2*x) + Real.exp (-(2*x)) - 2) := by
  rcases le_total ‖z‖ 1 with b|b
  · have e := pow_le_pow_left₀ (norm_nonneg _) ((Complex.norm_exp_sub_one_le b).trans
      (mul_le_mul_of_nonneg_left w (by norm_num))) 2
    rw [mul_pow,sq_abs] at e
    linarith only [real_center (2*x),e,sq_nonneg x]
  have q : ‖Complex.exp z-1‖ ≤ 2*Real.exp ‖z‖ := by
    have t := norm_sub_le (Complex.exp z) 1
    rw [norm_one] at t
    linarith only [t,Complex.norm_exp_le_exp_norm z,Real.one_le_exp (norm_nonneg z)]
  have e := pow_le_pow_left₀ (norm_nonneg _) q 2
  rw [mul_pow,← Real.exp_nat_mul] at e
  norm_num only [Nat.cast_ofNat] at e
  have u : 4 ≤ Real.exp (2 * ‖z‖) := by
    have a := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * ‖z‖ by positivity)
    nlinarith only [a,b]
  rcases le_total 0 x with t|t
  · rw [abs_of_nonneg t] at w
    linarith only [e,u,Real.exp_le_exp.mpr (show 2*‖z‖ ≤ 2*x by linarith),Real.exp_pos (-(2*x))]
  rw [abs_of_nonpos t] at w
  linarith only [e,u,Real.exp_le_exp.mpr (show 2*‖z‖ ≤ -(2*x) by linarith),Real.exp_pos (2*x)]

theorem small_real (p : 0 ≤ x) (s : x ≤ 1/2) : Real.exp x ≤ 1+2*x := by
  refine (Real.exp_bound_div_one_sub_of_interval p (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left s p]

end TiltLaw

end ExactContacts.Curvature
