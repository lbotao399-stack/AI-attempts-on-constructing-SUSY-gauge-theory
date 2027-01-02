import ExactContacts.AnchorCap

/-!
# Uniform second moments throughout the smaller disk from its two real endpoints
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

theorem weighted_square (x : ℝ) :
    x^2*Real.exp x ≤ 2*(Real.exp x-1)^2 := by
  have a := mul_le_mul_of_nonneg_right (real_center x) (Real.exp_pos x).le
  rw [sub_mul,add_mul,←Real.exp_add (-x),neg_add_cancel,Real.exp_zero] at a
  linarith only [a]

theorem two_endpoints (x t : ℝ) (u : |t| ≤ |x|) :
    (2*x)^2*Real.exp t ≤ 8*((Real.exp x-1)^2 + (Real.exp (-x)-1)^2) := by
  have a := le_trans (le_abs_self t) u
  rcases le_total 0 x with v|v
  · rw [abs_of_nonneg v] at a
    linarith only [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (sq_nonneg x),
      weighted_square x,sq_nonneg (Real.exp (-x)-1)]
  rw [abs_of_nonpos v] at a
  linarith only [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr a) (sq_nonneg x),
    weighted_square (-x),sq_nonneg (Real.exp x-1)]

theorem multiplier_real (β t : ℝ) (U : Config n) :
    l.multiplier β (t:ℂ) U = ↑(Real.exp (-t*l.deviation β U)) := by
  simp [multiplier,Complex.ofReal_exp]

theorem multiplier_diff_real (β t : ℝ) (U : Config n) :
    ‖l.multiplier β (t:ℂ) U-1‖^2 = (Real.exp (-t*l.deviation β U)-1)^2 := by
  rw [l.multiplier_real,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

def second (β t : ℝ) (U : Config n) :=
  l.deviation β U ^2 * Real.exp (-t*l.deviation β U)

theorem second_continuous (β t : ℝ) : Continuous (l.second β t) :=
  ((l.deviation_cont β).pow 2).mul (continuous_const.mul (l.deviation_cont β)).rexp

end TiltLaw

end ExactContacts.Curvature
