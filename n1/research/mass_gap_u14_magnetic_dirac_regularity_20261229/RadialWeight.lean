import Regularity.Radius

/-!
# A decreasing radial exponential with strictly positive logarithmic second derivative away from the center
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset


def weight (a : Vec) (c d t : ℝ) (x : Vec) :=
  Real.exp (t*(Real.log (1+(radSq a x + c)⁻¹) - Real.log (1+d)))

def radialSlope (a : Vec) (c t : ℝ) (x : Vec) := -2*t / ((radSq a x + c)*(radSq a x + c + 1))

def beta (a : Vec) (c t : ℝ) (x : Vec) := radialSlope a c t x * radSq a x

def curvature (a : Vec) (c : ℝ) (x : Vec) :=
  4*(radSq a x ^ 2 - c^2 - c) / ((radSq a x + c)*(radSq a x + c + 1))^2

def gainFn (a : Vec) (c : ℝ) (x : Vec) := curvature a c x * radSq a x

variable (a : Vec) {c : ℝ} (hc : 0 < c) (d t : ℝ)
include hc

theorem rad_plus (x : Vec) : 0 < radSq a x + c := add_pos_of_nonneg_of_pos (rad_nonneg _ _) hc

theorem rad_den (x : Vec) : 0 < (radSq a x + c)*(radSq a x + c + 1) :=
  mul_pos (rad_plus a hc x) (add_pos (rad_plus a hc x) zero_lt_one)

theorem log_arg (x : Vec) : 0 < 1 + (radSq a x + c)⁻¹ :=
  add_pos zero_lt_one (inv_pos.mpr (rad_plus a hc x))

theorem weight_smooth : ContDiff ℝ ∞ (weight a c d t) :=
  (contDiff_const.mul (((contDiff_const.add (((radial_smooth a).add contDiff_const).inv
    (fun x => (rad_plus a hc x).ne'))).log (fun x => (log_arg a hc x).ne')).sub contDiff_const)).exp

theorem beta_smooth : ContDiff ℝ ∞ (beta a c t) :=
  (contDiff_const.div (((radial_smooth a).add contDiff_const).mul
    (((radial_smooth a).add contDiff_const).add contDiff_const))
    (fun x => (rad_den a hc x).ne')).mul (radial_smooth a)

theorem gain_smooth : ContDiff ℝ ∞ (gainFn a c) :=
  ((contDiff_const.mul ((((radial_smooth a).pow 2).sub contDiff_const).sub contDiff_const)).div
    ((((radial_smooth a).add contDiff_const).mul
      (((radial_smooth a).add contDiff_const).add contDiff_const)).pow 2)
    (fun x => pow_ne_zero 2 (rad_den a hc x).ne')).mul (radial_smooth a)

theorem weight_grad (x : Vec) (i : Fin 4) :
    fderiv ℝ (weight a c d t) x (e i) =
      weight a c d t x * radialSlope a c t x * coordFn a i x := by
  have r := (((((((hasDerivAt_id' (radSq a x)).add_const c).inv
    (rad_plus a hc x).ne').const_add 1).log (log_arg a hc x).ne').sub_const
    (Real.log (1+d))).const_mul t).exp
  refine (radial_comp i r).trans ?_
  unfold weight radialSlope
  have h := (rad_plus a hc x).ne'
  have j := (add_pos (rad_plus a hc x) zero_lt_one).ne'
  have k := (log_arg a hc x).ne'
  field_simp
  ring

theorem beta_grad (x : Vec) (i : Fin 4) :
    fderiv ℝ (beta a c t) x (e i) = t * curvature a c x * coordFn a i x := by
  have z := (hasDerivAt_id' (radSq a x)).add_const c
  have r := ((hasDerivAt_const (radSq a x) (-2*t)).div
    (z.mul (z.add_const 1)) (rad_den a hc x).ne').mul (hasDerivAt_id' (radSq a x))
  refine (radial_comp i r).trans ?_
  have h := (rad_plus a hc x).ne'
  have j := (add_pos (rad_plus a hc x) zero_lt_one).ne'
  unfold curvature
  norm_num
  field_simp
  ring

theorem gain_positive {x : Vec} (m : c^2 + c < radSq a x ^ 2) : 0 < gainFn a c x := by
  have h : 0 < radSq a x := lt_of_le_of_ne (rad_nonneg _ _) (by
    intro b
    rw [←b] at m
    nlinarith)
  exact mul_pos (div_pos (mul_pos (by norm_num) (by linarith)) (pow_pos (rad_den a hc x) _)) h

#print axioms XuGap.MagneticGrid.Regularity.weight
#print axioms XuGap.MagneticGrid.Regularity.radialSlope
#print axioms XuGap.MagneticGrid.Regularity.beta
#print axioms XuGap.MagneticGrid.Regularity.curvature
#print axioms XuGap.MagneticGrid.Regularity.gainFn
#print axioms XuGap.MagneticGrid.Regularity.rad_plus
#print axioms XuGap.MagneticGrid.Regularity.rad_den
#print axioms XuGap.MagneticGrid.Regularity.log_arg
#print axioms XuGap.MagneticGrid.Regularity.weight_smooth
#print axioms XuGap.MagneticGrid.Regularity.beta_smooth
#print axioms XuGap.MagneticGrid.Regularity.gain_smooth
#print axioms XuGap.MagneticGrid.Regularity.weight_grad
#print axioms XuGap.MagneticGrid.Regularity.beta_grad
#print axioms XuGap.MagneticGrid.Regularity.gain_positive

end XuGap.MagneticGrid.Regularity
