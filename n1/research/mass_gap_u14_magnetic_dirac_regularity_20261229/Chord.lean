import Regularity.LocalProfile
import SmallChart

/-!
# Quadratic control of circular distance and a global Lipschitz estimate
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

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


open Real
variable {δ : ℝ} {a x y : Vec}

def chordSq (t : ℝ) := 1-cos (t*(2*π))

theorem chord_eq (t : ℝ) : chordSq t = 2 * sin (t*π)^2 := by
  rw [chordSq,show t*(2*π) = 2*(t*π) by ring,Real.cos_two_mul]
  linarith only [Real.sin_sq_add_cos_sq (t*π)]

theorem chord_nonneg (t : ℝ) : 0 ≤ chordSq t := sub_nonneg.mpr (Real.cos_le_one _)

theorem chord_upper (t : ℝ) : chordSq t ≤ 32*t^2 := by
  have e : |sin (t*π)| ≤ |t| * 4 := by
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_le_mul_of_nonneg_left pi_lt_four.le (abs_nonneg _)
  rw [chord_eq]
  have z := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow,sq_abs] at z
  linarith only [z]

theorem chord_lower {t : ℝ} (p : 0 < t) (m : t < 1/2) : 8*t^2 ≤ chordSq t := by
  have a : 2*t ≤ sin (t*π) := by
    refine le_trans ?_ (Real.mul_le_sin (by positivity) (by nlinarith [pi_pos]))
    exact le_of_eq (by field_simp; ring)
  rw [chord_eq]
  nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) a 2]

theorem chord_period (t : ℝ) (k : ℤ) : chordSq (t+k) = chordSq t := by
  rw [chordSq,chordSq,add_mul,Real.cos_add_int_mul_two_pi]

theorem cos_change (u v : ℝ) : |cos u-cos v| ≤ |u-v| := by
  have e := Convex.norm_image_sub_le_of_norm_deriv_le
    (f:=cos) (C:=1) (fun x _ => Real.differentiableAt_cos)
    (fun x _ => by
      rw [Real.deriv_cos,norm_neg,Real.norm_eq_abs]
      exact Real.abs_sin_le_one _)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ v) (Set.mem_univ u)
  simpa only [one_mul,Real.norm_eq_abs] using e

theorem chord_change (u v : ℝ) : |chordSq u-chordSq v| ≤ 8*|u-v| := by
  rw [chordSq,chordSq,sub_sub_sub_cancel_left,abs_sub_comm]
  refine (cos_change _ _).trans ?_
  rw [←sub_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_four]) (abs_nonneg _)

#print axioms XuGap.MagneticGrid.Regularity.chordSq
#print axioms XuGap.MagneticGrid.Regularity.chord_eq
#print axioms XuGap.MagneticGrid.Regularity.chord_nonneg
#print axioms XuGap.MagneticGrid.Regularity.chord_upper
#print axioms XuGap.MagneticGrid.Regularity.chord_lower
#print axioms XuGap.MagneticGrid.Regularity.chord_period
#print axioms XuGap.MagneticGrid.Regularity.cos_change
#print axioms XuGap.MagneticGrid.Regularity.chord_change

end XuGap.MagneticGrid.Regularity
