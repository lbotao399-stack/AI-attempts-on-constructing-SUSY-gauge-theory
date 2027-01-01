import MarkedProduct.Placement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Average the two allowed plane waves before estimating the short part. A change in the two spin projections is retained. -/

noncomputable section

open Filter Topology Set Function

namespace MarkedProduct

def wave (t : ℝ) (u v : ℂ) : ℂ :=
  (u * Complex.exp (t * Complex.I) + v * Complex.exp (-(t:ℂ) * Complex.I))/2

theorem wave_form (t : ℝ) (u v z : ℂ) :
    wave t u v - z =
      ((u+v)/2-z) * (Real.cos t:ℂ) + ((u-v)/2) * (Real.sin t:ℂ) * Complex.I +
      z * ((Real.cos t:ℂ)-1) := by
  rw [wave,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
    Complex.ofReal_cos,Complex.ofReal_sin]
  ring

theorem phase_error (t : ℝ) :
    ‖(Real.cos t:ℂ)-1‖ ≤ t^2/2 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := t)]

def spinCost (t : ℝ) (u v z : ℂ) : ℝ :=
  ‖(u+v)/2-z‖ + ‖(u-v)/2‖*|t| + ‖z‖*(t^2/2)

theorem wave_bound (t : ℝ) (u v z : ℂ) :
    ‖wave t u v - z‖ ≤ spinCost t u v z := by
  rw [wave_form,spinCost]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul,norm_mul, Complex.norm_I,mul_one,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
      (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (norm_nonneg _))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (phase_error t) (norm_nonneg _)

theorem common_projection (t : ℝ) (z : ℂ) :
    ‖wave t z z - z‖ ≤ ‖z‖*(t^2/2) := by
  simpa only [spinCost,show (z+z)/2=z by ring,sub_self,zero_div,norm_zero,zero_mul,zero_add] using
    wave_bound t z z z

end MarkedProduct

#print axioms MarkedProduct.wave_form
#print axioms MarkedProduct.phase_error
#print axioms MarkedProduct.wave_bound
#print axioms MarkedProduct.common_projection
