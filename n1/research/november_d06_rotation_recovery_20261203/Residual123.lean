import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace D06R123Residual
-- Wire the norm perturbation, complex Bessel support-function, and local star
-- type constants. These scalar facts do not assert holomorphy of a Wilson law.
theorem six_staples_budget : (1004/1000:ℚ)*(18/1000) < 181/10000 := by norm_num
theorem lower_radial_square :
    (5-181/10000:ℚ)^2-(181/10000)^2 > (498/100)^2 := by norm_num
theorem radial_slope : (1004/1000:ℚ)/(498/100) < 202/1000 := by norm_num
theorem bessel_contour_price :
    (602/100:ℚ)*(501/1000)+(23/1000)^2/(2*(498/100))*(1002/1000)
    < 303/100 := by norm_num
theorem star_type_square : 18*(202/1000:ℚ)^2 < 735/1000 := by norm_num
theorem markov_hard_surplus : (7/8:ℚ)*4 > 3 := by norm_num
theorem support_function (a b s : ℝ) (ha : 0 < a) 
    (h : s^2 = a^2+b^2) : s ≤ a+b^2/(2*a) := by
  have nonneg : 0 ≤ (s-a)^2 := sq_nonneg _
  apply (sub_le_iff_le_add'.mp ?_)
  apply (le_div_iff₀ (show 0 < 2*a by linarith)).mpr
  nlinarith
-- Equivalent form, convenient for denominators unscaled by cosh(t).
theorem contour_saving (j b : ℝ) (hb : 0 < b) :
    (303/100*b)*(j/(303/100*b))^2-2*j*(j/(303/100*b))
      = -(j^2/(303/100*b)) := by
  field_simp
  ring
theorem reanchored_radius : (1007/1000:ℚ)*30/1000 < 31/1000 := by norm_num
theorem reanchored_norm : (26/5-31/1000:ℚ)^2-(31/1000)^2 > (516/100)^2 := by norm_num
theorem reanchored_type : (1007/1000:ℚ)/(516/100) < 196/1000 := by norm_num
theorem reanchored_square : (15+3*5^2)*(196/1000:ℚ)^2 < 346/100 := by norm_num
theorem reanchored_bessel : (6031/1000:ℚ)*(501/1000)+(4/100)^2/(2*(516/100))*(1002/1000) < 303/100 := by norm_num
theorem physical_strong_budget : (31/32:ℚ)*(6-26/5) = 31/40 ∧ (31/40:ℚ) > 3/4 := by norm_num
#print axioms reanchored_radius
#print axioms reanchored_norm
#print axioms reanchored_type
#print axioms reanchored_square
#print axioms reanchored_bessel
#print axioms physical_strong_budget
#print axioms six_staples_budget
#print axioms lower_radial_square
#print axioms radial_slope
#print axioms bessel_contour_price
#print axioms star_type_square
#print axioms markov_hard_surplus
#print axioms support_function
#print axioms contour_saving
end D06R123Residual
