import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Basic

namespace CurvedCommonWardOrderedJets
/-- Finite interpolation nodes extract the linear Taylor term after canceling the
even and cubic terms. This is not a derivative bound from a value inequality. -/
theorem cubic_linear (a b c d t : ℝ) :
    8*((a+b*t+c*t^2+d*t^3)-(a-b*t+c*t^2-d*t^3)) -
      ((a+b*(2*t)+c*(2*t)^2+d*(2*t)^3)-
       (a-b*(2*t)+c*(2*t)^2-d*(2*t)^3)) = 12*b*t := by ring

theorem cubic_quadratic (a b c d t : ℝ) :
    (a+b*t+c*t^2+d*t^3)+(a-b*t+c*t^2-d*t^3)-2*a = 2*c*t^2 := by ring

theorem cubic_cubic (a b c d t : ℝ) :
    ((a+b*(2*t)+c*(2*t)^2+d*(2*t)^3)-
     (a-b*(2*t)+c*(2*t)^2-d*(2*t)^3)) -
    2*((a+b*t+c*t^2+d*t^3)-(a-b*t+c*t^2-d*t^3)) = 12*d*t^3 := by ring

/-- Representative finite price calculus for a second-order small coefficient,
at fixed stage epsilon and with an additional scaled derivative. -/
theorem scaled_recovery (M E e : ℝ) (h : 0 < e)
    (hE : E ≤ M*e^2) :
    (E/e)*e ≤ M*e^2 := by
  rw [div_mul_cancel₀ E h.ne']
  exact hE

/-- Current normalization turns the true mean residual rate epsilon² into
epsilon, without reducing the physical source radius. -/
theorem physical_mean_price (M e : ℝ) (h : 0 < e) :
    M*e^2/(2*e) = M*e/2 := by
  apply (div_eq_iff (by positivity : 2*e ≠ 0)).2
  ring

/-- A finite scalar majorant for the three compensated corrections. -/
theorem correction_price (a b c M N P e : ℝ)
    (he : 0 ≤ e) (e1 : e ≤ 1) (hP : 0 ≤ P)
    (ha : a ≤ M*e) (hb : b ≤ N) (hc : c ≤ P) :
    a+e*b+e^2*c ≤ (M+N+P)*e := by
  have h1 := mul_le_mul_of_nonneg_left hb he
  have h2 := mul_le_mul_of_nonneg_left hc (sq_nonneg e)
  have h3 : e^2*P ≤ e*P := by
    apply mul_le_mul_of_nonneg_right _ hP
    nlinarith [mul_nonneg he (sub_nonneg.mpr e1)]
  linarith

#print axioms cubic_linear
#print axioms cubic_quadratic
#print axioms cubic_cubic
#print axioms scaled_recovery
#print axioms physical_mean_price
#print axioms correction_price
end CurvedCommonWardOrderedJets
