import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite algebra of the isolated-cylinder estimates. No assertion about the
four-dimensional interacting conditional measure is formalized. -/
namespace D06.Sewing109

/-- Two independent samples of s in [0,1]: increasing responses and the
decreasing multiplier 1-s² have nonpositive covariance integrand. -/
theorem tiltOrder (s t f g : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : 0 ≤ (s-t)*(f-g)) :
    ((1-s^2)-(1-t^2))*(f-g) ≤ 0 := by
  have hh := mul_nonneg h (add_nonneg hs ht)
  nlinarith

/-- Minor of the constant character and the fundamental character. -/
theorem characterMinor (r x y : ℝ) :
    (1+r*x^2)*(1+r*y^2)-(1+r*x*y)^2 = r*(x-y)^2 := by ring

/-- Gram determinant lower bound gives a deficit after diagonal normalization. -/
theorem normGap (d k b : ℝ) (hd : 0 < d)
    (hb : b ≤ d^2-k^2) :
    b/(2*d^2) ≤ 1-k/d := by
  apply (div_le_iff₀ (by positivity : 0 < 2*d^2)).mpr
  have he : (1-k/d)*(2*d^2)= 2*d*(d-k) := by
    field_simp
  rw [he]
  nlinarith [sq_nonneg (d-k)]

/-- Exact numerator after a seam coupling is added to product cap averages. -/
theorem capConnected (u v t a b c : ℝ) :
    (u*v+c)*(1+t)-(u+a)*(v+b) =
      c + u*v*t+c*t-u*b-v*a-a*b := by ring

#print axioms tiltOrder
#print axioms characterMinor
#print axioms normGap
#print axioms capConnected
end D06.Sewing109
