import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R137Mesoscopic

/-- Exponent balance for the rectangular S4 interpolation. -/
theorem rectangular_powers (N t theta : ℝ) (h : N*theta = 2*t) :
    N*theta/4 = t/2 ∧ N*(1-theta)/4 = N/4-t/2 := by
  constructor <;> nlinarith

/-- The quartic norm weighting recovers the symmetric physical Gram. -/
theorem quartic_exponent (N t x y m : ℝ) :
    Real.exp ((N/2-t)*(x+y) + 2*t*m) =
    Real.exp (N*(x+y)/2) * Real.exp (2*t*m-t*(x+y)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Thermal strict-input versus symmetric external weight. -/
theorem physical_weight_ratio (N x y : ℝ) :
    Real.exp (N*x) =
    Real.exp (N*(x+y)/2) * Real.exp (N*(x-y)/2) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Actual bounded-band weight conversion. -/
theorem physical_weight_band (N h H : ℝ) (hN : 0 ≤ N) (hh : h ≤ H) :
    Real.exp (N*h/2) ≤ Real.exp (N*H/2) := by
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hh hN]

/-- The charged thermal moment exponent interpolates linearly in time. -/
theorem thermal_time_exponent (c beta N t : ℝ) :
    (-c*beta^2)*(2*t/N) = -2*c*beta^2*t/N := by ring

/-- Mesoscopic t=A*N/beta produces a genuine exponential in beta. -/
theorem mesoscopic_price (c beta N A t : ℝ)
    (hN : N ≠ 0) (hb : beta ≠ 0) (ht : t = A*N/beta) :
    2*c*beta^2*t/N = 2*c*A*beta := by
  rw [ht]
  field_simp

/-- If t is made larger, this charged attenuation improves. -/
theorem later_attenuation (c beta N t u : ℝ) (hc : 0 ≤ c)
    (hN : 0 < N) (h : t ≤ u) :
    Real.exp (-2*c*beta^2*u/N) ≤ Real.exp (-2*c*beta^2*t/N) := by
  apply Real.exp_le_exp.mpr
  have hp : 0 ≤ 2*c*beta^2/N := by positivity
  calc
    -2*c*beta^2*u/N = -(2*c*beta^2/N)*u := by ring
    _ ≤ -(2*c*beta^2/N)*t := mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hp)
    _ = -2*c*beta^2*t/N := by ring

/-- Scalar AM–GM for the endpoint quartic trace. -/
theorem quartic_amgm (x y w : ℝ) (hw : 0 ≤ w) :
    x*y*w ≤ (x^2+y^2)/2*w := by
  apply mul_le_mul_of_nonneg_right _ hw
  nlinarith [sq_nonneg (x-y)]


/-- Asymmetric split recovers the strict-oriented weight, with a+b=t. -/
theorem asymmetric_exponents (N a b t x y : ℝ) (ht : a+b=t) :
    Real.exp ((N-t)*x-t*y) =
      Real.exp ((N/2-2*b)*x+(N/2-2*a)*y) *
      Real.exp ((N/2+b-a)*(x-y)) := by
  rw [← Real.exp_add]
  congr 1
  nlinarith [show (a+b)*x=t*x by rw [ht],
    show (a+b)*y=t*y by rw [ht]]

/-- The split a=min(t,N/4) cannot be improved by another admissible a. -/
theorem optimal_split (N a b t : ℝ) (ha : a ≤ N/4) (hb : 0 ≤ b)
    (hab : a+b=t) :
    N/2+t-2*min t (N/4) ≤ N/2+b-a := by
  have h : a ≤ min t (N/4) := le_min (by linarith) ha
  linarith

/-- Correct original oriented quarter and half-cell prices. -/
theorem split_special (N : ℝ) :
    N/2+0-N/4=N/4 ∧ N/2+N/4-N/4=N/2 := by constructor <;> ring


/-- The bounded-operator orientation uses only t times the external split. -/
theorem bounded_weight_ratio (N t x y : ℝ) :
    Real.exp ((N-t)*x-t*y) =
      Real.exp ((N-2*t)*x) * Real.exp (t*(x-y)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Its external price never exceeds that of the best general S4 split. -/
theorem bounded_split_price (N t : ℝ) :
    t ≤ max (N/2-t) t := le_max_right _ _

#print axioms bounded_weight_ratio
#print axioms bounded_split_price
#print axioms asymmetric_exponents
#print axioms optimal_split
#print axioms split_special
#print axioms rectangular_powers
#print axioms quartic_exponent
#print axioms physical_weight_ratio
#print axioms physical_weight_band
#print axioms thermal_time_exponent
#print axioms mesoscopic_price
#print axioms later_attenuation
#print axioms quartic_amgm
end D06R137Mesoscopic
