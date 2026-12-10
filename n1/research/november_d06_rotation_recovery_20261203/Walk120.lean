import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing

namespace D06R120Walk

theorem recursion {A : Type*} [Ring A] (g R c r : A) :
    g*R-c*r=(g-c)*R+c*(R-r) := by noncomm_ring

theorem quaternion_norm (a b c d e f g h : ℝ) :
    (a*e-b*f-c*g-d*h)^2+(a*f+b*e+c*h-d*g)^2+
    (a*g-b*h+c*e+d*f)^2+(a*h+b*g-c*f+d*e)^2 =
    (a^2+b^2+c^2+d^2)*(e^2+f^2+g^2+h^2) := by ring

theorem sine_bracket : (63/50:ℚ)-(63/50)^3/6+(63/50)^5/120-(63/50)^7/5040 > 19/20 := by norm_num

theorem sqrt_bracket : (156/25:ℚ)^2 < 39 := by norm_num

theorem mgf_guard :
    (((20/(156/25:ℚ)+2*(63/50)/(19/20))/3-1)/(19/20)^2) < 27/25 := by norm_num

theorem tail_guard :
    (199/200:ℚ)*(19/20)*(43/100)-(11/10)*(1/40)*(19/20)^2 > 3/8 := by norm_num

theorem gaussian_guard : (199/200:ℚ)^2/(4*(11/10)/40)>2*(101/100)^2 := by norm_num

theorem near_endpoint :
    (199/200:ℚ)*(19/20)*(43/100)-(11/10)*(1/40)*(19/20)^2
    -2*(101/100)^2*(43/100)^2 > 44/10000 := by norm_num

theorem concave_chord (a b t c : ℝ) (ht0 : 0≤t) (ht : t≤1) (hc : 0≤c) :
    c*((1-t)*a+t*b)^2 ≤ c*((1-t)*a^2+t*b^2) := by
  have h : 0≤c*t*(1-t)*(b-a)^2 := by positivity
  nlinarith

#print axioms recursion
#print axioms quaternion_norm
#print axioms sine_bracket
#print axioms sqrt_bracket
#print axioms mgf_guard
#print axioms tail_guard
#print axioms gaussian_guard
#print axioms near_endpoint
#print axioms concave_chord
end D06R120Walk
