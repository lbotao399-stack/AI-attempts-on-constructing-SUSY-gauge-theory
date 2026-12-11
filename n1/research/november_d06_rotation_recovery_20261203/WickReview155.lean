import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06WickReview155

/-- Conditional on the three one-sphere IBP/angular moment relations,
    the unperturbed fourth moment is fixed, with no independence premise. -/
theorem sphereFourth (t m s z : ℝ) (hheight : s = 1 - 3*t*m)
    (hfourth : z = 4*s-1) : z = 3 - 12*t*m := by linarith

/-- Finite polynomial consequence of the radial asymptotic m=1−3t/2+t²r;
    no asymptotic analysis is certified by this identity alone. -/
theorem varianceExpansion (t r m z : ℝ)
    (hm : m = 1-3*t/2+t^2*r) (hz : z = 3-12*t*m) :
    z - m^2 = 2-9*t+(63/4-2*r)*t^2-9*r*t^3-r^2*t^4 := by
  rw [hz, hm]
  ring

/-- Fourth cumulant after covariance matching, not after unit matching. -/
theorem cumulantExpansion (t r m z : ℝ)
    (hm : m = 1-3*t/2+t^2*r) (hz : z = 3-12*t*m) :
    z - 3*m^2 = -3*t+(45/4-6*r)*t^2-3*r*t^3-3*r^2*t^4 := by
  rw [hz, hm]
  ring

#print axioms sphereFourth
#print axioms varianceExpansion
#print axioms cumulantExpansion
end D06WickReview155
