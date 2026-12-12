import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace StrongFiberQuartic163

-- The expectation of (S + 2 w Z_1 + w^2)^2, where S = Z·Z.
-- Inputs E[S²]=d(d+2), E[S]=d, E[Z_1²]=1, and all odd cross moments vanish.
theorem wickFourth (d w : ℚ) :
    d * (d + 2) + 2 * d * w^2 + 4 * w^2 + w^4 =
      d * (d + 2) + 2 * (d + 2) * w^2 + w^4 := by
  ring

-- Imaginary shift w = i*t and normalized characteristic function.
theorem compactJacobianAndGauge (t : ℚ) :
    ((15 - 10*t^2 + t^4) - 15) / 24 - ((3 - t^2) - 3) / 3 =
      -t^2/12 + t^4/24 := by
  ring

-- Any quadratic coefficient, including averaged curvature and the variance
-- of the conditional linear tilt, drops out of the two-test difference.
theorem fourthLogModulus (b t : ℚ) :
    (b * (2*t)^2 + (2*t)^4/24) - 4 * (b*t^2 + t^4/24) =
      t^4/2 := by
  ring

theorem tiltedMeanCancellation (h second first t : ℚ) :
    -(h + second)*t^2/2 - t^2/12 + t^4/24 + (first*t)^2/2 =
      -(h + (second-first^2))*t^2/2 - t^2/12 + t^4/24 := by
  ring

theorem strongStapleFloor (κ β : ℚ) (hk : 0 < κ) (hb : 0 < β)
    (hc : κ ≤ 6*β) :
    1/(12*β) ≤ 1/(2*κ) := by
  apply (div_le_div_iff₀ (by positivity : 0 < 12*β) (by positivity : 0 < 2*κ)).2
  linarith

theorem midpointGap (m n d : ℚ) (h : d ≤ m-n) :
    d/2 ≤ m - (m+n)/2 ∧ d/2 ≤ (m+n)/2 - n := by
  constructor <;> linarith

#print axioms wickFourth
#print axioms compactJacobianAndGauge
#print axioms fourthLogModulus
#print axioms tiltedMeanCancellation
#print axioms strongStapleFloor
#print axioms midpointGap

end StrongFiberQuartic163
