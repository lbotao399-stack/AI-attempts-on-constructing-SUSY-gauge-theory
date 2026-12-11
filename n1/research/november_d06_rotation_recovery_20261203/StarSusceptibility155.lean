import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

namespace D06StarSusceptibility155

/-- Unit S³ height-generator identity; dF is the true link force dotted with grad c. -/
theorem sphereGenerator (c lam dF : ℝ) :
    -3*c + lam*(1-c^2) + dF =
    2*(lam*(1-c))-3+(3*(1-c)-lam*(1-c)^2+dF) := by ring

/-- Distinguish the complete star energy from the conditional radial energy. -/
theorem heldStar (β b c : ℝ) :
    β*(6-b*c) = β*(6-b) + (β*b)*(1-c) := by ring

/-- Conditional IBP first-moment identity and quantitative error. -/
theorem meanBudget (m r err : ℝ) (h : 2*m-3+r=0) (hr : |r| ≤ err) :
    |m-3/2| ≤ err/2 := by
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  apply abs_le.mpr
  constructor <;> linarith

/-- Dimension-free variance receipt after analytic gradient/Dirichlet estimates. -/
theorem varianceBudget (V C A s e d : ℝ) (h : 2*V + C = A)
    (hA : |A-3*s| ≤ e*s) (hC : |C| ≤ d*s) :
    |V-(3/2)*s| ≤ ((e+d)/2)*s := by
  obtain ⟨h1,h2⟩ := abs_le.mp hA
  obtain ⟨h3,h4⟩ := abs_le.mp hC
  apply abs_le.mpr
  constructor <;> nlinarith

#print axioms sphereGenerator
#print axioms heldStar
#print axioms meanBudget
#print axioms varianceBudget
end D06StarSusceptibility155
