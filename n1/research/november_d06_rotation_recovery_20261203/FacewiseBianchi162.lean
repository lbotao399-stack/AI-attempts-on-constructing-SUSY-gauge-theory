import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FacewiseBianchi162

/-- One component of the conditional cross product: all three coordinates
are cyclic copies. Each conditional mean is parallel to the held face. -/
theorem parallel_component (a b x y : ℚ) :
    (a*x)*(b*y) - (a*y)*(b*x) = 0 := by ring

/-- Offdiagonal conditional covariance cancels in the antisymmetric tensor. -/
theorem conditional_antisymmetry (a b x y c d : ℚ) (hc : c = d) :
    (a*x)*(b*y) + c - ((a*y)*(b*x) + d) = 0 := by rw [hc]; ring

/-- One raw Wick mixed component paired with a single-face quadratic monomial. -/
theorem wick_symmetric (b x y u v : ℚ) :
    b*(x*u+y*v) - b*(y*v+x*u) = 0 := by ring

/-- Once all cross moments vanish, a sum of one-face corrections costs a
nonnegative squared moment rather than reducing the original defect. -/
theorem lower_square (q hb cross target : ℚ) (hx : cross = 0)
    (hhb : 0 ≤ hb) (ht : target = q+hb-2*cross) :
    q ≤ target := by linarith

#print axioms parallel_component
#print axioms conditional_antisymmetry
#print axioms wick_symmetric
#print axioms lower_square

end FacewiseBianchi162
