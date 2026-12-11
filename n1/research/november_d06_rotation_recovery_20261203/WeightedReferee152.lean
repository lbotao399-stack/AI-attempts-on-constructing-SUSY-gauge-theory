import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Algebra of a two-atom weighted Cauchy estimate and the monomial layer-cake
budget. Not a formalization of the Wilson measure or the tail estimate. -/
namespace D06WeightedReferee152
theorem weighted_cs_two (a b x y z v : ℚ) :
    (a*x^2+b*y^2)*(a*z^2+b*v^2)-(a*x*z+b*y*v)^2 = a*b*(x*v-y*z)^2 := by ring
theorem corner_tail_budget (s B d L : ℚ) :
    s*(B*L+d*L^2)+s*(B+2*d*(L+1)) = s*(B*(L+1)+d*((L+1)^2+1)) := by ring
theorem absorb_linear (L : ℚ) (h : 1 ≤ L) : L+1 ≤ 2*L := by linarith
theorem absorb_quad (L : ℚ) (h : 1 ≤ L) : (L+1)^2+1 ≤ 5*L^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h)]
#print axioms weighted_cs_two
#print axioms corner_tail_budget
#print axioms absorb_linear
#print axioms absorb_quad
end D06WeightedReferee152
