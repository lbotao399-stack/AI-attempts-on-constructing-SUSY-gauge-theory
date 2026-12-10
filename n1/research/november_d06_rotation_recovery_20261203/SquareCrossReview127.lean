import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace D06R127SquareCrossReview

theorem weighted_schur_edge (f g x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    2*f*g ≤ f^2*(y/x)+g^2*(x/y) := by
  have h0 : 0 < x*y := mul_pos hx hy
  apply (le_of_mul_le_mul_right (a := x*y) (by
    have ha : (f^2*(y/x)+g^2*(x/y))*(x*y) = f^2*y^2+g^2*x^2 := by field_simp
    rw [ha]
    nlinarith [sq_nonneg (f*y-g*x)]) h0)

def degreePrice (x y z : ℝ) : ℝ := 4*(x+y+z)-2*(x*y+x*z+y*z)

theorem degree_increments (x y z t : ℝ) :
    degreePrice t y z - degreePrice x y z = (t-x)*(4-2*(y+z)) := by
  unfold degreePrice; ring

theorem degree_monotone (x y z t : ℝ) (hx : x ≤ t) (hy : y ≤ 1) (hz : z ≤ 1) :
    degreePrice x y z ≤ degreePrice t y z := by
  have hn := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 4-2*(y+z) by linarith)
  linarith [degree_increments x y z t]

theorem degree_aligned (p : ℝ) :
    degreePrice p p p = 12*p-6*p^2 := by unfold degreePrice; ring

theorem strict_improvement (p : ℝ) (hp : 0 ≤ p) :
    degreePrice p p p ≤ 6*(1-(1-p)^3) := by
  rw [degree_aligned]
  nlinarith [mul_nonneg hp (sq_nonneg (1-p))]

#print axioms weighted_schur_edge
#print axioms degree_increments
#print axioms degree_monotone
#print axioms degree_aligned
#print axioms strict_improvement
end D06R127SquareCrossReview
