import ModeStep
import ModeIdentity

/-!
# Uniform scalar bounds for the ordered inverse differences
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

def greenPrice : ℝ :=
  4*rootGradient + 64*(rootGradient^2*secondMoment + 2*rootGradient^3*secondMoment^2)

theorem greenPrice_pos : 0 < greenPrice := by
  have := rootGradient_pos
  have := moment_nonneg
  unfold greenPrice
  positivity

theorem cube_pair {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : x^2*y ≤ x^3+y^3 := by
  rcases le_total y x with h|h
  · exact (mul_le_mul_of_nonneg_left h (sq_nonneg x)).trans
      (by rw [←pow_succ]; exact le_add_of_nonneg_right (by positivity))
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h 2) q).trans
      (by rw [←pow_succ]; exact le_add_of_nonneg_left (by positivity))

theorem price_cube {r s x y z t : ℝ} (a : 0 ≤ r) (b : 0 ≤ s)
    (p : 0 ≤ x) (q : 0 ≤ y) (h : 0 ≤ z) :
    (r*x)^2*((8*t)^2*s) + (r*x)^2*(8*t*s)^2*(r*y+r*z) ≤
    (4*r + 64*(r^2*s + 2*r^3*s^2))*t^2*(1+x^3+y^3+z^3) := by
  have d : x^2 ≤ 1+x^3+y^3+z^3 := by
    have e := cube_pair p zero_le_one
    norm_num at e
    linarith only [e,show 0 ≤ y^3 by positivity,show 0 ≤ z^3 by positivity]
  have e : x^2*y+x^2*z ≤ 2*(1+x^3+y^3+z^3) := by
    linarith only [cube_pair p q,cube_pair p h,show 0 ≤ y^3 by positivity,show 0 ≤ z^3 by positivity]
  linarith only [mul_le_mul_of_nonneg_left d (show 0 ≤ r^2*s*t^2 by positivity),
    mul_le_mul_of_nonneg_left e (show 0 ≤ r^3*s^2*t^2 by positivity),
    show 0 ≤ r*t^2*(1+x^3+y^3+z^3) by positivity]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.greenPrice_pos
#print axioms XuGap.MagneticGrid.cube_pair
#print axioms XuGap.MagneticGrid.price_cube
