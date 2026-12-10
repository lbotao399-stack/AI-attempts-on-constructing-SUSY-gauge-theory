import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R115DtN

theorem exterior_barrier_distance (r d p : ℝ) (hr : 0 ≤ r) (hp : p ≤ 0)
    (hd : d = r^2+r^2-2*r*p) : 2*r^2 ≤ d := by
  have h : 0 ≤ (-p)*r := mul_nonneg (by linarith) hr
  nlinarith

theorem young_force_square (a t s : ℝ) (hs : 0 < s) :
    a*t ≤ s*a^2/2 + t^2/(2*s) := by
  calc
    a*t ≤ (s^2*a^2+t^2)/(2*s) := by
      apply (le_div_iff₀ (show 0 < 2*s by positivity)).2
      nlinarith [sq_nonneg (s*a-t)]
    _ = s*a^2/2 + t^2/(2*s) := by field_simp

theorem near_angle_quadratic (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2/5) :
    (99/49)*θ^2 ≤ (198/245)*θ := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem chord_taylor_floor (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 2/5) :
    (149/150)*θ ≤ θ-θ^3/24 := by
  have hsq : θ^2 ≤ (2/5)^2 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hsq)]

theorem near_exponential_margin (θ : ℝ) (h : 0 ≤ θ) :
    (198/245)*θ + (3/20)*θ ≤ (49/50)*(149/150)*θ := by
  have hm : 0 ≤ (49:ℝ)/50*(149/150)-(198/245)-(3/20) := by norm_num
  nlinarith [mul_nonneg hm h]

theorem far_chord_margin :
    (19:ℝ)/50 < (49/50)*(149/375) := by norm_num

theorem far_calendar_margin : (3:ℝ) < 2*(19/50)*4 := by norm_num

#print axioms exterior_barrier_distance
#print axioms young_force_square
#print axioms near_angle_quadratic
#print axioms chord_taylor_floor
#print axioms near_exponential_margin
#print axioms far_chord_margin
#print axioms far_calendar_margin
end D06R115DtN
