import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite guards and counting implications only, not a Wil­son measure formalization. -/
namespace D06R123Gate

theorem young_exact (x y : ℚ) :
    (x + y)^2 ≤ 11/10*x^2 + 11*y^2 := by
  nlinarith [sq_nonneg (x - 10*y)]

theorem face_tail_gap :
    4*((1/2:ℚ)*(11/10)*(101/100)^2)*(43/100) + 1/50 < (199/200)*(99/100) := by norm_num

theorem complex_cost :
    (1/2:ℚ)*11*16*(104/100)^2+64 < 160 := by norm_num

theorem contour_budget :
    (2:ℚ)*(365/100)*(272/100)/20 < 994/1000 := by norm_num

theorem radius_cap : (20:ℚ)^2*(223/100)/10^6 < (3/100)^2 := by norm_num

theorem price_split (a b h : ℚ) :
    (20*a+b)^2*h = 400*a^2*h+40*a*b*h+b^2*h := by ring

theorem budget_guard : (160*20^2+8*20:ℚ)*(5/10^6) < 321/1000 := by norm_num

theorem tube_peel_guard : (20:ℚ)/700 < 3/100 := by norm_num

theorem peel_beats_residual :
    8*(2:ℚ)*(5/10^6)+(3/4)*(5/10^6)^2 < (3/10)/700 := by norm_num

theorem weighted_shell (x y k : ℚ) (hxy : x ≤ y)
    (hk : y ≤ k) : 64000*x + 160*y ≤ 64160*k := by linarith

#print axioms young_exact
#print axioms face_tail_gap
#print axioms complex_cost
#print axioms contour_budget
#print axioms radius_cap
#print axioms price_split
#print axioms budget_guard
#print axioms tube_peel_guard
#print axioms peel_beats_residual
#print axioms weighted_shell
end D06R123Gate
