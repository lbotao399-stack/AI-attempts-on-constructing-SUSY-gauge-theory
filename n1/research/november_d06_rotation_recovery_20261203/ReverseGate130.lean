import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06R130ReverseGate

theorem young_tight (x y : ℝ) :
    (x+y)^2 ≤ (1127/1000:ℝ)*x^2 + (1127/127:ℝ)*y^2 := by
  nlinarith [sq_nonneg ((127:ℝ)*x-1000*y)]

theorem real_margin :
    (999/1000:ℚ)*(99/100)-4*((1/2)*(1127/1000)*(101/100)^2)*(43/100)
      = 154339/500000000 ∧ (154339/500000000:ℚ)>3/10000 := by norm_num

theorem complex_margin :
    (8:ℚ)*(1127/127)*(104/100)^2+64 = 11174816/79375 ∧
    (11174816/79375:ℚ) < 141 := by norm_num

-- Exp upper constants here certified separately by rational Taylor sums.
theorem mark_radius_guard :
    (301/100:ℚ)*(1207/1000)<364/100 ∧
    2*(364/100:ℚ)*(271829/100000)/(99/5) < 9995/10000 ∧
    2*(364/100:ℚ)*(271829/100000)<20 := by norm_num

theorem radius_coeff :
    (141:ℚ)*(99/5)^2=1381941/25 ∧ 8*(99/5:ℚ)=792/5 := by norm_num

theorem high_branch_base :
    (10000001:ℚ)*10000000*9999999*9999998/(24*10^12) > 10000002^2 := by norm_num

theorem branch_ratio (m : ℝ) (hm : 0≤m) :
    (m+1)^3-(m-3)*(m+2)^2 = 2*m^2+11*m+13 ∧
    0 < (m+1)^3-(m-3)*(m+2)^2 := by
  constructor <;> nlinarith [mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg m)]

theorem branch_fugacity :
    (5:ℚ)*(13668/100000)*(1001/1000)=3420417/5000000 ∧
    (13668/100000:ℚ)*(1001/1000)<14/100 := by norm_num

-- Exponential upper bound exp(.377)<729/500 separately checked.
theorem length_reserve :
    (3420417/5000000:ℚ)*(729/500)<1 := by norm_num

theorem cold_threshold :
    ((1381941/25:ℚ)+2*(792/5))*(108/1000000+1/1000000000)/16
      = 150106377861/400000000000 ∧
    (150106377861/400000000000:ℚ)<376/1000 := by norm_num

theorem far_and_max_band :
    ((108/1000000:ℚ)+1/1000000000)/8<1/2800 ∧
    (99/5:ℚ)*(108/1000000+1/1000000000)+1/1000<3/100 := by norm_num

-- This proves the leading two-spend estimate under the imported R125/R126
-- true strand inequality, separate from o(length+1) cofinal terms.
theorem cheap_near (S C L : ℝ) (hL : 0≤L)
    (hS : S ≤ ((108/1000000:ℝ)+1/1000000000)*L/16)
    (hC : C ≤ ((108/1000000:ℝ)+1/1000000000)*L/16) :
    (1381941/25:ℝ)*S+(792/5)*(S+C) ≤ (376/1000)*L := by
  have h1 := mul_le_mul_of_nonneg_left hS (by norm_num : (0:ℝ)≤1381941/25)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hS hC)
    (by norm_num : (0:ℝ)≤792/5)
  linarith

theorem gamma_improvement (logw : ℝ) (h : 0 < logw) :
    8*(964/10000000:ℝ)*logw < 8*(108/1000000:ℝ)*logw := by
  exact mul_lt_mul_of_pos_right (by norm_num) h

#print axioms young_tight
#print axioms real_margin
#print axioms complex_margin
#print axioms mark_radius_guard
#print axioms radius_coeff
#print axioms high_branch_base
#print axioms branch_ratio
#print axioms branch_fugacity
#print axioms length_reserve
#print axioms cold_threshold
#print axioms far_and_max_band
#print axioms cheap_near
#print axioms gamma_improvement

end D06R130ReverseGate
