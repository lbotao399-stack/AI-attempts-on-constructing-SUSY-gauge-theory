import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace D06R124Islands

theorem single_price : (5*340*341*5*2+10 : ℕ) < 10^7 := by decide

theorem open_price : (5*20^16*5*9*5*2+10 : ℕ) < 10^25 := by decide

theorem block_perturbation : (2:ℚ)*(126/1000)*(340+1) < 86 := by norm_num

theorem square_margin :
    1-(((712/100:ℚ)+1/(712/100))/2-1) /
        (((7128728/1000000:ℚ)+1/(7128728/1000000))/2-1) > 1/1000 := by norm_num

theorem diagonal_budget : 1+(100:ℚ)*10^25 < 10^28 := by norm_num

theorem local_weight : (101/100:ℚ)^4<2 ∧
    (19/25:ℚ)*(101/100)<4/5 := by norm_num

theorem tail_ratio (d : ℝ) (h : d ≥ 2000) :
    (4/5:ℝ)*((2*d+3)/(2*d+1))^3 ≤ 81/100 := by
  have hd : 0<2*d+1 := by linarith
  have hq : (2*d+3)/(2*d+1) ≤ (2001/2000:ℝ) := by
    rw [div_le_iff₀ hd]
    linarith
  have hq0 : 0 ≤ (2*d+3)/(2*d+1) := div_nonneg (by linarith) hd.le
  calc
    _ ≤ (4/5:ℝ)*(2001/2000:ℝ)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 3) (by norm_num)
    _ ≤ _ := by norm_num

theorem tail_slack :
    (2*10^28:ℚ)*5000*4001^3*(4/5)^2000/(1-81/100)<1/4 := by
  have h0 : (4/5:ℚ)^10 ≤ 1/8 := by norm_num
  have h500 : (4/5:ℚ)^500 ≤ (1/8:ℚ)^50 := by
    rw [show (500:ℕ) = 10*50 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h0 50
  have h2000 : (4/5:ℚ)^2000 ≤ (4/5:ℚ)^500 := by
    rw [show (2000:ℕ)=500+1500 by decide,pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hh := h2000.trans h500
  calc
    _ ≤ (2*10^28:ℚ)*5000*4001^3*(1/8)^50/(1-81/100) := by
      gcongr
    _ < _ := by norm_num

theorem examples :
    (29/5:ℚ)*(65/1000)>3/8 ∧
    (23/10:ℚ)*(164/1000)>3/8 ∧
    (49/25:ℚ)*(192/1000)>3/8 := by norm_num

theorem power_transfer (eta : ℝ) :
    8*(3/8+eta) = 3+8*eta := by ring

#print axioms single_price
#print axioms open_price
#print axioms block_perturbation
#print axioms square_margin
#print axioms diagonal_budget
#print axioms local_weight
#print axioms tail_ratio
#print axioms tail_slack
#print axioms examples
#print axioms power_transfer
end D06R124Islands
