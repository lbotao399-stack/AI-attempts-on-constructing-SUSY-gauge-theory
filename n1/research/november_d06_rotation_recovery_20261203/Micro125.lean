import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06R125Micro

theorem fee_binomial_guard (m : ℝ) (hm : 200001≤m) :
    m^2 < (m*(m-1)*(m-2)*(m-3)/24)*10^(-8:ℤ) := by
  have h0 : 0≤m := by linarith
  have h1 : m/2≤m-1 := by linarith
  have h2 : m/2≤m-2 := by linarith
  have h3 : m/2≤m-3 := by linarith
  have h10 : 0≤m-1 := by linarith
  have h20 : 0≤m-2 := by linarith
  have h30 : 0≤m-3 := by linarith
  have hp : m*(m/2)*(m/2)*(m/2) ≤ m*(m-1)*(m-2)*(m-3) := by
    gcongr
  have hn : (192*10^8:ℝ) < m^2 := by
    nlinarith [sq_nonneg (m-200001)]
  have hmpos : 0<m^2 := by positivity
  have hh := mul_lt_mul_of_pos_right hn hmpos
  norm_num [zpow_neg] at *
  nlinarith [hp,hh]

theorem padded_raw : (13668/100000:ℚ)*(101/100)<14/100 := by norm_num

theorem lowpass_dim (j : ℕ) : (j+1)^2 = j^2+2*j+1 := by ring

theorem cap_guard (J C l beta : ℝ)
    (hb : 0≤beta) (hJ : J≤(49/10000000)*beta)
    (hC : C≤(1/100000000)*beta)
    (hC0 : 0≤C) (_hJ0 : 0≤J) (hl : 100*(1+C)≤l) :
    (J+C)*(l+C)≤(5/1000000)*beta*(1+l) := by
  have h1 : J+C≤(491/100000000)*beta := by linarith
  have h2 : l+C≤(101/100)*(1+l) := by linarith
  have h3 : 0≤l+C := by linarith
  have h4 : 0≤1+l := by linarith
  calc
    _ ≤ ((491/100000000:ℝ)*beta)*(l+C) := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ ((491/100000000:ℝ)*beta)*((101/100)*(1+l)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg hb h4]

theorem radius_guard : (20:ℚ)*(491/100000000)+1/100<3/100 := by norm_num

theorem actual_site_shell : (64000+160:ℚ)*(5/1000000)=3208/10000 := by norm_num

def bit (x : Bool) : ℤ := if x then 1 else 0
theorem exact_union (a b : Bool) : bit (a||b)=bit a+bit b-bit a*bit b := by
  cases a <;> cases b <;> decide

#print axioms fee_binomial_guard
#print axioms padded_raw
#print axioms lowpass_dim
#print axioms cap_guard
#print axioms radius_guard
#print axioms actual_site_shell
#print axioms exact_union
end D06R125Micro
