import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace D06R122Anisotropic

theorem magnetic_complete_square (eta y : ℝ) :
    eta*y-y^2/7 ≤ (7/4)*eta^2 := by nlinarith [sq_nonneg (y-(7/2)*eta)]

theorem middle_interval (y : ℝ) (h1 : 1≤y) (h2 : y≤12) :
    (2/25)*(6+y^2) ≤ y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem explicit_cold_price :
    5*(1/125000:ℚ)+(7/8)*(3/40)^2+(106/25)*(1/125000)/(3/40)^2 < 11/1000 := by norm_num

theorem explicit_shell_slack :
    (67/10:ℚ)*(3/5)/(4*(27/100)*(39/10)) < 955/1000 ∧
      (1-(955/1000:ℚ))*(27/100)>11/1000 := by norm_num

theorem cold_local_geometric :
    (36:ℚ)*(11/70)^2 < 1 := by norm_num

theorem global_log_margin_lower :
    (55/100:ℚ)*2*((99/299)+(99/299)^3/3)>3/8 := by norm_num

theorem local_log_margin_lower :
    (9/80:ℚ)*5*2*((1/3)+(1/81)) > 3/8 := by norm_num

theorem coordinate_sum_mono {ι : Type*} (s : Finset ι) (m n : ι → ℕ)
    (h : ∀ i ∈ s, m i≤n i) : ∑ i ∈ s, m i ≤ ∑ i ∈ s, n i :=
  Finset.sum_le_sum h

theorem weights_bound (x t : ℝ) (hx : 0≤x) (ht : 1≤t)
    (m n : ℕ) (hmn : m≤n) :
    x^n ≤ t^n*x^n / t^m := by
  have hpos : 0<t := lt_of_lt_of_le zero_lt_one ht
  apply (le_div_iff₀ (pow_pos hpos m)).2
  have hp : t^m ≤ t^n := pow_le_pow_right₀ ht hmn
  calc
    x^n*t^m ≤ x^n*t^n := mul_le_mul_of_nonneg_left hp (pow_nonneg hx n)
    _ = t^n*x^n := mul_comm _ _

#print axioms magnetic_complete_square
#print axioms middle_interval
#print axioms explicit_cold_price
#print axioms explicit_shell_slack
#print axioms cold_local_geometric
#print axioms global_log_margin_lower
#print axioms local_log_margin_lower
#print axioms coordinate_sum_mono
#print axioms weights_bound

end D06R122Anisotropic
