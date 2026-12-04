import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace ScalarConditionalMean
theorem good_cap_mass (bad outside : ℝ) (hb : bad < 1/2) (ho : outside ≤ 1/4) : 0 < 1 - bad - outside := by linarith
theorem bad_exterior_mass (b m : ℝ) (h : m / 2 ≤ b) : m ≤ 2*b := by linarith
theorem clamped_denominator (d dh : ℝ) (hd : 3/4 ≤ d) (herr : |dh-d| ≤ 1/4) : max (1/2 : ℝ) dh = dh := by
  have h := (abs_le.mp herr).1
  exact max_eq_right (by linarith)
theorem relative_ratio (n nh d dh : ℝ) (hd : d ≠ 0) (hh : dh ≠ 0) : n/d - nh/dh = ((n-nh)*dh + nh*(dh-d))/(d*dh) := by
  field_simp [hd, hh]
  ring
theorem root_coefficient (s0 s k c : ℝ) (h0 : s0 ≠ 0) (h : c = 2*s0*s + k) : s = (c-k)/(2*s0) := by
  apply (eq_div_iff (mul_ne_zero (show (2:ℝ) ≠ 0 from by norm_num) h0)).2
  linarith
end ScalarConditionalMean
#print axioms ScalarConditionalMean.good_cap_mass
#print axioms ScalarConditionalMean.bad_exterior_mass
#print axioms ScalarConditionalMean.clamped_denominator
#print axioms ScalarConditionalMean.relative_ratio
#print axioms ScalarConditionalMean.root_coefficient
