import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06R123TwistReview

theorem twist_wall_rate :
    (15:ℚ)/16*(7323/4000)=109845/64000 ∧
      (2:ℚ) < 4*(109845/64000)-4 := by norm_num

-- Absolute, not relative to a potentially tiny twisted sector.
theorem twist_signed_gated (x z e g : ℝ) (h : |x-z| ≤ e)
    (hg : 0 ≤ g) (hg' : g ≤ e) : |(x-g)-z| ≤ 2*e := by
  have h1 := (abs_le.mp h).1
  have h2 := (abs_le.mp h).2
  apply abs_le.mpr
  constructor <;> linarith

theorem normalized_calibration (c p z e : ℝ) (hp : |p| ≤ 1)
    (he : 0 ≤ e) (hz : 1/2 ≤ z)
    (hc : |c-p| ≤ e) (hb : |1-z| ≤ e) :
    |c / z - p| ≤ 4*e := by
  have hz' : 0 < z := by linarith
  have hid : c / z - p = ((c-p) + p*(1-z))/z := by
    field_simp
    ring
  rw [hid,abs_div, abs_of_pos hz']
  apply (div_le_iff₀ hz').2
  have hh : |p*(1-z)| ≤ 1*e := by
    rw [abs_mul]
    exact mul_le_mul hp hb (abs_nonneg _) (by norm_num)
  calc
    |c-p+p*(1-z)| ≤ |c-p|+|p*(1-z)| := abs_add_le _ _
    _ ≤ e+1*e := add_le_add hc hh
    _ ≤ 4*e*z := by nlinarith [mul_nonneg he (show 0 ≤ z-1/2 by linarith)]

theorem one_eighth_guard (p sp : ℝ) (hs : sp ≤ 1/16)
    (hp : 1/8 - sp ≤ p) : 1/16 ≤ p := by linarith

theorem flux_unclosed_gate (a b c : ℝ) (h : 0 ≤ a) (h' : b ≤ c) :
    a*b ≤ a*c := mul_le_mul_of_nonneg_left h' h

#print axioms twist_wall_rate
#print axioms twist_signed_gated
#print axioms normalized_calibration
#print axioms one_eighth_guard
#print axioms flux_unclosed_gate
end D06R123TwistReview
