import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite positive-weight cone comparison; does not formalize the native transfer. -/
namespace D06R114Cone

theorem rational_difference_floor (s x y P Q : ℝ)
    (hsx : 0 < s+x) (hsy : 0 < s+y)
    (hPQ : Q ≤ P) :
    Q*(y-x)/((s+x)*(s+y)) ≤ P/(s+x)-Q/(s+y) := by
  calc
    Q*(y-x)/((s+x)*(s+y)) = Q/(s+x)-Q/(s+y) := by
      field_simp
      ring
    _ ≤ P/(s+x)-Q/(s+y) := by
      exact sub_le_sub_right (div_le_div_of_nonneg_right hPQ hsx.le) _

theorem cone_denominator_floor (h W s x y P Q c C : ℝ)
    (hW : 0 < W) (hh : 0 ≤ h) (hc : 0 ≤ c) (hC : 0 < C)
    (hx : 0 < s+x) (hy : 0 < s+y)
    (hPQ : Q ≤ P) (hQ : c ≤ Q) (hD : c*W^2 ≤ y-x)
    (hDx : s+x ≤ C*(h+W)^2) (hDy : s+y ≤ C*(h+W)^2) :
    (c^2*W^2)/(C^2*(h+W)^4) ≤ P/(s+x)-Q/(s+y) := by
  have hb : 0 ≤ c*W^2 := by positivity
  have hden : (s+x)*(s+y) ≤ C^2*(h+W)^4 := by
    calc
      (s+x)*(s+y) ≤ (C*(h+W)^2)*(C*(h+W)^2) :=
        mul_le_mul hDx hDy hy.le (by positivity)
      _ = C^2*(h+W)^4 := by ring
  have hnum : c^2*W^2 ≤ Q*(y-x) := by
    calc
      c^2*W^2 = c*(c*W^2) := by ring
      _ ≤ Q*(y-x) := mul_le_mul hQ hD hb (le_trans hc hQ)
  calc
    c^2*W^2/(C^2*(h+W)^4) ≤ c^2*W^2/((s+x)*(s+y)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hx hy) hden
    _ ≤ Q*(y-x)/((s+x)*(s+y)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ P/(s+x)-Q/(s+y) := rational_difference_floor s x y P Q hx hy hPQ

theorem cone_weight_gain (W h hT pref diff C : ℝ)
    (_hW : 0 ≤ W) (_hC : 0 ≤ C) (hh : 0 ≤ h) (hT0 : 0 ≤ hT)
    (hpref : h ≤ C*pref) (_hdiff : 0 ≤ diff)
    (hD : W^2/(h+W)^4 ≤ C*diff) :
    hT*h*W^4/(h+W)^4 ≤ C^2*W^2*(hT*pref*diff) := by
  have hnp : 0 ≤ C*pref := le_trans hh hpref
  have hz : 0 ≤ W^2/(h+W)^4 := by positivity
  have hmul := mul_le_mul hpref hD hz hnp
  have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0≤hT*W^2 by positivity)
  convert hmul2 using 1 <;> ring

theorem price_hole_lattice (W M : ℝ) : W^2*(W^2*(W^3*M)) = W^7*M := by ring

theorem price_hole_physical (W M : ℝ) (hW : W ≠ 0) :
    (W^2*(W^2*(W^3*M)))/W^3=W^4*M := by
  field_simp

theorem signed_lock_upper (κ f g h r : ℝ) (hκ : 0 ≤ κ)
    (hg : g ≤ 0) (hh : 0 ≤ h) (hr : κ*f-(1+κ)*g+h=r) :
    κ*f≤r := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤1+κ by linarith) hg]

#print axioms rational_difference_floor
#print axioms cone_denominator_floor
#print axioms cone_weight_gain
#print axioms price_hole_lattice
#print axioms price_hole_physical
#print axioms signed_lock_upper
end D06R114Cone
