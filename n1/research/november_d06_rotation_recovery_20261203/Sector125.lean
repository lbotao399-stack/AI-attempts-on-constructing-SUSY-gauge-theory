import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D06R125Sector

-- The relative twist probabilities at fixed adjoints are unchanged by a
-- positive likelihood measurable on those adjoints.
theorem conditional_tilt (L w Z : ℝ) (hL : L ≠ 0) :
    (L*w)/(L*Z) = w/Z := by rw [mul_div_mul_left _ _ hL]

-- z = exp(i v/2). Together with the geometric series this gives the
-- dephased doubled thermal arc, including its sign.
theorem midpoint_phase (z w l : ℂ) (hzw : z*w=1)
    (ha : 1-l*z^2 ≠ 0) (hb : 1-l*w^2 ≠ 0) :
    z/(1-l*z^2) + w/(1-l*w^2) =
      ((1-l)*(z+w))/((1-l*z^2)*(1-l*w^2)) := by
  rw [div_add_div z w ha hb]
  congr 1
  linear_combination -l*(z+w)*hzw

-- For odd b, the average of the k and b-k sheets adds exactly the
-- common even-in-displacement coefficient, on BOTH arcs.
theorem bracket_pair (t A B : ℝ) :
    ((A*t + B*t⁻¹)+(A*t⁻¹+B*t))/2 =
      (t+t⁻¹)/2*(A+B) := by ring

theorem double_arc_den (r C : ℝ) (hr : r ≠ 0) :
    (1 - 2*r*C + r^2)/r = (1-r)^2/r + (2-2*C) := by
  field_simp
  ring

-- An analytic ingredient for the *actual* DC bound, not solely a
-- one-b value tested numerically.
private theorem sinh_nng {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)

private theorem sinh_pos' {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  exact div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))) (by norm_num)

private theorem cosh_ge_one (x : ℝ) : 1 ≤ Real.cosh x := by
  nlinarith [Real.cosh_sq x, sq_nonneg (Real.sinh x), Real.cosh_pos x]

theorem scale_sinh (b : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (b:ℝ) * Real.sinh x ≤ Real.sinh ((b:ℝ)*x) := by
  induction b with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul, Real.sinh_add]
    have hn := sinh_nng (mul_nonneg (Nat.cast_nonneg n) hx)
    have hs := sinh_nng hx
    have h1 := mul_le_mul_of_nonneg_left (cosh_ge_one x) hn
    have h2 := mul_le_mul_of_nonneg_right (cosh_ge_one ((n:ℝ)*x)) hs
    linarith

theorem dc_cost (b : ℕ) (hb : 0 < b) (x a : ℝ) (hx : 0 < x)
    (ha : a ≤ Real.cosh x) :
    (b:ℝ)*a/Real.sinh ((b:ℝ)*x) ≤ Real.cosh x/Real.sinh x := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hs := sinh_pos' hx
  have hbs := sinh_pos' (mul_pos hb' hx)
  apply (div_le_div_iff₀ hbs hs).mpr
  calc
    (b:ℝ)*a*Real.sinh x ≤ (b:ℝ)*Real.cosh x*Real.sinh x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hb'.le) hs.le
    _ = Real.cosh x*((b:ℝ)*Real.sinh x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_sinh b x hx.le) (Real.cosh_pos x).le

theorem three_nodes (s x y z c : ℝ) (hx : 0 < s+x) (hy : 0 < s+y)
    (hz : 0 < s+z) (h : y < z) :
    c/(s+x)-(1+(y-x)/(z-y))*(c/(s+y))+(y-x)/(z-y)*(c/(s+z))
      = c*(y-x)*(z-x)/((s+x)*(s+y)*(s+z)) := by
  field_simp [ne_of_gt hx,ne_of_gt hy,ne_of_gt hz,ne_of_gt (sub_pos.mpr h)]
  ring

#print axioms conditional_tilt
#print axioms midpoint_phase
#print axioms bracket_pair
#print axioms double_arc_den
#print axioms scale_sinh
#print axioms dc_cost
#print axioms three_nodes

end D06R125Sector
