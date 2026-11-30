import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

namespace BroadRealRegularPhaseObstruction

theorem ratio_bound (z a : ℂ) (e : ℝ) (ha : a ≠ 0)
    (h : ‖z-a‖ ≤ e * ‖a‖) : ‖z/a-1‖ ≤ e := by
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha
  rw [show z/a-1 = (z-a)/a by field_simp]
  rw [norm_div]
  exact (div_le_iff₀ hn).2 h

theorem ratio_nonzero_lower (q : ℂ) (h : ‖q-1‖ ≤ 1/2) :
    1/2 ≤ ‖q‖ := by
  have hh := norm_add_le (1-q) q
  rw [sub_add_cancel] at hh
  rw [norm_one, norm_sub_rev] at hh
  linarith

theorem inverse_ratio_bound (q : ℂ) (h : ‖q-1‖ ≤ 1/2) :
    ‖q⁻¹‖ ≤ 2 := by
  have hq := ratio_nonzero_lower q h
  rw [norm_inv]
  have hp : 0 < ‖q‖ := by linarith
  exact (inv_le_iff_one_le_mul₀ hp).2 (by linarith)

theorem cycle_term (d : ℝ) (hd : 0 ≤ d) (h : d ≤ 1/8) (k : ℕ) :
    2^k * d^(k+1) ≤ (1/8:ℝ)*(1/4)^k := by
  rw [pow_succ, ← mul_assoc, ← mul_pow]
  have h2 : 2*d ≤ (1/4:ℝ) := by linarith
  have hp : (2*d)^k ≤ (1/4:ℝ)^k := pow_le_pow_left₀ (by positivity) h2 _
  calc
    (2*d)^k*d ≤ (1/4:ℝ)^k*d := mul_le_mul_of_nonneg_right hp hd
    _ ≤ (1/4:ℝ)^k*(1/8) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_comm _ _

theorem pair_growth (a t b : ℝ) (ht : 0 < t)
    (h : b*t < a/2) :
    b*t^2 < a*t/2 := by
  have hh := mul_lt_mul_of_pos_right h ht
  nlinarith

theorem exact_mayer (e f : ℝ) (h : 0 < 1+e*f) :
    Real.exp (-(-Real.log (1+e*f)))-1 = e*f := by
  rw [neg_neg, Real.exp_log h]
  ring

theorem determinant_pauli (a b c : ℂ) :
    (Complex.I*c)*(-Complex.I*c) -
      (b+Complex.I*a)*(-b+Complex.I*a) = a^2+b^2+c^2 := by
  linear_combination -(c^2+a^2)*(Complex.I_sq)

#print axioms ratio_bound
#print axioms ratio_nonzero_lower
#print axioms inverse_ratio_bound
#print axioms cycle_term
#print axioms pair_growth
#print axioms exact_mayer
#print axioms determinant_pauli

end BroadRealRegularPhaseObstruction
