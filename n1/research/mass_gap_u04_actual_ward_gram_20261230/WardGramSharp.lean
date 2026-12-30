import XuGap.WardGramRadius
import XuGap.WardGramProfile
import XuGap.WardGramMeshLimit

/-!
# Sharp first-moment comparison

Use the parameter y² at the level of the profile. The fractional
power in the determinant contributes an exact half to the exponent.
-/

noncomputable section
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) (a : ℝ) (r : ℕ)

theorem sharp_slope (hp : 0 < p) (ha : 0 < a) (hr : 0 < r)
    {M : ℝ} (hM : 0 ≤ M) (h : PowerProfile β m p a r n M) :
    RadialSlope (fun x => comparison β m p (a*(x^2)^r) n) (r*M) := by
  intro x y hx hxy hy
  have ht := hx.trans_lt hxy
  have hu := pow_lt_pow_left₀ hxy hx hr.ne'
  have hv := pow_pos ht r
  have hs := Real.sqrt_pos.mpr ha
  have hb := radius_change (n := n) β m hp (mul_pos hs hv)
    (mul_nonneg hs.le (pow_nonneg hx r)) (mul_le_mul_of_nonneg_left hu.le hs.le)
  rw [mul_div_mul_left _ _ hs.ne',mul_pow,mul_pow,Real.sq_sqrt ha.le,
    pow_right_comm y r 2,pow_right_comm x r 2] at hb
  have hh := sub_nonneg.mpr ((div_le_one hv).mpr hu.le)
  have hd := power_loss (div_nonneg hx ht.le) ((div_le_one ht).mpr hxy.le) r
  rw [div_pow] at hd
  apply hb.trans
  apply (mul_le_mul_of_nonneg_left (h _ (pow_pos ht 2) (pow_le_one₀ ht.le hy)) hh).trans
  apply (mul_le_mul_of_nonneg_right hd (mul_nonneg
    (mul_nonneg hM (sq_nonneg _)) (comparison_nonneg _ _ _ _))).trans_eq
  dsimp only
  field_simp
  ring

theorem sharp_cost (hp : 0 < p) (ha : 0 < a) (hr : 0 < r)
    {M : ℝ} (hM : 0 ≤ M) (h : PowerProfile β m p a r n M) :
    comparison β m p a n ≤ Real.exp (r*M/2) * comparison β m p 0 n := by
  have hh := sharp_slope β m p a r hp ha hr hM h
  have t := radial_gronwall (fun _ => comparison_nonneg _ _ _ _) (by positivity) hh
  simpa only [one_pow,zero_pow hr.ne',zero_pow (by decide : 2 ≠ 0),mul_one,mul_zero] using t

theorem sharp_cells (hp : 0 < p) (ha : 0 < a) (hr : 0 < r)
    {C : ℝ} (hc : 0 ≤ C) (cells : ℕ) (h : PowerProfile β m p a r n (C*cells)) :
    comparison β m p a n ≤ Real.exp (r*C/2) ^ cells * comparison β m p 0 n := by
  rw [← Real.exp_nat_mul,show (cells:ℝ) * (r*C/2) = r*(C*cells)/2 by ring]
  exact sharp_cost β m p a r hp ha hr (by positivity) h

#print axioms XuGap.WardGram.sharp_slope
#print axioms XuGap.WardGram.sharp_cost
#print axioms XuGap.WardGram.sharp_cells

end XuGap.WardGram
