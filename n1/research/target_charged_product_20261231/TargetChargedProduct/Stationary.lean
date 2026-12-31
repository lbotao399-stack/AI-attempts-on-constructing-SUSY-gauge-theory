import TargetChargedProduct.Levels

/-! Recover the physical logarithmic slope on the variable-ratio schedule. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {s : Scales} {x : ℝ}

/-- An envelope on the reference trajectory. The flow and stationary
errors are kept apart below. -/
def slow (s : Scales) (x : ℝ) (n : ℕ) := 1 + Real.log (referenceSize s x n)

theorem slow_limit (s : Scales) (x : ℝ) :
    Tendsto (fun n => slow s x n / logSize s n) atTop (𝓝 0) := by
  have t := (size_slow s x 0).add (size_slow s x 1)
  rw [zero_add] at t
  refine t.congr fun n => ?_
  simp only [slow,pow_zero,pow_one,add_div]

theorem log_large (s : Scales) (x : ℝ) :
    ∀ᶠ n in atTop, 1 ≤ Real.log (referenceSize s x n) :=
  (Real.tendsto_log_atTop.comp (size_limit s x)).eventually (eventually_ge_atTop 1)

theorem sublinear {f : ℕ → ℝ} {K : ℝ}
    (h : ∀ᶠ n in atTop, |f n| ≤ K * slow s x n) :
    Tendsto (fun n => f n / logSize s n) atTop (𝓝 0) := by
  have ht := (slow_limit s x).const_mul K
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [h,(length_limit s).eventually (eventually_gt_atTop 0)] with n hn hp
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn hp.le

theorem slope_of_envelope {β : ℕ → ℝ} {K : ℝ}
    (h : ∀ᶠ n in atTop, |β n - slope * logSize s n| ≤ K * slow s x n) :
    Tendsto (fun n => β n / logSize s n) atTop (𝓝 slope) := by
  have t := (sublinear (f := fun n => β n - slope * logSize s n) h).add
    (tendsto_const_nhds (x := slope))
  rw [zero_add] at t
  refine t.congr' ?_
  filter_upwards [(length_limit s).eventually (eventually_gt_atTop 0)] with n hn
  field_simp
  exact sub_add_cancel _ _

/-- The two coefficients are distinct. Only the stationary centre has
the physical slope. The gauge reference size controls the error. -/
theorem physical_slope {β c : ℕ → ℝ} {B D : ℝ} (hB : 0 ≤ B)
    (stationary : ∀ᶠ n in atTop, |c n - c 0 - slope * Real.log (s.r 0 / s.r n)| ≤
      B * (1 + Real.log (referenceSize s x n) ^ (1/100 : ℝ)))
    (band : ∀ᶠ n in atTop, |β n - c n| ≤ D * slow s x n) :
    Tendsto (fun n => β n / logSize s n) atTop (𝓝 slope) := by
  let C := c 0 + slope * Real.log (s.r 0)
  apply slope_of_envelope (x := x) (K := D+B+|C|)
  filter_upwards [stationary,band,log_large s x] with n hc hd hx
  let f := c n - c 0 - slope * Real.log (s.r 0 / s.r n)
  have e : β n - slope * logSize s n = (β n - c n) + f + C := by
    unfold f C
    rw [length_ratio]
    ring
  have hf : |f| ≤ B * slow s x n :=
    hc.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (Real.rpow_le_self_of_one_le hx (by norm_num : (1/100:ℝ) ≤ 1)) _) hB)
  have hk : |C| ≤ |C| * slow s x n :=
    le_mul_of_one_le_right (abs_nonneg C) (by unfold slow; linarith)
  rw [e,add_mul,add_mul]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hd hf)) hk)

end
end TargetReconstruction.ShortTest.Charged
