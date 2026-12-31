import TargetChargedProduct.Delay
import TargetChargedProduct.Stationary

/-! Both terms of the mass drift in Tangent (2) vanish uniformly. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

variable {s : Scales} {x : ℝ} {sites : ℕ → ℝ}

def cost (s : Scales) (x : ℝ) (sites : ℕ → ℝ) (i : ℕ) : ℝ :=
  (slow s x i)^(1/100 : ℝ) / sites i +
    (slow s x i)^2 / Real.exp ((iterLog s x i)^2)

theorem first_bound {y n : ℝ} (hy : 1 ≤ y) (hn : y^4 ≤ n) :
    (1+y)^(1/100 : ℝ) / n ≤ 2 / y := by
  have hp : 0 < y := by linarith
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  rw [div_le_div_iff₀ hn' hp]
  have h : (1+y)^(1/100 : ℝ) ≤ 2*y :=
    (Real.rpow_le_self_of_one_le (by linarith) (by norm_num : (1/100:ℝ) ≤ 1)).trans
      (by linarith)
  refine (mul_le_mul_of_nonneg_right h hp.le).trans ?_
  have hh := (pow_le_pow_right₀ hy (show 2 ≤ (4:ℕ) by decide)).trans hn
  nlinarith

theorem cost_zero
    (width : ∀ᶠ i in atTop, Real.log (referenceSize s x i)^4 ≤ sites i) :
    Tendsto (cost s x sites) atTop (𝓝 0) := by
  have z := ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (log_limit s x)).add ((plateau_limit s x).const_mul (4:ℝ))
  rw [mul_zero,zero_add] at z
  apply squeeze_zero' _ _ z
  · filter_upwards [width,log_large s x] with i hi hl
    unfold cost slow
    have h : 0 < sites i := lt_of_lt_of_le (by positivity) hi
    positivity
  filter_upwards [width,log_large s x] with i hi hl
  refine add_le_add (first_bound hl hi) ?_
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.exp_pos _).le
  unfold slow
  nlinarith

end
end TargetReconstruction.ShortTest.Charged
