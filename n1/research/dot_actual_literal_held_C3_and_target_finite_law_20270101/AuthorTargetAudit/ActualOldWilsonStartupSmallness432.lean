import ActualOldWilsonStartupRate432
noncomputable section
open Filter Real
open scoped Topology
namespace ActualOldWilsonStartupRate
/-- Lower bound for the actual Step10 smallness scale at x=exp(s), with
    fixed slope increment d (the code's betaF minus x). -/
theorem smallness_lower (d : ℝ) :
  ∀ᶠ s : ℝ in atTop,
    (1/2:ℝ) * Real.exp (-s) ≤
      (Real.sqrt (Real.exp s+d))⁻¹ * (Real.sqrt (Real.exp s))⁻¹ *
       Real.exp ((Real.log s)^2) := by
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (max 1 (|d|+1))] with s hs
  have he : 0 < Real.exp s := Real.exp_pos _
  have hd : |d|+1 ≤ Real.exp s := (le_max_right _ _).trans hs
  have hu : 0 < Real.exp s+d := by linarith [neg_abs_le d]
  have hbound : Real.exp s+d ≤ 4*Real.exp s := by linarith [le_abs_self d]
  have hsq : Real.sqrt (Real.exp s+d) ≤ 2*Real.sqrt (Real.exp s) := by
    calc
      _ ≤ Real.sqrt (4*Real.exp s) := Real.sqrt_le_sqrt hbound
      _ = _ := by rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)), show Real.sqrt 4=2 by norm_num]
  have hh : 0 < Real.sqrt (Real.exp s+d)*Real.sqrt (Real.exp s) := 
    mul_pos (Real.sqrt_pos.2 hu) (Real.sqrt_pos.2 he)
  have hm : Real.sqrt (Real.exp s+d)*Real.sqrt (Real.exp s) ≤ 2*Real.exp s := by
    calc
      _ ≤ (2*Real.sqrt (Real.exp s))*Real.sqrt (Real.exp s) :=
        mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
      _ = 2*Real.exp s := by rw [mul_assoc,Real.mul_self_sqrt he.le]
  have hc : (1/2:ℝ)*Real.exp (-s) ≤ (Real.sqrt (Real.exp s+d)*Real.sqrt (Real.exp s))⁻¹ := by
    rw [Real.exp_neg]
    rw [one_div]
    rw [←mul_inv]
    exact (inv_le_inv₀ (by positivity) hh).2 hm
  rw [←mul_inv]
  exact hc.trans (le_mul_of_one_le_right (inv_nonneg.mpr hh.le) (Real.one_le_exp (sq_nonneg _)))
/-- The local Wilson residual book becomes arbitrarily small in the actual
    asymptotic Step10 smallness convention, independently of period. -/
theorem rate_smallness (C ε d : ℝ) (hC : 0<C) (hε : 0<ε) :
  ∀ᶠ s : ℝ in atTop,
      C * Real.exp s * (Real.exp (-(s/2) + (Real.log s)^2))^5 ≤
      ε*((Real.sqrt (Real.exp s+d))⁻¹ * (Real.sqrt (Real.exp s))⁻¹ *
       Real.exp ((Real.log s)^2)) := by
  filter_upwards [rate C (ε/2) hC (half_pos hε),smallness_lower d] with s h1 h2
  refine h1.trans ?_
  calc
    _ = ε*((1/2:ℝ)*Real.exp (-s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hε.le
end ActualOldWilsonStartupRate
#print axioms ActualOldWilsonStartupRate.smallness_lower
#print axioms ActualOldWilsonStartupRate.rate_smallness
