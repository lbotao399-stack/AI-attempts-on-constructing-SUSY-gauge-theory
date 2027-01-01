import YM.Extra.WILSON_STARTUP.Clock
import ActualOldWilsonStartupSmallness432
namespace Paper
open YM YM.WilsonStartup YM.WilsonStartup.Timing Filter Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 400000
/-- Actual old packet budget exp(quota)-1 (before the extra quote factor)
is smaller than any fixed fraction of the physical shifted dleaf. This is
precisely the budget used by the native KBound and prospective Dark. -/
theorem actualPaperNativeForcedStartupRate432(ε d:ℝ)(hε:0<ε):
    ∀ᶠ s:ℝ in atTop,
      Real.exp (quota s)-1≤ε*((Real.sqrt (Real.exp s+d))⁻¹*(Real.sqrt (Real.exp s))⁻¹*Real.exp ((Real.log s)^2)):=by
  filter_upwards [hard_growth 2,eventually_ge_atTop (4:ℝ),eventually_ge_atTop (Real.log 4-Real.log ε),
    ActualOldWilsonStartupRate.smallness_lower d] with s hs h4 hεs hl
  have hm:0<M s:=Real.exp_pos _
  have hq:0≤quota s:=(Real.exp_pos _).le
  have hw:Real.exp (quota s)-1≤2*quota s:=by
    refine (le_abs_self _).trans ((Real.abs_exp_sub_one_le ?_).trans_eq (by rw [abs_of_nonneg hq]))
    rw [abs_of_nonneg hq]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hM:s^2≤M s:=hs.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (Real.log s)]))
  have hM':2*s≤M s/2:=by nlinarith [sq_nonneg (s-4)]
  have he:2*quota s≤(ε/2)*Real.exp (-s):=by
    unfold quota
    calc
      2*Real.exp (-M s/2) = Real.exp (Real.log 2 + (-M s/2)) := by
        rw [Real.exp_add,Real.exp_log (by norm_num:0<(2:ℝ))]
      _ ≤ Real.exp (Real.log (ε/2) + (-s)) := by
        apply Real.exp_le_exp.mpr
        rw [show Real.log 4=2*Real.log 2 by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num] at hεs
        rw [Real.log_div hε.ne' (by norm_num)]
        linarith
      _ = _ := by rw [Real.exp_add,Real.exp_log (half_pos hε)]
  calc
    _≤2*quota s:=hw
    _≤(ε/2)*Real.exp (-s):=he
    _=ε*((1/2:ℝ)*Real.exp (-s)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left hl hε.le
end
end Paper
#print axioms Paper.actualPaperNativeForcedStartupRate432
