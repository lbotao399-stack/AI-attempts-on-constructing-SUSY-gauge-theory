import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
noncomputable section
open Filter Real
open scoped Topology
namespace ActualOldWilsonStartupRate
/-- Literal local residual cost (up to the fixed rooted support book constant)
    divided by the lower bound for the actual smallness scale. -/
theorem rate (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      C * Real.exp s * (Real.exp (-(s/2) + (Real.log s)^2))^5
        ≤ ε * Real.exp (-s) := by
  have hlog : ∀ᶠ s : ℝ in atTop, (Real.log s)^2 ≤ (1/20:ℝ)*s := by
    filter_upwards [Real.isLittleO_pow_log_id_atTop (n:=2) |>.def (by norm_num : 0 < (1/20:ℝ)),
      eventually_ge_atTop (0:ℝ)] with s hs h
    simpa [Real.norm_eq_abs,abs_of_nonneg h,abs_of_nonneg (sq_nonneg (Real.log s))] using hs
  filter_upwards [hlog,eventually_ge_atTop (4*(Real.log C-Real.log ε))] with s hs hb
  rw [← Real.exp_log hC,← Real.exp_log hε, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith
end ActualOldWilsonStartupRate
#print axioms ActualOldWilsonStartupRate.rate
