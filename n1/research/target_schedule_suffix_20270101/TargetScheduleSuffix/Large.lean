import TargetScheduleSuffix.Delay
import TargetScheduleSuffix.Overlap

/-! Choosing the first coupling once supplies the domain, the collar, the room for the shift, and a bound for the price of the first K steps. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
theorem scale_top : Tendsto scale atTop atTop := by
  exact (tendsto_const_nhds (x:=(1:ℝ))).add_atTop Real.tendsto_log_atTop

theorem radius_top : Tendsto radius atTop atTop := by
  have e := ((Real.tendsto_exp_div_pow_atTop 30).comp scale_top).atTop_div_const (Real.exp_pos 1)
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change Real.exp (scale x) / (scale x)^30 / Real.exp 1 = radius x
  rw [radius,scale,Real.exp_add,Real.exp_log hx]
  have h := Real.exp_pos 1
  rw [mul_div_assoc, mul_div_cancel_left₀ _ h.ne']

theorem ready_late (C : ℝ) {γ : ℝ} (p : 0 < γ) : ∀ᶠ x in atTop, ready C γ x := by
  have ll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have t := (Real.tendsto_exp_atTop.comp
    (((tendsto_pow_atTop (n:=2) (by decide)).comp ll).atTop_div_const
      (show (0:ℝ) < 2 by norm_num))).const_mul_atTop p
  filter_upwards [eventually_gt_atTop (0:ℝ),scale_top.eventually (eventually_ge_atTop 60),
    ll.eventually (eventually_ge_atTop 68),t.eventually (eventually_ge_atTop (400*C))]
    with x a b c d
  exact ⟨a,b,c,d⟩

theorem common_start (C : ℝ) {γ : ℝ} (p : 0 < γ) (D H : ℝ) :
    ∀ᶠ x in atTop, ready C γ x ∧
      4 * H ≤ radius x / 64 ∧ radius x / 16 + H + D / 4 ≤ radius x ∧
      D ≤ 4 * scale x ^ 30 := by
  have t := ((tendsto_pow_atTop (n:=30) (by decide)).comp scale_top).const_mul_atTop
    (show (0:ℝ) < 4 by norm_num)
  filter_upwards [ready_late C p,radius_top.eventually (eventually_ge_atTop (256*H)),
    radius_top.eventually (eventually_ge_atTop ((H+D/4)*16/15)),
    t.eventually (eventually_ge_atTop D)] with x r a b d
  exact ⟨r,by linarith,by linarith,d⟩

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.scale_top
#print axioms TargetScheduleSuffix.radius_top
#print axioms TargetScheduleSuffix.ready_late
#print axioms TargetScheduleSuffix.common_start
