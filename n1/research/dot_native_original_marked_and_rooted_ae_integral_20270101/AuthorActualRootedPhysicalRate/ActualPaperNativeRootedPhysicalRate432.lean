import ActualPaperNativeRootedEnvelopeRate432
import YM.Pressure.Seeds
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.WilsonStartup YM.WilsonStartup.Timing Filter Real
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 500000
/-- Exact original physical Seeds temp and radius, in the same variables
used by the native Clock startup payment. -/
theorem actualPaperNativeTempExp432(s:ℝ):
    YM.Pressure.temp (Real.exp s)=Timing.temp s:=by
  unfold YM.Pressure.temp Timing.temp
  rw [Real.log_exp,Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos s),Real.log_exp,←Real.exp_neg,←Real.exp_add] <;> congr 1 <;> ring
theorem actualPaperNativeRadiusExp432(s:ℝ):
    YM.Pressure.radiusB (Real.exp s)=Timing.balls s:=by
  unfold YM.Pressure.radiusB Timing.balls
  rw [Real.log_exp]
/-- Same schedule paid at the actual physical coupling x, not merely
the log-coordinate variable. The explicit leaf is later the original
Sere.Gilt dleaf, under fixed group slope and block ratio. -/
theorem actualPaperNativeRootedPhysicalRate432(a C ε d:ℝ)(hC:0<C)(hε:0<ε):
  ∀ᶠ x:ℝ in atTop,∀b:BudgetPoint,b.supportExponent=a→b.threshold=YM.Pressure.temp x→
    b.B=YM.Pressure.radiusB x→
    Start.Loan b (x/2) (Timing.M (Real.log x)) (Timing.M (Real.log x)) (Timing.quota (Real.log x)) ∧
    (Real.exp (Timing.quota (Real.log x))-1≤
        ε*((Real.sqrt (x+d))⁻¹*YM.Pressure.temp x)) ∧
    ∀β:ℝ,‖β‖≤2*x→(4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖β‖*C*b.threshold^5))≤
        ε*((Real.sqrt (x+d))⁻¹*YM.Pressure.temp x):=by
  filter_upwards [Real.tendsto_log_atTop.eventually
    (actualPaperNativeRootedSchedulePaid432 a C ε d hC hε),eventually_gt_atTop (0:ℝ)] with x hx hx0
  intro b ha ht hb
  have he:Real.exp (Real.log x)=x:=Real.exp_log hx0
  have hTemp:YM.Pressure.temp x=Timing.temp (Real.log x):=by
    rw [←he,actualPaperNativeTempExp432,Real.log_exp]
  have hRadius:YM.Pressure.radiusB x=Timing.balls (Real.log x):=by
    rw [←he,actualPaperNativeRadiusExp432,Real.log_exp]
  have H:=hx b ha (ht.trans hTemp) (hb.trans hRadius)
  rw [he] at H
  unfold YM.Pressure.temp
  simpa only [mul_assoc] using H
end
end Paper
#print axioms Paper.actualPaperNativeTempExp432
#print axioms Paper.actualPaperNativeRadiusExp432
#print axioms Paper.actualPaperNativeRootedPhysicalRate432
