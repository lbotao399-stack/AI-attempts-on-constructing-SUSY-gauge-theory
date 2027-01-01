import ActualPaperNativeRootedScalarRate432
import ActualPaperNativeForcedStartupRate432
import YM.Extra.WILSON_STARTUP.Clock
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.WilsonStartup YM.WilsonStartup.Timing Filter Real
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 500000
/-- Exact envelope used by the actual physical IncX weight constructor,
not merely a bound on an individual site. Fixed before every period. -/
theorem actualPaperNativeRootedEnvelopeRate432(a C ε d:ℝ)(hC:0<C)(hε:0<ε):
    ∀ᶠ s:ℝ in atTop,∀b:BudgetPoint,b.supportExponent=a→
      b.threshold=Timing.temp s→∀β:ℝ,‖β‖≤2*Real.exp s→
      (4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖β‖*C*b.threshold^5))≤
        ε*((Real.sqrt (Real.exp s+d))⁻¹*(Real.sqrt (Real.exp s))⁻¹*Real.exp ((Real.log s)^2)):=by
  let K:ℝ:=(4*Fintype.card PlaqAxes:ℝ)*Real.exp (a*5^4)*(2*C)
  have hK:0<K:=by unfold K;positivity
  filter_upwards [ActualOldWilsonStartupRate.rate_smallness K ε d hK hε] with s hs
  intro b ha ht β hβ
  refine le_trans ?_ hs
  unfold Start.overhead K Timing.temp at *
  rw [ha,ht]
  calc
    _≤(4*Fintype.card PlaqAxes:ℝ)*(Real.exp (a*5^4)*(2*Real.exp s*C*(Real.exp (-(s/2)+(Real.log s)^2))^5)):=by gcongr
    _=_:=by ring
/-- The same physical terminal schedule obtains a real Loan for every
matching old budget and simultaneously pays both rooted envelopes. -/
theorem actualPaperNativeRootedSchedulePaid432(a C ε d:ℝ)(hC:0<C)(hε:0<ε):
    ∀ᶠ s:ℝ in atTop,∀b:BudgetPoint,b.supportExponent=a→
      b.threshold=Timing.temp s→b.B=Timing.balls s→
      Start.Loan b (Real.exp s/2) (Timing.M s) (Timing.M s) (Timing.quota s) ∧
      (Real.exp (Timing.quota s)-1≤
        ε*((Real.sqrt (Real.exp s+d))⁻¹*(Real.sqrt (Real.exp s))⁻¹*Real.exp ((Real.log s)^2))) ∧
      ∀β:ℝ,‖β‖≤2*Real.exp s→
        (4*Fintype.card PlaqAxes:ℝ)*(Start.overhead b*(‖β‖*C*b.threshold^5))≤
        ε*((Real.sqrt (Real.exp s+d))⁻¹*(Real.sqrt (Real.exp s))⁻¹*Real.exp ((Real.log s)^2)):=by
  filter_upwards [Timing.loan a,actualPaperNativeForcedStartupRate432 ε d hε,
    actualPaperNativeRootedEnvelopeRate432 a C ε d hC hε] with s hL hf hR
  intro b ha ht hb
  exact ⟨(hL b ht hb ha).1,hf,hR b ha ht⟩
end
end Paper
#print axioms Paper.actualPaperNativeRootedEnvelopeRate432
#print axioms Paper.actualPaperNativeRootedSchedulePaid432
