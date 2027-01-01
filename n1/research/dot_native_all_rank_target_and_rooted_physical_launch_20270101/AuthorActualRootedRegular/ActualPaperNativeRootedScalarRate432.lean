import ActualPaperNativeRootedScalar432
import ActualOldWilsonStartupSmallness432
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup Filter
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000
/-- Genuine rooted regular scalar budget at every site and period, for the
same fixed physical shifted dleaf. No bound on total volume is used. -/
theorem actualPaperNativeRootedScalarRate432 (a C ε d:ℝ)(hC:0<C)(hε:0<ε):
    ∀ᶠ s:ℝ in atTop,∀b:BudgetPoint,2≤b.B→b.supportExponent=a→
      b.threshold=Real.exp (-(s/2)+(Real.log s)^2)→
      ∀(n:Side)(c:Clip),c.direct≤1→∀β:ℝ,‖β‖≤2*Real.exp s→∀o:Site n,
        (∑X:ActualNativeStartupHub432 n,if X.val.1=o then
          b.mass X.val.2 (actualPaperNativeRootedPrice432 b c β C X) else 0)≤
        ε*((Real.sqrt (Real.exp s+d))⁻¹*(Real.sqrt (Real.exp s))⁻¹*Real.exp ((Real.log s)^2)):=by
  let K:ℝ:=(4*Fintype.card PlaqAxes:ℝ)*Real.exp (a*5^4)*(2*C)
  have hK:0<K:=by unfold K;positivity
  filter_upwards [ActualOldWilsonStartupRate.rate_smallness K ε d hK hε] with s hs
  intro b hB ha ht n c hc β hβ o
  refine (actualPaperNativeRootedBudget432 b hB c hc β C hC.le o).trans ?_
  refine le_trans ?_ hs
  unfold Start.overhead K
  rw [ha,ht]
  calc
    _ ≤ (4*Fintype.card PlaqAxes:ℝ)*(Real.exp (a*5^4)*(2*Real.exp s*C*(Real.exp (-(s/2)+(Real.log s)^2))^5)):=by
      gcongr
    _ = _ := by ring
end
end Paper
#print axioms Paper.actualPaperNativeRootedScalarRate432
