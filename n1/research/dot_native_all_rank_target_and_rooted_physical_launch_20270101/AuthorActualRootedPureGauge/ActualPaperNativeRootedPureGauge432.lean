import ActualPaperNativeRootedScalar432
import ActualPaperNativeRootedFueled432
namespace Paper
open YM YM.CF YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.Ac
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 800000
variable {n:Side}
/-- The scalar gauge part of the physical GramM launch: the same native
top.inChannels contribution, the full rooted masked regular residual,
and the actual rooted finite forced roster yield exactly pure Wilson times
the fixed smooth plaquette cutoff. No Loom/fermionic identity asserted. -/
theorem actualPaperNativeRootedPureGauge432(c:Clip)(b:BudgetPoint)(β r:ℝ)
    (h:Decent c b)(hB:1≤b.B)(hr:0<r)(ht:b.threshold^2≤r^2/2)
    (U:Config SU.group n)(hEq:∀p:Cell n,SU.group.chord (faceValue U p)≠b.threshold):
      Real.exp (-(Design.top SU.group c).inChannels c b β U)*
      Real.exp (∑X:ActualNativeStartupHub432 n,masked b.threshold X.val.2 (actualPaperNativeRootedScalar432 c β X) U)*
      actualPaperNativeRootedFueled432 c b β r U=
      bare β U*∏p:Cell n,actualPaperNativeFaceCutoff432 r U p:=by
  rw [actualPaperNativeRootedMaskedTotal432,
    actualPaperNativeRootedFueledEq432 c b β r h hB hr ht U hEq,
    actualPaperSmoothStartupGas432 c b hB β r hr ht U,
    Start.gas_raw h,←mul_assoc,←Real.exp_add,←Real.exp_add,bare]
  congr 1
  congr 1
  linarith only [channel_split c b U h.direct β]
end
end Paper
#print axioms Paper.actualPaperNativeRootedPureGauge432
