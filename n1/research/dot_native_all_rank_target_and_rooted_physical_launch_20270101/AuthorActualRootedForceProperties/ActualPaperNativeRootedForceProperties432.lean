import ActualPaperNativeRootedFueled432
import ActualPaperNativeOpenGPacket432
namespace Paper
open YM YM.CF YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 700000
variable {n:Side}
theorem actualPaperNativeRootedForceLocal432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n)(h:Decent c b):
    LocalOn i.val.1.val.2 (actualPaperNativeRootedForceComplex432 c b z r i):=by
  intro U V hUV
  unfold actualPaperNativeRootedForceComplex432
  by_cases hS:Spark (pad b) i.val.2∧i.val.1.val.2=region b i.val.2
  · rw [if_pos hS,if_pos hS]
    rw [actualPaperNativeFrozenComplexLocal432 c b z r i.val.2 h U V (hS.2 ▸ hUV)]
  · simp [hS]
theorem actualPaperNativeRootedForceGauge432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n):
    GaugeInvariant (actualPaperNativeRootedForceComplex432 c b z r i):=by
  intro k U
  simp only [actualPaperNativeRootedForceComplex432,actualPaperNativeFrozenComplexGauge432 c b z r i.val.2 k U]
theorem actualPaperNativeRootedForceMeas432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n):
    Measurable (actualPaperNativeRootedForceComplex432 c b z r i):=by
  unfold actualPaperNativeRootedForceComplex432
  by_cases hS:Spark (pad b) i.val.2∧i.val.1.val.2=region b i.val.2
  · simp only [hS,if_true]
    exact (actualPaperNativeFrozenComplexMeas432 c b z r i.val.2).div_const _
  · simp [hS,measurable_const]
theorem actualPaperNativeRootedForceHolo432(c:Clip)(b:BudgetPoint)(r:ℝ)(i:ActualNativeStartupForce432 n)(U:Config SU.group n):
    Differentiable ℂ (fun z=>actualPaperNativeRootedForceComplex432 c b z r i U):=by
  unfold actualPaperNativeRootedForceComplex432
  by_cases hS:Spark (pad b) i.val.2∧i.val.1.val.2=region b i.val.2
  · simp only [hS,if_true]
    exact (actualPaperNativeFrozenComplexHolo432 c b r i.val.2 U).div_const _
  · simp [hS]
theorem actualPaperNativeRootedForceProtect432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n)(U:Config SU.group n)
    (hh:actualPaperNativeRootedForceComplex432 c b z r i U≠0):i.val.2⊆flags b.threshold U:=by
  by_contra hn
  apply hh
  simp [actualPaperNativeRootedForceComplex432,actualPaperNativeFrozenComplexPacket432,hn]
theorem actualPaperNativeRootedForceReadZero432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n)(h:Decent c b)
    (hn:¬inspected i.val.2⊆i.val.1.val.2)(U:Config SU.group n):
    actualPaperNativeRootedForceComplex432 c b z r i U=0:=by
  unfold actualPaperNativeRootedForceComplex432
  split_ifs with hS
  · exact False.elim (hn (by rw [hS.2];exact actualPaperFrozenInventoryReads432 b h.radius i.val.2))
  · rfl
theorem actualPaperNativeRootedForceOpenG432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(i:ActualNativeStartupForce432 n)
    (h:Decent c b)(U:Config SU.group n)(a:Directions SU.group n):
    actualPaperNativeRootedForceComplex432 c b z r i (increment U (actualPaperNativeOpenG432 b i.val.2 a))=
      actualPaperNativeRootedForceComplex432 c b z r i U:=by
  unfold actualPaperNativeRootedForceComplex432
  by_cases hS:Spark (pad b) i.val.2∧i.val.1.val.2=region b i.val.2
  · simp only [hS,if_true,actualPaperNativeOpenGComplexConst432 c b z r i.val.2 h U a]
  · simp [hS]
theorem actualPaperNativeRootedForceReal432(c:Clip)(b:BudgetPoint)(β r:ℝ)(i:ActualNativeStartupForce432 n)(U:Config SU.group n):
    actualPaperNativeRootedForceComplex432 c b (β:ℂ) r i U=(actualPaperNativeRootedForceValue432 c b β r i U:ℂ):=by
  unfold actualPaperNativeRootedForceComplex432 actualPaperNativeRootedForceValue432
  split_ifs
  · rw [actualPaperNativeFrozenComplexReal432,Complex.ofReal_div,Complex.ofReal_natCast]
  · simp
end
end Paper
#print axioms Paper.actualPaperNativeRootedForceLocal432
#print axioms Paper.actualPaperNativeRootedForceGauge432
#print axioms Paper.actualPaperNativeRootedForceMeas432
#print axioms Paper.actualPaperNativeRootedForceHolo432
#print axioms Paper.actualPaperNativeRootedForceProtect432
#print axioms Paper.actualPaperNativeRootedForceReadZero432
#print axioms Paper.actualPaperNativeRootedForceOpenG432
#print axioms Paper.actualPaperNativeRootedForceReal432
