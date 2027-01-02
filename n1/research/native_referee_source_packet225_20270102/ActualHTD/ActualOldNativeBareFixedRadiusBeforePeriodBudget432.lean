import ActualOldNativeBareCommonCappedQuarter432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix ENNReal
noncomputable section
variable {n:ℕ}[NeZero n]{Read:Type}
theorem actualOldNativeBareFixedRadiusBeforePeriodBudget432(A:Op n)(r:ℕ)(rm:Link n→List Read)
    (stride:ℕ)(a a0 p:ℝ)(ha:a≤a0)(hp:0≤p):
    let H:=actualOldNativeBarePhysicalBlockBank432 A r rm stride a
    let E:=fun (i j:ActualOldNativeSpinSite432 n)(_ : H.Path i j) (_ _ : Fin 3)=>
      if actualOldNativeBareBlockDist432 i.1 j.1≤r then p else 0
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432 H E)
      (ENNReal.ofReal (Real.exp (a0*(stride:ℝ)*(32*(2*r+5:ℕ)^4:ℝ))*(12*((2*r+1:ℕ):ℝ)^4*p))):=by
  have h:=actualOldNativeBareFixedRadiusBudget432 A r rm stride a p hp
  refine actualNativePathBudgetMono432 _ _ _ h ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareFixedRadiusBeforePeriodBudget432
