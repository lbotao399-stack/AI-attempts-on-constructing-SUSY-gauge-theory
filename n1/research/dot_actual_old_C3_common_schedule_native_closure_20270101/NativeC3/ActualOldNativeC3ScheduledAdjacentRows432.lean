import ActualOldNativeC3BeforeLSchedule432
import ActualOldUniformRowChoiceProducer432
noncomputable section
namespace Step17Source.Occupied.HardTwo
def actualOldNativeC3ScheduledAdjacentRows432 (J K:ℕ)(κmin D γ3:ℝ)(C:ActualRootBounds):ActualOrdinaryRowConstants:=
  actualOldHistAdjacentRowConstants432 J K κmin
    (actualOldNativeC3StageSigma432 J κmin D) (actualOldNativeC3StageSigma432 K κmin D) γ3 C
theorem actualOldNativeC3ScheduledAdjacentShared432 (J K T:ℕ)(κmin D γ γ':ℝ)(C C':ActualRootBounds):
    let row:=actualOldNativeC3ScheduledAdjacentRows432 J K κmin D γ C
    let row':=actualOldNativeC3ScheduledAdjacentRows432 K T κmin D γ' C'
    row.σout=row'.σfine∧row.cdout=row'.cdfine∧row.outRoot=row'.fineRoot:=by
  exact ⟨rfl,rfl,rfl⟩
theorem actualOldNativeC3ScheduledAdjacentBudgets432
    (J K L:ℕ)(κmin D γ:ℝ)(C:ActualRootBounds)
    (hJ:1≤J)(hK:4≤K)(hJK:K≤J)(hKJ:J≤K+1)(hmin:0<κmin)
    (hL:0<L)(hBlock:actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2):
    let row:=actualOldNativeC3ScheduledAdjacentRows432 J K κmin D γ C
    let w:=actualOldNativeTUniformWidth432 J K κmin
    0≤row.σfine∧0≤row.σout∧0<w∧
      actualOldNativeC3Z0Cost432 J K κmin D+2≤row.σout∧
      row.σfine*(actualOldFineComplementRelativeGramConst432 J K κmin w/(L:ℝ)^2)≤1:=by
  exact ⟨(actualOldNativeC3StageSigmaPositive432 J κmin D).le,
    (actualOldNativeC3StageSigmaPositive432 K κmin D).le,
    actualOldFineComplementBeforeLWidth432 J K hJ (by omega) κmin hmin,
    actualOldNativeC3StageSigmaDestBudget432 J K κmin D hJK hKJ,
    actualOldNativeC3BlockBudget432 J K L κmin D hJK hKJ hL hBlock⟩
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledAdjacentShared432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3ScheduledAdjacentBudgets432
