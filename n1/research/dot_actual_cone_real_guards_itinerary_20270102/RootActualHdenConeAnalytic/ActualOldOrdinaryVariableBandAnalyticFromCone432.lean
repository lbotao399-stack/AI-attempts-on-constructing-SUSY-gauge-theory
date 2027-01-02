import ActualOldOrdinaryVariableBandAnalytic432
import ActualOldOrdinaryWilsonSqrtSlitFromCone432
import ActualOldOrdinaryWilsonNonprincipalAliasDenNonzero432
import ActualOldOrdinarySpinNonprincipalUniform432
/-! Genuine actual principal slit and all nonprincipal denominator
guards from original microscopic Wilson cone. Analytic Hden and
numerator ingredients for same actual variable history, without
assuming regularity of original totalized augmented Gram inverse. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix Complex XuGap.OriginalOccupiedBandBilinearPole851
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryVariableHdenAnalyticFromCone432(steps:List ActualOrdinaryHistoryStep)
    (hodd:actualOldOrdinarySpinWidthLiteral432 steps%2=1)
    (p:HistMomentum)(η:ℝ)(hη:0≤η)(hη1:4*η≤1/10000)
    (hηκ:16*η≤actualOldOrdinaryWilsonConeκ432*Real.pi)
    (hx:∀j,|(p j).re|≤3*Real.pi/2)(hy:∀j,|(p j).im|≤η):
    DifferentiableAt ℂ (actualOldOrdinaryVariableSpinHden432 steps) p:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hM:0<M:=actualOldOrdinarySpinWidthPos432 steps
  let c:=histPrincipalAlias M hM
  have hz(r:HistAlias M):actualOldOrdinaryWilsonZLiteral432 (histAliasMomentum M p r)∈Complex.slitPlane:=
    actualOldOrdinaryWilsonSqrtSlitFromAlias432 M hM hodd p r η hη hη1 hx hy
  have hz0:=hz c
  change actualOldOrdinaryWilsonZLiteral432 (histAliasMomentum M p (histPrincipalAlias M hM))∈Complex.slitPlane at hz0
  rw [histAliasPrincipalMomentum M hM p] at hz0
  unfold actualOldOrdinaryWilsonZLiteral432 at hz0
  have hN:∀r∈Finset.univ.erase c,
      let q:=histAliasMomentum M p r
      actualOldOrdinaryBandOmegaLiteral432 q+actualOldOrdinaryBandKLiteral432 q≠0:=by
    intro r hr
    obtain ⟨i,hi⟩:=actualOldOrdinaryAliasNonprincipalAxis432 M hM r (Finset.mem_erase.mp hr).1
    exact actualOldOrdinaryWilsonNonprincipalAliasDenNonzero432 M hM hodd p r i η hη
      (hη1.trans (by norm_num)) hηκ hx hy hi
  exact actualOldOrdinaryHdenDifferentiableAt432 steps p hz0
    (fun i=>actualOldOrdinaryNonprincipalDifferentiableAt432 steps p i (fun r _=>by simpa only [actualOldOrdinaryWilsonZLiteral432] using hz r) hN)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryVariableHdenAnalyticFromCone432
