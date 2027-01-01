import ActualOldSignedRegularT432

import ActualOrdinaryPositiveRowsSymbol432
/-! Analytic T dual signed covariance from actual regular real
transfer at −p and exact signed alias reflection commutation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNegativeAliasRev432 (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L)(i:Fin 4):
    actualOrdinaryNegativeAlias step l i=(l i).rev:=by
  apply Fin.ext
  unfold actualOrdinaryNegativeAlias
  simp [Fin.val_rev]
  omega

theorem actualOldSignedNegativeAliasComm432 (step:ActualOrdinaryHistoryStep)(σ:HistSignedCoord)
    (l:HistAlias step.L):
    actualOrdinaryNegativeAlias step (actualOldSignedAliasEquiv432 step.L σ l)=
      actualOldSignedAliasEquiv432 step.L σ (actualOrdinaryNegativeAlias step l):=by
  funext j
  obtain ⟨i,rfl⟩:=σ.1.surjective j
  rw [actualOldNegativeAliasRev432,actualOldSignedAliasAtAxis432,actualOldSignedAliasAtAxis432,
    actualOldNegativeAliasRev432]
  by_cases h:σ.2 i <;> simp [h]

theorem actualOldSignedRegularTDualReal432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (σ:HistSignedCoord)(h:ActualOldSignedHistorySplit432 S σ)(hodd:step.L%2=1)
    (hκ:0<step.κ)(hJ:0<step.J)(hNorm:PoleNormalizedAtZero S)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    actualRegularTAliasDual S step (histSignedMomentum σ p) (actualOldSignedAliasEquiv432 step.L σ l)*
      histCohomologicalAction 2 σ k=
      histCohomologicalAction 2 σ p*actualRegularTAliasDual S step p l:=by
  let k:=histAliasMomentum step.L p l
  have hh:=actualOldSignedRegularTReal432 S step σ h hodd hκ hJ hNorm hPole hPr hPos (-p)
    (actualHistoryRealCubeNeg432 p hp) (actualOrdinaryNegativeAlias step l)
  dsimp only at hh
  rw [actualOrdinaryNegativeAliasMomentum step hodd p l,actualHistSignedMomentumNeg432,
    ←actualOldSignedNegativeAliasComm432] at hh
  have he:=actualOldSignedFilterReverseAlgebra432 _ _ _ _ _ _ hh
    (actualHistCohomologicalSharpMul432 2 σ p) (actualHistCohomologicalSharpMul432 2 σ k)
  exact he

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedRegularTDualReal432
