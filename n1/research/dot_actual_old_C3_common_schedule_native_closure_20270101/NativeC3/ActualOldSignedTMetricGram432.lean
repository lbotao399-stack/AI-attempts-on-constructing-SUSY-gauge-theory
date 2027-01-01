import ActualOldSignedRegularTDual432
import ActualOldSignedModifiedMetric432

/-! The same actual physical L^4 counting Gram is signed covariant.
Exact signed alias equiv reindexes every fine term once. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldSignedTMetricGramReal432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(σ:HistSignedCoord)(h:ActualOldSignedHistorySplit432 S σ)(hodd:step.L%2=1)
    (hκ:0<step.κ)(hJ:0<step.J)(hNorm:PoleNormalizedAtZero S)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (hH:∀l:HistAlias step.L,IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l)))
    (hHs:∀l:HistAlias step.L,IsUnit (actualRegularHsymbol S (histAliasMomentum step.L (histSignedMomentum σ p) l))):
    actualTMetricGram S step row (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualTMetricGram S step row p:=by
  let q:=histSignedMomentum σ p
  let C:=histCohomologicalAction 2 σ p
  let E:=actualOldSignedAliasEquiv432 step.L σ
  let f:=fun (u:HistMomentum)(l:HistAlias step.L)=>
    actualRegularTAliasDual S step u l*actualModifiedHinv S row.σfine (histAliasMomentum step.L u l)*
      actualRegularTAlias S step u l
  have hslot(l:HistAlias step.L):f q (E l)*C=C*f p l:=by
    let k:=histAliasMomentum step.L p l
    let Ck:=histCohomologicalAction 2 σ k
    have hk:histAliasMomentum step.L q (E l)=histSignedMomentum σ k:=
      actualOldSignedAliasMomentum432 step.L hodd σ p l
    unfold f
    rw [hk]
    apply actualOldIntertwineMul432 _ _ _ _ _ Ck
    · apply actualOldIntertwineMul432 _ _ _ _ _ Ck
      · exact actualOldSignedRegularTDualReal432 S step σ h hodd hκ hJ hNorm hPole hPr hPos p hp l
      · exact actualOldSignedModifiedInv432 S σ h row.σfine k (hH l) (by rw [←hk];exact hHs (E l))
    · exact actualOldSignedRegularTReal432 S step σ h hodd hκ hJ hNorm hPole hPr hPos p hp l
  change ((step.L:ℂ)^4 • ∑l:HistAlias step.L,f q l)*C=C*((step.L:ℂ)^4 • ∑l:HistAlias step.L,f p l)
  rw [←Equiv.sum_comp E (f q),Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  exact congrArg (fun A:Matrix HistTwo HistTwo ℂ=>(step.L:ℂ)^4 • A)
    (Finset.sum_congr rfl (fun l _=>hslot l))

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedTMetricGramReal432
