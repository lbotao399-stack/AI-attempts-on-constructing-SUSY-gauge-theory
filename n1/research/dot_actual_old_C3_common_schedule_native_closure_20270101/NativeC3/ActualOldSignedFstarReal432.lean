import ActualOldSignedTMetricGram432
import ActualOldBareCorrectedDefectClosureUnified432

/-! Literal signed covariance of original actual Fstar (same Zstar,
same outgoing modified H, same true T counting Gram and one noise).
Real actual old history supplies every matrix unit in the terminal. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualOldSignedFstarRealCore432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(σ:HistSignedCoord)(h:ActualOldSignedHistorySplit432 S σ)(hodd:step.L%2=1)
    (hκ:0<step.κ)(hJ:0<step.J)(hNorm:PoleNormalizedAtZero S)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (hH:∀l:HistAlias step.L,IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l)))
    (hHs:∀l:HistAlias step.L,IsUnit (actualRegularHsymbol S (histAliasMomentum step.L (histSignedMomentum σ p) l)))
    (hHo:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p))
    (hHos:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) (histSignedMomentum σ p)))
    (hKo:IsUnit (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p))
    (hKos:IsUnit (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout (histSignedMomentum σ p))):
    actualOrdinaryFstar S step row (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualOrdinaryFstar S step row p:=by
  let q:=histSignedMomentum σ p
  let C:=histCohomologicalAction 2 σ p
  let O:=actualOrdinaryPoleStep S step
  have hO:=actualOldSignedHistoryStep432 S step σ h hodd
  have hT:=actualOldSignedTMetricGramReal432 S step row σ h hodd hκ hJ hNorm hPole hPr hPos p hp hH hHs
  have hInv:=actualOldSignedModifiedInv432 O σ hO row.σout p hHo hHos
  have hNoise:(histD1 q*histD1star q)*C=C*(histD1 p*histD1star p):=by
    exact actualOldIntertwineMul432 _ _ _ _ _ (actualOldC1Signed432 σ p) _
      (actualOldSignedD1Covariance432 σ p) (actualOldSignedD1StarCovariance432 σ p)
  have hZ:actualOrdinaryZstar S step row q*C=C*actualOrdinaryZstar S step row p:=by
    change (actualModifiedHinv O row.σout q-actualTMetricGram S step row q-
      (step.κ:ℂ)⁻¹ • (histD1 q*histD1star q))*C=
      C*(actualModifiedHinv O row.σout p-actualTMetricGram S step row p-(step.κ:ℂ)⁻¹ • (histD1 p*histD1star p))
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,hInv,hT,hNoise]
  have hM:=actualOldSignedModifiedH432 O σ hO row.σout p hHo hHos hKo hKos
  change (actualModifiedH O row.σout q*actualOrdinaryZstar S step row q*actualModifiedH O row.σout q)*C=
    C*(actualModifiedH O row.σout p*actualOrdinaryZstar S step row p*actualModifiedH O row.σout p)
  apply actualOldIntertwineMul432 _ _ _ _ _ C
  · exact actualOldIntertwineMul432 _ _ _ _ _ C _ hM hZ
  · exact hM

theorem actualOldSignedBareFstarReal432 (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(σ:HistSignedCoord)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hodd:∀s∈steps,s.L%2=1)
    (hL':1<step.L)(hκ':0<step.κ)(hodd':step.L%2=1)(hJ:0<step.J)
    (hσo:0≤row.σout)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    let S:=actualOldDiagonalHistory432 steps
    actualOrdinaryFstar S step row (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualOrdinaryFstar S step row p:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let q:=histSignedMomentum σ p
  have hq:ActualHistoryRealCube432 q:=actualOldSignedMomentumRealCube432 σ p hp
  have hs:actualOldDiagonalHistory432 (steps++[step])=O:=actualOldHistorySnoc432 steps step
  have hLa:∀s∈steps++[step],1<s.L:=by
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact hL s h
    · have he:s=step:=by simpa using h
      simpa [he] using hL'
  have hκa:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact hκ s h
    · have he:s=step:=by simpa using h
      simpa [he] using hκ'
  have hH (u:HistMomentum)(hu:ActualHistoryRealCube432 u)(l:HistAlias step.L):
      IsUnit (actualRegularHsymbol S (histAliasMomentum step.L u l)):=
    (actualOldDiagonalHistoryHPosDefReal432 steps hL hκ _ (actualHistoryAliasRealCube432 step.L step.hL u hu l)).isUnit
  have hHo(u:HistMomentum)(hu:ActualHistoryRealCube432 u):IsUnit (actualRegularHsymbol O u):=by
    rw [←hs]
    exact (actualOldDiagonalHistoryHPosDefReal432 (steps++[step]) hLa hκa u hu).isUnit
  have hKo(u:HistMomentum)(hu:ActualHistoryRealCube432 u):IsUnit (actualModifiedHinv O row.σout u):=by
    rw [←hs]
    exact (actualOldModifiedHistoryHinvPosDefReal432 (steps++[step]) hLa hκa row.σout hσo u hu).isUnit
  exact actualOldSignedFstarRealCore432 S step row σ (actualOldSignedBareHistory432 steps σ hodd) hodd'
    hκ' hJ (actualOrdinaryBareHistoryNormalized432 steps)
    (actualA0FoldRealPoleSafe432 steps _ actualOrdinaryBareRealPoleSafe432)
    (actualHistoryFoldPrincipalSafe432 steps _ actualA0BareBasePrincipalSafe432)
    (actualHistoryFoldPositiveSplit432 steps _ actualOrdinaryBareRealPoleSafe432 actualA0BareBasePositiveSplit432 hκ)
    p hp (hH p hp) (hH q hq) (hHo p hp) (hHo q hq) (hKo p hp) (hKo q hq)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedBareFstarReal432
