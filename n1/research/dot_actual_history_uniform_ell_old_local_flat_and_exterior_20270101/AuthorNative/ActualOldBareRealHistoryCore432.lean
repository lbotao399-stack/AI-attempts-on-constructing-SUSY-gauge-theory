import ActualOldBareHistoryDefinitionCore432
import ActualOrdinaryA0RealAliasAnalytic432
import ActualDiagonalHistoryRealMetric432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldBareSourceEqual432:actualOldBarePoleSplit432=actualOrdinaryBarePoleSplit432:=rfl
theorem actualOldHistorySourceEqual432 (steps:List ActualOrdinaryHistoryStep):
    actualOldDiagonalHistory432 steps=actualOrdinaryBareDiagonalHistory432 steps:=rfl
theorem actualOldHistoryNormalized432 (steps:List ActualOrdinaryHistoryStep):
    PoleNormalizedAtZero (actualOldDiagonalHistory432 steps):=
  actualOrdinaryBareHistoryNormalized432 steps
theorem actualOldHistoryRealSeam432(steps:List ActualOrdinaryHistoryStep)
    (hL:∀step∈steps,1<step.L):
    ActualHistoryRealPoleSafe432 (actualOldDiagonalHistory432 steps)∧
      ActualHistoryRealUnitSeam432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldRealSeam432 steps _ actualOrdinaryBareRealPoleSafe432
    actualOrdinaryBareRealUnitSeam432 hL
theorem actualOldHistoryPositiveSplit432 (steps:List ActualOrdinaryHistoryStep)
    (hκ:∀step∈steps,0<step.κ):ActualHistoryPositiveSplitRealCube432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldPositiveSplit432 steps _ actualOrdinaryBareRealPoleSafe432 actualA0BareBasePositiveSplit432 hκ
theorem actualOldHistoryPrincipalSafe432 (steps:List ActualOrdinaryHistoryStep):
    ActualHistoryPrincipalSafeRealCube432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldPrincipalSafe432 steps _ actualA0BareBasePrincipalSafe432
theorem actualOldHistoryAnalyticRealCube432 (steps:List ActualOrdinaryHistoryStep):
    ActualHistoryPoleAnalyticRealCube432 (actualOldDiagonalHistory432 steps):=
  actualHistoryFoldAnalyticRealCube432 steps _ actualOrdinaryBareRealPoleSafe432 actualA0BareBaseAnalyticRealCube432
theorem actualOldDiagonalHistoryHscalarPositive432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualHistPositive432 (actualRegularHscalar (actualOldDiagonalHistory432 steps) p):=by
  let S:=actualOldDiagonalHistory432 steps
  have hPos:=actualOldHistoryPositiveSplit432 steps hκ p hp
  have haB:=actualOldHistoryPrincipalSafe432 steps p hp
  have haB':=actualOldHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hp)
  have hG:∀i,ActualHistPositive432 (S.Ghat p i):=fun i=>actualHistoryGhatPositive432 S p hPos i
  have hb:S.b p*S.b (-p)≠0:=mul_ne_zero haB.1 haB'.1
  by_cases hz:p=0
  · subst p
    have hzero:actualRegularHscalar S 0=1:=by
      have hn:=actualOldHistoryNormalized432 steps
      simp [actualRegularHscalar,S,hn.hb,histQ,histQstar]
    rw [hzero]
    exact ⟨1,by norm_num,by norm_num⟩
  · have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hz
    have hs:S.s p≠0:=(actualOldHistoryRealSeam432 steps hL).1 p hpun
    have hsPos:=actualHistNonnegOfNonzero432 hPos.s hs
    change ActualHistPositive432 (actualRegularHscalar S p)
    rw [actualRegularHscalarFromPole432 S p hs hb haB.2.1
      (fun i=>actualHistPosNonzero432 (hG i)) haB.2.2]
    apply actualHistPPdiv432 _ hsPos
    obtain ⟨j,hj⟩:=hpun.2
    refine actualHistPositiveSumWithHit432 Finset.univ _ ?_ j (Finset.mem_univ _) ?_
    · intro i _
      rw [actualHistQStarReal432 p hpun.1 i]
      exact actualHistNNdiv432 (actualHistNormSqNN432 _) (hG i)
    · rw [actualHistQStarReal432 p hpun.1 j]
      exact actualHistPPdiv432 (actualHistNormSqPP432 _ hj) (hG j)

theorem actualOldDiagonalHistoryRegularHAnalyticAtRealCube432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    AnalyticAt ℂ (actualRegularHsymbol (actualOldDiagonalHistory432 steps)) p:=by
  let S:=actualOldDiagonalHistory432 steps
  have haB:=actualOldHistoryPrincipalSafe432 steps p hp
  have haB':=actualOldHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hp)
  have hPos:=actualOldHistoryPositiveSplit432 steps hκ p hp
  exact actualRegularHistoryHsymbolAnalyticAt432 S p
    (actualOldHistoryAnalyticRealCube432 steps p hp)
    (actualOldHistoryAnalyticRealCube432 steps (-p) (actualHistoryRealCubeNeg432 p hp))
    (mul_ne_zero haB.1 haB'.1) haB.2.1
    (fun i=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S p hPos i))
    (actualHistPosNonzero432 (actualOldDiagonalHistoryHscalarPositive432 steps hL hκ p hp))

/-- Exact real overlap is away from zero automatically because the
two unit-seam representatives both lie in the strict <2π cube.
Then the *actual* principal split safety and covariance seam proved
above eliminate every previous external assumption. -/
theorem actualOldDiagonalHistoryRealMetricSeam432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(axis:Fin 4)
    (hp:ActualHistoryRealCube432 p)
    (hp':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 p (Pi.single axis 1))):
    actualRegularHsymbol (actualOldDiagonalHistory432 steps)
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualRegularHsymbol (actualOldDiagonalHistory432 steps) p:=by
  let S:=actualOldDiagonalHistory432 steps
  let q:=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hp0:p≠0:=by
    intro h0
    have h:= (hp' axis).2
    simp [h0,actualHistoryMomentumTranslate432,Pi.single_apply,abs_of_pos
      (by positivity : 0<2*Real.pi)] at h
  have hpunc:=actualHistoryRealCubePunctureOfNonzero432 p hp hp0
  have hqpun:=actualHistoryTranslatePuncture432 p (Pi.single axis 1) hpunc
  have hS:=actualOldHistoryRealSeam432 steps hL
  have haB:=actualOldHistoryPrincipalSafe432 steps p hp
  have haBneg:=actualOldHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hp)
  have hqB:=actualOldHistoryPrincipalSafe432 steps q hp'
  have hqBneg:=actualOldHistoryPrincipalSafe432 steps (-q) (actualHistoryRealCubeNeg432 q hp')
  have hPos:=actualOldHistoryPositiveSplit432 steps hκ p hp
  have hqPos:=actualOldHistoryPositiveSplit432 steps hκ q hp'
  exact actualRegularHentrySeamAgreement432 S p axis
    (hS.1 p hpunc) (mul_ne_zero haB.1 haBneg.1) haB.2.1
    (fun i=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S p hPos i)) haB.2.2
    (hS.1 q hqpun) (mul_ne_zero hqB.1 hqBneg.1) hqB.2.1
    (fun i=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S q hqPos i)) hqB.2.2
    (hS.2 p hpunc axis)

theorem actualOldDiagonalHistoryHentryPositive432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (I:HistFace 2):ActualHistPositive432 (actualRegularHentry (actualOldDiagonalHistory432 steps) p I):=by
  let S:=actualOldDiagonalHistory432 steps
  have hPos:=actualOldHistoryPositiveSplit432 steps hκ p hp
  have hH:=actualOldDiagonalHistoryHscalarPositive432 steps hL hκ p hp
  have hProd:ActualHistPositive432 (∏i∈I.val,S.Ghat p i):=by
    classical
    induction I.val using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih=>
      rw [Finset.prod_insert hi]
      exact actualHistPPmul432 (actualHistoryGhatPositive432 S p hPos i) ih
  exact actualHistPPdiv432 ⟨1,by norm_num,by norm_num⟩ (actualHistPPmul432 hH hProd)


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryHentryPositive432
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryRegularHAnalyticAtRealCube432
#print axioms Step17Source.Occupied.HardTwo.actualOldDiagonalHistoryRealMetricSeam432
