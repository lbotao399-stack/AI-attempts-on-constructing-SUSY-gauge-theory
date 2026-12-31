import ActualDiagonalHistoryRealPositiveSplit432

/-! Fixed admitted real cube positivity, exact pointwise H analyticity,
and actual seam equality on real overlaps. No arbitrary h/Ghat
nonzero assumptions remain. The compact complex strip and contour
shift are separate analytic continuation steps. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualHistoryRealCubePunctureOfNonzero432
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(h:p≠0):
    ActualHistoryRealPuncture432 p:=by
  refine ⟨fun i=>(hp i).1,?_⟩
  by_contra! hn
  apply h
  funext i
  exact (actualHistoryQZeroCoordinate432 p hp i).mp (hn i)

theorem actualHistPositiveSumWithHit432 {I:Type}[DecidableEq I]
    (s:Finset I)(a:I→ℂ)(h:∀i∈s,ActualHistNonnegative432 (a i))
    (j:I)(hj:j∈s)(hpos:ActualHistPositive432 (a j)):
    ActualHistPositive432 (∑i∈s,a i):=by
  rw [←Finset.sum_erase_add _ _ hj]
  rw [add_comm]
  exact actualHistPPaddNN432 hpos
    (actualHistNNSum432 (s.erase j) a (fun i hi=>h i (Finset.mem_of_mem_erase hi)))

theorem actualDiagonalHistoryHscalarPositive432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualHistPositive432 (actualRegularHscalar (actualDiagonalHistory steps) p):=by
  let S:=actualDiagonalHistory steps
  have hPos:=actualDiagonalHistoryPositiveSplit432 steps hκ p hp
  have haB:=actualDiagonalHistoryPrincipalSafe432 steps p hp
  have haB':=actualDiagonalHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hp)
  have hG:∀i,ActualHistPositive432 (S.Ghat p i):=fun i=>actualHistoryGhatPositive432 S p hPos i
  have hb:S.b p*S.b (-p)≠0:=mul_ne_zero haB.1 haB'.1
  by_cases hz:p=0
  · subst p
    have hzero:actualRegularHscalar S 0=1:=by
      have hn:=actualDiagonalHistoryNormalized steps
      simp [actualRegularHscalar,S,hn.hb,histQ,histQstar]
    rw [hzero]
    exact ⟨1,by norm_num,by norm_num⟩
  · have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hz
    have hs:S.s p≠0:=(actualDiagonalHistoryRealSeam432 steps hL).1 p hpun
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

theorem actualDiagonalHistoryRegularHAnalyticAtRealCube432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    AnalyticAt ℂ (actualRegularHsymbol (actualDiagonalHistory steps)) p:=by
  let S:=actualDiagonalHistory steps
  have haB:=actualDiagonalHistoryPrincipalSafe432 steps p hp
  have haB':=actualDiagonalHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hp)
  have hPos:=actualDiagonalHistoryPositiveSplit432 steps hκ p hp
  exact actualRegularHistoryHsymbolAnalyticAt432 S p
    (actualDiagonalHistoryAnalyticRealCube432 steps p hp)
    (actualDiagonalHistoryAnalyticRealCube432 steps (-p) (actualHistoryRealCubeNeg432 p hp))
    (mul_ne_zero haB.1 haB'.1) haB.2.1
    (fun i=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S p hPos i))
    (actualHistPosNonzero432 (actualDiagonalHistoryHscalarPositive432 steps hL hκ p hp))

/-- Exact real overlap is away from zero automatically because the
two unit-seam representatives both lie in the strict <2π cube.
Then the *actual* principal split safety and covariance seam proved
above eliminate every previous external assumption. -/
theorem actualDiagonalHistoryRealMetricSeam432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(axis:Fin 4)
    (hp:ActualHistoryRealCube432 p)
    (hp':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 p (Pi.single axis 1))):
    actualRegularHsymbol (actualDiagonalHistory steps)
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualRegularHsymbol (actualDiagonalHistory steps) p:=by
  let S:=actualDiagonalHistory steps
  let q:=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hp0:p≠0:=by
    intro h0
    have h:= (hp' axis).2
    simp [h0,actualHistoryMomentumTranslate432,Pi.single_apply,abs_of_pos
      (by positivity : 0<2*Real.pi)] at h
  have hpunc:=actualHistoryRealCubePunctureOfNonzero432 p hp hp0
  have hqpun:=actualHistoryTranslatePuncture432 p (Pi.single axis 1) hpunc
  have hS:=actualDiagonalHistoryRealSeam432 steps hL
  have haB:=actualDiagonalHistoryPrincipalSafe432 steps p hp
  have haBneg:=actualDiagonalHistoryPrincipalSafe432 steps (-p) (actualHistoryRealCubeNeg432 p hp)
  have hqB:=actualDiagonalHistoryPrincipalSafe432 steps q hp'
  have hqBneg:=actualDiagonalHistoryPrincipalSafe432 steps (-q) (actualHistoryRealCubeNeg432 q hp')
  have hPos:=actualDiagonalHistoryPositiveSplit432 steps hκ p hp
  have hqPos:=actualDiagonalHistoryPositiveSplit432 steps hκ q hp'
  exact actualRegularHentrySeamAgreement432 S p axis
    (hS.1 p hpunc) (mul_ne_zero haB.1 haBneg.1) haB.2.1
    (fun i=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S p hPos i)) haB.2.2
    (hS.1 q hqpun) (mul_ne_zero hqB.1 hqBneg.1) hqB.2.1
    (fun i=>actualHistPosNonzero432 (actualHistoryGhatPositive432 S q hqPos i)) hqB.2.2
    (hS.2 p hpunc axis)

theorem actualDiagonalHistoryHentryPositive432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀step∈steps,1<step.L)
    (hκ:∀step∈steps,0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (I:HistFace 2):ActualHistPositive432 (actualRegularHentry (actualDiagonalHistory steps) p I):=by
  let S:=actualDiagonalHistory steps
  have hPos:=actualDiagonalHistoryPositiveSplit432 steps hκ p hp
  have hH:=actualDiagonalHistoryHscalarPositive432 steps hL hκ p hp
  have hProd:ActualHistPositive432 (∏i∈I.val,S.Ghat p i):=by
    classical
    induction I.val using Finset.induction_on with
    | empty=>exact ⟨1,by norm_num,by simp⟩
    | @insert i s hi ih=>
      rw [Finset.prod_insert hi]
      exact actualHistPPmul432 (actualHistoryGhatPositive432 S p hPos i) ih
  exact actualHistPPdiv432 ⟨1,by norm_num,by norm_num⟩ (actualHistPPmul432 hH hProd)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryRegularHAnalyticAtRealCube432
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryRealMetricSeam432
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryHentryPositive432
