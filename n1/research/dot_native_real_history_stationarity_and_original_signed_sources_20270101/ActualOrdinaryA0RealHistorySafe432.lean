import ActualOrdinaryA0HarmonicPhysical432
import ActualDiagonalHistoryRealMetric432
import ActualOrdinaryBareHistoryPole432

/-! Actual real punctured physical alias receipt for both original
ordinary-only bare history and distinct hard-two inherited history.
No arbitrary A0, K, determinant or pole denominators on real cube.
Complex strip stationarity is not needed by real finite P2. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualA0SafeFromActualRealHistory432 (S:ActualDiagonalPoleSplit)
    (hpole:ActualHistoryRealPoleSafe432 S)
    (hpr:ActualHistoryPrincipalSafeRealCube432 S)
    (hpos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)
    (hpun:ActualHistoryRealPuncture432 p):ActualA0PoleSafe432 S p:=by
  have hs:=hpole p hpun
  have hP:=hpr p hp
  have hN:=hpr (-p) (actualHistoryRealCubeNeg432 p hp)
  have hB:=mul_ne_zero hP.1 hN.1
  have hPos:=hpos p hp
  have hG:∀i,ActualHistPositive432 (S.Ghat p i):=
    fun i=>actualHistoryGhatPositive432 S p hPos i
  have hGn:∀i,S.Ghat p i≠0:=fun i=>actualHistPosNonzero432 (hG i)
  refine ⟨hs,hB,hP.2.1,hGn,?_,hP.2.2⟩
  apply actualHistPosNonzero432
  rw [actualRegularHscalarFromPole432 S p hs hB hP.2.1 hGn hP.2.2]
  apply actualHistPPdiv432 _ (actualHistNonnegOfNonzero432 hPos.s hs)
  obtain ⟨j,hj⟩:=hpun.2
  refine actualHistPositiveSumWithHit432 Finset.univ _ ?_ j (Finset.mem_univ _) ?_
  · intro i _
    rw [actualHistQStarReal432 p hpun.1 i]
    exact actualHistNNdiv432 (actualHistNormSqNN432 _) (hG i)
  · rw [actualHistQStarReal432 p hpun.1 j]
    exact actualHistPPdiv432 (actualHistNormSqPP432 _ hj) (hG j)

theorem actualA0MeanGmerPositive432 (S:ActualDiagonalPoleSplit)(p:HistMomentum)
    (hPos:ActualHistoryRealPositiveSplit432 S p)(hs:S.s p≠0):
    ActualHistPositive432 (histMeanGmer S p):=by
  unfold histMeanGmer
  apply actualHistPPdiv432 _ ⟨4,by norm_num,by norm_num⟩
  refine actualHistPositiveSumWithHit432 Finset.univ _ ?_ (0:Fin 4) (Finset.mem_univ _) ?_
  · intro i _
    exact actualHistPosToNonneg432 (actualHistoryGmerPositive432 S p hPos hs i)
  · exact actualHistoryGmerPositive432 S p hPos hs 0

theorem actualA0AliasPuncture432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hpun:ActualHistoryRealPuncture432 p)
    (l:HistAlias step.L):ActualHistoryRealPuncture432 (histAliasMomentum step.L p l):=by
  by_cases hl:l=histPrincipalAlias step.L step.hL
  · subst l
    rw [histAliasPrincipalMomentum]
    exact actualHistoryScalePuncture432 step.L step.hL p hpun
  · exact actualHistoryNonprincipalRealPuncture432 step.L step.hL p hp l hl

theorem actualA0VregularNonzeroOfRealHistory432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hpole:ActualHistoryRealPoleSafe432 S)
    (hpos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hpun:ActualHistoryRealPuncture432 p):
    histVregular S step p≠0:=by
  let l0:=histPrincipalAlias step.L step.hL
  let f:=fun l:HistAlias step.L=>let k:=histAliasMomentum step.L p l
    histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k
  have hconj (l:HistAlias step.L):
      histLocalBoxPower step (-(histAliasMomentum step.L p l))=
       star (histLocalBoxPower step (histAliasMomentum step.L p l)):=by
    unfold histLocalBoxPower
    rw [actualHistBoxConj432 step.L _ (actualA0AliasPuncture432 step p hp hpun l).1]
    simp
  have hMean (l:HistAlias step.L):ActualHistPositive432 (histMeanGmer S
      (histAliasMomentum step.L p l)):=
    actualA0MeanGmerPositive432 S _
      (hpos _ (actualHistoryAliasRealCube432 step.L step.hL p hp l))
      (hpole _ (actualA0AliasPuncture432 step p hp hpun l))
  have hD:ActualHistPositive432 (actualA0MerWeightDen432 S step p):=by
    change ActualHistPositive432 (∑l:HistAlias step.L,f l)
    refine actualHistPositiveSumWithHit432 Finset.univ f ?_ l0 (Finset.mem_univ _) ?_
    · intro l _
      dsimp only [f]
      rw [hconj]
      exact actualHistNNmul432 (actualHistNormSqNN432 _) (actualHistPosToNonneg432 (hMean l))
    · dsimp only [f]
      rw [hconj]
      apply actualHistPPmul432 _ (hMean l0)
      apply actualHistNormSqPP432
      rw [histAliasPrincipalMomentum]
      exact pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp)
  have hs:=hpole _ (actualHistoryScalePuncture432 step.L step.hL p hpun)
  intro hv
  have hn:=actualHistPosNonzero432 hD
  rw [actualA0MerWeightDenEq432 S step p hs,hv,mul_zero,zero_div] at hn
  exact hn rfl

theorem actualA0BareBasePositiveSplit432:
    ActualHistoryPositiveSplitRealCube432 actualOrdinaryBarePoleSplit432:=by
  intro p hp
  constructor
  · exact actualHistDeltaNN432 p (fun i=>(hp i).1)
  · intro i
    exact ⟨1,by norm_num,rfl⟩
  · intro i
    exact ⟨0,le_rfl,rfl⟩

theorem actualA0BareBasePrincipalSafe432:
    ActualHistoryPrincipalSafeRealCube432 actualOrdinaryBarePoleSplit432:=by
  intro p hp
  refine ⟨by norm_num [actualOrdinaryBarePoleSplit432],
    fun i=>by norm_num [actualOrdinaryBarePoleSplit432],?_⟩
  simp [ActualRegularHistoryPrincipalChainAt432,actualOrdinaryBarePoleSplit432,histDelta]

theorem actualA0FoldRealPoleSafe432
    (steps:List ActualOrdinaryHistoryStep)(S:ActualDiagonalPoleSplit)
    (hS:ActualHistoryRealPoleSafe432 S):
    ActualHistoryRealPoleSafe432 (steps.foldl actualOrdinaryPoleStep S):=by
  induction steps generalizing S with
  | nil=>exact hS
  | cons step tail ih=>exact ih _ (actualOrdinaryHistoryRealPoleSafe432 S step hS)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0SafeFromActualRealHistory432
#print axioms Step17Source.Occupied.HardTwo.actualA0VregularNonzeroOfRealHistory432
