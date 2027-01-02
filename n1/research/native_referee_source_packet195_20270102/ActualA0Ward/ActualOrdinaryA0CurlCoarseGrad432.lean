import ActualOrdinaryDualMeromorphicTransfer432
import ActualOrdinaryA0RealHistorySafe432
import ActualOldBareHistoryDefinitionCore432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
 theorem actualOrdinaryA0MerCurlCoarseGrad432 (S:ActualDiagonalPoleSplit) (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L) (hKo:actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p=actualHistRankOneK432 (actualOrdinaryPoleStep S step) p) : (histD1 (histAliasMomentum step.L p l)*actualA0MerSplit432 S step p l)*actualDualQCol432 p=0:=by
  rw [actualDualA0CurvatureSplit432 S step p l hKo,Matrix.smul_mul]
  unfold actualHistCurvatureK432
  simp only [Matrix.mul_assoc,actualDualDqZero432,Matrix.mul_zero,smul_zero]
 theorem actualOrdinaryA0RealCurlCoarseGrad432 (S:ActualDiagonalPoleSplit) (step:ActualOrdinaryHistoryStep)(hκ:0<step.κ) (hPole:ActualHistoryRealPoleSafe432 S) (hPr:ActualHistoryPrincipalSafeRealCube432 S) (hPos:ActualHistoryPositiveSplitRealCube432 S) (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L) : (histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias S step p l)*actualDualQCol432 p=0:=by
  by_cases hz:p=0
  · subst p
    have hq:actualDualQCol432 0=0:=by ext i j; simp [actualDualQCol432,histQ]
    rw [hq,Matrix.mul_zero]
  · let O:=actualOrdinaryPoleStep S step
    have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hz
    have hp0:=actualA0SafeFromActualRealHistory432 S hPole hPr hPos _ (actualHistoryAliasRealCube432 step.L step.hL p hp (histPrincipalAlias step.L step.hL)) (actualA0AliasPuncture432 step p hp hpun (histPrincipalAlias step.L step.hL))
    rw [histAliasPrincipalMomentum] at hp0
    have hOut:ActualA0PoleSafe432 O p:=actualA0SafeFromActualRealHistory432 _ (actualOrdinaryHistoryRealPoleSafe432 S step hPole) (actualOrdinaryHistoryPrincipalSafe432 S step hPr) (actualOrdinaryHistoryPositiveSplit432 S step hκ hPole hPos) p hp hpun
    have hb:histLocalBoxPower step (histScale step.L p)≠0:=pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp)
    have hv:=actualA0VregularNonzeroOfRealHistory432 S step hPole hPos p hp hpun
    have hA:actualRegularA0Alias S step p l=actualA0MerSplit432 S step p l:=by
      rw [actualA0RegularMeromorphic432 S step p l hp0.hs hκ.ne' hb hv hOut.hg]
      symm
      exact actualA0MerSplitExpanded432 S step p l hp0.hs hOut.hg hOut.hh (actualA0LambdaCoarse432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc) (actualA0MerRhoEq432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc)
    rw [hA]
    exact actualOrdinaryA0MerCurlCoarseGrad432 S step p l (actualHistCurvatureKRankOne432 O p hOut.hs hOut.hb hOut.ha hOut.hg (actualA0PoleSafeRho432 O p hOut) hOut.hc)
 theorem actualOldOrdinaryA0CurlCoarseGrad432 (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep) (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L) : (histD1 (histAliasMomentum step.L p l)*actualRegularA0Alias (actualOldDiagonalHistory432 steps) step p l)*actualDualQCol432 p=0:=by
  exact actualOrdinaryA0RealCurlCoarseGrad432 (actualOrdinaryBareDiagonalHistory432 steps) step hκ' (actualA0FoldRealPoleSafe432 steps _ actualOrdinaryBareRealPoleSafe432) (actualHistoryFoldPrincipalSafe432 steps _ actualA0BareBasePrincipalSafe432) (actualHistoryFoldPositiveSplit432 steps _ actualOrdinaryBareRealPoleSafe432 actualA0BareBasePositiveSplit432 hκ) p hp l
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryA0CurlCoarseGrad432
