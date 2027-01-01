import ActualOrdinaryDualMeromorphicTransfer432
import ActualOrdinaryA0RealPhysicalStationarity432

/-! Corrected actual (8.21) at every real admitted momentum: exact
punctured alias factors from actual history and harmonic from literal
regular values. Both bare Wilson and hard-two histories separately.
No supplied arbitrary T/A0/curvature matrix, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def ActualOrdinaryCorrectedTTransferAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Prop:=
  ∀l:HistAlias step.L,
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    histD1star k*actualRegularTAlias S step p l=
      (1/(step.L:ℂ)^4) • (histF1Diag step (-k)*histD1star p) ∧
    actualRegularTAlias S step p l*(actualRegularHsymbol O p*histD1 p)=
      actualRegularHsymbol S k*histD1 k*actualRegularA0Alias S step p l

/-- Actual safe pole receipt provides both corrected matrix columns,
not independent fit data. -/
theorem actualOrdinaryCorrectedTTransferFromPole432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hκ:step.κ≠0)
    (hFine:∀l:HistAlias step.L,ActualA0PoleSafe432 S (histAliasMomentum step.L p l))
    (hOut:ActualA0PoleSafe432 (actualOrdinaryPoleStep S step) p)
    (hb:histLocalBoxPower step (histScale step.L p)≠0)
    (hv:histVregular S step p≠0)
    (hF:∀I,histF2Entry step (histScale step.L p) I≠0):
    ActualOrdinaryCorrectedTTransferAt432 S step p:=by
  let O:=actualOrdinaryPoleStep S step
  have hp:=hFine (histPrincipalAlias step.L step.hL)
  rw [histAliasPrincipalMomentum] at hp
  intro l
  have hT:=actualOrdinaryMerTAllAlias432 S step p l hκ hp.hs hp.hh hOut.hh hp.hg hOut.hg hF
  have hA:actualRegularA0Alias S step p l=actualA0MerSplit432 S step p l:=by
    rw [actualA0RegularMeromorphic432 S step p l hp.hs hκ hb hv hOut.hg]
    symm
    exact actualA0MerSplitExpanded432 S step p l hp.hs hOut.hg hOut.hh
      (actualA0LambdaCoarse432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc)
      (actualA0MerRhoEq432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc)
  exact actualOrdinaryRegularTTransfer432 S step p l hT hA
    (actualHistCurvatureKRankOne432 S _ (hFine l).hs (hFine l).hb
      (hFine l).ha (hFine l).hg (actualA0PoleSafeRho432 S _ (hFine l)) (hFine l).hc)
    (fun i=>div_ne_zero ((hFine l).hg i) (hFine l).hs)
    (actualHistCurvatureKRankOne432 O p hOut.hs hOut.hb hOut.ha hOut.hg
      (actualA0PoleSafeRho432 O p hOut) hOut.hc)
    (fun i=>div_ne_zero (hOut.hg i) hOut.hs) (actualA0PoleSafeRho432 O p hOut)

/-- At harmonic no meromorphic value is used: native A0/T principal
values, actual nonprincipal J-fold zero and d1(0)=0. -/
theorem actualOrdinaryCorrectedTHarmonic432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hJ:0<step.J)(hn:PoleNormalizedAtZero S):
    ActualOrdinaryCorrectedTTransferAt432 S step 0:=by
  intro l
  dsimp only
  have hd:histD1star 0=0:=by simp [histD1star,histD1_zero]
  by_cases hl:l=histPrincipalAlias step.L step.hL
  · subst l
    have hk:histScale step.L 0=0:=by funext i; simp [histScale]
    rw [histAliasPrincipalMomentum,hk,histD1_zero,hd]
    simp
  · have h:=actualNonprincipalHarmonicZero_fromLiteralBox S step hJ l hl
    simp [actualRegularTAlias,actualRegularA0Alias,hl,h.1,h.2,histD1_zero,hd]

/-- Literal real physical history receiver, using same safe pole and
same finite box factors as the actual A0 stationarity theorem. -/
theorem actualOrdinaryCorrectedTRealHistory432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hJ:0<step.J)(hκ:0<step.κ)
    (hNorm:PoleNormalizedAtZero S)(hPole:ActualHistoryRealPoleSafe432 S)
    (hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualOrdinaryCorrectedTTransferAt432 S step p:=by
  by_cases hz:p=0
  · subst p
    exact actualOrdinaryCorrectedTHarmonic432 S step hJ hNorm
  · have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hz
    have hFine (l:HistAlias step.L):
        ActualA0PoleSafe432 S (histAliasMomentum step.L p l):=
      actualA0SafeFromActualRealHistory432 S hPole hPr hPos _
        (actualHistoryAliasRealCube432 step.L step.hL p hp l)
        (actualA0AliasPuncture432 step p hp hpun l)
    have hOut:ActualA0PoleSafe432 (actualOrdinaryPoleStep S step) p:=
      actualA0SafeFromActualRealHistory432 _
        (actualOrdinaryHistoryRealPoleSafe432 S step hPole)
        (actualOrdinaryHistoryPrincipalSafe432 S step hPr)
        (actualOrdinaryHistoryPositiveSplit432 S step hκ hPole hPos) p hp hpun
    have hb:histLocalBoxPower step (histScale step.L p)≠0:=
      pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp)
    have hF (I:HistFace 2):histF2Entry step (histScale step.L p) I≠0:=by
      unfold histF2Entry
      apply mul_ne_zero hb
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact actualHistLinePrincipalNonzero432 step.L step.hL p hp i
    exact actualOrdinaryCorrectedTTransferFromPole432 S step p hκ.ne' hFine hOut hb
      (actualA0VregularNonzeroOfRealHistory432 S step hPole hPos p hp hpun) hF

/-- Actual old Wilson-start bare ordinary history, no initial hard2. -/
theorem actualOrdinaryBareCorrectedTRealTransfer432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualOrdinaryCorrectedTTransferAt432 (actualOrdinaryBareDiagonalHistory432 steps) step p:=
  actualOrdinaryCorrectedTRealHistory432 _ step hJ hκ'
    (actualOrdinaryBareHistoryNormalized432 steps)
    (actualA0FoldRealPoleSafe432 steps _ actualOrdinaryBareRealPoleSafe432)
    (actualHistoryFoldPrincipalSafe432 steps _ actualA0BareBasePrincipalSafe432)
    (actualHistoryFoldPositiveSplit432 steps _ actualOrdinaryBareRealPoleSafe432
      actualA0BareBasePositiveSplit432 hκ) p hp

theorem actualOrdinaryHardTwoCorrectedTRealTransfer432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)(hJ:0<step.J)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    ActualOrdinaryCorrectedTTransferAt432 (actualDiagonalHistory steps) step p:=
  actualOrdinaryCorrectedTRealHistory432 _ step hJ hκ'
    (actualDiagonalHistoryNormalized steps)
    (actualA0FoldRealPoleSafe432 steps _ actualHardHistoryRealPoleSafe432)
    (actualDiagonalHistoryPrincipalSafe432 steps)
    (actualDiagonalHistoryPositiveSplit432 steps hκ) p hp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryBareCorrectedTRealTransfer432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryHardTwoCorrectedTRealTransfer432
