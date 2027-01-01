import ActualOldSignedMeromorphicT432
import ActualOrdinaryCorrectedTRealTransfer432

/-! Actual regular T signed covariance on genuine old real history,
punctured meromorphic rebind and actual harmonic zero/principal value.
No arbitrary choice of matrix or singular continuation. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldSignedMomentumZero432 (σ:HistSignedCoord):
    histSignedMomentum σ 0=0:=by funext i; simp [histSignedMomentum]

theorem actualOldSignedMomentumRealCube432 (σ:HistSignedCoord)(p:HistMomentum)
    (hp:ActualHistoryRealCube432 p):ActualHistoryRealCube432 (histSignedMomentum σ p):=by
  intro j
  unfold histSignedMomentum histAxisSign
  by_cases h:σ.2 (σ.1.symm j)
  · simpa [h] using hp (σ.1.symm j)
  · simpa [h] using hp (σ.1.symm j)

theorem actualOldSignedMomentumNonzero432 (σ:HistSignedCoord)(p:HistMomentum)(hp:p≠0):
    histSignedMomentum σ p≠0:=by
  intro h
  apply hp
  funext i
  have hh:=congrFun h (σ.1 i)
  simp only [histSignedMomentum,Equiv.symm_apply_apply,Pi.zero_apply,histAxisSign] at hh
  by_cases hi:σ.2 i <;> simpa [hi] using hh

theorem actualOldMerTRealPunctured432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hκ:0<step.κ)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hn:p≠0)(l:HistAlias step.L):
    actualRegularTAlias S step p l=actualOrdinaryMerT432 S step p l:=by
  have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hn
  have hFine:ActualA0PoleSafe432 S (histScale step.L p):=by
    rw [←histAliasPrincipalMomentum step.L step.hL p]
    exact actualA0SafeFromActualRealHistory432 S hPole hPr hPos _
      (actualHistoryAliasRealCube432 step.L step.hL p hp _)
      (actualA0AliasPuncture432 step p hp hpun _)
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
  exact actualOrdinaryMerTAllAlias432 S step p l hκ.ne' hFine.hs hFine.hh hOut.hh hFine.hg hOut.hg hF

theorem actualOldSignedRegularTReal432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (σ:HistSignedCoord)(h:ActualOldSignedHistorySplit432 S σ)(hodd:step.L%2=1)
    (hκ:0<step.κ)(hJ:0<step.J)(hNorm:PoleNormalizedAtZero S)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    actualRegularTAlias S step (histSignedMomentum σ p) (actualOldSignedAliasEquiv432 step.L σ l)*
      histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ k*actualRegularTAlias S step p l:=by
  by_cases hn:p=0
  · subst p
    dsimp only
    rw [actualOldSignedMomentumZero432]
    let E:=actualOldSignedAliasEquiv432 step.L σ
    let l0:=histPrincipalAlias step.L step.hL
    have hE:E l0=l0:=actualOldSignedAliasPrincipal432 step.L step.hL hodd σ
    by_cases hl:l=l0
    · subst l
      rw [show actualOldSignedAliasEquiv432 step.L σ l0=l0 from hE]
      unfold l0
      rw [histAliasPrincipalMomentum]
      have hk:histScale step.L 0=0:=by funext i; simp [histScale]
      rw [hk]
      simp only [actualRegularTAlias,if_true,actualTPrincipalAtZero S step hNorm,
        Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
    · have hl':E l≠l0:=fun hh=>hl (E.injective (hh.trans hE.symm))
      have h1:actualRegularTAlias S step 0 l=0:=by
        unfold actualRegularTAlias
        rw [if_neg hl]
        exact (actualNonprincipalHarmonicZero_fromLiteralBox S step hJ l hl).2
      have h2:actualRegularTAlias S step 0 (E l)=0:=by
        unfold actualRegularTAlias
        rw [if_neg hl']
        exact (actualNonprincipalHarmonicZero_fromLiteralBox S step hJ (E l) hl').2
      rw [h1,h2,Matrix.zero_mul,Matrix.mul_zero]
  · dsimp only
    rw [actualOldMerTRealPunctured432 S step hκ hPole hPr hPos p hp hn l,
      actualOldMerTRealPunctured432 S step hκ hPole hPr hPos _ (actualOldSignedMomentumRealCube432 σ p hp)
        (actualOldSignedMomentumNonzero432 σ p hn)]
    exact actualOldSignedMerT432 S step σ h hodd p l

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldMerTRealPunctured432
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedRegularTReal432
