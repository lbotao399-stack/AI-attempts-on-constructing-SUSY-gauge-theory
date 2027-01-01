import ActualOldSignedAliasFilterReverse432
import ActualOrdinaryDualMeromorphicPrincipal432

/-! Signed covariance of the literal actual meromorphic T, using
the true scalar alias factors and actual physical cochain phase,
not a signed average of already chosen T. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldIntertwineMul432 {I J K:Type}[Fintype I][Fintype J][Fintype K]
    (A A':Matrix I J ℂ)(B B':Matrix J K ℂ)
    (CI:Matrix I I ℂ)(CJ:Matrix J J ℂ)(CK:Matrix K K ℂ)
    (hA:A'*CJ=CI*A)(hB:B'*CK=CJ*B):
    (A'*B')*CK=CI*(A*B):=by
  rw [Matrix.mul_assoc,hB,←Matrix.mul_assoc,hA,Matrix.mul_assoc]

theorem actualOldSignedGmerMatrix432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum):
    actualHistGmerDiag432 S (histSignedMomentum σ p)*actualOldC1Signed432 σ p=
      actualOldC1Signed432 σ p*actualHistGmerDiag432 S p:=by
  ext i j
  unfold actualHistGmerDiag432
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,actualOldC1SignedEntry432]
  by_cases he:i=σ.1 j
  · subst i
    simp only [if_pos rfl]; rw [actualOldSignedHistoryGmer432 S σ h]
    ring
  · simp [he]

theorem actualOldSignedMerPi432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum):
    actualOrdinaryMerPi432 S (histSignedMomentum σ p)*histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ p*actualOrdinaryMerPi432 S p:=by
  unfold actualOrdinaryMerPi432
  apply actualOldIntertwineMul432 _ _ _ _ _ (actualOldC1Signed432 σ p)
  · apply actualOldIntertwineMul432 _ _ _ _ _ (actualOldC1Signed432 σ p)
    · apply actualOldIntertwineMul432 _ _ _ _ _ (histCohomologicalAction 2 σ p)
      · exact actualOldSignedRegularHMatrix432 S σ h p
      · exact actualOldSignedD1Covariance432 σ p
    · exact actualOldSignedGmerMatrix432 S σ h p
  · exact actualOldSignedD1StarCovariance432 σ p

theorem actualOldSignedMerRho432 (S:ActualDiagonalPoleSplit)(σ:HistSignedCoord)
    (h:ActualOldSignedHistorySplit432 S σ)(p:HistMomentum):
    actualOrdinaryMerRhoT432 S (histSignedMomentum σ p)=actualOrdinaryMerRhoT432 S p:=by
  simp [actualOrdinaryMerRhoT432,h.s,actualOldSignedRegularHscalar432 S σ h]

theorem actualOldSignedMerT432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (σ:HistSignedCoord)(h:ActualOldSignedHistorySplit432 S σ)(hodd:step.L%2=1)
    (p:HistMomentum)(l:HistAlias step.L):
    let k:=histAliasMomentum step.L p l
    actualOrdinaryMerT432 S step (histSignedMomentum σ p) (actualOldSignedAliasEquiv432 step.L σ l)*
      histCohomologicalAction 2 σ p=
      histCohomologicalAction 2 σ k*actualOrdinaryMerT432 S step p l:=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  let q:=histSignedMomentum σ p
  let k':=histSignedMomentum σ k
  let Ck:=histCohomologicalAction 2 σ k
  let Cp:=histCohomologicalAction 2 σ p
  let Ak:=actualOldC1Signed432 σ k
  let Ap:=actualOldC1Signed432 σ p
  have hO:ActualOldSignedHistorySplit432 O σ:=actualOldSignedHistoryStep432 S step σ h hodd
  have hFirst:(actualRegularHsymbol S k'*histD1 k'*actualHistGmerDiag432 S k'*
    histF1Diag step (-k')*histD1star q)*Cp=
    Ck*(actualRegularHsymbol S k*histD1 k*actualHistGmerDiag432 S k*histF1Diag step (-k)*histD1star p):=by
    apply actualOldIntertwineMul432 _ _ _ _ _ Ap
    · apply actualOldIntertwineMul432 _ _ _ _ _ Ak
      · apply actualOldIntertwineMul432 _ _ _ _ _ Ak
        · apply actualOldIntertwineMul432 _ _ _ _ _ Ck
          · exact actualOldSignedRegularHMatrix432 S σ h k
          · exact actualOldSignedD1Covariance432 σ k
        · exact actualOldSignedGmerMatrix432 S σ h k
      · exact actualOldSignedF1Reverse432 step hodd σ p l
    · exact actualOldSignedD1StarCovariance432 σ p
  have hPi: (1-actualOrdinaryMerPi432 O q)*Cp=Cp*(1-actualOrdinaryMerPi432 O p):=by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,actualOldSignedMerPi432 O σ hO p]
  have hSecond:(histF2Diag step (-k')*(actualOrdinaryMerRhoT432 O q • (1-actualOrdinaryMerPi432 O q)))*Cp=
      Ck*(histF2Diag step (-k)*(actualOrdinaryMerRhoT432 O p • (1-actualOrdinaryMerPi432 O p))):=by
    apply actualOldIntertwineMul432 _ _ _ _ _ Cp
    · exact actualOldSignedF2Reverse432 step hodd σ p l
    · rw [Matrix.smul_mul,Matrix.mul_smul,actualOldSignedMerRho432 O σ hO p,hPi]
  unfold actualOrdinaryMerT432
  rw [actualOldSignedAliasMomentum432 step.L hodd σ p l]
  dsimp only
  change ((1/(step.L:ℂ)^4) • (actualRegularHsymbol S k'*histD1 k'*actualHistGmerDiag432 S k'*
      histF1Diag step (-k')*histD1star q)+
      (histLocalBoxPower step k'*histLocalBoxPower step (-k')/((step.L:ℂ)^8*actualOrdinaryMerRhoT432 S k')) •
        (histF2Diag step (-k')*(actualOrdinaryMerRhoT432 O q • (1-actualOrdinaryMerPi432 O q))))*Cp=
      Ck*((1/(step.L:ℂ)^4) • (actualRegularHsymbol S k*histD1 k*actualHistGmerDiag432 S k*
      histF1Diag step (-k)*histD1star p)+
      (histLocalBoxPower step k*histLocalBoxPower step (-k)/((step.L:ℂ)^8*actualOrdinaryMerRhoT432 S k)) •
        (histF2Diag step (-k)*(actualOrdinaryMerRhoT432 O p • (1-actualOrdinaryMerPi432 O p))))
  have hB:histLocalBoxPower step k'=histLocalBoxPower step k:=by
    unfold histLocalBoxPower k'
    rw [actualOldHistBoxSigned432 step.L hodd]
  have hBn:histLocalBoxPower step (-k')=histLocalBoxPower step (-k):=by
    unfold k' histLocalBoxPower
    rw [←actualHistSignedMomentumNeg432,actualOldHistBoxSigned432 step.L hodd]
  rw [hB,hBn,actualOldSignedMerRho432 S σ h k,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hFirst,hSecond,
    Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul]
  simp only [Matrix.mul_smul,Matrix.smul_mul]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSignedMerT432
