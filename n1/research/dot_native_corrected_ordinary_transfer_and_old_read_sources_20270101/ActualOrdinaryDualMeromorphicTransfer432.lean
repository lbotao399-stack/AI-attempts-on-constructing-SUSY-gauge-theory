import ActualOrdinaryDualMeromorphicGaugeProjection432
import ActualOrdinaryA0MeromorphicSplit432

/-! Literal corrected (8.21) on actual safe meromorphic aliases.
The row identities are derived from actual rank-one history and
actual regular A0 rebind, not assumed abstract M/N cancellation.
Source-only before native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualDualAliasGradientFilter432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):
    actualDualQStarRow432 (histAliasMomentum step.L p l)*histF1Diag step (-(histAliasMomentum step.L p l))=
      histLocalBoxPower step (-(histAliasMomentum step.L p l)) • actualDualQStarRow432 p:=by
  ext u i
  simp only [actualDualQStarRow432,histF1Diag,Matrix.mul_diagonal,
    Matrix.smul_apply,smul_eq_mul,histFilter,histLocalBoxPower,histQstar]
  rw [←actualOrdinaryDualAliasQLineNeg432 step p l i]
  ring

theorem actualDualAliasRankKGFilter432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hK:actualHistCurvatureK432 S (histAliasMomentum step.L p l)=
      actualHistRankOneK432 S (histAliasMomentum step.L p l))
    (hG:∀i,S.Gmer (histAliasMomentum step.L p l) i≠0):
    let k:=histAliasMomentum step.L p l
    actualHistCurvatureK432 S k*actualHistGmerDiag432 S k*
      histF1Diag step (-k)*histD1star p = histF1Diag step (-k)*histD1star p:=by
  dsimp only
  rw [hK,actualDualRankKG432 S (histAliasMomentum step.L p l) hG]
  simp only [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  rw [show (actualDualGqCol432 S (histAliasMomentum step.L p l)*
      actualDualQStarRow432 (histAliasMomentum step.L p l))*
      histF1Diag step (-(histAliasMomentum step.L p l))*histD1star p =
      actualDualGqCol432 S (histAliasMomentum step.L p l)*
      ((actualDualQStarRow432 (histAliasMomentum step.L p l)*
      histF1Diag step (-(histAliasMomentum step.L p l)))*histD1star p) by simp only [Matrix.mul_assoc],
    actualDualAliasGradientFilter432,Matrix.smul_mul,actualDualqstarDstarZero432,
    smul_zero,Matrix.mul_zero,smul_zero,sub_zero]

/-- Actual first dual transfer, before physical alias L^4 counting. -/
theorem actualOrdinaryMerTTransferLeft432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hKf:actualHistCurvatureK432 S (histAliasMomentum step.L p l)=
      actualHistRankOneK432 S (histAliasMomentum step.L p l))
    (hGf:∀i,S.Gmer (histAliasMomentum step.L p l) i≠0)
    (hKo:actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p=
      actualHistRankOneK432 (actualOrdinaryPoleStep S step) p)
    (hGo:∀i,(actualOrdinaryPoleStep S step).Gmer p i≠0):
    let k:=histAliasMomentum step.L p l
    histD1star k*actualOrdinaryMerT432 S step p l=
      (1/(step.L:ℂ)^4) • (histF1Diag step (-k)*histD1star p):=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  have ha:histD1star k*(actualRegularHsymbol S k*histD1 k*actualHistGmerDiag432 S k*
      histF1Diag step (-k)*histD1star p)=histF1Diag step (-k)*histD1star p:=by
    calc
      _=actualHistCurvatureK432 S k*actualHistGmerDiag432 S k*
          histF1Diag step (-k)*histD1star p:=by simp only [actualHistCurvatureK432,Matrix.mul_assoc]
      _=_:=actualDualAliasRankKGFilter432 S step p l hKf hGf
  have hb:histD1star k*(histF2Diag step (-k)*
      (actualOrdinaryMerRhoT432 O p • (1-actualOrdinaryMerPi432 O p)))=0:=by
    rw [Matrix.mul_smul,Matrix.mul_smul]
    have he:histD1star k*(histF2Diag step (-k)*(1-actualOrdinaryMerPi432 O p))=
        histF1Diag step (-k)*(histD1star p*(1-actualOrdinaryMerPi432 O p)):=by
      rw [←Matrix.mul_assoc,actualOrdinaryAliasExteriorDual432 step p l,Matrix.mul_assoc]
    rw [he,actualDualMerPiComplementLeft432 O p hKo hGo,Matrix.mul_zero,smul_zero]
  change histD1star k*actualOrdinaryMerT432 S step p l=_
  change histD1star k * ((1/(step.L:ℂ)^4) •
    (actualRegularHsymbol S k*histD1 k*actualHistGmerDiag432 S k*
      histF1Diag step (-k)*histD1star p) +
    (histLocalBoxPower step k*histLocalBoxPower step (-k)/
      ((step.L:ℂ)^8*actualOrdinaryMerRhoT432 S k)) •
    (histF2Diag step (-k)*(actualOrdinaryMerRhoT432 O p •
      (1-actualOrdinaryMerPi432 O p)))) = _
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,ha,hb,smul_zero,add_zero]

/-- Literal A0's second term is a fine gradient, exactly killed by
actual D_l. No independent linear map or arbitrary stationary fit. -/
theorem actualDualA0CurvatureSplit432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hKo:actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p=
      actualHistRankOneK432 (actualOrdinaryPoleStep S step) p):
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    histD1 k*actualA0MerSplit432 S step p l=
      (1/(step.L:ℂ)^4) • (histD1 k*actualHistGmerDiag432 S k*
        histF1Diag step (-k)*actualHistCurvatureK432 O p):=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  let L:Matrix Unit (Fin 4) ℂ:=fun _ j=>actualA0MerWeight432 S step p l*actualA0MerLambda432 O p j
  have hSplit:actualA0MerSplit432 S step p l=
      (1/(step.L:ℂ)^4) • (actualHistGmerDiag432 S k*histF1Diag step (-k)*
        actualHistCurvatureK432 O p)+actualDualQCol432 k*L:=by
    rw [hKo]
    ext i j
    simp only [actualA0MerSplit432,actualHistGmerDiag432,histF1Diag,Matrix.diagonal_mul_diagonal,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,
      actualDualQCol432,L,histFilterStar]
    simp [Matrix.mul_apply,actualDualQCol432,L,k,O]
    <;> ring
  have hz:histD1 k*(actualDualQCol432 k*L)=0:=by
    rw [←Matrix.mul_assoc,actualDualDqZero432,Matrix.zero_mul]
  change histD1 k*actualA0MerSplit432 S step p l= _
  rw [hSplit,Matrix.mul_add,Matrix.mul_smul,hz,add_zero]
  simp only [Matrix.mul_assoc]
  rfl

/-- Actual second dual transfer on the same meromorphic alias. -/
theorem actualOrdinaryMerTTransferRight432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hKo:actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p=
      actualHistRankOneK432 (actualOrdinaryPoleStep S step) p)
    (hGo:∀i,(actualOrdinaryPoleStep S step).Gmer p i≠0)
    (hRo:actualHistoryMerRho432 (actualOrdinaryPoleStep S step) p≠0):
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    actualOrdinaryMerT432 S step p l*(actualRegularHsymbol O p*histD1 p)=
      actualRegularHsymbol S k*histD1 k*actualA0MerSplit432 S step p l:=by
  let k:=histAliasMomentum step.L p l
  let O:=actualOrdinaryPoleStep S step
  have hb:(histF2Diag step (-k)*
      (actualOrdinaryMerRhoT432 O p • (1-actualOrdinaryMerPi432 O p)))*
      (actualRegularHsymbol O p*histD1 p)=0:=by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
      actualDualMerPiComplementRight432 O p hKo hGo hRo,Matrix.mul_zero,smul_zero]
  change ((1/(step.L:ℂ)^4) •
    (actualRegularHsymbol S k*histD1 k*actualHistGmerDiag432 S k*
      histF1Diag step (-k)*histD1star p) +
    (histLocalBoxPower step k*histLocalBoxPower step (-k)/
      ((step.L:ℂ)^8*actualOrdinaryMerRhoT432 S k)) •
    (histF2Diag step (-k)*(actualOrdinaryMerRhoT432 O p •
      (1-actualOrdinaryMerPi432 O p)))) *
      (actualRegularHsymbol O p*histD1 p)=_
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,hb,smul_zero,add_zero]
  change _ = actualRegularHsymbol S k*histD1 k*actualA0MerSplit432 S step p l
  have hc : histD1 k*actualA0MerSplit432 S step p l =
      (1/(step.L:ℂ)^4) • (histD1 k*actualHistGmerDiag432 S k*
        histF1Diag step (-k)*actualHistCurvatureK432 O p) :=
    actualDualA0CurvatureSplit432 S step p l hKo
  conv_rhs => rw [Matrix.mul_assoc,hc,Matrix.mul_smul]
  simp only [actualHistCurvatureK432,Matrix.mul_assoc]

/-- Rebind both actual regular symbols at the same safe alias. The
actual T and A0 meromorphic equations are supplied by their literal
corrected/native source clients. -/
theorem actualOrdinaryRegularTTransfer432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hT:actualRegularTAlias S step p l=actualOrdinaryMerT432 S step p l)
    (hA:actualRegularA0Alias S step p l=actualA0MerSplit432 S step p l)
    (hKf:actualHistCurvatureK432 S (histAliasMomentum step.L p l)=
      actualHistRankOneK432 S (histAliasMomentum step.L p l))
    (hGf:∀i,S.Gmer (histAliasMomentum step.L p l) i≠0)
    (hKo:actualHistCurvatureK432 (actualOrdinaryPoleStep S step) p=
      actualHistRankOneK432 (actualOrdinaryPoleStep S step) p)
    (hGo:∀i,(actualOrdinaryPoleStep S step).Gmer p i≠0)
    (hRo:actualHistoryMerRho432 (actualOrdinaryPoleStep S step) p≠0):
    let k:=histAliasMomentum step.L p l
    let O:=actualOrdinaryPoleStep S step
    histD1star k*actualRegularTAlias S step p l=
      (1/(step.L:ℂ)^4) • (histF1Diag step (-k)*histD1star p) ∧
    actualRegularTAlias S step p l*(actualRegularHsymbol O p*histD1 p)=
      actualRegularHsymbol S k*histD1 k*actualRegularA0Alias S step p l:=by
  dsimp only
  rw [hT,hA]
  exact ⟨actualOrdinaryMerTTransferLeft432 S step p l hKf hGf hKo hGo,
    actualOrdinaryMerTTransferRight432 S step p l hKo hGo hRo⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryRegularTTransfer432
