import ActualOrdinaryCorrectedTRealTransfer432
import ActualOrdinaryPositiveRowsSymbol432
import ActualHistoryPositiveRowGram432

/-! Physical fine/coarse counting adjoint of corrected T. The
L^4 factor is attached to actual alias contraction once. Retains
actual negative alias at -p and literal Htilde curvature identity.
Source-only prior replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualCorrectedTRealDualAtAlias432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(p:HistMomentum)
    (h:ActualOrdinaryCorrectedTTransferAt432 S step (-p))(l:HistAlias step.L):
    actualRegularTAliasDual S step p l*histD1 (histAliasMomentum step.L p l)=
      (1/(step.L:ℂ)^4) •
        (histD1 p*histF1Diag step (histAliasMomentum step.L p l)):=by
  have h1:=(h (actualOrdinaryNegativeAlias step l)).1
  dsimp only at h1
  rw [actualOrdinaryNegativeAliasMomentum step hodd p l] at h1
  have ht:=congrArg Matrix.transpose h1
  simpa only [Matrix.transpose_mul,Matrix.transpose_smul,histD1star,neg_neg,
    Matrix.transpose_transpose,actualRegularTAliasDual,histF1Diag,Matrix.diagonal_transpose] using ht

/-- Corrected metric inverse sends the actual weighted exact curvature
back to plain d1. Same actual H and sigma, no arbitrary Gram. -/
theorem actualCorrectedModifiedMetricOnCurl432 (S:ActualDiagonalPoleSplit)
    (σ:ℝ)(p:HistMomentum)(hH:IsUnit (actualRegularHsymbol S p))
    (hK:IsUnit (actualModifiedHinv S σ p)):
    actualModifiedHinv S σ p*(actualRegularHsymbol S p*histD1 p)=histD1 p:=by
  rw [←actualHistoryModifiedH_d1_432 S σ p hH hK]
  unfold actualModifiedH
  rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK),Matrix.one_mul]

/-- Literal complete centered physical alias Q1 A0 symbol. -/
def actualCorrectedQ1A0Symbol432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  ∑l:HistAlias step.L,histF1Diag step (histAliasMomentum step.L p l)*actualRegularA0Alias S step p l

/-- Actual counting Gram T* Htilde_f^-1 T acts on output weighted
curvature as d1' Q1 A0. Every inner alias identity is physical, and
outer L^4 exactly cancels its own L^-4. -/
theorem actualCorrectedTMetricOnOutputCurl432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hodd:step.L%2=1)(p:HistMomentum)
    (hf:ActualOrdinaryCorrectedTTransferAt432 S step p)
    (hr:ActualOrdinaryCorrectedTTransferAt432 S step (-p))
    (hH:∀l:HistAlias step.L,IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l)))
    (hK:∀l:HistAlias step.L,IsUnit (actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)))
    (hHo:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p))
    (hKo:IsUnit (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p)):
    let O:=actualOrdinaryPoleStep S step
    actualTMetricGram S step row p*(actualModifiedH O row.σout p*histD1 p)=
      histD1 p*actualCorrectedQ1A0Symbol432 S step p:=by
  let O:=actualOrdinaryPoleStep S step
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hslot (l:HistAlias step.L):
      (actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)*
       actualRegularTAlias S step p l)*(actualModifiedH O row.σout p*histD1 p)=
      (1/(step.L:ℂ)^4) • (histD1 p*(histF1Diag step (histAliasMomentum step.L p l)*
        actualRegularA0Alias S step p l)):=by
    let k:=histAliasMomentum step.L p l
    have h2:=(hf l).2
    dsimp only at h2
    change _= (1/(step.L:ℂ)^4) • (histD1 p*(histF1Diag step k*actualRegularA0Alias S step p l))
    rw [actualHistoryModifiedH_d1_432 O row.σout p hHo hKo]
    calc
      _=actualRegularTAliasDual S step p l*(actualModifiedHinv S row.σfine k*
          (actualRegularTAlias S step p l*(actualRegularHsymbol O p*histD1 p))):=by noncomm_ring
      _=actualRegularTAliasDual S step p l*(actualModifiedHinv S row.σfine k*
          (actualRegularHsymbol S k*histD1 k*actualRegularA0Alias S step p l)):=by rw [h2]
      _=actualRegularTAliasDual S step p l*((actualModifiedHinv S row.σfine k*
          (actualRegularHsymbol S k*histD1 k))*actualRegularA0Alias S step p l):=by noncomm_ring
      _=actualRegularTAliasDual S step p l*(histD1 k*actualRegularA0Alias S step p l):=by
        rw [actualCorrectedModifiedMetricOnCurl432 S row.σfine k (hH l) (hK l)]
      _=(actualRegularTAliasDual S step p l*histD1 k)*actualRegularA0Alias S step p l:=by noncomm_ring
      _=_:=by
        rw [actualCorrectedTRealDualAtAlias432 S step hodd p hr l,Matrix.smul_mul,Matrix.mul_assoc]
  unfold actualTMetricGram actualCorrectedQ1A0Symbol432
  rw [Matrix.smul_mul,Matrix.sum_mul]
  simp_rw [hslot]
  rw [←Finset.smul_sum,smul_smul]
  have hsc:(step.L:ℂ)^4*(1/(step.L:ℂ)^4)=1:=by field_simp [hL]
  rw [hsc,one_smul,Matrix.mul_sum]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualCorrectedTMetricOnOutputCurl432
