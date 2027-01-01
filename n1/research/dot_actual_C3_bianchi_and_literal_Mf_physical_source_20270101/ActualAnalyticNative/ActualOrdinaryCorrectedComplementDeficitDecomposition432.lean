import ActualOrdinaryPositiveRowsSymbol432

/-! Literal actual positive-complement (8.26),(8.29),(8.30),(8.31)
algebra. Exact unmodified deficit and true fine/coarse complement
Gram with one physical L^4 alias factor. No arbitrary C3 matrix or
assumed positivity. Source-only; quantitative range bound follows
from actual corrected T/strip and bounded exterior lift separately. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def actualOrdinaryRawTMetricGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  (step.L:ℂ)^4 • ∑l:HistAlias step.L,
    actualRegularTAliasDual S step p l*(actualRegularHsymbol S (histAliasMomentum step.L p l))⁻¹*
      actualRegularTAlias S step p l

def actualOrdinaryUnmodifiedZ0432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  (actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹-
    actualOrdinaryRawTMetricGram432 S step p-
    (step.κ:ℂ)⁻¹ • (histD1 p*histD1star p)

def actualOrdinaryCoarseComplement432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix HistThree HistTwo ℂ:=
  histDnext 2 p*(actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹

def actualOrdinaryCoarseComplementGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  let H:=(actualRegularHsymbol (actualOrdinaryPoleStep S step) p)⁻¹
  H*histDnextStar 2 p*histDnext 2 p*H

def actualOrdinaryFineComplement432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L):Matrix HistThree HistTwo ℂ:=
  let k:=histAliasMomentum step.L p l
  histDnext 2 k*(actualRegularHsymbol S k)⁻¹*actualRegularTAlias S step p l

def actualOrdinaryFineComplementGram432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix HistTwo HistTwo ℂ:=
  (step.L:ℂ)^4 • ∑l:HistAlias step.L,
    let k:=histAliasMomentum step.L p l
    let H:=(actualRegularHsymbol S k)⁻¹
    actualRegularTAliasDual S step p l*(H*histDnextStar 2 k*histDnext 2 k*H)*
      actualRegularTAlias S step p l

/-- Exact actual modified shifted T Gram (8.30) at any momentum,
including complex. All coefficients are literal actual kernels. -/
theorem actualOrdinaryModifiedTGramSplit432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum):
    actualTMetricGram S step row p=actualOrdinaryRawTMetricGram432 S step p+
      (row.σfine:ℂ) • actualOrdinaryFineComplementGram432 S step p:=by
  unfold actualTMetricGram actualOrdinaryRawTMetricGram432 actualOrdinaryFineComplementGram432 actualModifiedHinv
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Finset.sum_add_distrib,Finset.smul_sum,smul_add,smul_smul]
  congr 1
  ring

/-- Exact (8.30) actual modified deficit decomposition, no root
positivity presumed. -/
theorem actualOrdinaryCorrectedZstarSplit432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum):
    actualOrdinaryZstar S step row p=actualOrdinaryUnmodifiedZ0432 S step p+
      (row.σout:ℂ) • actualOrdinaryCoarseComplementGram432 S step p-
      (row.σfine:ℂ) • actualOrdinaryFineComplementGram432 S step p:=by
  unfold actualOrdinaryZstar actualOrdinaryUnmodifiedZ0432
  rw [actualOrdinaryModifiedTGramSplit432]
  unfold actualModifiedHinv actualOrdinaryCoarseComplementGram432
  abel_nf
  simp only [add_assoc]

/-- Actual coarse response relation (8.31) in multiplied form.
This exact identity is sufficient for a lower bound without dividing
by the coarse curvature or at harmonic. -/
theorem actualOrdinaryComplementResponse432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(p:HistMomentum)
    (hK:IsUnit (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p)):
    let O:=actualOrdinaryPoleStep S step
    (1+(row.σout:ℂ) • (histDnext 2 p*(actualRegularHsymbol O p)⁻¹*histDnextStar 2 p))*
      (actualOrdinaryCoarseComplement432 S step p*actualModifiedH O row.σout p)=histDnext 2 p:=by
  let O:=actualOrdinaryPoleStep S step
  let B:=(actualRegularHsymbol O p)⁻¹
  let E:=histDnext 2 p
  let Et:=histDnextStar 2 p
  let K:=actualModifiedHinv O row.σout p
  have h:K=B+(row.σout:ℂ) • (B*Et*E*B):=rfl
  change (1+(row.σout:ℂ) • (E*B*Et))*((E*B)*K⁻¹)=E
  calc
    _=(E*K)*K⁻¹:=by
      rw [h]
      simp only [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    _=E*(K*K⁻¹):=by simp only [Matrix.mul_assoc]
    _=E:=by rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK),Matrix.mul_one]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryCorrectedZstarSplit432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryComplementResponse432
