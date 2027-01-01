import ActualOldCorrectedDefectCurvatureZeroUnified432
import ActualHistoryEvenMetric432

/-! True analytic bilinear sharp symmetry of the corrected actual
T Gram and full Fstar. No Hermitian operation at complex p and no
assumption of independent T covariance; exact negative-alias
permutation handles same physical counting. Source-only. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualModifiedHistoryInvSharp432 (S:ActualDiagonalPoleSplit)
    (h:ActualHistoryEvenSplit432 S)(σ:ℝ)(p:HistMomentum):
    (actualModifiedHinv S σ (-p))ᵀ=actualModifiedHinv S σ p:=by
  have he:=actualHistoryEvenRegularH432 S h p
  have hdiag:(actualRegularHsymbol S p)ᵀ=actualRegularHsymbol S p:=by
    simp [actualRegularHsymbol,Matrix.diagonal_transpose]
  unfold actualModifiedHinv
  rw [he]
  simp only [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv,hdiag,histDnextStar,neg_neg,Matrix.transpose_transpose]
  congr 1
  simp only [Matrix.mul_assoc] <;> rfl

theorem actualModifiedHistorySharp432 (S:ActualDiagonalPoleSplit)
    (h:ActualHistoryEvenSplit432 S)(σ:ℝ)(p:HistMomentum):
    (actualModifiedH S σ (-p))ᵀ=actualModifiedH S σ p:=by
  unfold actualModifiedH
  rw [Matrix.transpose_nonsing_inv,actualModifiedHistoryInvSharp432 S h σ p]

theorem actualOrdinaryNegativeAliasInvolution432 (step:ActualOrdinaryHistoryStep)(l:HistAlias step.L):
    actualOrdinaryNegativeAlias step (actualOrdinaryNegativeAlias step l)=l:=
  (actualOrdinaryNegativeAliasEquiv432 step).left_inv l

/-- Analytic sharp symmetry of the exact corrected physical alias Gram.
The transpose at -p is reindexed by the true odd centered alias bijection. -/
theorem actualCorrectedTMetricGramSharp432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualHistoryEvenSplit432 S)(hodd:step.L%2=1)(p:HistMomentum):
    (actualTMetricGram S step row (-p))ᵀ=actualTMetricGram S step row p:=by
  let f:HistAlias step.L→Matrix (HistFace 2) (HistFace 2) ℂ:=fun l=>
    actualRegularTAliasDual S step p l*
      actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)*actualRegularTAlias S step p l
  have hslot (l:HistAlias step.L):
      (actualRegularTAliasDual S step (-p) l*
        actualModifiedHinv S row.σfine (histAliasMomentum step.L (-p) l)*
        actualRegularTAlias S step (-p) l)ᵀ=f (actualOrdinaryNegativeAlias step l):=by
    have hk:histAliasMomentum step.L (-p) l=
        -(histAliasMomentum step.L p (actualOrdinaryNegativeAlias step l)):=by
      have h' := actualOrdinaryNegativeAliasMomentum step hodd (-p) l
      have h'' := congrArg Neg.neg h'
      simpa only [neg_neg] using h''.symm
    unfold f actualRegularTAliasDual
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,neg_neg,
      actualOrdinaryNegativeAliasInvolution432]
    rw [hk,actualModifiedHistoryInvSharp432 S h row.σfine]
    simp only [Matrix.mul_assoc] <;> rfl
  unfold actualTMetricGram
  rw [Matrix.transpose_smul,Matrix.transpose_sum]
  simp_rw [hslot]
  exact congrArg (fun x:Matrix HistTwo HistTwo ℂ=>(step.L:ℂ)^4 • x)
    (Equiv.sum_comp (actualOrdinaryNegativeAliasEquiv432 step) f)

theorem actualCorrectedFstarSharp432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualHistoryEvenSplit432 S)(hodd:step.L%2=1)(p:HistMomentum):
    (actualOrdinaryFstar S step row (-p))ᵀ=actualOrdinaryFstar S step row p:=by
  let O:=actualOrdinaryPoleStep S step
  have hO:ActualHistoryEvenSplit432 O:=actualOrdinaryEvenSplitStep432 S step h hodd
  have hz:(actualOrdinaryZstar S step row (-p))ᵀ=actualOrdinaryZstar S step row p:=by
    change (actualModifiedHinv O row.σout (-p)-actualTMetricGram S step row (-p)-
      (step.κ:ℂ)⁻¹ • (histD1 (-p)*histD1star (-p)))ᵀ=
      actualModifiedHinv O row.σout p-actualTMetricGram S step row p-(step.κ:ℂ)⁻¹ • (histD1 p*histD1star p)
    simp only [Matrix.transpose_sub,Matrix.transpose_smul,
      actualModifiedHistoryInvSharp432 O hO row.σout,
      actualCorrectedTMetricGramSharp432 S step row h hodd,
      Matrix.transpose_mul,histD1star,neg_neg,Matrix.transpose_transpose]
    <;> rfl
  change (actualModifiedH O row.σout (-p)*actualOrdinaryZstar S step row (-p)*actualModifiedH O row.σout (-p))ᵀ=
    actualModifiedH O row.σout p*actualOrdinaryZstar S step row p*actualModifiedH O row.σout p
  simp only [Matrix.transpose_mul,actualModifiedHistorySharp432 O hO row.σout,hz]
  simp only [Matrix.mul_assoc] <;> rfl

/-- Both exact closures from actual right closure at p and -p.
The right proofs still refer to same actual stationarity and history;
no arbitrary supplied closed defect. -/
theorem actualCorrectedFstarLeftFromRight432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (h:ActualHistoryEvenSplit432 S)(hodd:step.L%2=1)(p:HistMomentum)
    (hr:actualOrdinaryFstar S step row (-p)*histD1 (-p)=0):
    histD1star p*actualOrdinaryFstar S step row p=0:=by
  have ht:=congrArg Matrix.transpose hr
  simpa only [Matrix.transpose_mul,Matrix.transpose_zero,histD1star,
    actualCorrectedFstarSharp432 S step row h hodd] using ht

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualCorrectedFstarSharp432
#print axioms Step17Source.Occupied.HardTwo.actualCorrectedFstarLeftFromRight432
