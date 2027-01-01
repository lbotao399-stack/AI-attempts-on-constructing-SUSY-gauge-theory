import ActualOldCorrectedTMetricCountingUnified432

/-! Corrected actual (8.26)–(8.32) defect annihilates weighted exact
curvatures. Uses actual A0 stationarity (same physical history) and
corrected T counting Gram, not an assumed arbitrary defect closure.
Source candidate, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualCorrectedQ1A0FromStationary432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hA:ActualA0PhysicalStationary432 S step p):
    let O:=actualOrdinaryPoleStep S step
    actualCorrectedQ1A0Symbol432 S step p=
      1-(step.κ:ℂ)⁻¹ • actualHistCurvatureK432 O p:=by
  dsimp only
  ext i j
  have h:=(hA.2.1 i j)
  simpa only [actualCorrectedQ1A0Symbol432,histF1Diag,Matrix.sum_apply,
    Matrix.diagonal_mul,Matrix.one_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] using h

/-- Literal Zstar closure on the actual weighted curvature, then
Fstar closure on unweighted d1'. No C3 bound or root required. -/
theorem actualCorrectedZstarAndFstarRightZero432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hodd:step.L%2=1)(p:HistMomentum)
    (hf:ActualOrdinaryCorrectedTTransferAt432 S step p)
    (hr:ActualOrdinaryCorrectedTTransferAt432 S step (-p))
    (hA:ActualA0PhysicalStationary432 S step p)
    (hH:∀l:HistAlias step.L,IsUnit (actualRegularHsymbol S (histAliasMomentum step.L p l)))
    (hK:∀l:HistAlias step.L,IsUnit (actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)))
    (hHo:IsUnit (actualRegularHsymbol (actualOrdinaryPoleStep S step) p))
    (hKo:IsUnit (actualModifiedHinv (actualOrdinaryPoleStep S step) row.σout p)):
    let O:=actualOrdinaryPoleStep S step
    actualOrdinaryZstar S step row p*(actualModifiedH O row.σout p*histD1 p)=0 ∧
    actualOrdinaryFstar S step row p*histD1 p=0:=by
  let O:=actualOrdinaryPoleStep S step
  let D:=histD1 p
  let Dt:=histD1star p
  let H:=actualModifiedH O row.σout p
  let K:=actualModifiedHinv O row.σout p
  have hKHD:K*(H*D)=D:=by
    unfold H K actualModifiedH
    rw [←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKo),Matrix.one_mul]
  have hGram:actualTMetricGram S step row p*(H*D)=
      D*actualCorrectedQ1A0Symbol432 S step p:=
    actualCorrectedTMetricOnOutputCurl432 S step row hodd p hf hr hH hK hHo hKo
  have hNoise:(D*Dt)*(H*D)=D*actualHistCurvatureK432 O p:=by
    rw [actualHistoryModifiedH_d1_432 O row.σout p hHo hKo]
    unfold actualHistCurvatureK432
    simp only [Matrix.mul_assoc]
    rfl
  have hz:actualOrdinaryZstar S step row p*(H*D)=0:=by
    change (K-actualTMetricGram S step row p-(step.κ:ℂ)⁻¹ • (D*Dt))*(H*D)=0
    rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,hKHD,hGram,hNoise,
      actualCorrectedQ1A0FromStationary432 S step p hA]
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one]
    abel
  refine ⟨hz,?_⟩
  change (H*actualOrdinaryZstar S step row p*H)*D=0
  calc
    _=H*(actualOrdinaryZstar S step row p*(H*D)):=by simp only [Matrix.mul_assoc]
    _=0:=by rw [hz,Matrix.mul_zero]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualCorrectedZstarAndFstarRightZero432
