import ActualOrdinaryL0NormalizedRelative432

/-! Actual complete before-L complex relative Qform action
bound. All three physical row receipt families are now
instantiated with the genuine bare history, exact Q1 and X0
occurrence banks, and literal analytic sharp/reversal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

def actualOrdinaryRowRelativeCost432 (J:ℕ):ℝ:=
  2*(34+actualOrdinaryCompletionUpperConst432 J+
    actualOrdinaryNoiseNormalizedDifferenceConst432 J+actualOrdinaryL0RelativeCost432 J)

theorem actualOrdinaryRowRelativeCostNonnegative432 (J:ℕ):
    0≤actualOrdinaryRowRelativeCost432 J:=by
  unfold actualOrdinaryRowRelativeCost432 actualOrdinaryCompletionUpperConst432
    actualOrdinaryNoiseNormalizedDifferenceConst432 actualOrdinaryL0RelativeCost432
    actualX0CompleteDiffCost432 actualX0CompleteRealCost432 actualX0AliasBeforeLConst432
  positivity

theorem actualOrdinaryNoiseRightComplexBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hJ:0<step.J)(hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hδ:actualX0ResidueImagSize432 p≤1):
    let pR:=actualX0ResidueRealMomentum432 p
    ActualPhysicalActionSquareBound432 (actualOrdinaryNoiseNormalizedRight432 step p pR)
      (actualOrdinaryRowRelativeCost432 step.J):=by
  dsimp only
  let pR:=actualX0ResidueRealMomentum432 p
  let Z:=actualOrdinaryNoiseNormalizedRight432 step p pR
  let ZR:=actualOrdinaryNoiseNormalizedRight432 step pR pR
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have h0:=actualOrdinaryNoiseNormalizedRightRealBound432 step pR hr hJ
  have hd:=actualOrdinaryNoiseNormalizedRightDifference432 step p hJ hSmall
  have h:=actualPhysicalActionBoundAdd432 (Z-ZR) ZR _ _ hd h0
  rw [sub_add_cancel] at h
  intro v
  apply (h v).trans
  unfold actualOrdinaryRowRelativeCost432
  have hd0:0≤actualX0ResidueImagSize432 p:=by unfold actualX0ResidueImagSize432; positivity
  have hδ2:actualX0ResidueImagSize432 p^2≤1:=by nlinarith
  have hv:0≤actualAliasEuclideanNormSq432 v:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hC:0≤actualOrdinaryNoiseNormalizedDifferenceConst432 step.J:=by unfold actualOrdinaryNoiseNormalizedDifferenceConst432; positivity
  have hD:0≤actualOrdinaryCompletionUpperConst432 step.J:=by unfold actualOrdinaryCompletionUpperConst432 actualX0AliasBeforeLConst432; positivity
  have hL:0≤actualOrdinaryL0RelativeCost432 step.J:=by unfold actualOrdinaryL0RelativeCost432 actualX0CompleteDiffCost432 actualX0CompleteRealCost432 actualX0AliasBeforeLConst432; positivity
  nlinarith [mul_le_mul_of_nonneg_right hδ2 (mul_nonneg hC hv),mul_nonneg hD hv,mul_nonneg hL hv]

theorem actualOrdinaryL0RightComplexBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hJ:0<step.J)(hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hτ:actualX0ResidueImagSize432 p≤1/12):
    let pR:=actualX0ResidueRealMomentum432 p
    ActualPhysicalActionSquareBound432 (actualOrdinaryL0NormalizedRight432 step p pR)
      (actualOrdinaryRowRelativeCost432 step.J):=by
  dsimp only
  let pR:=actualX0ResidueRealMomentum432 p
  let L:=actualOrdinaryL0NormalizedRight432 step p pR
  let LR:=actualOrdinaryL0NormalizedRight432 step pR pR
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have h0:=actualOrdinaryL0NormalizedRightRealBound432 step pR hr hJ
  have hd:=actualOrdinaryL0NormalizedRightRelative432 step p hJ hSmall hτ
  have h:=actualPhysicalActionBoundAdd432 (L-LR) LR _ _ hd h0
  rw [sub_add_cancel] at h
  intro v
  apply (h v).trans
  unfold actualOrdinaryRowRelativeCost432
  have hd0:0≤actualX0ResidueImagSize432 p:=by unfold actualX0ResidueImagSize432; positivity
  have hδ2:actualX0ResidueImagSize432 p^2≤1:=by nlinarith
  have hv:0≤actualAliasEuclideanNormSq432 v:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
  have hC:0≤actualOrdinaryNoiseNormalizedDifferenceConst432 step.J:=by unfold actualOrdinaryNoiseNormalizedDifferenceConst432; positivity
  have hL:0≤actualOrdinaryL0RelativeCost432 step.J:=by unfold actualOrdinaryL0RelativeCost432 actualX0CompleteDiffCost432 actualX0CompleteRealCost432 actualX0AliasBeforeLConst432; positivity
  nlinarith [mul_le_mul_of_nonneg_right hδ2 (mul_nonneg hL hv),mul_nonneg hC hv]

theorem actualX0RealMomentumNeg432 (p:HistMomentum):
    actualX0ResidueRealMomentum432 (-p)=-(actualX0ResidueRealMomentum432 p):=by
  funext i; simp [actualX0ResidueRealMomentum432]
theorem actualX0ImagSizeNeg432 (p:HistMomentum):
    actualX0ResidueImagSize432 (-p)=actualX0ResidueImagSize432 p:=by
  simp [actualX0ResidueImagSize432]

theorem actualOrdinaryBareQPhysicalRelative432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJcur:0<step.J)(p:HistMomentum)
    (hp:(fun i=>(p i).re)∈physicalMomentumBox)
    (hδ:actualX0ResidueImagSize432 p≤1/12)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hH:actualX0ResidueImagSize432 p<actualBareUniformHWidth432 J κmin/2):
    let pR:=actualX0ResidueRealMomentum432 p
    let C:=actualOrdinaryRowRelativeCost432 step.J
    let F:=16*(actualOrdinaryBareCurvatureEntryDiffConst432 J κmin)^2
    ActualPhysicalActionSquareBound432
      (actualOrdinaryBareQNormalized432 steps step p pR-actualOrdinaryBareQNormalized432 steps step pR pR)
      (actualQRelativeActionCost432 step.κ C F*(actualX0ResidueImagSize432 p)^2):=by
  dsimp only
  let pR:=actualX0ResidueRealMomentum432 p
  let C:=actualOrdinaryRowRelativeCost432 step.J
  let F:=16*(actualOrdinaryBareCurvatureEntryDiffConst432 J κmin)^2
  let δ:=actualX0ResidueImagSize432 p
  have hC:0≤C:=actualOrdinaryRowRelativeCostNonnegative432 step.J
  have hF:0≤F:=by unfold F; positivity
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have hδ1:δ≤1:=hδ.trans (by norm_num)
  have hFine:=actualOrdinaryBareFineNormalizedRelative432 J steps hA hJ κmin hmin hκ
    step hOdd p hp hδ1 hH
  have hZR0:=actualOrdinaryNoiseNormalizedRightRealBound432 step pR hr hJcur
  have hΔZR:=actualOrdinaryNoiseNormalizedRightDifference432 step p hJcur hSmall
  have hLR0:=actualOrdinaryL0NormalizedRightRealBound432 step pR hr hJcur
  have hΔLR:=actualOrdinaryL0NormalizedRightRelative432 step p hJcur hSmall hδ
  have hSmallNeg:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 (-p)≤1:=by
    rw [actualX0ImagSizeNeg432]; exact hSmall
  have hδNeg:actualX0ResidueImagSize432 (-p)≤1/12:=by rw [actualX0ImagSizeNeg432]; exact hδ
  have hZL:=actualOrdinaryNoiseRightComplexBound432 step (-p) hJcur hSmallNeg (hδNeg.trans (by norm_num))
  rw [actualX0RealMomentumNeg432] at hZL
  have hZL':ActualPhysicalActionSquareBound432 (actualOrdinaryNoiseNormalizedLeft432 step p pR) C:=by
    rw [actualOrdinaryNoiseNormalizedLeftReindex432 step hOdd]
    exact actualPhysicalActionBoundReindex432 (actualOrdinaryAliasJointNegEquiv432 step) (Equiv.refl (Fin 4)) _ _
      (actualPhysicalActionBoundTranspose432 _ C hC hZL)
  have hLL:=actualOrdinaryL0RightComplexBound432 step (-p) hJcur hSmallNeg hδNeg
  rw [actualX0RealMomentumNeg432] at hLL
  have hLL':ActualPhysicalActionSquareBound432 (actualOrdinaryL0NormalizedLeft432 step p pR) C:=by
    rw [actualOrdinaryL0NormalizedLeftReindex432 step hOdd]
    exact actualPhysicalActionBoundReindex432 (actualOrdinaryAliasJointNegEquiv432 step)
      (actualOrdinaryNegativeAliasEquiv432 step) _ _ (actualPhysicalActionBoundTranspose432 _ C hC hLL)
  have hΔZL:=actualOrdinaryNoiseNormalizedRightDifference432 step (-p) hJcur hSmallNeg
  rw [actualX0RealMomentumNeg432,actualX0ImagSizeNeg432] at hΔZL
  have hΔZL':ActualPhysicalActionSquareBound432
      (actualOrdinaryNoiseNormalizedLeft432 step p pR-actualOrdinaryNoiseNormalizedLeft432 step pR pR)
      (actualOrdinaryNoiseNormalizedDifferenceConst432 step.J*δ^2):=by
    rw [actualOrdinaryNoiseNormalizedLeftReindex432 step hOdd,actualOrdinaryNoiseNormalizedLeftReindex432 step hOdd]
    have he:=actualPhysicalActionBoundReindex432 (actualOrdinaryAliasJointNegEquiv432 step) (Equiv.refl (Fin 4)) _ _
      (actualPhysicalActionBoundTranspose432 _ _ (by unfold actualOrdinaryNoiseNormalizedDifferenceConst432; positivity) hΔZL)
    exact he
  have hΔLL:=actualOrdinaryL0NormalizedRightRelative432 step (-p) hJcur hSmallNeg hδNeg
  rw [actualX0RealMomentumNeg432,actualX0ImagSizeNeg432] at hΔLL
  have hΔLL':ActualPhysicalActionSquareBound432
      (actualOrdinaryL0NormalizedLeft432 step p pR-actualOrdinaryL0NormalizedLeft432 step pR pR)
      (actualOrdinaryL0RelativeCost432 step.J*δ^2):=by
    rw [actualOrdinaryL0NormalizedLeftReindex432 step hOdd,actualOrdinaryL0NormalizedLeftReindex432 step hOdd]
    exact actualPhysicalActionBoundReindex432 (actualOrdinaryAliasJointNegEquiv432 step)
      (actualOrdinaryNegativeAliasEquiv432 step) _ _ (actualPhysicalActionBoundTranspose432 _ _
        (by unfold actualOrdinaryL0RelativeCost432 actualX0CompleteDiffCost432 actualX0CompleteRealCost432 actualX0AliasBeforeLConst432; positivity) hΔLL)
  have hCosts:34≤C ∧ actualOrdinaryCompletionUpperConst432 step.J≤C ∧
      actualOrdinaryNoiseNormalizedDifferenceConst432 step.J≤C ∧ actualOrdinaryL0RelativeCost432 step.J≤C:=by
    unfold C actualOrdinaryRowRelativeCost432 actualOrdinaryCompletionUpperConst432
      actualOrdinaryNoiseNormalizedDifferenceConst432 actualOrdinaryL0RelativeCost432
      actualX0CompleteDiffCost432 actualX0CompleteRealCost432 actualX0AliasBeforeLConst432
    constructor <;> try constructor <;> try constructor <;> positivity
  have widen {I K:Type}[Fintype I][Fintype K] (A:Matrix I K ℂ)(x y:ℝ)(h:x≤y)
      (hA:ActualPhysicalActionSquareBound432 A x):ActualPhysicalActionSquareBound432 A y:=by
    intro v
    exact (hA v).trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg (fun i _=>sq_nonneg _)))
  exact actualOrdinaryBareQRelativeAssembly432 steps step p pR C F δ hC hF hFine hZL'
    (widen _ _ _ hCosts.1 hZR0)
    (widen _ _ _ (mul_le_mul_of_nonneg_right hCosts.2.2.1 (sq_nonneg _)) hΔZL')
    (widen _ _ _ (mul_le_mul_of_nonneg_right hCosts.2.2.1 (sq_nonneg _)) hΔZR)
    hLL' (widen _ _ _ hCosts.2.1 hLR0)
    (widen _ _ _ (mul_le_mul_of_nonneg_right hCosts.2.2.2 (sq_nonneg _)) hΔLL')
    (widen _ _ _ (mul_le_mul_of_nonneg_right hCosts.2.2.2 (sq_nonneg _)) hΔLR)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryBareQPhysicalRelative432
