import ActualOrdinaryPhysicalSharpActionBound432

/-! Complete actual X row (fine pair plus one coarse frame)
in the same physical site metric and μ² normalization. Real
and complex relative bounds use the true pre-sum X producer. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualX0CompleteRealCost432 (J:ℕ):ℝ:=2*actualX0AliasBeforeLConst432 J+2
def actualX0CompleteDiffCost432 (J:ℕ):ℝ:=8*(J+4:ℝ)^2*actualX0AliasBeforeLConst432 J+8

theorem actualX0CompleteRealMuBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    (1/(step.L:ℝ))^4*actualOrdinaryAliasSiteNormSq432 step
      (actualPhysicalX0AliasMode432 step p a χ)≤
      actualX0CompleteRealCost432 step.J*actualOrdinaryAliasJointNormSq432 step p a χ:=by
  have hf:=actualX0AliasFineMuWeighted432 step p hr hJ a
  have hc:=actualX0AliasCoarseOnlyNorm432 step p hr χ
  have hL:0<(step.L:ℝ):=by positivity
  have hs:=actualAliasNormSqAdd432 (actualPhysicalX0AliasMode432 step p a 0)
    (actualX0AliasCoarseOnly432 step p χ)
  rw [←actualX0AliasCompleteSplit432] at hs
  unfold actualAliasEuclideanNormSq432 at hs
  rw [hc] at hs
  unfold actualOrdinaryAliasSiteNormSq432 at hf ⊢
  have hμ:(1/(step.L:ℝ))^4*(step.L:ℝ)^4=1:=by field_simp [hL.ne']; ring
  rw [←mul_assoc,hμ,one_mul] at hf ⊢
  unfold actualX0CompleteRealCost432 actualOrdinaryAliasJointNormSq432
  have hC:0≤actualX0AliasBeforeLConst432 step.J:=by unfold actualX0AliasBeforeLConst432; positivity
  have hM:0≤actualOrdinaryAliasWeightedFine432 step p a:=by
    unfold actualOrdinaryAliasWeightedFine432
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro l _
    have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
    rw [actualHistDeltaRealNormSum432 _ hk]
    unfold actualOrdinaryAliasPotentialNormSq432; positivity
  nlinarith [hs,hf,mul_nonneg hC (sq_nonneg ‖χ‖)]

theorem actualX0CompleteRelativeMuBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ):
    let pR:=actualX0ResidueRealMomentum432 p
    (1/(step.L:ℝ))^4*actualOrdinaryAliasSiteNormSq432 step
      (actualPhysicalX0AliasMode432 step p a χ-actualPhysicalX0AliasMode432 step pR a χ)≤
      actualX0CompleteDiffCost432 step.J*(actualX0ResidueImagSize432 p)^2*
        actualOrdinaryAliasJointNormSq432 step pR a χ:=by
  dsimp only
  let pR:=actualX0ResidueRealMomentum432 p
  have hδ:actualX0ResidueImagSize432 p≤1:=by
    have hC:1≤actualX0ResidueDisplacementCap432 step:=by unfold actualX0ResidueDisplacementCap432; positivity
    have hd:0≤actualX0ResidueImagSize432 p:=by unfold actualX0ResidueImagSize432; positivity
    nlinarith [mul_le_mul_of_nonneg_right hC hd,hSmall]
  have hf:=actualX0AliasFineRelativeMuWeighted432 step p hSmall hJ a
  have hc:=actualX0AliasCoarseDifferenceNorm432 step p χ hδ
  let Xf:=actualPhysicalX0AliasMode432 step p a 0-actualPhysicalX0AliasMode432 step pR a 0
  let Xc:=actualX0AliasCoarseOnly432 step p χ-actualX0AliasCoarseOnly432 step pR χ
  have he:actualPhysicalX0AliasMode432 step p a χ-actualPhysicalX0AliasMode432 step pR a χ=Xf+Xc:=by
    rw [actualX0AliasCompleteSplit432,actualX0AliasCompleteSplit432]
    unfold Xf Xc
    abel
  have hs:=actualAliasNormSqAdd432 Xf Xc
  rw [←he] at hs
  have hL:0<(step.L:ℝ):=by positivity
  unfold actualOrdinaryAliasSiteNormSq432 at hf ⊢
  have hμ:(1/(step.L:ℝ))^4*(step.L:ℝ)^4=1:=by field_simp [hL.ne']; ring
  rw [←mul_assoc,hμ,one_mul] at hf ⊢
  unfold actualAliasEuclideanNormSq432 Xf Xc at hs
  simp only [Pi.sub_apply] at hs hf hc ⊢
  unfold actualX0CompleteDiffCost432 actualOrdinaryAliasJointNormSq432
    actualX0ResidueDifferenceCap432 actualX0ResidueDisplacementCap432 at hf ⊢
  have hC:0≤actualX0AliasBeforeLConst432 step.J:=by unfold actualX0AliasBeforeLConst432; positivity
  have hM:0≤actualOrdinaryAliasWeightedFine432 step pR a:=by
    unfold actualOrdinaryAliasWeightedFine432
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro l _
    have hk:∀i,(histAliasMomentum step.L pR l i).im=0:=by
      intro i; unfold pR; rw [actualOrdinaryAliasRealPart432]; simp
    rw [actualHistDeltaRealNormSum432 _ hk]
    unfold actualOrdinaryAliasPotentialNormSq432; positivity
  nlinarith [hs,hf,hc,mul_nonneg (sq_nonneg (actualX0ResidueImagSize432 p))
    (mul_nonneg hC (sq_nonneg ‖χ‖)),mul_nonneg (sq_nonneg (actualX0ResidueImagSize432 p)) hM]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0CompleteRelativeMuBound432
