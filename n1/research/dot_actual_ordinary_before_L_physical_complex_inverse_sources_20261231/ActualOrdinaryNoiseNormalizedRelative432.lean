import ActualOrdinaryQ1AliasSchur432

/-! Actual one-soft-noise normalized right row and relative
complex difference. The literal Q1 residue Schur price pays
the fine input after the actual M half-weight, and the one
coarse frame derivative has bounded phase independently of L. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOrdinaryMinvRootRawFine432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    let w:=actualOrdinaryAliasMinvRoot432 step p *ᵥ v
    (step.L:ℝ)^2*(∑l:HistAlias step.L,∑i:Fin 4,‖w (.inl(l,i))‖^2)≤
      actualAliasEuclideanNormSq432 v:=by
  dsimp only
  let w:=actualOrdinaryAliasMinvRoot432 step p *ᵥ v
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hM:=actualOrdinaryAliasMinvRootNorm432 step p hr v
  have hterm:∀l:HistAlias step.L,
      (1/(step.L:ℝ))^2*(∑i:Fin 4,‖w (.inl(l,i))‖^2)≤
      ((histDelta (histAliasMomentum step.L p l)).re+(1/(step.L:ℝ))^2)*
        (∑i:Fin 4,‖w (.inl(l,i))‖^2):=by
    intro l
    have hk:∀i,(histAliasMomentum step.L p l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
    have hd:0≤(histDelta (histAliasMomentum step.L p l)).re:=by
      rw [actualHistDeltaRealNormSum432 _ hk]; positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun i _=>sq_nonneg _))
  have hs:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>hterm l)
  rw [←Finset.mul_sum] at hs
  have ht:=mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
  unfold actualOrdinaryAliasJointNormSq432 actualOrdinaryAliasWeightedFine432 at hM
  simp_rw [actualOrdinaryAliasPotentialNormSq432,Complex.normSq_eq_norm_sq] at hM
  calc
    _=(step.L:ℝ)^4*((1/(step.L:ℝ))^2*(∑l:HistAlias step.L,∑i:Fin 4,‖w (.inl(l,i))‖^2)):=by field_simp [hL.ne']; ring
    _≤_:=by nlinarith [ht,hM,sq_nonneg ‖w (.inr ())‖]

theorem actualOrdinaryMinvRootCoarse432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (v:ActualOrdinaryAliasJointIndex432 step→ℂ):
    ‖(actualOrdinaryAliasMinvRoot432 step p *ᵥ v) (.inr ())‖^2≤actualAliasEuclideanNormSq432 v:=by
  rw [actualOrdinaryAliasMinvRootRead432]
  simp [actualOrdinaryAliasMweight432]
  exact Finset.single_le_sum (fun j (_:j∈Finset.univ)=>sq_nonneg ‖v j‖) (Finset.mem_univ (.inr ()))

theorem actualOrdinaryCoarseQRealNorm432 (p:HistMomentum)(hr:∀i,(p i).im=0):
    (∑i:Fin 4,‖histQ p i‖^2)≤16:=by
  calc
    _≤∑i:Fin 4,(2:ℝ)^2:=Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [hr i] using actualHistQUpper432 p i 0 (by simp [hr i])) 2)
    _=16:=by norm_num [Fin.sum_univ_four]

theorem actualOrdinaryCoarseQDifferenceNorm432 (p:HistMomentum)(hSmall:actualX0ResidueImagSize432 p≤1):
    (∑i:Fin 4,‖histQ p i-histQ (actualX0ResidueRealMomentum432 p) i‖^2)≤
      4*(actualX0ResidueImagSize432 p)^2:=by
  have h i:|(p i).im|≤1:=
    (Finset.single_le_sum (fun j (_:j∈Finset.univ)=>abs_nonneg (p j).im) (Finset.mem_univ i)).trans hSmall
  calc
    _≤∑i:Fin 4,(2*|(p i).im|)^2:=by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold histQ actualX0ResidueRealMomentum432
      rw [sub_sub_sub_cancel_right]
      exact actualOrdinaryComplexQRealDifference432 (p i) (h i)
    _=4*(∑i:Fin 4,|(p i).im|^2):=by simp_rw [mul_pow,←Finset.mul_sum]; ring
    _≤_:=by
      unfold actualX0ResidueImagSize432
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_sq_le_sq_sum_of_nonneg (fun i _=>abs_nonneg _)) (by norm_num)

theorem actualOrdinaryNoiseNormalizedRightRealBound432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hJ:0<step.J):
    ActualPhysicalActionSquareBound432 (actualOrdinaryNoiseNormalizedRight432 step p p) 34:=by
  intro v
  unfold actualOrdinaryNoiseNormalizedRight432
  rw [←Matrix.mulVec_mulVec,actualOrdinaryAliasNoiseMatrixRead432]
  let w:=actualOrdinaryAliasMinvRoot432 step p *ᵥ v
  let a:=fun l i=>w (.inl(l,i))
  let χ:=w (.inr ())
  have hA:actualAliasEuclideanNormSq432 (actualOrdinaryQ1AliasAction432 step p a)≤
      actualAliasEuclideanNormSq432 v:=
    (actualQ1AliasRealBound432 step p hr hJ a).trans (actualOrdinaryMinvRootRawFine432 step p hr v)
  have hχ:=actualOrdinaryMinvRootCoarse432 step p v
  have hQ:actualAliasEuclideanNormSq432 (fun i=>-histQ p i*χ)≤16*actualAliasEuclideanNormSq432 v:=by
    unfold actualAliasEuclideanNormSq432
    simp_rw [norm_mul,norm_neg,mul_pow,←Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (actualOrdinaryCoarseQRealNorm432 p hr) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hχ (by norm_num))
  have he:(fun i=>actualOrdinaryAliasNoiseMode432 step p a χ i)=
      actualOrdinaryQ1AliasAction432 step p a+(fun i=>-histQ p i*χ):=by
    funext i
    unfold actualOrdinaryAliasNoiseMode432 actualOrdinaryQ1AliasAction432
    simp; ring
  change actualAliasEuclideanNormSq432 (fun i=>actualOrdinaryAliasNoiseMode432 step p a χ i)≤_
  rw [he]
  exact (actualAliasNormSqAdd432 _ _).trans (by nlinarith [hA,hQ])

def actualOrdinaryNoiseNormalizedDifferenceConst432 (J:ℕ):ℝ:=8*(J+4:ℝ)^2+8

theorem actualOrdinaryNoiseNormalizedRightDifference432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hJ:0<step.J)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1):
    let pR:=actualX0ResidueRealMomentum432 p
    ActualPhysicalActionSquareBound432
      (actualOrdinaryNoiseNormalizedRight432 step p pR-actualOrdinaryNoiseNormalizedRight432 step pR pR)
      (actualOrdinaryNoiseNormalizedDifferenceConst432 step.J*(actualX0ResidueImagSize432 p)^2):=by
  dsimp only
  intro v
  let pR:=actualX0ResidueRealMomentum432 p
  let w:=actualOrdinaryAliasMinvRoot432 step pR *ᵥ v
  let a:=fun l i=>w (.inl(l,i))
  let χ:=w (.inr ())
  let δ:=actualX0ResidueImagSize432 p
  have hδ:δ≤1:=by
    have hc:1≤actualX0ResidueDisplacementCap432 step:=by unfold actualX0ResidueDisplacementCap432; positivity
    have hd:0≤δ:=by unfold δ actualX0ResidueImagSize432; positivity
    nlinarith [mul_le_mul_of_nonneg_right hc hd,hSmall]
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have hA:=actualQ1AliasDifferenceBound432 step p hSmall hJ a
  have hFine:=actualOrdinaryMinvRootRawFine432 step pR hr v
  have hA':actualAliasEuclideanNormSq432
      (actualOrdinaryQ1AliasAction432 step p a-actualOrdinaryQ1AliasAction432 step pR a)≤
      (actualX0ResidueDifferenceCap432 step p)^2*actualAliasEuclideanNormSq432 v:=by
    unfold actualAliasEuclideanNormSq432
    exact hA.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hFine (sq_nonneg _))
  have hχ:=actualOrdinaryMinvRootCoarse432 step pR v
  have hQ:actualAliasEuclideanNormSq432 (fun i=>-(histQ p i-histQ pR i)*χ)≤
      4*δ^2*actualAliasEuclideanNormSq432 v:=by
    unfold actualAliasEuclideanNormSq432
    simp_rw [norm_mul,norm_neg,mul_pow,←Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (actualOrdinaryCoarseQDifferenceNorm432 p hδ) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hχ (by positivity))
  unfold actualOrdinaryNoiseNormalizedRight432
  rw [Matrix.sub_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
    actualOrdinaryAliasNoiseMatrixRead432,actualOrdinaryAliasNoiseMatrixRead432]
  have he:(fun i=>actualOrdinaryAliasNoiseMode432 step p a χ i)-
      (fun i=>actualOrdinaryAliasNoiseMode432 step pR a χ i)=
      (actualOrdinaryQ1AliasAction432 step p a-actualOrdinaryQ1AliasAction432 step pR a)+
      (fun i=>-(histQ p i-histQ pR i)*χ):=by
    funext i
    unfold actualOrdinaryAliasNoiseMode432 actualOrdinaryQ1AliasAction432
    simp; ring
  change actualAliasEuclideanNormSq432 ((fun i=>actualOrdinaryAliasNoiseMode432 step p a χ i)-
      (fun i=>actualOrdinaryAliasNoiseMode432 step pR a χ i))≤_
  rw [he]
  have h:= (actualAliasNormSqAdd432 _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left hA' (by norm_num)) (mul_le_mul_of_nonneg_left hQ (by norm_num)))
  exact h.trans_eq (by unfold actualOrdinaryNoiseNormalizedDifferenceConst432 actualX0ResidueDifferenceCap432 actualX0ResidueDisplacementCap432 δ; ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryNoiseNormalizedRightDifference432
