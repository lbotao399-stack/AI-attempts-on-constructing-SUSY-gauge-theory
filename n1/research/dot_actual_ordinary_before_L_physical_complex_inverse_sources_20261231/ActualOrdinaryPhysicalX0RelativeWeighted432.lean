import ActualOrdinaryNoiseNormalizedRelative432

/-! Actual X relative complex cost in the same fixed reciprocal
alias basis. Fine relative phase is the exact pre-sum Schur
source. Coarse χ is one D_p^-1 frame replication, whose
phase difference is bounded with no alias multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualX0AliasCoarseDistributedRead432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (χ:ℂ)(x:Paper.Lattice (actualOrdinaryResiduePeriod432 step)):
    actualX0ResidueDistributedPhase432 step p x*
      actualPhysicalResidueSynthesis432 step.L 0 (actualX0AliasCoarseOnly432 step p χ)
        (actualA0FineResidue432 step x)=-χ:=by
  have h:=congrFun (actualPhysicalResidueSynthesisAnalysis432 step.L step.hL p (fun _=>-χ))
    (actualA0FineResidue432 step x)
  change actualPhysicalResidueSynthesis432 step.L p (actualX0AliasCoarseOnly432 step p χ)
        (actualA0FineResidue432 step x)=-χ at h
  unfold actualPhysicalResidueSynthesis432 at h ⊢
  simp_rw [actualX0ResidueAliasPhaseSplit432, mul_assoc,←Finset.mul_sum] at h
  exact h

theorem actualX0AliasCoarseDistributedDifference432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (χ:ℂ)(x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (hSmall:actualX0ResidueImagSize432 p≤1):
    ‖actualPhysicalResidueSynthesis432 step.L 0 (actualX0AliasCoarseOnly432 step p χ)
        (actualA0FineResidue432 step x)-
      actualPhysicalResidueSynthesis432 step.L 0
        (actualX0AliasCoarseOnly432 step (actualX0ResidueRealMomentum432 p) χ)
        (actualA0FineResidue432 step x)‖≤
      2*actualX0ResidueImagSize432 p*‖χ‖:=by
  let k:=fun i=>((actualOrdinaryStationaryOffset step.L x i:ℝ)/(step.L:ℝ))
  let z:ℂ:=∑i:Fin 4,p i*(k i:ℂ)
  have hk(i:Fin 4):|k i|≤1:=by
    have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
    have hm:=Nat.mod_lt (x i).val step.hL
    unfold k actualOrdinaryStationaryOffset
    rw [abs_div,abs_of_pos hL]
    exact (div_le_iff₀ hL).mpr (by
      exact_mod_cast (show |((x i).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ) by omega))
  have hIm:|z.im|≤actualX0ResidueImagSize432 p:=by
    unfold z actualX0ResidueImagSize432
    rw [Complex.im_sum]
    simp_rw [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    apply (abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hk i)
  have hPhase:actualX0ResidueDistributedPhase432 step p x=Complex.exp (Complex.I*z):=by
    unfold actualX0ResidueDistributedPhase432 z k
    push_cast
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have hPhaseR:actualX0ResidueDistributedPhase432 step (actualX0ResidueRealMomentum432 p) x=
      Complex.exp (Complex.I*(z.re:ℂ)):=by
    unfold actualX0ResidueDistributedPhase432 actualX0ResidueRealMomentum432 z k
    push_cast
    congr 1
    rw [Complex.re_sum,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]; ring
  have hs:=actualX0AliasCoarseDistributedRead432 step p χ x
  have hsR:=actualX0AliasCoarseDistributedRead432 step (actualX0ResidueRealMomentum432 p) χ x
  rw [hPhase] at hs
  rw [hPhaseR] at hsR
  have h0:Complex.exp (Complex.I*z)≠0:=Complex.exp_ne_zero _
  have hR0:Complex.exp (Complex.I*(z.re:ℂ))≠0:=Complex.exp_ne_zero _
  have he:actualPhysicalResidueSynthesis432 step.L 0 (actualX0AliasCoarseOnly432 step p χ)
      (actualA0FineResidue432 step x)=Complex.exp (-Complex.I*z)*(-χ):=by
    apply (mul_left_cancel₀ h0)
    rw [hs,←mul_assoc,←Complex.exp_add]
    simp
  have heR:actualPhysicalResidueSynthesis432 step.L 0
      (actualX0AliasCoarseOnly432 step (actualX0ResidueRealMomentum432 p) χ)
      (actualA0FineResidue432 step x)=Complex.exp (-Complex.I*(z.re:ℂ))*(-χ):=by
    apply (mul_left_cancel₀ hR0)
    rw [hsR,←mul_assoc,←Complex.exp_add]
    simp
  rw [he,heR,←sub_mul,norm_mul,norm_neg]
  have hQ:=actualOrdinaryComplexQRealDifference432 (-z) (by simp [Complex.neg_im,abs_neg]; exact hIm.trans hSmall)
  have hh:‖Complex.exp (-Complex.I*z)-Complex.exp (-Complex.I*(z.re:ℂ))‖≤
      2*actualX0ResidueImagSize432 p:=by
    exact (by simpa [Complex.neg_re,Complex.neg_im,Complex.ofReal_neg,abs_neg,mul_neg,neg_mul] using hQ).trans
      (mul_le_mul_of_nonneg_left hIm (by norm_num))
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

theorem actualX0AliasCoarseDifferenceNorm432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (χ:ℂ)(hSmall:actualX0ResidueImagSize432 p≤1):
    (∑l:HistAlias step.L,‖actualX0AliasCoarseOnly432 step p χ l-
      actualX0AliasCoarseOnly432 step (actualX0ResidueRealMomentum432 p) χ l‖^2)≤
      4*(actualX0ResidueImagSize432 p)^2*‖χ‖^2:=by
  let d:=actualX0AliasCoarseOnly432 step p χ-
    actualX0AliasCoarseOnly432 step (actualX0ResidueRealMomentum432 p) χ
  have hs:=Finset.sum_le_sum (fun x (_:x∈Finset.univ)=>pow_le_pow_left₀ (norm_nonneg _)
    (actualX0AliasCoarseDistributedDifference432 step p χ x hSmall) 2)
  change (∑x:Paper.Lattice (actualOrdinaryResiduePeriod432 step),
    ‖actualPhysicalResidueSynthesis432 step.L 0 d (actualA0FineResidue432 step x)‖^2)≤_ at hs
  rw [actualX0PhysicalResidueParseval432] at hs
  have hCard:Fintype.card (Paper.Lattice (actualOrdinaryResiduePeriod432 step))=step.L^4:=by
    simp [Paper.Lattice,actualOrdinaryResiduePeriod432,Fintype.card_fun]
  have hL:0<(step.L:ℝ)^4:=by positivity
  simp [Finset.sum_const,hCard,nsmul_eq_mul] at hs
  apply le_of_mul_le_mul_left _ hL
  convert hs using 1 <;> simp [d,Pi.sub_apply] <;> ring

theorem actualX0AliasFineRelativeMuWeighted432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hJ:0<step.J)(a:HistAlias step.L→Fin 4→ℂ):
    (1/(step.L:ℝ))^4*actualOrdinaryAliasSiteNormSq432 step
      (actualPhysicalX0AliasMode432 step p a 0-
        actualPhysicalX0AliasMode432 step (actualX0ResidueRealMomentum432 p) a 0)≤
      (actualX0ResidueDifferenceCap432 step p)^2*actualX0AliasBeforeLConst432 step.J*
        actualOrdinaryAliasWeightedFine432 step (actualX0ResidueRealMomentum432 p) a:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  let pR:=actualX0ResidueRealMomentum432 p
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have hS:=actualX0AliasComplexDifferenceSchur432 step p hSmall hJ a
  have hC:=actualX0AliasSchurBeforeL432 step
  have hA:(step.L:ℝ)^2*(∑l:HistAlias step.L,∑i:Fin 4,‖a l i‖^2)≤actualOrdinaryAliasWeightedFine432 step pR a:=by
    unfold actualOrdinaryAliasWeightedFine432
    simp_rw [actualOrdinaryAliasPotentialNormSq432,Complex.normSq_eq_norm_sq]
    have hterm:∀l:HistAlias step.L,(1/(step.L:ℝ))^2*(∑i:Fin 4,‖a l i‖^2)≤
      ((histDelta (histAliasMomentum step.L pR l)).re+(1/(step.L:ℝ))^2)*(∑i:Fin 4,‖a l i‖^2):=by
      intro l
      have hk:∀i,(histAliasMomentum step.L pR l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
      have hd:0≤(histDelta (histAliasMomentum step.L pR l)).re:=by rw [actualHistDeltaRealNormSum432 _ hk]; positivity
      exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun i _=>sq_nonneg _))
    have hs:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>hterm l)
    rw [←Finset.mul_sum] at hs
    have h:=mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
    convert h using 1 <;> field_simp [hL.ne'] <;> ring
  unfold actualOrdinaryAliasSiteNormSq432
  simp only [Pi.sub_apply]
  have hμ:(1/(step.L:ℝ))^4*(step.L:ℝ)^4=1:=by field_simp [hL.ne']; ring
  rw [←mul_assoc,hμ,one_mul]
  refine hS.trans ?_
  have hs:=mul_le_mul_of_nonneg_right hC
    (Finset.sum_nonneg (fun l _=>Finset.sum_nonneg (fun i _=>sq_nonneg ‖a l i‖)))
  have ht:=mul_le_mul_of_nonneg_left hs (sq_nonneg (actualX0ResidueDifferenceCap432 step p))
  have h:=mul_le_mul_of_nonneg_left hA (by unfold actualX0AliasBeforeLConst432; positivity:
    0≤(actualX0ResidueDifferenceCap432 step p)^2*actualX0AliasBeforeLConst432 step.J)
  nlinarith [ht,h]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0AliasFineRelativeMuWeighted432
