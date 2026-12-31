import ActualOrdinaryL0ScalarRelative432

/-! Full literal normalized L0 complex right row. Its four
product differences are measured in the same real physical
site/fine metric, using actual tau and X sources. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

private theorem fourNormSqBound432 (a b c d:ℂ):
    ‖a+b+c+d‖^2≤4*(‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2):=by
  have h:‖a+b+c+d‖≤‖a‖+‖b‖+‖c‖+‖d‖:=
    (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
      (add_le_add_right (norm_add_le _ _) _)) _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith
    [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖a‖-‖d‖),
      sq_nonneg (‖b‖-‖c‖),sq_nonneg (‖b‖-‖d‖),sq_nonneg (‖c‖-‖d‖)])

theorem actualOrdinaryL0ScalarRelative432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(χ:ℂ)(hJ:0<step.J)
    (hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hτ:actualX0ResidueImagSize432 p≤1/12):
    let pR:=actualX0ResidueRealMomentum432 p
    actualOrdinaryAliasSiteNormSq432 step
      (actualOrdinaryL0ScalarAliasMode432 step p a χ-
        actualOrdinaryL0ScalarAliasMode432 step pR a χ)≤
      actualOrdinaryL0RelativeCost432 step.J*(actualX0ResidueImagSize432 p)^2*
        actualOrdinaryAliasJointNormSq432 step pR a χ:=by
  dsimp only
  let pR:=actualX0ResidueRealMomentum432 p
  let δ:=actualX0ResidueImagSize432 p
  let R:=fun l=>∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i
  let RR:=fun l=>∑i:Fin 4,-histQ (-(histAliasMomentum step.L pR l)) i*a l i
  let X:=actualPhysicalX0AliasMode432 step p a χ
  let XR:=actualPhysicalX0AliasMode432 step pR a χ
  let P:=fun l=>∑i:Fin 4,actualOrdinarySiteAliasTau432 step p l^i.val
  let PR:=fun l=>∑i:Fin 4,actualOrdinarySiteAliasTau432 step pR l^i.val
  let T:=fun l=>actualOrdinarySiteAliasTau432 step p l^3
  let TR:=fun l=>actualOrdinarySiteAliasTau432 step pR l^3
  let μ2:ℂ:=(1/(step.L:ℂ))^2
  let μ4:ℝ:=(1/(step.L:ℝ))^4
  let M:=actualOrdinaryAliasJointNormSq432 step pR a χ
  let S:=actualOrdinaryAliasSiteNormSq432 step
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have hμ:‖μ2‖^2=μ4:=by unfold μ2 μ4; simp [norm_pow,norm_div]; ring
  have hterm(l:HistAlias step.L):
      ‖actualOrdinaryL0ScalarAliasMode432 step p a χ l-actualOrdinaryL0ScalarAliasMode432 step pR a χ l‖^2≤
        4*(225*‖R l-RR l‖^2+204^2*δ^2*‖RR l‖^2+
          64*μ4*‖X l-XR l‖^2+144^2*δ^2*μ4*‖XR l‖^2):=by
    obtain ⟨hP,hPd,hT,hTd⟩:=actualOrdinaryTauSumRelative432 step p l hτ
    change ‖P l*R l+μ2*T l*X l-(PR l*RR l+μ2*TR l*XR l)‖^2≤_
    rw [show P l*R l+μ2*T l*X l-(PR l*RR l+μ2*TR l*XR l)=
      P l*(R l-RR l)+(P l-PR l)*RR l+μ2*T l*(X l-XR l)+μ2*(T l-TR l)*XR l by ring]
    apply (fourNormSqBound432 _ _ _ _).trans
    simp_rw [norm_mul,mul_pow,hμ]
    have hP2:=pow_le_pow_left₀ (norm_nonneg _) hP 2
    have hPd2:=pow_le_pow_left₀ (norm_nonneg _) hPd 2
    have hT2:=pow_le_pow_left₀ (norm_nonneg _) hT 2
    have hTd2:=pow_le_pow_left₀ (norm_nonneg _) hTd 2
    nlinarith [mul_le_mul_of_nonneg_right hP2 (sq_nonneg ‖R l-RR l‖),
      mul_le_mul_of_nonneg_right hPd2 (sq_nonneg ‖RR l‖),
      mul_le_mul_of_nonneg_right hT2 (by positivity:0≤μ4*‖X l-XR l‖^2),
      mul_le_mul_of_nonneg_right hTd2 (by positivity:0≤μ4*‖XR l‖^2)]
  have hsum:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>hterm l)
  simp_rw [Finset.sum_add_distrib,←Finset.mul_sum] at hsum
  have hSite:S (actualOrdinaryL0ScalarAliasMode432 step p a χ-
      actualOrdinaryL0ScalarAliasMode432 step pR a χ)≤
      4*(225*S (R-RR)+204^2*δ^2*S RR+
        64*μ4*S (X-XR)+144^2*δ^2*μ4*S XR):=by
    unfold S actualOrdinaryAliasSiteNormSq432
    simp only [Pi.sub_apply]
    have h:=mul_le_mul_of_nonneg_left hsum (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
    convert h using 1 <;> ring
  have hR:=actualOrdinaryFineTransposeRelative432 step p a (hτ.trans (by norm_num))
  have hRR:=actualOrdinaryAliasFineTransposeWeighted432 step pR a hr
  have hX:=actualX0CompleteRelativeMuBound432 step p hSmall hJ a χ
  have hXR:=actualX0CompleteRealMuBound432 step pR hr hJ a χ
  have hM:actualOrdinaryAliasWeightedFine432 step pR a≤M:=le_add_of_nonneg_right (sq_nonneg _)
  change _≤actualOrdinaryL0RelativeCost432 step.J*δ^2*M
  unfold actualOrdinaryL0RelativeCost432
  have h1:=mul_le_mul_of_nonneg_left (hR.trans (mul_le_mul_of_nonneg_left hM (by positivity))) (by norm_num:0≤(225:ℝ))
  have h2:=mul_le_mul_of_nonneg_left (hRR.trans hM) (by positivity:0≤204^2*δ^2)
  have h3:=mul_le_mul_of_nonneg_left hX (by norm_num:0≤(64:ℝ))
  have h4:=mul_le_mul_of_nonneg_left hXR (by positivity:0≤144^2*δ^2)
  exact hSite.trans (by nlinarith [h1,h2,h3,h4])

theorem actualOrdinaryL0NormalizedRightRealBound432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hJ:0<step.J):
    ActualPhysicalActionSquareBound432 (actualOrdinaryL0NormalizedRight432 step p p)
      (actualOrdinaryCompletionUpperConst432 step.J):=by
  intro v
  unfold actualOrdinaryL0NormalizedRight432
  rw [Matrix.smul_mulVec,←Matrix.mulVec_mulVec,actualOrdinaryAliasL0MatrixRead432]
  let w:=actualOrdinaryAliasMinvRoot432 step p *ᵥ v
  have h:=actualOrdinaryL0WeightedUpper432 step p (fun l i=>w (.inl(l,i))) (w (.inr ())) hr hJ
  have hn:=actualOrdinaryAliasMinvRootNorm432 step p hr v
  unfold actualOrdinaryAliasJointNormSq432 at hn
  unfold actualOrdinaryAliasSiteNormSq432 at h
  unfold actualAliasEuclideanNormSq432
  simp_rw [Pi.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_natCast,mul_pow,
    ←Finset.mul_sum]
  rw [show (step.L:ℝ)^2^2=(step.L:ℝ)^4 by ring]
  rw [hn] at h
  exact h

theorem actualOrdinaryL0NormalizedRightRelative432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hJ:0<step.J)(hSmall:actualX0ResidueDisplacementCap432 step*actualX0ResidueImagSize432 p≤1)
    (hτ:actualX0ResidueImagSize432 p≤1/12):
    let pR:=actualX0ResidueRealMomentum432 p
    ActualPhysicalActionSquareBound432
      (actualOrdinaryL0NormalizedRight432 step p pR-actualOrdinaryL0NormalizedRight432 step pR pR)
      (actualOrdinaryL0RelativeCost432 step.J*(actualX0ResidueImagSize432 p)^2):=by
  dsimp only
  intro v
  let pR:=actualX0ResidueRealMomentum432 p
  let w:=actualOrdinaryAliasMinvRoot432 step pR *ᵥ v
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  have h:=actualOrdinaryL0ScalarRelative432 step p (fun l i=>w (.inl(l,i))) (w (.inr ())) hJ hSmall hτ
  rw [actualOrdinaryAliasMinvRootNorm432 step pR hr v] at h
  unfold actualOrdinaryL0NormalizedRight432
  rw [←smul_sub,Matrix.smul_mulVec,Matrix.sub_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,
    actualOrdinaryAliasL0MatrixRead432,actualOrdinaryAliasL0MatrixRead432]
  unfold actualAliasEuclideanNormSq432
  simp_rw [Pi.smul_apply,smul_eq_mul,norm_mul,norm_pow,Complex.norm_natCast,mul_pow,
    ←Finset.mul_sum]
  rw [show (step.L:ℝ)^2^2=(step.L:ℝ)^4 by ring]
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryL0NormalizedRightRelative432
