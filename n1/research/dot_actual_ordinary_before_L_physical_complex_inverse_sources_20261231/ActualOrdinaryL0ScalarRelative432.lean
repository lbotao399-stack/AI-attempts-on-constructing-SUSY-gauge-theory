import ActualOrdinaryX0CompleteRelative432

/-! Actual complex L0 scalar alias row variation. Four literal
T powers, signed fine transpose, and one μ² T³ X. Product
difference is evaluated on the same fixed real M weights. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualOrdinaryL0RelativeCost432 (J:ℕ):ℝ:=
  4*(900+204^2+64*actualX0CompleteDiffCost432 J+144^2*actualX0CompleteRealCost432 J)

private theorem actualTauPowDifferenceSmall432 (a b:ℂ)(δ:ℝ)
    (ha:‖a‖≤2)(hb:‖b‖≤1)(hd:‖a-b‖≤12*δ)(hδ:0≤δ):
    ∀n:Fin 4,‖a^n.val-b^n.val‖≤(if n=0 then 0 else if n=1 then 12 else if n=2 then 48 else 144)*δ:=by
  intro n
  fin_cases n
  · simp
  · simpa using hd
  · have he:a^2-b^2=(a-b)*(a+b):=by ring
    rw [show (2:Fin 4).val=2 from rfl]
    simp only [Fin.isValue,show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,if_false,if_true,rfl]
    rw [he,norm_mul]
    have hsum:‖a+b‖≤3:=(norm_add_le _ _).trans (by linarith)
    exact (mul_le_mul hd hsum (norm_nonneg _) (by positivity)).trans (by linarith)
  · have he:a^3-b^3=(a-b)*(a^2+a*b+b^2):=by ring
    rw [show (3:Fin 4).val=3 from rfl]
    simp only [Fin.isValue,show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,
      show (3:Fin 4)≠2 by decide,if_false]
    rw [he,norm_mul]
    have hsum:‖a^2+a*b+b^2‖≤7:=by
      apply (norm_add_le _ _).trans
      apply (add_le_add_right (norm_add_le _ _) _).trans
      rw [norm_pow,norm_mul,norm_pow]
      nlinarith [pow_le_pow_left₀ (norm_nonneg a) ha 2,pow_le_pow_left₀ (norm_nonneg b) hb 2,
        mul_le_mul ha hb (norm_nonneg b) (by norm_num:0≤(2:ℝ))]
    exact (mul_le_mul hd hsum (norm_nonneg _) (by positivity)).trans (by linarith)

theorem actualOrdinaryTauSumRelative432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(hSmall:actualX0ResidueImagSize432 p≤1/12):
    let τ:=actualOrdinarySiteAliasTau432 step p l
    let τR:=actualOrdinarySiteAliasTau432 step (actualX0ResidueRealMomentum432 p) l
    ‖∑i:Fin 4,τ^i.val‖≤15 ∧
      ‖(∑i:Fin 4,τ^i.val)-(∑i:Fin 4,τR^i.val)‖≤204*actualX0ResidueImagSize432 p ∧
      ‖τ^3‖≤8 ∧ ‖τ^3-τR^3‖≤144*actualX0ResidueImagSize432 p:=by
  dsimp only
  let τ:=actualOrdinarySiteAliasTau432 step p l
  let τR:=actualOrdinarySiteAliasTau432 step (actualX0ResidueRealMomentum432 p) l
  let δ:=actualX0ResidueImagSize432 p
  have ha:=actualOrdinarySiteTauComplexNorm432 step p l hSmall
  have hb:=actualOrdinarySiteTauNormLeOne432 step (actualX0ResidueRealMomentum432 p) l (by intro i; simp [actualX0ResidueRealMomentum432])
  have hd:=actualOrdinarySiteTauComplexDifference432 step p l hSmall
  have hδ:0≤δ:=by unfold δ actualX0ResidueImagSize432; positivity
  have hp:=actualTauPowDifferenceSmall432 τ τR δ ha hb hd hδ
  refine ⟨?_,?_,?_,?_⟩
  · apply (norm_sum_le _ _).trans
    simp_rw [norm_pow]
    exact (Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) ha i.val)).trans_eq
      (by norm_num [Fin.sum_univ_four])
  · rw [←Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _=>hp i)).trans_eq
      (by norm_num [Fin.sum_univ_four]; ring))
  · rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 3).trans_eq (by norm_num)
  · simpa using hp (3:Fin 4)

theorem actualOrdinaryFineTransposeRelative432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (a:HistAlias step.L→Fin 4→ℂ)(hSmall:actualX0ResidueImagSize432 p≤1):
    let pR:=actualX0ResidueRealMomentum432 p
    let R:=fun l=>∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i
    let RR:=fun l=>∑i:Fin 4,-histQ (-(histAliasMomentum step.L pR l)) i*a l i
    actualOrdinaryAliasSiteNormSq432 step (R-RR)≤
      4*(actualX0ResidueImagSize432 p)^2*actualOrdinaryAliasWeightedFine432 step pR a:=by
  dsimp only
  let pR:=actualX0ResidueRealMomentum432 p
  let δ:=actualX0ResidueImagSize432 p
  have hL:0<(step.L:ℝ):=by positivity
  have hr:∀i,(pR i).im=0:=by intro i; simp [pR,actualX0ResidueRealMomentum432]
  unfold actualOrdinaryAliasSiteNormSq432 actualOrdinaryAliasWeightedFine432
  have hterm(l:HistAlias step.L):
      ‖(∑i:Fin 4,-histQ (-(histAliasMomentum step.L p l)) i*a l i)-
        (∑i:Fin 4,-histQ (-(histAliasMomentum step.L pR l)) i*a l i)‖^2≤
        4*δ^2*(((histDelta (histAliasMomentum step.L pR l)).re+(1/(step.L:ℝ))^2)*
          actualOrdinaryAliasPotentialNormSq432 (a l)):=by
    rw [←Finset.sum_sub_distrib]
    simp_rw [←sub_mul,norm_neg]
    let d:=fun i=>-histQ (-(histAliasMomentum step.L p l)) i+
      histQ (-(histAliasMomentum step.L pR l)) i
    have h0:‖∑i:Fin 4,d i*a l i‖≤∑i:Fin 4,‖d i‖*‖a l i‖:=by simpa [norm_mul] using norm_sum_le _ _
    have hCS:(∑i:Fin 4,‖d i‖*‖a l i‖)^2≤(∑i:Fin 4,‖d i‖^2)*(∑i:Fin 4,‖a l i‖^2):=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun i _=>sq_nonneg _) (fun i _=>sq_nonneg _) (fun i _=>by ring_nf)
    have hD:(∑i:Fin 4,‖d i‖^2)≤4*δ^2*(1/(step.L:ℝ))^2:=by
      calc
        _≤∑i:Fin 4,(2*|(p i).im|/(step.L:ℝ))^2:=by
          apply Finset.sum_le_sum
          intro i _
          apply pow_le_pow_left₀ (norm_nonneg _)
          unfold d
          rw [←neg_sub,norm_neg]
          exact actualOrdinaryAliasQStarVariation432 step p l i hSmall
        _=4*(∑i:Fin 4,|(p i).im|^2)*(1/(step.L:ℝ))^2:=by
          simp_rw [div_pow,mul_pow,←Finset.mul_sum,←Finset.sum_div]
          ring
        _≤_:=by
          unfold δ actualX0ResidueImagSize432
          gcongr
          exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _=>abs_nonneg _)
    have hk:∀i,(histAliasMomentum step.L pR l i).im=0:=by intro i; simp [histAliasMomentum,Complex.div_natCast_im,hr]
    have hD0:0≤(histDelta (histAliasMomentum step.L pR l)).re:=by rw [actualHistDeltaRealNormSum432 _ hk]; positivity
    unfold actualOrdinaryAliasPotentialNormSq432
    simp_rw [Complex.normSq_eq_norm_sq]
    exact ((pow_le_pow_left₀ (norm_nonneg _) h0 2).trans hCS).trans
      ((mul_le_mul_of_nonneg_right hD (Finset.sum_nonneg (fun i _=>sq_nonneg _))).trans
        (by nlinarith [mul_nonneg hD0 (mul_nonneg (sq_nonneg δ) (Finset.sum_nonneg (fun i _=>sq_nonneg ‖a l i‖)))]))
  simp only [Pi.sub_apply]
  have hs:=Finset.sum_le_sum (fun l (_:l∈Finset.univ)=>hterm l)
  simp_rw [←Finset.mul_sum] at hs
  have h:=mul_le_mul_of_nonneg_left hs (by positivity:(0:ℝ)≤(step.L:ℝ)^4)
  convert h using 1 <;> ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryFineTransposeRelative432
