import ActualOrdinaryBareCompletedRealFiberBound432

/-! Literal actual fine alias q and site g variation in the
complex external momentum. The small perturbation is relative
to g_R=Δ_R+μ²; no division by the principal gradient. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualOrdinaryAliasRealPart432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(i:Fin 4):
    (histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l i)=
      ((histAliasMomentum step.L p l i).re:ℂ):=by
  unfold histAliasMomentum actualX0ResidueRealMomentum432
  apply Complex.ext <;> simp [Complex.div_natCast_re,Complex.div_natCast_im]

theorem actualOrdinaryComplexQRealDifference432 (z:ℂ)(hy:|z.im|≤1):
    ‖Complex.exp (Complex.I*z)-Complex.exp (Complex.I*(z.re:ℂ))‖≤2*|z.im|:=by
  have he:Complex.exp (Complex.I*z)=
      Complex.exp (Complex.I*(z.re:ℂ))*(Real.exp (-z.im):ℂ):=by
    rw [←Complex.ofReal_exp,←Complex.exp_add]
    congr 1
    rw [show z=(z.re:ℂ)+Complex.I*(z.im:ℂ) by apply Complex.ext <;> simp]
    ring_nf
    simp
  have hn:‖Complex.exp (Complex.I*(z.re:ℂ))‖=1:=by rw [Complex.norm_exp]; simp [Complex.mul_re]
  rw [he,←mul_sub_one,norm_mul,hn,one_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real]
  simpa [abs_neg] using Real.abs_exp_sub_one_le (x:=-z.im) (by simpa [abs_neg] using hy)

theorem actualOrdinaryAliasQVariation432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(i:Fin 4)(hSmall:actualX0ResidueImagSize432 p≤1):
    ‖histQ (histAliasMomentum step.L p l) i-
      histQ (histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l) i‖≤
      2*|(p i).im|/(step.L:ℝ):=by
  let k:=histAliasMomentum step.L p l
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hi:|(p i).im|≤1:=
    (Finset.single_le_sum (fun j (_:j∈Finset.univ)=>abs_nonneg (p j).im) (Finset.mem_univ i)).trans hSmall
  have him:|(k i).im|=|(p i).im|/(step.L:ℝ):=by
    dsimp [k]; rw [actualHistAliasImag432 step.L step.hL p l i,abs_div,abs_of_pos hL]
  have h1:|(k i).im|≤1:=by
    rw [him]
    apply (div_le_iff₀ hL).mpr
    have hL1:1≤(step.L:ℝ):=by exact_mod_cast (show 1≤step.L by omega)
    linarith
  unfold histQ
  rw [actualOrdinaryAliasRealPart432,sub_sub_sub_cancel_right]
  exact (actualOrdinaryComplexQRealDifference432 (k i) h1).trans_eq (by rw [him]; ring)

theorem actualOrdinaryAliasQStarVariation432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(i:Fin 4)(hSmall:actualX0ResidueImagSize432 p≤1):
    ‖histQstar (histAliasMomentum step.L p l) i-
      histQstar (histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l) i‖≤
      2*|(p i).im|/(step.L:ℝ):=by
  let k:=histAliasMomentum step.L p l
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hi:|(p i).im|≤1:=
    (Finset.single_le_sum (fun j (_:j∈Finset.univ)=>abs_nonneg (p j).im) (Finset.mem_univ i)).trans hSmall
  have him:|(k i).im|=|(p i).im|/(step.L:ℝ):=by
    dsimp [k]; rw [actualHistAliasImag432 step.L step.hL p l i,abs_div,abs_of_pos hL]
  have h1:|(-k i).im|≤1:=by
    simp only [Complex.neg_im,abs_neg,him]
    apply (div_le_iff₀ hL).mpr
    have hL1:1≤(step.L:ℝ):=by exact_mod_cast (show 1≤step.L by omega)
    linarith
  unfold histQstar histQ
  rw [Pi.neg_apply,Pi.neg_apply,actualOrdinaryAliasRealPart432,sub_sub_sub_cancel_right]
  have h:=actualOrdinaryComplexQRealDifference432 (-k i) h1
  simpa [k,Complex.neg_re,Complex.ofReal_neg,abs_neg,him,mul_div_assoc] using h

theorem actualOrdinarySiteGRelativeDifference432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(hSmall:actualX0ResidueImagSize432 p≤1):
    let k:=histAliasMomentum step.L p l
    let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
    ‖actualOrdinaryGaugeSiteSymbol432 step k-actualOrdinaryGaugeSiteSymbol432 step kR‖≤
      6*actualX0ResidueImagSize432 p*(actualOrdinaryGaugeSiteSymbol432 step kR).re:=by
  dsimp only
  let k:=histAliasMomentum step.L p l
  let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
  let δ:=actualX0ResidueImagSize432 p
  let μ:ℝ:=1/(step.L:ℝ)
  let Δ:ℝ:=(histDelta kR).re
  let g:ℝ:=Δ+μ^2
  have hkr:∀i,(kR i).im=0:=by intro i; rw [actualOrdinaryAliasRealPart432]; simp
  have hd:0≤Δ:=by unfold Δ; rw [actualHistDeltaRealNormSum432 kR hkr]; positivity
  have hμ:0<μ:=by unfold μ; positivity
  have hδ:0≤δ:=by unfold δ actualX0ResidueImagSize432; positivity
  have hq(i:Fin 4):‖histQ kR i‖≤Real.sqrt Δ:=by
    apply (Real.le_sqrt (norm_nonneg _) hd).mpr
    unfold Δ
    rw [actualHistDeltaRealNormSum432 kR hkr]
    exact Finset.single_le_sum (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  have hs(i:Fin 4):‖histQstar kR i‖≤Real.sqrt Δ:=by
    rw [actualHistQStarReal432 kR hkr,norm_star]
    exact hq i
  have ht(i:Fin 4):
      ‖histQ k i*histQstar k i-histQ kR i*histQstar kR i‖≤
        4*μ*|(p i).im|*Real.sqrt Δ+4*μ^2*|(p i).im|^2:=by
    have hA:=actualOrdinaryAliasQVariation432 step p l i hSmall
    have hB:=actualOrdinaryAliasQStarVariation432 step p l i hSmall
    have hA':‖histQ k i-histQ kR i‖≤2*μ*|(p i).im|:=by simpa [k,kR,μ,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hA
    have hB':‖histQstar k i-histQstar kR i‖≤2*μ*|(p i).im|:=by simpa [k,kR,μ,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hB
    have hC:‖histQ k i‖≤Real.sqrt Δ+2*μ*|(p i).im|:=by
      have h:=norm_add_le (histQ kR i) (histQ k i-histQ kR i)
      rw [add_sub_cancel_left] at h
      exact h.trans (add_le_add (hq i) hA')
    rw [show histQ k i*histQstar k i-histQ kR i*histQstar kR i=
        (histQ k i-histQ kR i)*histQstar kR i+
          histQ k i*(histQstar k i-histQstar kR i) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h1:=mul_le_mul hA' (hs i) (norm_nonneg _) (by positivity:0≤2*μ*|(p i).im|)
    have h2:=mul_le_mul hC hB' (norm_nonneg _) (by positivity:0≤Real.sqrt Δ+2*μ*|(p i).im|)
    linarith
  rw [actualOrdinaryGaugeSiteSymbolDelta432,actualOrdinaryGaugeSiteSymbolDelta432,add_sub_add_left_eq_sub]
  unfold histDelta
  rw [←Finset.sum_sub_distrib]
  have hsum:‖∑i:Fin 4,histQ k i*histQstar k i-histQ kR i*histQstar kR i‖≤
      4*μ*δ*Real.sqrt Δ+4*μ^2*δ^2:=by
    apply (norm_sum_le _ _).trans
    have h:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>ht i)
    simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at h
    have hSq:(∑i:Fin 4,|(p i).im|^2)≤δ^2:=by
      unfold δ actualX0ResidueImagSize432
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _=>abs_nonneg _)
    exact h.trans (by gcongr)
  have hroot:2*μ*Real.sqrt Δ≤g:=by
    unfold g
    nlinarith [sq_nonneg (μ-Real.sqrt Δ),Real.sq_sqrt hd]
  have hδ2:δ^2≤δ:=by nlinarith
  have hG:0≤g:=by unfold g; positivity
  have hre:(actualOrdinaryGaugeSiteSymbol432 step kR).re=g:=by
    rw [actualOrdinaryGaugeSiteSymbolReal432 step kR hkr,Complex.ofReal_re]
    unfold g Δ μ; ring
  change _≤6*δ*(actualOrdinaryGaugeSiteSymbol432 step kR).re
  rw [hre]
  exact hsum.trans (by nlinarith [mul_le_mul_of_nonneg_left hroot (by positivity:0≤2*δ),
    mul_le_mul_of_nonneg_left hδ2 (sq_nonneg μ),mul_nonneg hd hδ])

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinarySiteGRelativeDifference432
