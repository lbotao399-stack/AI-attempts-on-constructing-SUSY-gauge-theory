import ActualOrdinaryPhysicalSiteComplexPerturb432

/-! Literal actual normalized site multiplier τ=μ²/g on the
same before-L small complex fibre. Relative g estimate gives
uniform denominator, τ≤2 and τ difference O(δ), including
principal harmonic. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

theorem actualOrdinarySiteComplexLower432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(hSmall:actualX0ResidueImagSize432 p≤1/12):
    let k:=histAliasMomentum step.L p l
    let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
    (actualOrdinaryGaugeSiteSymbol432 step kR).re/2≤‖actualOrdinaryGaugeSiteSymbol432 step k‖:=by
  dsimp only
  let g:=actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)
  let gr:=actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l)
  have hkr:∀i,(histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l i).im=0:=by
    intro i; rw [actualOrdinaryAliasRealPart432]; simp
  have hr:0<gr.re:=actualOrdinaryGaugeSiteSymbolRealPositive432 step _ hkr
  have hnorm:‖gr‖=gr.re:=by
    unfold gr
    rw [actualOrdinaryGaugeSiteSymbolReal432 step _ hkr]
    rw [Complex.norm_of_nonneg,Complex.ofReal_re]
    rw [actualHistDeltaRealNormSum432 _ hkr]; positivity
  have hΔ:=actualOrdinarySiteGRelativeDifference432 step p l (hSmall.trans (by norm_num))
  have h0:‖gr‖≤‖g‖+‖g-gr‖:=by
    have he:=norm_add_le g (gr-g)
    rw [add_sub_cancel_left,norm_sub_rev] at he
    exact he
  change gr.re/2≤‖g‖
  rw [hnorm] at h0
  nlinarith [hΔ,mul_le_mul_of_nonneg_right hSmall hr.le]

theorem actualOrdinarySiteTauComplexNorm432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(hSmall:actualX0ResidueImagSize432 p≤1/12):
    ‖actualOrdinarySiteAliasTau432 step p l‖≤2:=by
  let k:=histAliasMomentum step.L p l
  let kR:=histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l
  have hkr:∀i,(kR i).im=0:=by intro i; unfold kR; rw [actualOrdinaryAliasRealPart432]; simp
  have hg:0<(actualOrdinaryGaugeSiteSymbol432 step kR).re:=actualOrdinaryGaugeSiteSymbolRealPositive432 step kR hkr
  have hlow:=actualOrdinarySiteComplexLower432 step p l hSmall
  have hgr:‖actualOrdinaryGaugeSiteSymbol432 step kR‖=(actualOrdinaryGaugeSiteSymbol432 step kR).re:=by
    rw [actualOrdinaryGaugeSiteSymbolReal432 step kR hkr]
    rw [Complex.norm_of_nonneg,Complex.ofReal_re]
    rw [actualHistDeltaRealNormSum432 _ hkr]; positivity
  have hμ:=actualOrdinaryGaugeSiteSymbolNormLower432 step kR hkr
  rw [hgr] at hμ
  have hpos:0<‖actualOrdinaryGaugeSiteSymbol432 step k‖:=(div_pos hg (by norm_num)).trans_le hlow
  unfold actualOrdinarySiteAliasTau432
  rw [norm_div,norm_pow,norm_div,norm_one,Complex.norm_natCast]
  apply (div_le_iff₀ hpos).mpr
  linarith

theorem actualOrdinarySiteTauComplexDifference432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (l:HistAlias step.L)(hSmall:actualX0ResidueImagSize432 p≤1/12):
    ‖actualOrdinarySiteAliasTau432 step p l-
      actualOrdinarySiteAliasTau432 step (actualX0ResidueRealMomentum432 p) l‖≤
      12*actualX0ResidueImagSize432 p:=by
  let g:=actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L p l)
  let gr:=actualOrdinaryGaugeSiteSymbol432 step (histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l)
  let μ2:ℂ:=(1/(step.L:ℂ))^2
  have hr:∀i,(histAliasMomentum step.L (actualX0ResidueRealMomentum432 p) l i).im=0:=by
    intro i; rw [actualOrdinaryAliasRealPart432]; simp
  have hp:0<gr.re:=actualOrdinaryGaugeSiteSymbolRealPositive432 step _ hr
  have hn:‖gr‖=gr.re:=by
    unfold gr
    rw [actualOrdinaryGaugeSiteSymbolReal432 step _ hr]
    rw [Complex.norm_of_nonneg,Complex.ofReal_re]
    rw [actualHistDeltaRealNormSum432 _ hr]; positivity
  have hlow:=actualOrdinarySiteComplexLower432 step p l hSmall
  have hg0:g≠0:=norm_pos_iff.mp ((div_pos hp (by norm_num)).trans_le hlow)
  have hgr0:gr≠0:=by intro h; rw [h,Complex.zero_re] at hp; linarith
  have hΔ:=actualOrdinarySiteGRelativeDifference432 step p l (hSmall.trans (by norm_num))
  have hτ:=actualOrdinarySiteTauComplexNorm432 step p l hSmall
  change ‖μ2/g-μ2/gr‖≤_
  rw [show μ2/g-μ2/gr=(μ2/g)*((gr-g)/gr) by field_simp [hg0,hgr0]; ring]
  rw [norm_mul,norm_div,norm_sub_rev,hn]
  have hRel:‖g-gr‖/gr.re≤6*actualX0ResidueImagSize432 p:=(div_le_iff₀ hp).mpr hΔ
  calc
    _≤2*(6*actualX0ResidueImagSize432 p):=
      mul_le_mul hτ hRel (by positivity) (by norm_num)
    _=_:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinarySiteTauComplexDifference432
