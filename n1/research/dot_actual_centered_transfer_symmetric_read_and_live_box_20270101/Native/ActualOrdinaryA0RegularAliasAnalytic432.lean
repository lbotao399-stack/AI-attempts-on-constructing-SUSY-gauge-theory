import ActualOrdinaryA0RegularFactorsAnalytic432

/-! Full literal regular A0 aliases analytic, including harmonic,
from actual real-history pole and nonprincipal data. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise

theorem actualRegularA0AliasAnalyticAt432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (h0:ActualHistoryPoleAnalyticAt432 S (histScale step.L p))
    (hA:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      ActualHistoryPoleAnalyticAt432 S (histAliasMomentum step.L p l))
    (hD:∀l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      S.s (histAliasMomentum step.L p l)≠0)
    (hm:ActualHistoryPoleAnalyticAt432 (actualOrdinaryPoleStep S step) (-p))
    (hb:(actualOrdinaryPoleStep S step).b p*(actualOrdinaryPoleStep S step).b (-p)≠0)
    (ha:∀i,(actualOrdinaryPoleStep S step).a p i≠0)
    (hg:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hh:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hv:histVregular S step p≠0)
    (hbox:histLocalBoxPower step (histScale step.L p)≠0):
    AnalyticAt ℂ (fun q=>actualRegularA0Alias S step q l) p:=by
  let O:=actualOrdinaryPoleStep S step
  have hO:=actualOrdinaryPoleStepAnalyticAt432 S step p h0 hA hD
  have hH:=actualRegularHistoryHscalarAnalyticAt432 O p hO hm hb ha hg
  have hV:=actualA0VregularAnalyticAt432 S step p h0 hA hD
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hG (i:Fin 4):AnalyticAt ℂ (fun q=>O.Ghat q i) p:=
    actualHistoryGhatAnalyticAt432 O p hO i
  have hEnd (j:Fin 4):AnalyticAt ℂ (fun q=>histQstar q j/
      (O.Ghat q j*actualRegularHscalar O q)) p:=
    (actualHistQStarAnalyticAt432 j p).div ((hG j).mul hH) (mul_ne_zero (hg j) hh)
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases hl:l=histPrincipalAlias step.L step.hL
  · subst l
    let k:=histScale step.L p
    have hk:=actualHistScaleAnalyticAt432 step.L p
    have hB:AnalyticAt ℂ (fun q=>histLocalBoxPower step (histScale step.L q)) p:=
      ((actualHistBoxAnalyticAt432 step.L k).comp hk).pow step.J
    have hR:=actualA0OneStepRAnalyticAt432 S step p i hA hD
    have hSh:=actualA0ShAnalyticAt432 S step p hA hD
    have hx:AnalyticAt ℂ (fun q=>(histOneStepRemainder S step q i/O.Ghat q i-
      histSh S step q/((step.L:ℂ)^2*histVregular S step q))/
      histLocalBoxPower step (histScale step.L q)) p:=
      ((hR.div (hG i) (hg i)).sub
        (hSh.div (analyticAt_const.mul hV) (mul_ne_zero (pow_ne_zero _ hL) hv))).div hB hbox
    have hz:AnalyticAt ℂ (fun q=>histQ (histScale step.L q) i*
      ((histOneStepRemainder S step q i/O.Ghat q i-
        histSh S step q/((step.L:ℂ)^2*histVregular S step q))/
        histLocalBoxPower step (histScale step.L q))*
      (histQstar q j/(O.Ghat q j*actualRegularHscalar O q))) p:=
      ((AnalyticAt.comp (g:=fun q=>histQ q i) (f:=histScale step.L) (actualHistQAnalyticAt432 i k) hk).mul hx).mul (hEnd j)
    have hd:AnalyticAt ℂ (fun q=>S.Ghat (histScale step.L q) i*
      histFilterStar step.L step.J (histScale step.L q) i/
      ((step.L:ℂ)^2*O.Ghat q i)) p:=
      ((AnalyticAt.comp (g:=fun q=>S.Ghat q i) (f:=histScale step.L) (actualHistoryGhatAnalyticAt432 S k h0 i) hk).mul
        (AnalyticAt.comp (g:=fun q=>histFilterStar step.L step.J q i) (f:=histScale step.L) (actualHistFilterStarAnalyticAt432 step.L step.J i k) hk)).div
        (analyticAt_const.mul (hG i)) (mul_ne_zero (pow_ne_zero _ hL) (hg i))
    by_cases hij:i=j
    · convert hd.add hz using 1
      funext q
      simp only [actualRegularA0Alias,if_pos rfl,if_true,actualA0PrincipalSymbol,if_pos hij,Pi.add_apply,mul_div_assoc,O]
    · simpa only [actualRegularA0Alias,if_pos rfl,if_true,actualA0PrincipalSymbol,if_neg hij,zero_add,
        mul_div_assoc,O] using hz
  · let k:=histAliasMomentum step.L p l
    have hk:=actualHistAliasAnalyticAt432 step.L l p
    have hmemb:l∈Finset.univ.erase (histPrincipalAlias step.L step.hL):=
      Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩
    have hB:AnalyticAt ℂ (fun q=>histLocalBoxPower step (-(histAliasMomentum step.L q l))) p:=
      (AnalyticAt.comp (g:=histBox step.L) (f:=fun q=> -histAliasMomentum step.L q l) (actualHistBoxAnalyticAt432 step.L (-k)) hk.neg).pow step.J
    have hM:AnalyticAt ℂ (fun q=>histMeanGmer S (histAliasMomentum step.L q l)) p := AnalyticAt.comp (g:=histMeanGmer S) (f:=fun q=>histAliasMomentum step.L q l) (actualA0MeanGmerAnalyticAt432 S k (hA l hmemb) (hD l hmemb)) hk
    have hGi:AnalyticAt ℂ (fun q=>S.Gmer (histAliasMomentum step.L q l) i) p:=
      AnalyticAt.comp (g:=fun q=>S.Gmer q i) (f:=fun q=>histAliasMomentum step.L q l) (actualHistoryGmerAnalyticAt432 S k (hA l hmemb) (hD l hmemb) i) hk
    have h1:AnalyticAt ℂ (fun q=>histMeanGmer S (histAliasMomentum step.L q l)/
      ((step.L:ℂ)^2*histVregular S step q)-
      S.Gmer (histAliasMomentum step.L q l) i*
      histLine step.L (histAliasMomentum step.L q l) i*
      histLine step.L (-(histAliasMomentum step.L q l)) i/
      ((step.L:ℂ)^4*O.Ghat q i)) p:=
      (hM.div (analyticAt_const.mul hV) (mul_ne_zero (pow_ne_zero _ hL) hv)).sub
      (((hGi.mul (AnalyticAt.comp (g:=fun q=>histLine step.L q i) (f:=fun q=>histAliasMomentum step.L q l) (actualHistLineAnalyticAt432 step.L i k) hk)).mul
        (AnalyticAt.comp (g:=fun q=>histLine step.L q i) (f:=fun q=> -histAliasMomentum step.L q l) (actualHistLineAnalyticAt432 step.L i (-k)) hk.neg)).div
        (analyticAt_const.mul (hG i)) (mul_ne_zero (pow_ne_zero _ hL) (hg i)))
    have hz:AnalyticAt ℂ (fun q=>histQ (histAliasMomentum step.L q l) i*
      histLocalBoxPower step (-(histAliasMomentum step.L q l))*
      (histMeanGmer S (histAliasMomentum step.L q l)/((step.L:ℂ)^2*histVregular S step q)-
       S.Gmer (histAliasMomentum step.L q l) i*histLine step.L (histAliasMomentum step.L q l) i*
       histLine step.L (-(histAliasMomentum step.L q l)) i/((step.L:ℂ)^4*O.Ghat q i))*
      (histQstar q j/(O.Ghat q j*actualRegularHscalar O q))) p:=
      (((AnalyticAt.comp (g:=fun q=>histQ q i) (f:=fun q=>histAliasMomentum step.L q l) (actualHistQAnalyticAt432 i k) hk).mul hB).mul h1).mul (hEnd j)
    have hd:AnalyticAt ℂ (fun q=>S.Gmer (histAliasMomentum step.L q l) i*
      histFilterStar step.L step.J (histAliasMomentum step.L q l) i*O.s q/
      ((step.L:ℂ)^4*O.Ghat q i)) p:=
      ((hGi.mul (AnalyticAt.comp (g:=fun q=>histFilterStar step.L step.J q i) (f:=fun q=>histAliasMomentum step.L q l) (actualHistFilterStarAnalyticAt432 step.L step.J i k) hk)).mul hO.s).div
        (analyticAt_const.mul (hG i)) (mul_ne_zero (pow_ne_zero _ hL) (hg i))
    by_cases hij:i=j
    · convert hd.add hz using 1
      funext q
      simp only [actualRegularA0Alias,if_neg hl,actualA0NonprincipalSymbol,if_pos hij,Pi.add_apply,mul_div_assoc,O]
    · simpa only [actualRegularA0Alias,if_neg hl,actualA0NonprincipalSymbol,if_neg hij,
        zero_add,mul_div_assoc,O] using hz

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualRegularA0AliasAnalyticAt432
