import ActualOldNativeMerTAliasSeam432
import ActualOldNativeTUniformOldHistory432

/-! Old actual corrected T on true punctured real seam pairs.
All pole and principal nonzero receipts are from original old bare
history and its same next step. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeA0PoleSafe432(steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hpun:ActualHistoryRealPuncture432 p):
    ActualA0PoleSafe432 (actualOldDiagonalHistory432 steps) p:=
  actualA0SafeFromActualRealHistory432 _ (actualOldHistoryRealSeam432 steps hL).1
    (actualOldHistoryPrincipalSafe432 steps) (actualOldHistoryPositiveSplit432 steps hκ) p hp hpun

theorem actualOldNativeTMerReal432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hLs:1<step.L)(hκs:0<step.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hpun:ActualHistoryRealPuncture432 p)
    (l:HistAlias step.L):
    actualRegularTAlias (actualOldDiagonalHistory432 steps) step p l=
      actualOrdinaryMerT432 (actualOldDiagonalHistory432 steps) step p l:=by
  have hLo:∀s∈steps++[step],1<s.L:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hL s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hLs
  have hκo:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  have hk:ActualHistoryRealCube432 (histScale step.L p):=by
    rw [←histAliasPrincipalMomentum step.L step.hL p]
    exact actualHistoryAliasRealCube432 step.L step.hL p hp _
  have hki:=actualOldNativeA0PoleSafe432 steps hL hκ _ hk
    (actualHistoryScalePuncture432 step.L step.hL p hpun)
  have hOut:=actualOldNativeA0PoleSafe432 (steps++[step]) hLo hκo p hp hpun
  rw [actualOldNativeHistorySnoc432] at hOut
  apply actualOrdinaryMerTAllAlias432 _ step p l hκs.ne' hki.hs hki.hh hOut.hh hki.hg hOut.hg
  intro I
  unfold histF2Entry histLocalBoxPower
  apply mul_ne_zero (pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp))
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact actualHistLinePrincipalNonzero432 step.L step.hL p hp i

theorem actualOldNativeTRealAliasSeam432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hLs:1<step.L)(hκs:0<step.κ)
    (p:HistMomentum)(axis:Fin 4)
    (hp:ActualHistoryRealCube432 p)
    (hp':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 p (Pi.single axis 1)))
    (l:HistAlias step.L):
    actualRegularTAlias (actualOldDiagonalHistory432 steps) step (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l=
    actualRegularTAlias (actualOldDiagonalHistory432 steps) step p (actualHistoryAliasShift432 step.L step.hL axis l):=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
  let d:=actualHistoryAliasWrap432 step.L axis l
  have hp0:p≠0:=by
    intro h0
    have hh:=(hp' axis).2
    simp [h0,actualHistoryMomentumTranslate432,Pi.single_apply,abs_of_pos (by positivity:0<2*Real.pi)] at hh
  have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hp0
  have hpun':=actualHistoryTranslatePuncture432 p (Pi.single axis 1) hpun
  have hk:ActualHistoryRealCube432 k:=actualHistoryAliasRealCube432 step.L step.hL p hp _
  have hk':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 k d):=by
    rw [←actualHistoryAliasMomentumSeam432 step.L hLs p axis l]
    exact actualHistoryAliasRealCube432 step.L step.hL p' hp' l
  have hkpun:=actualHistoryAliasPhysicalPuncture432 step.L step.hL p hpun
    (actualHistoryAliasShift432 step.L step.hL axis l)
  have hkpun':=actualHistoryTranslatePuncture432 k d hkpun
  have hGi:=actualA0GmerWrap432 S step p axis l hpun (actualOldHistoryRealSeam432 steps hL).2
  have hHi:actualRegularHsymbol S (actualHistoryMomentumTranslate432 k d)=actualRegularHsymbol S k:=by
    by_cases hw:(l axis).val+1=step.L
    · have hd:d=Pi.single axis 1:=by
        funext j
        by_cases hj:j=axis <;> simp [d,actualHistoryAliasWrap432,Pi.single_apply,hj,hw]
      rw [hd] at hk' ⊢
      exact actualOldDiagonalHistoryRealMetricSeam432 steps hL hκ k axis hk hk'
    · have hd:d=0:=by funext j;simp [d,actualHistoryAliasWrap432,hw]
      rw [hd]
      have hz:actualHistoryMomentumTranslate432 k 0=k:=by funext j;simp [actualHistoryMomentumTranslate432]
      rw [hz]
  have hRi:=actualOldNativeMerRhoPeriod432 S k d
    (actualOldNativeA0PoleSafe432 steps hL hκ k hk hkpun)
    (actualOldNativeA0PoleSafe432 steps hL hκ _ hk' hkpun') hGi
  have hLo:∀s∈steps++[step],1<s.L:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hL s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hLs
  have hκo:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs
  have hHo:=actualOldDiagonalHistoryRealMetricSeam432 (steps++[step]) hLo hκo p axis hp hp'
  rw [actualOldNativeHistorySnoc432] at hHo
  have hGo:∀i,O.Gmer p' i=O.Gmer p i:=by
    intro i
    dsimp [O,S]
    rw [←actualOldNativeHistorySnoc432]
    exact (actualOldHistoryRealSeam432 (steps++[step]) hLo).2 p hpun axis i
  have hOut:=actualOldNativeA0PoleSafe432 (steps++[step]) hLo hκo p hp hpun
  have hOut':=actualOldNativeA0PoleSafe432 (steps++[step]) hLo hκo p' hp' hpun'
  rw [actualOldNativeHistorySnoc432] at hOut hOut'
  have hRo:=actualOldNativeMerRhoPeriod432 O p (Pi.single axis 1) hOut hOut' hGo
  rw [actualOldNativeTMerReal432 steps step hL hκ hLs hκs p' hp' hpun',
    actualOldNativeTMerReal432 steps step hL hκ hLs hκs p hp hpun]
  exact actualOldNativeMerTAliasSeam432 S step hLs p axis l hHi hGi hRi hHo hGo hRo

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTMerReal432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeTRealAliasSeam432
