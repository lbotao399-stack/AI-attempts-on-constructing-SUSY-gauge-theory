import ActualOldNativeTRealAliasSeam432
import ActualOldNativeMfCellSeamFromAliases432
import ActualOldNativeFstarUniformAnalytic432
import ActualOldUniformTAliasReality432
import ActualHistoryComplexSeamCore432

/-! Actual Fstar real seam is a complete alias reindex of the
true T metric Gram; dual equals true Hermitian on this real
section. Both outgoing metric factors and D1 noise are the
same original periodic source. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix Matrix.Norms.Elementwise

theorem actualOldNativeFstarUniformRealSeam432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hA:ActualHistUniformAdmission432 J steps)
    (hOdd:step.L%2=1)(hL:3≤step.L)(κmin:ℝ)(hmin:0<κmin)
    (hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (p:HistMomentum)(axis:Fin 4)
    (hp:ActualHistoryNumericalCube432 p)(hp':ActualHistoryNumericalCube432 (actualHistoryMomentumTranslate432 p (Pi.single axis 1)))
    (hr:∀i,(p i).im=0):
    actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step row
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step row p:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hrr:∀i,(p' i).im=0:=by intro i;simp [p',actualHistoryMomentumTranslate432,hr i]
  have hpR:ActualHistoryRealCube432 p:=actualHistoryRealCompactInsideCube432 _ (actualOldNumericalRealCompact432 p hp hr)
  have hpR':ActualHistoryRealCube432 p':=actualHistoryRealCompactInsideCube432 _ (actualOldNumericalRealCompact432 p' hp' hrr)
  have hLo:∀s∈steps,1<s.L:=by
    intro s hs
    have hh:=(actualHistAdmissionWidths432 J steps hA s hs).2.1
    omega
  have hκo:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hLs:1<step.L:=by omega
  have hκs':0<step.κ:=hmin.trans_le hκs
  have hT(l:HistAlias step.L):actualRegularTAlias S step p' l=
    actualRegularTAlias S step p (actualHistoryAliasShift432 step.L step.hL axis l):=
    actualOldNativeTRealAliasSeam432 steps step hLo hκo hLs hκs' p axis hpR hpR' l
  have hD(l:HistAlias step.L):actualRegularTAliasDual S step p' l=
    actualRegularTAliasDual S step p (actualHistoryAliasShift432 step.L step.hL axis l):=by
    rw [actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκs p' hp' hrr l,
      actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκs p hp hr _,hT l]
  have hHi(l:HistAlias step.L):actualModifiedHinv S row.σfine (histAliasMomentum step.L p' l)=
    actualModifiedHinv S row.σfine (histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)):=by
    let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
    let d:=actualHistoryAliasWrap432 step.L axis l
    have hk:ActualHistoryRealCube432 k:=actualHistoryAliasRealCube432 step.L step.hL p hpR _
    have hk':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 k d):=by
      rw [←actualHistoryAliasMomentumSeam432 step.L hLs p axis l]
      exact actualHistoryAliasRealCube432 step.L step.hL p' hpR' l
    have hH:actualRegularHsymbol S (actualHistoryMomentumTranslate432 k d)=actualRegularHsymbol S k:=by
      by_cases hw:(l axis).val+1=step.L
      · have hd:d=Pi.single axis 1:=by
          funext j
          by_cases hj:j=axis <;> simp [d,actualHistoryAliasWrap432,Pi.single_apply,hj,hw]
        rw [hd] at hk' ⊢
        exact actualOldDiagonalHistoryRealMetricSeam432 steps hLo hκo k axis hk hk'
      · have hd:d=0:=by funext j;simp [d,actualHistoryAliasWrap432,hw]
        rw [hd]
        have hz:actualHistoryMomentumTranslate432 k 0=k:=by funext j;simp [actualHistoryMomentumTranslate432]
        rw [hz]
    rw [actualHistoryAliasMomentumSeam432 step.L hLs p axis l]
    exact actualOldNativeModifiedInvSeam432 S row.σfine k d hH
  have hGram:actualTMetricGram S step row p'=actualTMetricGram S step row p:=by
    let f:=fun l:HistAlias step.L=>actualRegularTAliasDual S step p l*
      actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)*actualRegularTAlias S step p l
    unfold actualTMetricGram
    apply congrArg (fun X:Matrix HistTwo HistTwo ℂ=>(step.L:ℂ)^4 • X)
    calc
      _=∑l:HistAlias step.L,f (actualHistoryAliasShift432 step.L step.hL axis l):=by
        apply Finset.sum_congr rfl
        intro l _
        dsimp [f]
        rw [hD l,hHi l,hT l]
      _=∑l:HistAlias step.L,f l:=(actualHistoryAliasShift432 step.L step.hL axis).sum_comp f
  have hWall:∀s∈steps++[step],1<s.L:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hLo s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hLs
  have hκall:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκo s hs
    · have h:s=step:=by simpa using hs
      subst s;exact hκs'
  have hHo:=actualOldDiagonalHistoryRealMetricSeam432 (steps++[step]) hWall hκall p axis hpR hpR'
  rw [actualOldNativeHistorySnoc432] at hHo
  have hInvO:=actualOldNativeModifiedInvSeam432 O row.σout p (Pi.single axis 1) hHo
  have hModO:=actualModifiedHistoryHSeamFromRegular432 O row.σout p (Pi.single axis 1) hHo
  unfold actualOrdinaryFstar actualOrdinaryZstar
  dsimp only
  rw [hModO,hInvO,hGram,actualOldNativeD1Period432,actualOldNativeD1starPeriod432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFstarUniformRealSeam432
