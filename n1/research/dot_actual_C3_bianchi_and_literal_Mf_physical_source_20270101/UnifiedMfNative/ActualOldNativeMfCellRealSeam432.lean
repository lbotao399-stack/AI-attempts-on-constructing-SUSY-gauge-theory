import ActualOldNativeMfCellSeamFromAliases432
import ActualOldNativeTRealAliasSeam432

/-! Direct literal M_f cell real seam for actual old history,
including the outgoing J dual at the *negative* translated momentum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeMfCellRealSeam432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (hLs:1<step.L)(hκs:0<step.κ)
    (r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)(p:HistMomentum)(axis:Fin 4)
    (hp:ActualHistoryRealCube432 p)
    (hp':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 p (Pi.single axis 1))):
    actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row r
      (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOrdinaryMfCell (actualOldDiagonalHistory432 steps) step row r p:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  apply actualOldNativeMfCellSeamFromAliases432 S step row hLs r p axis
  · exact actualOldNativeTRealAliasSeam432 steps step hL hκ hLs hκs p axis hp hp'
  · intro l
    let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
    let d:=actualHistoryAliasWrap432 step.L axis l
    have hk:ActualHistoryRealCube432 k:=actualHistoryAliasRealCube432 step.L step.hL p hp _
    have hk':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 k d):=by
      rw [←actualHistoryAliasMomentumSeam432 step.L hLs p axis l]
      exact actualHistoryAliasRealCube432 step.L step.hL p' hp' l
    change actualRegularHsymbol S (actualHistoryMomentumTranslate432 k d)=actualRegularHsymbol S k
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
  · have hLo:∀s∈steps++[step],1<s.L:=by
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
    have hneg:actualHistoryMomentumTranslate432 (-p') (Pi.single axis 1)= -p:=by
      funext i
      simp [p',actualHistoryMomentumTranslate432]
    have hNegP:=actualHistoryRealCubeNeg432 p hp
    have hNegP':=actualHistoryRealCubeNeg432 p' hp'
    have h:=actualOldDiagonalHistoryRealMetricSeam432 (steps++[step]) hLo hκo (-p') axis hNegP'
      (hneg.symm ▸ hNegP)
    rw [hneg,actualOldNativeHistorySnoc432] at h
    exact h.symm

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellRealSeam432
