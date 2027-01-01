import ActualOldUniformModifiedMetric432
import ActualHistoryRealFundamentalReindex432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
theorem actualOldHistoryPartialCenterHSeam432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (S:Finset (Fin 4))(p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualRegularHsymbol (actualOldDiagonalHistory432 steps) (actualHistoryPartialRealCenter432 S p)=
      actualRegularHsymbol (actualOldDiagonalHistory432 steps) p:=by
  classical
  induction S using Finset.induction_on with
  | empty=>rfl
  | @insert i S hi ih=>
    let q:=actualHistoryPartialRealCenter432 S p
    let q':=actualHistoryPartialRealCenter432 (insert i S) p
    have hq:=actualHistoryPartialRealCenterRealCube432 S p hr hx
    have hq':=actualHistoryPartialRealCenterRealCube432 (insert i S) p hr hx
    change actualRegularHsymbol (actualOldDiagonalHistory432 steps) q' = _
    apply Eq.trans _ ih
    by_cases h:Real.pi<(p i).re
    · have he:actualHistoryMomentumTranslate432 q' (Pi.single i 1)=q:=by
        funext j
        by_cases hj:j=i
        · subst j
          simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,hi,
            actualHistoryMomentumTranslate432,Pi.single_apply]
        · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
      have hh:=actualOldDiagonalHistoryRealMetricSeam432 steps hL hκ q' i hq' (he.symm ▸ hq)
      rw [he] at hh
      exact hh.symm
    · by_cases h':(p i).re< -Real.pi
      · have he:actualHistoryMomentumTranslate432 q (Pi.single i 1)=q':=by
          funext j
          by_cases hj:j=i
          · subst j
            simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi,
              actualHistoryMomentumTranslate432,Pi.single_apply]
          · simp [q,q',actualHistoryPartialRealCenter432,hj,actualHistoryMomentumTranslate432,Pi.single_apply]
        have hh:=actualOldDiagonalHistoryRealMetricSeam432 steps hL hκ q i hq (he.symm ▸ hq')
        rw [he] at hh
        exact hh
      · have he:q'=q:=by
          funext j
          by_cases hj:j=i
          · subst j; simp [q,q',actualHistoryPartialRealCenter432,actualHistRealCentered432,h,h',hi]
          · simp [q,q',actualHistoryPartialRealCenter432,hj]
        rw [he]

theorem actualOldHistoryRealCenterH432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualRegularHsymbol (actualOldDiagonalHistory432 steps) (actualHistoryRealCenter432 p)=
      actualRegularHsymbol (actualOldDiagonalHistory432 steps) p:=
  actualOldHistoryPartialCenterHSeam432 steps hL hκ Finset.univ p hr hx

theorem actualOldHistoryRealCenterModifiedH432 (steps:List ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(σ:ℝ)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualModifiedH (actualOldDiagonalHistory432 steps) σ (actualHistoryRealCenter432 p)=
      actualModifiedH (actualOldDiagonalHistory432 steps) σ p:=by
  unfold actualModifiedH actualModifiedHinv
  rw [actualOldHistoryRealCenterH432 steps hL hκ p hr hx,
    actualHistoryRealCenterTranslate432 p,actualHistDnextPeriod432,actualHistDnextStarPeriod432]


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldHistoryRealCenterModifiedH432
