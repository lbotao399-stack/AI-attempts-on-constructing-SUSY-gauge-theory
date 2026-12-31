import ActualOrdinaryA0MeromorphicReality432
import ActualOrdinaryA0HarmonicPhysical432

/-! Actual real physical A0 cell symbol equals the restricted
complex source. Reality at harmonic uses literal regular rows. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators

theorem actualA0ComplexCellPhaseConj432 (p:HistMomentum)(r:LiftVector)
    (hp:∀i,(p i).im=0):
    actualA0ComplexCellPhase432 (-p) r=star (actualA0ComplexCellPhase432 p r):=by
  unfold actualA0ComplexCellPhase432
  change Complex.exp (Complex.I*(∑i:Fin 4,(-p) i*(r i:ℂ)))=
    (starRingEnd ℂ) (Complex.exp (Complex.I*(∑i:Fin 4,p i*(r i:ℂ))))
  rw [←Complex.exp_conj,map_mul,Complex.conj_I,map_sum]
  congr 1
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,mul_neg,neg_mul]
  apply congrArg (fun z:ℂ=>-(Complex.I*z))
  apply Finset.sum_congr rfl
  intro i _
  have h:(starRingEnd ℂ) (p i)=p i:=by apply Complex.ext <;> simp [hp i]
  rw [map_mul,h]
  simp

theorem actualA0RegularAliasReality432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(hκ:0<step.κ)(hJ:0<step.J)
    (hNorm:PoleNormalizedAtZero S)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)(hEven:ActualHistoryEvenSplit432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L):
    actualRegularA0Alias S step (-p) (actualOrdinaryNegativeAlias step l)=
      (actualRegularA0Alias S step p l).map star:=by
  by_cases hz:p=0
  · subst p
    simp only [neg_zero]
    let l0:=histPrincipalAlias step.L step.hL
    let E:=actualOrdinaryNegativeAliasEquiv432 step
    have hp:E l0=l0:=actualOrdinaryNegativeAliasPrincipal432 step hodd
    have hP:actualRegularA0Alias S step 0 l0=
        (1/(step.L:ℂ)) • (1:Matrix (Fin 4) (Fin 4) ℂ):=by
      unfold actualRegularA0Alias
      rw [if_pos rfl]
      exact actualA0PrincipalAtZero S step hNorm
    have hN (u:HistAlias step.L)(hu:u≠l0):actualRegularA0Alias S step 0 u=0:=by
      unfold actualRegularA0Alias
      rw [if_neg hu]
      exact (actualNonprincipalHarmonicZero_fromLiteralBox S step hJ u hu).1
    change actualRegularA0Alias S step 0 (E l)=_
    by_cases hl:l=l0
    · rw [hl,hp,hP]
      ext i j
      by_cases h:i=j <;> simp [Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,h]
    · have hn:E l≠l0:=fun he=>hl (E.injective (he.trans hp.symm))
      rw [hN l hl,hN (E l) hn]
      ext i j
      simp
  · have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hz
    have hp':ActualHistoryRealCube432 (-p):=actualHistoryRealCubeNeg432 p hp
    have hpun':=actualHistoryRealCubePunctureOfNonzero432 (-p) hp' (neg_ne_zero.mpr hz)
    rw [actualA0RegularSplitFromReal432 S step hκ hPole hPr hPos p hp hpun l,
      actualA0RegularSplitFromReal432 S step hκ hPole hPr hPos (-p) hp' hpun']
    exact actualA0MerSplitReality432 S step hodd hκ p l hp hpun hPole hPos hEven

theorem actualA0ComplexCellReality432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hodd:step.L%2=1)(hκ:0<step.κ)(hJ:0<step.J)
    (hNorm:PoleNormalizedAtZero S)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)(hEven:ActualHistoryEvenSplit432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(r:LiftVector):
    actualA0ComplexCellSymbol432 S step r (-p)=
      (actualA0ComplexCellSymbol432 S step r p).map star:=by
  let E:=actualOrdinaryNegativeAliasEquiv432 step
  ext i j
  simp only [actualA0ComplexCellSymbol432,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,star_sum,star_mul']
  rw [←Equiv.sum_comp E (fun l=>actualA0ComplexCellPhase432 (histAliasMomentum step.L (-p) l) r * actualRegularA0Alias S step (-p) l i j)]
  apply Finset.sum_congr rfl
  intro l _
  change actualA0ComplexCellPhase432 (histAliasMomentum step.L (-p) (actualOrdinaryNegativeAlias step l)) r *
    actualRegularA0Alias S step (-p) (actualOrdinaryNegativeAlias step l) i j = _
  rw [actualOrdinaryNegativeAliasMomentum step hodd p l,
    actualA0ComplexCellPhaseConj432 _ r
      (fun i=>(actualHistoryAliasRealCube432 step.L step.hL p hp l i).1)]
  rw [show actualRegularA0Alias S step (-p) (actualOrdinaryNegativeAlias step l) i j=
      star (actualRegularA0Alias S step p l i j) from
      congrFun (congrFun (actualA0RegularAliasReality432 S step hodd hκ hJ hNorm
        hPole hPr hPos hEven p hp l) i) j]


end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0ComplexCellReality432
