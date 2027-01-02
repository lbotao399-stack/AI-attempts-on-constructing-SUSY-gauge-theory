import Step05ActualNativeOriginalProjectionOrigin432
import ActualOldOrdinaryHistoryPhysicalEndLiteral432

/-! Actual first principal fine alias and coarse projection at the
lifted zero momentum, the same old band and same history AF/AG. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped BigOperators Matrix
noncomputable section

theorem actualFirstSpinFinePrincipalRow432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep) (i:Fin 4) (q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinaryHistoryFineBandAlias432 s tail 0 (histPrincipalAlias s.L s.hL,i) q =
      if q=(histPrincipalAlias s.L s.hL,i) ∧ (2 ≤ i.val) then 1 else 0 := by
  classical
  rcases q with ⟨l,j⟩
  unfold actualOldOrdinaryHistoryFineBandAlias432 actualOldOrdinaryCellAliasBandDiagonal432
  by_cases h:l=histPrincipalAlias s.L s.hL
  · subst l
    have h0 : histScale s.L 0 = (0:HistMomentum) := by funext x; simp [histScale]
    simp only [if_pos rfl,histAliasPrincipalMomentum,h0,
      rawTopNativeOriginalProjectionChiralOrigin432]
    fin_cases i <;> fin_cases j <;>
      norm_num [actualOldOrdinaryPaperGammaFive432,Matrix.one_apply]
  · rw [if_neg (Ne.symm h)]
    simp [h]

theorem actualFirstSpinFinePrincipalCol432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep) (i:Fin 4) (q:ActualOldOrdinaryFineSpin432 s.L) :
    actualOldOrdinaryHistoryFineBandAlias432 s tail 0 q (histPrincipalAlias s.L s.hL,i) =
      if q=(histPrincipalAlias s.L s.hL,i) ∧ (2 ≤ i.val) then 1 else 0 := by
  classical
  rcases q with ⟨l,j⟩
  unfold actualOldOrdinaryHistoryFineBandAlias432 actualOldOrdinaryCellAliasBandDiagonal432
  by_cases h:l=histPrincipalAlias s.L s.hL
  · subst l
    have h0 : histScale s.L 0 = (0:HistMomentum) := by funext x; simp [histScale]
    simp only [if_pos rfl,histAliasPrincipalMomentum,h0,
      rawTopNativeOriginalProjectionChiralOrigin432]
    fin_cases i <;> fin_cases j <;>
      norm_num [actualOldOrdinaryPaperGammaFive432,Matrix.one_apply]
  · rw [if_neg h]
    simp [h]

theorem actualFirstSpinCoarseMinus432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep) (i j:Fin 4) :
    actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0 i j =
      if j=i ∧ (2 ≤ i.val) then 1 else 0 := by
  rw [rawTopNativeOriginalProjectionChiralOrigin432]
  fin_cases i <;> fin_cases j <;>
    norm_num [actualOldOrdinaryPaperGammaFive432,Matrix.one_apply]

theorem actualFirstSpinCoarsePlus432 (s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep) (i j:Fin 4) :
    ((1:Matrix (Fin 4) (Fin 4) ℂ)-
      actualOldOrdinaryVariableSpinProjectionLiteral432 (s::tail) 0) i j =
      if j=i ∧ (i.val < 2) then 1 else 0 := by
  rw [rawTopNativeOriginalProjectionChiralOrigin432]
  fin_cases i <;> fin_cases j <;>
    norm_num [actualOldOrdinaryPaperGammaFive432,Matrix.one_apply]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSpinFinePrincipalRow432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinFinePrincipalCol432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinCoarseMinus432
#print axioms Step17Source.Occupied.Marked.actualFirstSpinCoarsePlus432
