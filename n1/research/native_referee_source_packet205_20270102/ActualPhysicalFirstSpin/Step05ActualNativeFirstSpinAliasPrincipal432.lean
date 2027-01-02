import ActualOrdinaryAliasRootZero432
import ActualOldOrdinaryVariableAliasTransferBounds432

/-! Literal centered spin column at zero lifted momentum for the actual
first uniform ordered box draws. This is alias zero, not a physical AP
zero mode. Arbitrary actual m=s.J-1≥1. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section

theorem actualFirstSpinAliasAtZero432 (s : ActualOrdinaryHistoryStep)
    (hm : 1≤s.J-1) (l : HistAlias s.L) :
    actualOldOrdinaryVariableAliasT432 s.L (s.J-1) 0 l =
      if l = histPrincipalAlias s.L s.hL then
        ((Real.sqrt (s.L:ℝ):ℝ):ℂ)⁻¹ else 0 := by
  classical
  unfold actualOldOrdinaryVariableAliasT432
  by_cases h : l = histPrincipalAlias s.L s.hL
  · subst l
    have h0 : histScale s.L 0 = (0:HistMomentum) := by funext i; simp [histScale]
    rw [if_pos rfl,histAliasPrincipalMomentum,h0,histBox_zero s.L s.hL]
    simp
  · rw [if_neg h,(actualNonprincipalBoxZero s l h).1,zero_pow (by omega)]
    simp

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstSpinAliasAtZero432
