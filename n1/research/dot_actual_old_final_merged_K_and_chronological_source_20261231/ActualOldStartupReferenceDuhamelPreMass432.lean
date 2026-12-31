import ActualOldDuhamelReadWordExpansion432
import ActualOldFinalMergedKNestedAssignmentMass432

/-! Full chosen original Duhamel term layer BEFORE the
reference Wick assignment sum. Absolute mass is taken after
the canonical CAR of ONE chosen whole word (not after summing
distinct selected region words); actual complete original
Duhamel word reads survive separately. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (Slot N.val)]
variable (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))

/-- Actual one chosen whole region word, evaluated by the
original half-CAR exteriorization, then actual same-level
reference Wick path bank with h=1. -/
def actualOldStartupReferenceWordValue432
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read):OldInheritedExt432 N.val:=
  ∑A:Finset (SignedSlot (Slot N.val)),
    actualOutputCoefficient A (u.term.1 • actualComparisonCanonicalSymbol u.term.2) •
      actualWeightedPathVector (actualOldStartupComparisonKey432 A) W.openBank.bank W.pairBank.bank 1

theorem actualOldStartupReferenceWordSumEq432
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read)):
    actualOldStartupReferenceComparison432 W J regions=
      ((actualOldSelectedDuhamelReadWordRoster432 regions J).map
        (actualOldStartupReferenceWordValue432 W)).sum:=by
  classical
  unfold actualOldStartupReferenceComparison432
  rw [actualOldSelectedDuhamelComparison_readWordSum432]
  induction (actualOldSelectedDuhamelReadWordRoster432 regions J) with
  | nil=>simp [actualOldStartupReferenceWordValue432]
  | cons u us ih=>
    simp only [List.map_cons,List.sum_cons,map_add,add_smul,Finset.sum_add_distrib]
    rw [ih]
    rfl

def actualOldStartupReferenceWordPreMass432
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read):ℝ:=
  ∑A:Finset (SignedSlot (Slot N.val)),
    ‖actualOutputCoefficient A (u.term.1 • actualComparisonCanonicalSymbol u.term.2)‖ *
    actualWeightedPathAssignmentMass (actualOldStartupComparisonKey432 A)
      W.openBank.bank W.pairBank.bank 1

def actualOldStartupReferenceAllDuhamelPreMass432
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):ℝ:=
  ((actualOldSelectedDuhamelReadWordRoster432 R.regions J).map
    (actualOldStartupReferenceWordPreMass432 W)).sum

/-- Refine the earlier partial signed-comparison basis price:
sum the distinct original chosen Duhamel words BEFORE their
absolute comparison basis value. The whole word CAR is still
evaluated exactly; no product of independently exteriorized
regions. -/
theorem actualOldStartupReferencePreMass_le_allDuhamel432
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    actualOldStartupReferencePreMass432 W J R≤
      actualOldStartupReferenceAllDuhamelPreMass432 W J R:=by
  classical
  unfold actualOldStartupReferencePreMass432 actualOldStartupReferenceAllDuhamelPreMass432
  rw [actualOldSelectedDuhamelComparison_readWordSum432]
  induction (actualOldSelectedDuhamelReadWordRoster432 R.regions J) with
  | nil=>simp
  | cons u us ih=>
    simp only [List.map_cons,List.sum_cons,map_add]
    calc
      _≤ ∑A:Finset (SignedSlot (Slot N.val)),
        (‖actualOutputCoefficient A (u.term.1 • actualComparisonCanonicalSymbol u.term.2)‖+
          ‖actualOutputCoefficient A
             ((us.map fun t=>t.term.1 • actualComparisonCanonicalSymbol t.term.2).sum)‖) *
          actualWeightedPathAssignmentMass (actualOldStartupComparisonKey432 A)
            W.openBank.bank W.pairBank.bank 1:=by
        apply Finset.sum_le_sum
        intro A _
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by
          unfold actualWeightedPathAssignmentMass
          positivity)
      _≤ _:=by
        simp_rw [add_mul,Finset.sum_add_distrib]
        exact add_le_add_left ih _

end
end Step17Source.Occupied.Marked
