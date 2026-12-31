import ActualOldStartupMergedKReferenceSource432
import ActualOldPhysicalAssignmentPullReadEq432

/-! Literal same-level original Startup K reference restoration:
retain each actual chosen comparison basis and each actual Wick
assignment before summing. No independent owner factorization. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open OriginalActualThreeListOpenPairPaths851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section

variable {K Out:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)(O:PathMatrix K Out)(C:PathMatrix K K)
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI : ∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j

theorem actualWeightedPathVector_eq_assignedSum432 (h:ℝ):
    actualWeightedPathVector key O C h=
      ∑ d:ActualPhysicalAssignment key O C,actualPathAssignmentVector key O C h d:=by
  classical
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out (actualWeightedPathVector key O C h)=
    actualOutputCoefficient out (∑ d:ActualPhysicalAssignment key O C,
      actualPathAssignmentVector key O C h d)
  rw [actualWeightedPathVector,generatedActualVector_coeff]
  simp only [map_sum,actualPathAssignmentVector_coeff]

variable {N:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]

abbrev ActualOldStartupReferenceAssignment432
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
    (A:Finset (SignedSlot (Slot N.val))):=
  ActualPhysicalAssignment (actualOldStartupComparisonKey432 A)
    W.openBank.bank W.pairBank.bank

def actualOldStartupReferenceAssignedValue432
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (A:Finset (SignedSlot (Slot N.val)))
    (d:ActualOldStartupReferenceAssignment432 W A):OldInheritedExt432 N.val:=
  (Complex.exp R.compulsoryExponent.sum *
    (R.selectedDifferenceExponent.map (fun F=>Complex.exp F-1)).prod *
    R.originalDivisor *
    actualOutputCoefficient A (actualOldSelectedDuhamelComparison432 R.regions J)) •
      actualPathAssignmentVector (actualOldStartupComparisonKey432 A)
        W.openBank.bank W.pairBank.bank 1 d

/-- Actual whole K source decomposed before the signed sum of
comparison basis / reference assignments. The scalar compensation
and original copy divisor multiply exactly once. -/
theorem actualOldStartupMergedKBase_eq_assignedSum432
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    actualOldStartupMergedKBase432 W J R=
      ∑A:Finset (SignedSlot (Slot N.val)),
        ∑d:ActualOldStartupReferenceAssignment432 W A,
          actualOldStartupReferenceAssignedValue432 W J R A d:=by
  classical
  unfold actualOldStartupMergedKBase432 actualOldStartupReferenceComparison432
    actualOldStartupReferenceAssignedValue432
  simp_rw [actualWeightedPathVector_eq_assignedSum432,Finset.smul_sum,smul_smul]

/-- All structural comparison slots and attached scalar/region
read support retained even when Ward/Wick deletes a pair. -/
def actualOldStartupReferenceAssignedReads432
    (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))
    (R:ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (slotRead:ActualSlots (Slot N.val)→List Read)
    (outRead:SignedSlot (Slot N.val)→List Read)
    (A:Finset (SignedSlot (Slot N.val)))
    (d:ActualOldStartupReferenceAssignment432 W A):List Read:=
  actualOldStartupMergedKBeforeWickReads432 R++
    actualPhysicalAssignmentReads432 (actualOldStartupComparisonKey432 A)
      W.openBank.bank W.pairBank.bank W.openBank.reads W.pairBank.reads
      slotRead outRead d

end
end Step17Source.Occupied.Marked
