import ActualOldStartupReferenceDuhamelPreMass432

/-! Literal old Startup chosen nested FINAL K reference record:
one actual Duhamel term in each original whole region,
one canonical comparison basis of that whole word, and one
actual reference Wick assignment. This is the source for
positive assignment-level hull pricing; scalar factors and
the existing collar are still central and undivided. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualRecordPathAssignments851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read K:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))][LinearOrder (Slot N.val)]
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (W:ActualOldStartupReferenceWick432 (N:=N)(Read:=Read))

local instance (A:Finset (SignedSlot (Slot N.val))):
    Fintype (ActualOldStartupReferenceAssignment432 W A):=by
  let key:=actualOldStartupComparisonKey432 A
  let O:=W.openBank.bank
  let C:=W.pairBank.bank
  letI (i:Fin _):Fintype (OpenOccurrence key O i):=by
    letI : ∀out:SignedSlot (Slot N.val),Fintype (O.Path (key i) out):=
      fun out=>O.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:ActualSlots (Slot N.val)):Fintype (C.Path (key i) j):=
    C.finite (key i) j
  unfold ActualOldStartupReferenceAssignment432 ActualPhysicalAssignment
  infer_instance

/-- Actual full final K assigned contribution before all
three distinct signed sums (chosen region word, canonical
comparison basis, selected Wick paths). The coefficient of
one whole CAR word is grouped exactly as original Regions. -/
def actualOldFinalKFullAssignedValue432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (i:K)(u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (A:Finset (SignedSlot (Slot N.val)))
    (d:ActualOldStartupReferenceAssignment432 W A):OldInheritedExt432 N.val:=
  (actualOldFinalKSelectedCollar432 D P U hit i *
    Complex.exp (R i).compulsoryExponent.sum *
    ((R i).selectedDifferenceExponent.map (fun F=>Complex.exp F-1)).prod *
    (R i).originalDivisor *
    actualOutputCoefficient A (u.term.1 • actualComparisonCanonicalSymbol u.term.2)) •
      actualPathAssignmentVector (actualOldStartupComparisonKey432 A)
        W.openBank.bank W.pairBank.bank 1 d

/-- Exact full K numerical exterior reconstructed from the
original ordered selected region-word roster and true
reference choices, with the one existing collar scalar. -/
theorem actualOldFinalKFullAssignedSumEq432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):
    actualOldMergedKValue432 D P U (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit i=
      ((actualOldSelectedDuhamelReadWordRoster432 (R i).regions J).map
        (fun u=>∑A:Finset (SignedSlot (Slot N.val)),
          ∑d:ActualOldStartupReferenceAssignment432 W A,
            actualOldFinalKFullAssignedValue432 D P W U hit R i u A d)).sum:=by
  classical
  change actualOldFinalKSelectedCollar432 D P U hit i • actualOldStartupMergedKBase432 W J (R i)=_
  unfold actualOldStartupMergedKBase432
  rw [actualOldStartupReferenceWordSumEq432]
  induction (actualOldSelectedDuhamelReadWordRoster432 (R i).regions J) with
  | nil=>simp
  | cons u us ih=>
    simp only [List.map_cons,List.sum_cons,smul_add]
    rw [ih]
    congr 1
    simp_rw [actualOldStartupReferenceWordValue432,actualWeightedPathVector_eq_assignedSum432,
      Finset.smul_sum,actualOldFinalKFullAssignedValue432,smul_smul]
    simp only [mul_assoc]

/-- The complete raw/repair/negative/explicit smooth guard
supports of the true selected role, selected original word's
actual both-hybrid Duhamel/ad reads, and actual Wick slot
reads. The collar's own raw read roster remains separately
in the original final merged K owner record. -/
def actualOldFinalKFullAssignedReads432
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (i:K)(u:ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (slotRead:ActualSlots (Slot N.val)→List Read)
    (outRead:SignedSlot (Slot N.val)→List Read)
    (A:Finset (SignedSlot (Slot N.val)))
    (d:ActualOldStartupReferenceAssignment432 W A):List Read:=
  (R i).completeReads++u.reads++
    actualPhysicalAssignmentReads432 (actualOldStartupComparisonKey432 A)
      W.openBank.bank W.pairBank.bank W.openBank.reads W.pairBank.reads
      slotRead outRead d

def actualOldFinalKFullDuhamelPreMass432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):ℝ:=
  ‖actualOldFinalKSelectedCollar432 D P U hit i *
    Complex.exp (R i).compulsoryExponent.sum *
    ((R i).selectedDifferenceExponent.map (fun F=>Complex.exp F-1)).prod *
    (R i).originalDivisor‖ *
    actualOldStartupReferenceAllDuhamelPreMass432 W J (R i)

theorem actualOldFinalKPreMass_le_fullDuhamel432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):
    actualOldFinalKPreMass432 D P W U hit J R i≤
      actualOldFinalKFullDuhamelPreMass432 D P W U hit J R i:=by
  unfold actualOldFinalKPreMass432 actualOldFinalKFullDuhamelPreMass432
  exact mul_le_mul_of_nonneg_left (actualOldStartupReferencePreMass_le_allDuhamel432 W J (R i))
    (norm_nonneg _)

end
end Step17Source.Occupied.Marked
