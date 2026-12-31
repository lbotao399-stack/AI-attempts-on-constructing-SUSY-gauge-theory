import ActualOldSharpStartupFinalKHeldHalo432
import ActualOldFinalMergedKNestedAssignmentMass432

/-! Original actual selected SAME-level K reference
assignment, multiplied by one external sharp marker.
The original PHYSICAL Ward collar replacement hit is
unchanged, and is a distinct parameter from the sharp
external derivative. No extra law or per-owner split. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualWickOrderedRecords851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read K:Type}[DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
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

def actualOldSharpExternalKMultiplier432(η:ℝ)(z:ℂ)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))(i:K):ℂ:=
  match mark with
  | none=>actualOldSharpComplexFinalKScalar432 D P η z U i
  | some (j,p)=>if i=j then actualOldSharpComplexFinalKMarkedScalar432 D P η z U i p
      else actualOldSharpComplexFinalKScalar432 D P η z U i

def actualOldSharpFinalKAssignedReferenceValue432(η:ℝ)(z:ℂ)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (i:K)(c:ActualOldStartupKReferenceChoice432 W):OldInheritedExt432 N.val:=
  actualOldSharpExternalKMultiplier432 D P η z U mark i •
    actualOldFinalKReferenceAssignedValue432 D P W U hit J R i c

theorem actualOldSharpFinalKAssignedReferenceSum432(η:ℝ)(z:ℂ)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):
    actualOldSharpExternalKMultiplier432 D P η z U mark i •
      actualOldMergedKValue432 D P U
        (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit i=
      ∑c:ActualOldStartupKReferenceChoice432 W,
        actualOldSharpFinalKAssignedReferenceValue432 D P W η z U mark hit J R i c:=by
  rw [actualOldFinalKValue_eq_referenceChoiceSum432,Finset.smul_sum]
  rfl

theorem actualOldSharpExternalKMultiplierBound432(η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)
    (U:Config N.val)(mark:Option (K×OldPlaquetteIndex N.val))(i:K):
    ‖actualOldSharpExternalKMultiplier432 D P η z U mark i‖≤
      actualOldSharpFinalKCircleCap432 D P i:=by
  cases mark with
  | none=>exact actualOldSharpComplexFinalKScalarBound432 D P η z hz U i
  | some q=>
    rcases q with ⟨j,p⟩
    unfold actualOldSharpExternalKMultiplier432
    split
    · exact actualOldSharpComplexFinalKMarkedBound432 D P η z hz U i p
    · exact actualOldSharpComplexFinalKScalarBound432 D P η z hz U i

theorem actualOldSharpFinalKAssignedReferenceBasisBound432
    (η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (i:K)(c:ActualOldStartupKReferenceChoice432 W)(A:Finset (SignedSlot (Slot N.val))):
    ‖actualOutputCoefficient A
      (actualOldSharpFinalKAssignedReferenceValue432 D P W η z U mark hit J R i c)‖≤
      actualOldSharpFinalKCircleCap432 D P i*
        ‖actualOutputCoefficient A (actualOldFinalKReferenceAssignedValue432 D P W U hit J R i c)‖:=by
  unfold actualOldSharpFinalKAssignedReferenceValue432
  rw [actualOutputCoefficient_smul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (actualOldSharpExternalKMultiplierBound432 D P η z hz U mark i) (norm_nonneg _)

/-- Exact all-target mass of all genuine chosen reference
assignments at fixed actual final K. A positive inequality
before signed sum, retaining the original same hit and
all original compulsory/collar/Duhamel/graph roles once. -/
theorem actualOldSharpFinalKAssignedReferenceMassBound432
    (η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):
    (∑c:ActualOldStartupKReferenceChoice432 W,
      actualExteriorL1 (actualOldSharpFinalKAssignedReferenceValue432 D P W η z U mark hit J R i c))≤
      actualOldSharpFinalKCircleCap432 D P i*actualOldFinalKPreMass432 D P W U hit J R i:=by
  unfold actualOldSharpFinalKAssignedReferenceValue432
  simp_rw [Step17Source.Occupied.HardTwo.actualExteriorL1_smul']
  rw [←Finset.mul_sum,actualOldFinalKAssignedMassEq432]
  exact mul_le_mul_of_nonneg_right
    (actualOldSharpExternalKMultiplierBound432 D P η z hz U mark i)
    (by rw [←actualOldFinalKAssignedMassEq432];exact Finset.sum_nonneg fun _ _=>actualExteriorL1_nonneg _)

end
end Step17Source.Occupied.Marked
