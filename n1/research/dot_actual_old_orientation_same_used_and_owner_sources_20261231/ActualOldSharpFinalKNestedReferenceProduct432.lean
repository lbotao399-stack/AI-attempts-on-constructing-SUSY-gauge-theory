import ActualOldSharpFinalKAssignedReferenceSource432

/-! The WHOLE original ordered chosen final K reference product
with one external sharp mark. Complete finite reference
assignments remain per true final K key. Positive mass only
on a fixed common held chart, not factorization of law. -/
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

def actualOldSharpFinalKNestedAssigned432(η:ℝ)(z:ℂ)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    List K→OldInheritedExt432 N.val
  | []=>1
  | i::is=>∑c:ActualOldStartupKReferenceChoice432 W,
    actualOldSharpFinalKAssignedReferenceValue432 D P W η z U mark hit J R i c *
      actualOldSharpFinalKNestedAssigned432 η z U mark hit J R is

theorem actualOldSharpFinalKNestedAssignedEq432(η:ℝ)(z:ℂ)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(is:List K):
    (is.map (fun i=>actualOldSharpExternalKMultiplier432 D P η z U mark i •
      actualOldMergedKValue432 D P U (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit i)).prod=
      actualOldSharpFinalKNestedAssigned432 D P W η z U mark hit J R is:=by
  induction is with
  | nil=>rfl
  | cons i is ih=>
    rw [List.map_cons,List.prod_cons,ih,actualOldSharpFinalKAssignedReferenceSum432,Finset.sum_mul]
    rfl

def actualOldSharpFinalKNestedPreMass432(η:ℝ)(z:ℂ)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    List K→ℝ
  | []=>1
  | i::is=>∑c:ActualOldStartupKReferenceChoice432 W,
    actualExteriorL1 (actualOldSharpFinalKAssignedReferenceValue432 D P W η z U mark hit J R i c) *
      actualOldSharpFinalKNestedPreMass432 η z U mark hit J R is

theorem actualOldSharpFinalKNestedPreMassNonneg432(η:ℝ)(z:ℂ)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(is:List K):
    0≤actualOldSharpFinalKNestedPreMass432 D P W η z U mark hit J R is:=by
  induction is with
  | nil=>simp [actualOldSharpFinalKNestedPreMass432]
  | cons i is ih=>
    exact Finset.sum_nonneg (fun _ _=>mul_nonneg (actualExteriorL1_nonneg _) ih)

/-- Sum every genuine nested choice before signed sum.
Each actual final key contributes its one true numerical
preMass and external count price. No initial-owner product. -/
theorem actualOldSharpFinalKNestedPreMassBound432(η:ℝ)(z:ℂ)(hz:‖z‖≤3/2)(U:Config N.val)
    (mark:Option (K×OldPlaquetteIndex N.val))
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(is:List K):
    actualOldSharpFinalKNestedPreMass432 D P W η z U mark hit J R is≤
      (is.map (fun i=>actualOldSharpFinalKCircleCap432 D P i*
        actualOldFinalKPreMass432 D P W U hit J R i)).prod:=by
  induction is with
  | nil=>simp [actualOldSharpFinalKNestedPreMass432]
  | cons i is ih=>
    simp only [actualOldSharpFinalKNestedPreMass432,List.map_cons,List.prod_cons,←Finset.sum_mul]
    have hmass:0≤∑c:ActualOldStartupKReferenceChoice432 W,
        actualExteriorL1 (actualOldSharpFinalKAssignedReferenceValue432 D P W η z U mark hit J R i c):=
      Finset.sum_nonneg fun _ _=>actualExteriorL1_nonneg _
    have hb:=actualOldSharpFinalKAssignedReferenceMassBound432 D P W η z hz U mark hit J R i
    exact mul_le_mul hb ih
      (actualOldSharpFinalKNestedPreMassNonneg432 D P W η z U mark hit J R is)
      (hmass.trans hb)

end
end Step17Source.Occupied.Marked
