import ActualOldStartupReferenceChosenAssignment432
import ActualOldFinalMergedKMemberFiber432

/-! Expand the original selected FINAL K product into nested
actual same-level reference choices, without factoring any
merged K into initial owners. Each nested K term has its
one existing undivided collar replacement coefficient and
its complete original reference assignment before the next
chronological old-basis coefficient is extracted. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualRecordPathAssignments851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read K:Type}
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

abbrev ActualOldStartupKReferenceChoice432:=
  Σ A:Finset (SignedSlot (Slot N.val)),ActualOldStartupReferenceAssignment432 W A

/-- The single selected final K's central collar coefficient.
It is not independently repeated for each initial owner. -/
def actualOldFinalKSelectedCollar432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))(i:K):ℂ:=
  match hit with
  | none=>actualOldMergedKCollarScalar432 D P U i
  | some (A,p,v)=>if A∈P.members i ∧ p∈actualOldMergedKCollarRoster432 D (P.members i) then
      v*∏q∈(actualOldMergedKCollarRoster432 D (P.members i)).erase p,
        actualOldCollarFactor432 q U
    else actualOldMergedKCollarScalar432 D P U i

def actualOldFinalKReferenceAssignedValue432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))
    (i:K)(c:ActualOldStartupKReferenceChoice432 W):OldInheritedExt432 N.val:=
  actualOldFinalKSelectedCollar432 D P U hit i •
    actualOldStartupReferenceAssignedValue432 W J (R i) c.1 c.2

theorem actualOldFinalKValue_eq_referenceChoiceSum432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(i:K):
    actualOldMergedKValue432 D P U (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit i=
      ∑c:ActualOldStartupKReferenceChoice432 W,
        actualOldFinalKReferenceAssignedValue432 D P W U hit J R i c:=by
  classical
  change actualOldFinalKSelectedCollar432 D P U hit i • actualOldStartupMergedKBase432 W J (R i)=_
  rw [actualOldStartupMergedKBase_eq_assignedSum432]
  rw [Fintype.sum_sigma]
  simp_rw [actualOldFinalKReferenceAssignedValue432,Finset.smul_sum]

/-- Recursive finite source of all choices in the ORIGINAL
ordered K list. Lists preserve the whole exterior product
order; no commutation of noncentral K factors. -/
def actualOldFinalKAssignedProduct432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    List K→OldInheritedExt432 N.val
  | []=>1
  | i::is=>∑c:ActualOldStartupKReferenceChoice432 W,
    actualOldFinalKReferenceAssignedValue432 D P W U hit J R i c *
      actualOldFinalKAssignedProduct432 U hit J R is

theorem actualOldFinalKOrderedProductAssignedEq432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read))(is:List K):
    (is.map (actualOldMergedKValue432 D P U
      (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit)).prod=
      actualOldFinalKAssignedProduct432 D P W U hit J R is:=by
  classical
  induction is with
  | nil=>rfl
  | cons i is ih=>
    rw [List.map_cons,List.prod_cons,ih,actualOldFinalKValue_eq_referenceChoiceSum432,
      Finset.sum_mul]
    rfl

theorem actualOldFinalKProductAssignedEq432(U:Config N.val)
    (hit:Option (D.Owner432×OldPlaquetteIndex N.val×ℂ))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)
    (R:K→ActualOldStartupMergedBaseRoles432 (N:=N)(Read:=Read)):
    actualOldMergedKProduct432 D P U (fun i=>actualOldStartupMergedKBase432 W J (R i)) hit=
      actualOldFinalKAssignedProduct432 D P W U hit J R P.keys:=
  actualOldFinalKOrderedProductAssignedEq432 D P W U hit J R P.keys

end
end Step17Source.Occupied.Marked
