import ActualOldPhysicalAssignmentPullReadEq432
import ActualPathAssignmentPostWickMass432

/-! Actual selected path assignment transport, not just
pulling the new numerical coefficients back to an old type.
The original open target, send partner and accept masks
survive the exact same-shape physical label equivalence.
Then the full exterior assigned vector is equal under
complete chosen actual reads. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open XuGap.ActualWickGeneratedBase851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickRecordDecoration851 XuGap.ActualWickOrderedRecords851
open XuGap.ActualGeneratedPathRow851 XuGap.ActualOrderedPathProduct851
open scoped BigOperators
noncomputable section
variable {K Out Read:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)
variable {O O':PathMatrix K Out}{C C':PathMatrix K K}
variable {o:ActualPathReadRegistry432 O Read}{o':ActualPathReadRegistry432 O' Read}
variable {c:ActualPathReadRegistry432 C Read}{c':ActualPathReadRegistry432 C' Read}
variable {agree:Read→Prop}

local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI:∀out:Out,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C.Path (key i) j):=C.finite (key i) j
local instance (i:Fin n):Fintype (OpenOccurrence key O' i):=by
  letI:∀out:Out,Fintype (O'.Path (key i) out):=fun out=>O'.finite (key i) out
  infer_instance
local instance (i:Fin n)(j:K):Fintype (C'.Path (key i) j):=C'.finite (key i) j

def actualPhysicalAssignedSlotTransport432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)(i:Fin n):
    SlotChoice (O:=fun k=>OpenOccurrence key O k) (P:=fun k j=>C.Path (key k) (key j)) i→
      SlotChoice (O:=fun k=>OpenOccurrence key O' k) (P:=fun k j=>C'.Path (key k) (key j)) i
  | .inl p=>.inl ⟨p.1,ho.shape (key i) p.1 p.2⟩
  | .inr (.inl p)=>.inr (.inl ⟨p.1,hc.shape (key i) (key p.1) p.2⟩)
  | .inr (.inr u)=>.inr (.inr u)

def actualPhysicalAssignmentTransport432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)
    (d:ActualPhysicalAssignment key O C):ActualPhysicalAssignment key O' C':=
  fun i=>actualPhysicalAssignedSlotTransport432 key ho hc i (d i)

/-- Both original record decoration and exact assigned
physical kernel agree. No change of target or partner and
no assumption on any unchosen matrix path coefficient. -/
theorem actualPhysicalAssignmentTransportVectorEq432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)
    (slotRead:K→List Read)(outRead:Out→List Read)
    (d:ActualPhysicalAssignment key O C)(h:ℝ)
    (hr:∀e∈actualPhysicalAssignmentReads432 key O C o c slotRead outRead d,agree e):
    actualPathAssignmentVector key O C h d=
      actualPathAssignmentVector key O' C' h (actualPhysicalAssignmentTransport432 key ho hc d):=by
  classical
  apply (actualOutputBasis (O:=Out)).repr.injective
  ext out
  change actualOutputCoefficient out (actualPathAssignmentVector key O C h d)=
    actualOutputCoefficient out
      (actualPathAssignmentVector key O' C' h (actualPhysicalAssignmentTransport432 key ho hc d))
  rw [actualPathAssignmentVector_coeff,actualPathAssignmentVector_coeff]
  unfold generatedActualPayload
  apply Finset.sum_congr rfl
  intro t ht
  unfold actualRecordPathRead
  apply congrArg (fun V=>actualOutputCoefficient out (t.sign • V))
  apply congrArg (actualOrderedProduct n)
  funext i
  have hi:∀e∈actualAssignedSlotReadList432 key O C o c slotRead outRead i (d i),agree e:=by
    intro e he
    apply hr
    exact List.mem_flatMap.mpr ⟨i,by simp,he⟩
  rcases hd:d i with p|⟨p|p⟩
  · have hp:=ho.coeff (key i) p.1 p.2 (fun e he=>hi e (by
      simp [actualAssignedSlotReadList432,hd,he]))
    simp [actualPhysicalAssignmentTransport432,actualPhysicalAssignedSlotTransport432,hd,
      markedSlotValue,generatedSlotDecoration,actualPathChoiceKey,assignedTrueKernel,
      openCoefficient,hp]
  · have hp:=hc.coeff (key i) (key p.1) p.2 (fun e he=>hi e (by
      simp [actualAssignedSlotReadList432,hd,he]))
    simp [actualPhysicalAssignmentTransport432,actualPhysicalAssignedSlotTransport432,hd,
      markedSlotValue,generatedSlotDecoration,actualPathChoiceKey,assignedTrueKernel,
      pairCoefficient,hp]
  · simp [actualPhysicalAssignmentTransport432,actualPhysicalAssignedSlotTransport432,hd,
      markedSlotValue,generatedSlotDecoration,actualPathChoiceKey,assignedTrueKernel]

end
end Step17Source.Occupied.Marked
