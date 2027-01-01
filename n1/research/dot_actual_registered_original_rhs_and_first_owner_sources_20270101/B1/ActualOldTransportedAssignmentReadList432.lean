import ActualOldPhysicalAssignmentPullTransportVector432

/-! Actual chosen physical assignment read list is invariant
under exact common path label transport. Numerical values
may differ; complete read labels and target endpoints fixed.
This permits pregraph attachment from W0 and local numerical
read from actual W z without extra independent support. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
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

theorem actualOldTransportedAssignmentReadList432
    (ho:ActualFinitePathReadAgreement432 o o' agree)
    (hc:ActualFinitePathReadAgreement432 c c' agree)
    (slotRead:K→List Read)(outRead:Out→List Read)
    (d:ActualPhysicalAssignment key O C):
    actualPhysicalAssignmentReads432 key O' C' o' c' slotRead outRead
      (actualPhysicalAssignmentTransport432 key ho hc d)=
    actualPhysicalAssignmentReads432 key O C o c slotRead outRead d:=by
  unfold actualPhysicalAssignmentReads432
  apply List.flatMap_congr_left
  intro i hi
  rcases hd:d i with p|⟨p|p⟩
  · simp only [actualPhysicalAssignmentTransport432,actualPhysicalAssignedSlotTransport432,hd,
      actualAssignedSlotReadList432]
    rw [←ho.reads]
  · simp only [actualPhysicalAssignmentTransport432,actualPhysicalAssignedSlotTransport432,hd,
      actualAssignedSlotReadList432]
    rw [←hc.reads]
  · simp [actualPhysicalAssignmentTransport432,actualPhysicalAssignedSlotTransport432,hd,
      actualAssignedSlotReadList432]

end
end Step17Source.Occupied.Marked
