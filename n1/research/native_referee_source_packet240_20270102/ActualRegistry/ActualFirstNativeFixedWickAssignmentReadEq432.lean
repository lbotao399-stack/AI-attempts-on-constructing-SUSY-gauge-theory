import ActualFirstNativeHeldFixedPathReadEq432
import OriginalActualSignedWickAssignmentRead851
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedComponentIntegrated851 XuGap.ActualSignedWickAssignmentRead851
  XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
  OriginalActualCompletePathMatrix948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1500000
variable {Z K Out Read:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪K)
variable (O:ActualOldNativeHeldPathFamily432 Z K Out)(C:ActualOldNativeHeldPathFamily432 Z K K)
variable (rO:ActualPathReadRegistry432 O.shape Read)(rC:ActualPathReadRegistry432 C.shape Read)
variable (slotRead:K→List Read)(outRead:Out→List Read)(scale:ℝ)
variable {x y:Z}{agree:Read→Prop}
variable (hO:ActualFirstNativeHeldPathReadEq432 O rO x y agree)(hC:ActualFirstNativeHeldPathReadEq432 C rC x y agree)
include hO hC in
theorem actualFirstNativeFixedWickSlotReadEq432
    (i:Fin n)(d:SlotChoice (O:=fun i=>OpenOccurrence key O.shape i)
      (P:=fun i j=>C.shape.Path (key i) (key j)) i)
    (hr:∀r∈actualAssignedSlotReadList432 key O.shape C.shape rO rC slotRead outRead i d,agree r):
    actualAssignedCoeff (fun i p=>O.coeff x (key i) p.1 p.2)
      (fun i j p=>C.coeff x (key i) (key j) p) scale i d =
    actualAssignedCoeff (fun i p=>O.coeff y (key i) p.1 p.2)
      (fun i j p=>C.coeff y (key i) (key j) p) scale i d:=by
  cases d with
  | inl p=>
    change O.coeff x (key i) p.1 p.2=O.coeff y (key i) p.1 p.2
    apply hO (key i) p.1 p.2
    intro r h
    exact hr r (List.mem_append_right _ (List.mem_append_left _ h))
  | inr p=>cases p with
    | inl p=>
      change C.coeff x (key i) (key p.1) p.2/(scale:ℂ)^2=
        C.coeff y (key i) (key p.1) p.2/(scale:ℂ)^2
      rw [hC (key i) (key p.1) p.2 (fun r h=>hr r (List.mem_append_right _ h))]
    | inr p=>rfl
include hO hC in
theorem actualFirstNativeFixedWickAssignmentReadEq432
    (d:ActualPhysicalAssignment key O.shape C.shape)
    (hr:∀r∈actualPhysicalAssignmentReads432 key O.shape C.shape rO rC slotRead outRead d,agree r):
    (∏i,actualAssignedCoeff (fun i p=>O.coeff x (key i) p.1 p.2)
      (fun i j p=>C.coeff x (key i) (key j) p) scale i (d i))=
    (∏i,actualAssignedCoeff (fun i p=>O.coeff y (key i) p.1 p.2)
      (fun i j p=>C.coeff y (key i) (key j) p) scale i (d i)):=by
  classical
  apply Finset.prod_congr rfl
  intro i hi
  apply actualFirstNativeFixedWickSlotReadEq432 key O C rO rC slotRead outRead scale hO hC
  intro r h
  exact hr r (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeFixedWickSlotReadEq432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeFixedWickAssignmentReadEq432
