import OriginalActualSignedWickAssignmentRead851
namespace Step17Source.Occupied.Marked
open XuGap.ActualSignedWickAssignmentRead851 XuGap.ActualGeneratedPathRow851
  XuGap.ActualRecordPathAssignments851
noncomputable section
variable {n:ℕ}{Out Read:Type}
variable {O:Fin n→Type}{P:(i:Fin n)→Fin n→Type}
variable (rO:∀i,O i→List Read)(rP:∀i j,P i j→List Read)
variable (slotRead:Fin n→List Read)(outRead:Out→List Read)(target:∀i,O i→Out)
-- Literal historical slot read branch; the selected open p retains endpoint
-- and full path; pair send uses complete chosen path. Accept keeps slot reads.
def actualOldNativeAssignedPrimitiveSlotReads432 (i:Fin n)(d:SlotChoice (O:=O) (P:=P) i):List Read:=
  slotRead i++(match d with
  | .inl p=>rO i p++outRead (target i p)
  | .inr (.inl p)=>rP i p.1 p.2
  | .inr (.inr _)=>[])

variable (a a':∀i,O i→ℂ)(c c':∀i j,P i j→ℂ)(h:ℝ)
variable (agree:Read→Prop)
variable (hO:∀i p,(∀q∈rO i p,agree q)→a i p=a' i p)
variable (hP:∀i j p,(∀q∈rP i j p,agree q)→c i j p=c' i j p)
include hO hP in
theorem actualOldNativeAssignedPrimitiveSlotReadEq432
    (i:Fin n)(d:SlotChoice (O:=O) (P:=P) i)
    (hRead:∀q∈actualOldNativeAssignedPrimitiveSlotReads432 rO rP slotRead outRead target i d,agree q):
    actualAssignedCoeff a c h i d=actualAssignedCoeff a' c' h i d:=by
  cases d with
  | inl p=>
    change a i p=a' i p
    apply hO i p
    intro q hq
    exact hRead q (List.mem_append_right _ (List.mem_append_left _ hq))
  | inr p=>
    cases p with
    | inl p=>
      change c i p.1 p.2/(h:ℂ)^2=c' i p.1 p.2/(h:ℂ)^2
      rw [hP i p.1 p.2 (fun q hq=>hRead q (List.mem_append_right _ hq))]
    | inr u=>rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAssignedPrimitiveSlotReadEq432
