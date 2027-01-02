import ActualExplicitAbsoluteAssignmentLabelsJan02
import ActualThreeListAssignmentReadRegistry432

/-! The literal original actualAssignedSlotReadList432 is a
function of the absolute signed input/path label alone. Accept
has the original input support but no second numeric pair read.
This is the exact local source legality decoder, not equality
of numerical coefficients. Source-only native. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
variable {K Out Read:Type}[Fintype K][Fintype Out][LinearOrder Out]
variable (OP:PathMatrix K Out)(CP:PathMatrix K K)
variable (o:ActualPathReadRegistry432 OP Read)(c:ActualPathReadRegistry432 CP Read)
variable (slotRead:K→List Read)(outRead:Out→List Read)

def actualExplicitAbsoluteSourceReadsJan02(v:ActualExplicitAbsoluteSlotLabelJan02 OP CP):List Read:=
  slotRead v.1++match v.2 with
  | .inl p=>o v.1 p.1 p.2++outRead p.1
  | .inr (.inl p)=>c v.1 p.1 p.2
  | .inr (.inr _)=>[]

variable {n:ℕ}(key:Fin n↪K)(d:ActualPhysicalAssignment key OP CP)

theorem actualExplicitAbsoluteSourceReads_eqJan02(i:Fin n):
    actualExplicitAbsoluteSourceReadsJan02 OP CP o c slotRead outRead
      (actualExplicitAbsoluteSlotLabelJan02 key OP CP d i)=
    actualAssignedSlotReadList432 key OP CP o c slotRead outRead i (d i):=by
  rcases h:d i with p|⟨p|u⟩ <;>
    simp [actualExplicitAbsoluteSourceReadsJan02,actualExplicitAbsoluteSlotLabelJan02,
      actualExplicitAbsoluteChoiceJan02,actualAssignedSlotReadList432,h]

end Step17Source.Occupied.Marked
