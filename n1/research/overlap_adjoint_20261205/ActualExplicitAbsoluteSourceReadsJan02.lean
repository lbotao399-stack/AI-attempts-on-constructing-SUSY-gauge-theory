import ActualExplicitAbsoluteAssignmentLabelsJan02
import ActualThreeListAssignmentReadRegistry432
import ActualOldPhysicalTwoListOwnerDecoration432
import ActualCorrectedOwnerOrbitReadJan02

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

/-- Original sender's complete physical owner read adds the
actual target input token after its selected numeric path.
The accepting input retains its own token only, never a
second numeric pair. Absolute label determines this list. -/
def actualExplicitAbsoluteOwnerFullReadsJan02(v:ActualExplicitAbsoluteSlotLabelJan02 OP CP):List Read:=
  actualExplicitAbsoluteSourceReadsJan02 OP CP o c slotRead outRead v++
    match v.2 with
    | .inr (.inl p)=>slotRead p.1
    | _=>[]

theorem actualExplicitAbsoluteOwnerFullReads_eqJan02(i:Fin n):
    actualExplicitAbsoluteOwnerFullReadsJan02 OP CP o c slotRead outRead
      (actualExplicitAbsoluteSlotLabelJan02 key OP CP d i)=
    actualOldOwnerFullSlotDecorationReads432 key OP CP o c slotRead outRead d i:=by
  unfold actualExplicitAbsoluteOwnerFullReadsJan02 actualOldOwnerFullSlotDecorationReads432
  rw [actualExplicitAbsoluteSourceReads_eqJan02]
  rcases h:d i with p|⟨p|u⟩ <;>
    simp [actualExplicitAbsoluteSlotLabelJan02,actualExplicitAbsoluteChoiceJan02,h]

section SiteIncidence
open XuGap.ActualFiniteSU2OverlapU01
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "R"=>OldPhysicalRead (N:=N)(M:=M)
local notation "K0"=>ActualSlots (Slot N.val)
local notation "O0"=>SignedSlot (Slot M.val)
variable (Op:PathMatrix K0 O0)(Cp:PathMatrix K0 K0)

def actualExplicitAbsoluteSlotSitesJan02(v:ActualExplicitAbsoluteSlotLabelJan02 Op Cp):List R:=
  [.fineSite (actualExplicitInputPhysicalSiteJan02 v.1)]++
    match v.2 with
    | .inl p=>[.coarseSite (actualOldComparisonUnderlyingCoord432 p.1).1]
    | .inr (.inl p)=>[.fineSite (actualExplicitInputPhysicalSiteJan02 p.1)]
    | .inr (.inr _)=>[]

theorem actualExplicitAbsoluteSlotSites_eqJan02 {m:ℕ}(ky:Fin m↪K0)
    (dd:ActualPhysicalAssignment ky Op Cp)(i:Fin m):
    actualExplicitAbsoluteSlotSitesJan02 Op Cp
      (actualExplicitAbsoluteSlotLabelJan02 ky Op Cp dd i)=
    actualExplicitAssignedSlotSitesJan02 ky Op Cp dd i:=by
  rcases h:dd i with p|⟨p|q⟩ <;>
    simp [actualExplicitAbsoluteSlotSitesJan02,actualExplicitAssignedSlotSitesJan02,
      actualExplicitAbsoluteSlotLabelJan02,actualExplicitAbsoluteChoiceJan02,h]

def actualExplicitColorClassPhysicalSiteJan02:
    ActualSlots (Site N.val×Fin 4)→Site N.val
  | .inl a=>a.1
  | .inr (.inl a)=>(Sum.elim id id a).1
  | .inr (.inr a)=>(Sum.elim id id a).1

theorem actualExplicitColorClassPhysicalSite_eqJan02(s:K0):
    actualExplicitColorClassPhysicalSiteJan02 (actualColorOrbitSlotClassJan02 s)=
      actualExplicitInputPhysicalSiteJan02 s:=by
  rcases s with a|⟨a|a⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> rfl

theorem actualExplicitColorOrbitSamePhysicalSiteJan02(a b:K0)
    (h:actualColorOrbitSlotClassJan02 a=actualColorOrbitSlotClassJan02 b):
    actualExplicitInputPhysicalSiteJan02 a=actualExplicitInputPhysicalSiteJan02 b:=by
  rw [←actualExplicitColorClassPhysicalSite_eqJan02 a,
    ←actualExplicitColorClassPhysicalSite_eqJan02 b,h]
end SiteIncidence

end Step17Source.Occupied.Marked
