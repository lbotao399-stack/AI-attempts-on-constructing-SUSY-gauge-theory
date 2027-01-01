import ActualOldCenteredSlotFiniteWick432
import ActualOldMarkedBranchPreSum432

/-! Complete old physical marked assignment coordinates and their
literal raw/column/incoming/coarse support. All slots retain their
true physical site; a site label does not create a held link or a
Gaussian coordinate. All other factor reads are the actual complete
decorated factor rosters, not inferred from a field's endpoint. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualRecordPathAssignments851 XuGap.ActualPathMatrixWickRead851
noncomputable section
variable {N M:ℕ+}{k:ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldSignedSlotPhysical432 {n:ℕ}:
    SignedSlot (Slot n)→Slot n
  | .inl a=>a
  | .inr a=>a

def actualOldThreeListSlotPhysical432 {n:ℕ}:
    ActualSlots (Slot n)→Slot n
  | .inl a=>a
  | .inr (.inl a)=>actualOldSignedSlotPhysical432 a
  | .inr (.inr a)=>actualOldSignedSlotPhysical432 a

def actualOldPhysicalInputSiteRead432 (a:ActualSlots (Slot N.val)):
    List (ActualOldPhysicalRead432 N.val M.val):=
  [.fineSite (actualOldThreeListSlotPhysical432 a).1]

def actualOldPhysicalOutputSiteRead432 (a:SignedSlot (Slot M.val)):
    List (ActualOldPhysicalRead432 N.val M.val):=
  [.coarseSite (actualOldSignedSlotPhysical432 a).1]

variable {x:Site N.val}(B:ActualOldMarkedPathBranch (k:=k) x)
variable (W:ActualOldResolvedWick432 N M (ActualOldPhysicalRead432 N.val M.val))
variable [LinearOrder (SignedSlot (Slot M.val))]

/-- Exact literal chosen assignment, on the same physical old
three-list branch, not an assignment independently rebuilt
after collecting a support. -/
abbrev ActualOldResolvedMarkedAssignment432:=
  ActualPhysicalAssignment (actualOldMarkedBranchKey B)
    (actualOldResolvedOpen432 N M W).bank
    (actualOldResolvedPair432 N M W).bank

/-- Every true chosen complete assignment keeps the raw equation
clover/trace/row/triple read and all the actual separately
numbered input factors and tests. The follower's own stencil,
its own derivative/repair support, and the unique marked density
factor are not reconstructed from a list of exterior coordinates. -/
def actualOldMarkedAssignmentPhysicalReads432
    (follower density old comparison graph contour guard:
      List (ActualOldPhysicalRead432 N.val M.val))
    (d:ActualOldResolvedMarkedAssignment432 B W):
    List (ActualOldPhysicalRead432 N.val M.val):=
  actualCompleteMarkedAssignmentReads432
    (actualOldMarkedBranchKey B)
    (actualOldResolvedOpen432 N M W).bank
    (actualOldResolvedPair432 N M W).bank
    (actualOldResolvedOpen432 N M W).reads
    (actualOldResolvedPair432 N M W).reads
    actualOldPhysicalInputSiteRead432 actualOldPhysicalOutputSiteRead432
    (((actualOldEquationPathReads x B.q).toList.map ActualOldPhysicalRead432.raw)++
      [.fineSite x]++follower++density)
    old comparison graph contour guard d

end
end Step17Source.Occupied.Marked
