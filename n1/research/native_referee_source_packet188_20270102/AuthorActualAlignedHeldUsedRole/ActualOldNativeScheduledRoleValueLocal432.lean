import ActualOldNativeScheduledRoleLocals432
import ActualOldNativeCorrectedRoleValueCore432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
namespace ActualOldNativeAlignedScheduledRepair432
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)
theorem roleLocal (role:List (ActualOldCorrectedPhysicalRead432 n m))(guards:Finset (Link n))(V V':Config n)
    (hS:∀e∈R.rawReads role guards,V e=V' e)
    (e:ActualOldCorrectedPhysicalRead432 n m)(he:e∈role):
    actualOldNativeCorrectedRoleValue432 V (R.pair V) e=
      actualOldNativeCorrectedRoleValue432 V' (R.pair V') e:=
  actualOldNativeCorrectedRoleValueLocal432 role V V' (R.pair V) (R.pair V')
    (R.rawLocal role guards V V' hS)
    (R.columnLocal role guards V V' hS)
    (R.incomingLocal role guards V V' hS)
    (R.coarseLocal V V')
    (R.alignedLocal role guards V V' hS) e he
end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.roleLocal
