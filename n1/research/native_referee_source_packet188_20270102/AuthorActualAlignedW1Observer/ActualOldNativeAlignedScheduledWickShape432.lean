import ActualOldNativeAlignedScheduledWickPaths432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

namespace ActualOldNativeAlignedScheduledRepair432
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)

noncomputable abbrev shape (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)(U V:Config n):=
  actualOldNativeFirstAlignedSharpShape432 R.L R.hL R.hNM (R.pair U) (R.pair V) cutF cutC η K a
    (fun e=>[.inl (.column e)] :Link n→List (ActualOldCorrectedPhysicalRead432 n m))
    (fun e=>[.inr e] :Link n→List (ActualOldCorrectedPhysicalRead432 n m))
    (fun e=>[.inl (.incoming e)] :Link n→List (ActualOldCorrectedPhysicalRead432 n m))
    (fun e=>[.inl (.coarse e)] :Link m→List (ActualOldCorrectedPhysicalRead432 n m)) wave wave


end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.shape
