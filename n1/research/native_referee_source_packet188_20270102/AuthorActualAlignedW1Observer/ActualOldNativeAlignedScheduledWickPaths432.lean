import ActualOldNativeAlignedScheduledRepairCore432
import ActualOldNativeFirstAlignedSharpWickPaths432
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

/-- Original sharp complete primitive bank at the same literal raw
configuration U. The four distinct physical path callbacks are the exact old
physical role tokens; no additional centered coordinate reindex. -/
def paths (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)(U:Config n):
    ActualOldNativePhysicalWickPrimitiveBank432 n m (ActualOldCorrectedPhysicalRead432 n m):=
  actualOldNativeFirstAlignedSharpWickPaths432 R.L R.hL R.hNM (R.pair U) cutF cutC η K a
    (fun e=>[.inl (.column e)])
    (fun e=>[.inr e])
    (fun e=>[.inl (.incoming e)])
    (fun e=>[.inl (.coarse e)]) wave


end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.paths
