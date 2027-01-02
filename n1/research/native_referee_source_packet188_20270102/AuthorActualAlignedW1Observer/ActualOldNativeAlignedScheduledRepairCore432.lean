import ActualOldNativeScheduledAlignedPairCore432
import ActualOldNativeCorrectedPhysicalRoleSets432
import ActualOldPhysicalReadTokenCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

/-- Fixed actual original repair instruction roster for ONE physical
raw field variable and one held coarse configuration. The auxiliary
forest is reconstructed from the original literal tag, and both
reference fits from the actual ordered finite-net schedule. -/
structure ActualOldNativeAlignedScheduledRepair432 (n m:ℕ)[NeZero n][NeZero m]
    (FineCell CoarseCell:Type) where
  L:ℕ
  hL:0<L
  hNM:n=L*m
  V:Config m
  gf:Site n→SU2
  gc:Site m→SU2
  CF:XuGap.ActualRepairReferenceCell851.CellComplex (n := n) (Cell := FineCell)
  CC:XuGap.ActualRepairReferenceCell851.CellComplex (n := m) (Cell := CoarseCell)
  aF:ℝ
  aC:ℝ
  RF:ℕ→ℝ
  RC:ℕ→ℝ
  rankF:FineCell→ℕ
  rankC:CoarseCell→ℕ
  netF:FineCell→List (Site n→SU2)
  netC:CoarseCell→List (Site m→SU2)
  KF:ℕ
  KC:ℕ
  tag:Site m→FrameOrder
  d0:ℝ
  χ:ℝ→ℝ

namespace ActualOldNativeAlignedScheduledRepair432
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)

def pair (U:Config n):ActualOldNativeHeldPair432 n m:=
  actualOldNativeHeldAlignedScheduledCore432 R.L U R.V R.gf R.gc R.CF R.CC R.aF R.aC R.RF R.RC
    R.rankF R.rankC R.netF R.netC R.KF R.KC R.d0 R.χ
    (actualOldNativeHeldAuxForest432 R.L R.hL R.hNM R.tag)


end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.pair
