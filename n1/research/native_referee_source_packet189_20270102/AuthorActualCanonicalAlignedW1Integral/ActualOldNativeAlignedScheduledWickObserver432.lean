import ActualOldNativeAlignedScheduledWickShape432
import ActualOldNativeResolvedHeldFixedWick432
import ActualOldNativeFixedPathObservable432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualGeneratedComponentIntegrated851
  OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000

namespace ActualOldNativeAlignedScheduledRepair432
variable {n m:ℕ}[NeZero n][NeZero m]{FineCell CoarseCell:Type}
variable (R:ActualOldNativeAlignedScheduledRepair432 n m FineCell CoarseCell)

def resolved (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)(U0:Config n)
    (keep:ActualOldNativePrimitiveKeep432 (R.paths cutF cutC η K a wave U0)):
    ActualOldNativeHeldResolvedWick432 (Config n) n m:=
  actualOldNativeResolvedHeldFixedWick432 (R.paths cutF cutC η K a wave U0)
    (R.paths cutF cutC η K a wave) (R.shape cutF cutC η K a wave U0) keep

variable [LinearOrder (SignedSlot (Slot m))]

/-- Literal raw physical W1 observable for the exact original active
Haar/owner/ratio integral. Its extra scalar is identically one: the
actual gauge owner/ratio weight is supplied ONCE by that integral,
not multiplied a second time here. The original guard, chosen
primitive keep, original numbered slots and actual output are explicit.
No independent held draw or assumed all-label uniform price. -/
def observer (cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(wave:ℂ)(U0:Config n)
    (keep:ActualOldNativePrimitiveKeep432 (R.paths cutF cutC η K a wave U0))
    {Nslot:ℕ}(key:Fin Nslot↪ActualSlots (Slot n))(out:Finset (SignedSlot (Slot m)))
    (h:ℝ)(rare:Config n→Prop)(U:Config n):ℂ:=
  let p:=R.resolved cutF cutC η K a wave U0 keep
  actualOldNativeFixedPathObservable432 key
    (actualOldNativeFixedOpenPath432 p.plus p.J p.Pc p.minus p.P p.Ep p.Eh)
    (actualOldNativeFixedPairPath432 p.plus p.J p.Pc p.minus p.P p.M0 p.Mc) out h (fun _=>1) rare U


end ActualOldNativeAlignedScheduledRepair432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualOldNativeAlignedScheduledRepair432.observer
